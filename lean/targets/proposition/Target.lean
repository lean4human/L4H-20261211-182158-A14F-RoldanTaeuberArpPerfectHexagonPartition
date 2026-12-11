import Mathlib

def wishpool_target_prop : Prop :=
  let triangle (cell : ℤ × ℤ × Bool) : Set (ℝ × ℝ) :=
    let x : ℝ := (cell.1 : ℝ)
    let y : ℝ := (cell.2.1 : ℝ)
    if cell.2.2 = true then
      {p | x ≤ p.1 ∧ y ≤ p.2 ∧ p.1 + p.2 ≤ x + y + 1}
    else
      {p | p.1 ≤ x + 1 ∧ p.2 ≤ y + 1 ∧ x + y + 1 ≤ p.1 + p.2}
  let region (piece : Finset (ℤ × ℤ × Bool)) : Set (ℝ × ℝ) :=
    {p | ∃ cell ∈ piece, p ∈ triangle cell}
  let hexagon (n : ℕ) : Set (ℝ × ℝ) :=
    {p | |p.1| ≤ (n : ℝ) ∧ |p.2| ≤ (n : ℝ) ∧ |p.1 + p.2| ≤ (n : ℝ)}
  let squaredDistance (p q : ℝ × ℝ) : ℝ :=
    let dx := p.1 - q.1
    let dy := p.2 - q.2
    dx ^ 2 + dx * dy + dy ^ 2
  ∃ (n : ℕ) (pieces : Finset (Finset (ℤ × ℤ × Bool))),
    1 ≤ n ∧
    2 ≤ pieces.card ∧
    (∀ A ∈ pieces, A.Nonempty ∧ Convex ℝ (region A)) ∧
    (∀ p : ℝ × ℝ, p ∈ hexagon n ↔ ∃ A ∈ pieces, p ∈ region A) ∧
    (∀ A ∈ pieces, ∀ B ∈ pieces, A ≠ B →
      Disjoint A B ∧ A.card = B.card ∧
      ¬ (∃ f : (ℝ × ℝ) ≃ (ℝ × ℝ),
        (∀ p q : ℝ × ℝ, squaredDistance (f p) (f q) = squaredDistance p q) ∧
        (∀ p : ℝ × ℝ, p ∈ region A ↔ f p ∈ region B)))
