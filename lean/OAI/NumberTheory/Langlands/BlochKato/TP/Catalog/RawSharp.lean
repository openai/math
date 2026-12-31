module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Catalog.Catalog
public import OAI.NumberTheory.Langlands.RankedBasic
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Order.Filter.Basic

/-!
# Pair sharpness before taking the limit

This is the arithmetic input for Paper 9 PP preservation, from finite models.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Catalog

variable {D P I : Type} [AddCommGroup P] (c : Catalog D P)
variable {L : I → Type} [∀ i, Lattice (L i)] [∀ i, Ranked (L i)] [∀ i, OrderTop (L i)]

/-- Sharpness and finite-test approximation for a family, valid eventually on each finite
window. Slot length factor normalized (=1).

`J` is a depth constraint in the master independent of pole; at pole p take its meet with
`W p`. Consequently rectangle pullback after exhaustion only needs eventual wire
monotonicity (available as separate input).
-/
structure RawSharp (u : Filter I)
    (W : (i : I) → (Bool → P) → L i) (J : (i : I) → D → L i) : Prop where
  test {d p x y} : c.Good d → c.Test d x y → ∀ᶠ i in u,
    J i d ⊓ W i p ≤ W i (p - Pi.single false x) ⊔ W i (p - Pi.single true y)
  approx {d p ε} : c.Good d → 0 < ε → ∃ s : Finset (P × P),
    (∀ xy ∈ s, c.Test d xy.1 xy.2) ∧ ∀ᶠ i in u,
      gap (W i p ⊓ s.inf (fun xy =>
        W i (p - Pi.single false xy.1) ⊔ W i (p - Pi.single true xy.2))) (J i d) ≤ ε
  lower {d μ ν E r p} : c.Good d → c.Rate d μ ν E r →
    μ < c.width (p false) → ν < c.width (p true) → ∀ᶠ i in u,
    (c.width (p false) - μ) * (c.width (p true) - ν) - E ≤ rk (J i d ⊓ W i p)
  upper {d μ ν E r p} : c.Good d → c.Rate d μ ν E r → ∀ᶠ i in u,
    rk (J i d ⊓ W i p) ≤ max (c.width (p false) - μ) 0 * max (c.width (p true) - ν) 0
  high {d μ ν E r p} : c.Good d → c.Rate d μ ν E r →
    r < c.width (p false) → r < c.width (p true) → ∀ᶠ i in u,
    rk (J i d ⊓ W i p) = (c.width (p false) - μ) * (c.width (p true) - ν) - E
  guard {A B C r p} : c.Guard A B C r → c.Good A.1 → c.Good B.1 → c.Good C.1 →
    r < c.width (p false) → r < c.width (p true) → ∀ᶠ i in u,
    J i C.1 ⊓ W i (p - C.2) ≤ (J i A.1 ⊓ W i (p - A.2)) ⊔ (J i B.1 ⊓ W i (p - B.2))

/-- Refine the indexing filter with no change at each model. -/
theorem RawSharp.reindex {u : Filter I} {W : (i : I) → (Bool → P) → L i}
    {J : (i : I) → D → L i} {c : Catalog D P} (h : c.RawSharp u W J)
    {I' : Type} {v : Filter I'} {e : I' → I} (he : Filter.Tendsto e v u) :
    c.RawSharp v (fun i => W (e i)) (fun i => J (e i)) where
  test := fun hd hxy => he.eventually (h.test hd hxy)
  approx := by
    intro d p ε hd hε
    obtain ⟨s,h₁,h₂⟩ := h.approx (p := p) hd hε
    exact ⟨s,h₁,he.eventually h₂⟩
  lower := fun a b d e => he.eventually (h.lower a b d e)
  upper := fun a b => he.eventually (h.upper a b)
  high := fun a b d e => he.eventually (h.high a b d e)
  guard := fun a b d e g k => he.eventually (h.guard a b d e g k)

end OAI.NumberTheory.Langlands.BlochKato.TP.Catalog
