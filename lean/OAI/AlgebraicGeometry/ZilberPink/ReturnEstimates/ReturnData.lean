module

public import OAI.NumberTheory.Transcendence.PeriodBounds.ArithmeticOrbits.FiniteOrbits
public import OAI.NumberTheory.Transcendence.PeriodBounds.SchwarzBounds.Comparison

/-!
# Packet supply interface

Two outputs:

* For a root variety open: `Supply`, coarse and (with extra hypotheses)
  fine price. Given arbitrary requests to hit labels in a finite orbit,
  supplies packet point, embeddings, return markings etc., so all the
  jumps hit the required labels.
* At a scalar: `OppositeSupply`, fine-price packets near it and its negative.

Extensive use of *Arithmetic estimates*; adapted e.g. from `ArithmeticOrbits.Roped`
(including home-participation formulation of `SchwarzBounds.FullAt`), using the library's
actual `MarkedOrbitBranch`, `Leaf` etc.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates

open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.PeriodBounds
open MarkedSystems HodgeBounds SchwarzBounds ArithmeticOrbits

def coarsePrice (C d h δ : ℝ) : Prop :=
  h ≤ C ∧ 1 ≤ d * δ * C

/-- Fine price with a saving in the exponent. -/
def finePrice (k η d h δ : ℝ) : Prop :=
  1 + h ≤ d * δ * k ^ (1 - η)

variable {ι J : Type} {Z : Hall}

/-- Packet supply data for one request. -/
structure Fulfill (cc : ι → Z.A) (R : Set Z.Mark) (price : ℝ → ℝ → ℝ → Prop)
    (M : Dart Z) (tag : J → M.I) (j₀ : J) (b : MarkedOrbitBranch Z J) : Prop where
  home : ∃ p : Pick b.leaf j₀, p.aut = RingEquiv.refl ℂ ∧ b.plays p = b.x
  region {j} (p : Pick b.leaf j) : b.plays p ∈ R
  hits {j} (p : Pick b.leaf j) : M.act (b.jump p) (tag j₀) = tag j
  cost : price (Nat.card M.I) (Arith.affineHeight (b.pt ∘ cc)) b.leaf.δ

/-- Supply for arbitrary finite orbit and labels, at given price. -/
def Supply (Z : Hall) (cc : ι → Z.A) (R : Set Z.Mark) (price : ℝ → ℝ → ℝ → Prop) : Prop :=
  ∀ (M : Dart Z) {J : Type} [Finite J] (tag : J → M.I) (j₀ : J),
    ∃ b, Fulfill cc R price M tag j₀ b

theorem Fulfill.home_mem {cc : ι → Z.A} {R : Set Z.Mark} {price : ℝ → ℝ → ℝ → Prop}
    {M : Dart Z} {tag : J → M.I} {j₀ : J} {b : MarkedOrbitBranch Z J}
    (h : Fulfill cc R price M tag j₀ b) : b.x ∈ R := by
  obtain ⟨p, -, hp⟩ := h.home
  exact hp ▸ h.region p

theorem Supply.mono {cc : ι → Z.A} {R R' : Set Z.Mark} {price price' : ℝ → ℝ → ℝ → Prop}
    (h : Supply Z cc R price) (hr : R ⊆ R') (hp : ∀ d h δ, price d h δ → price' d h δ) :
    Supply Z cc R' price' := by
  intro M J _ tag j₀
  obtain ⟨b, hb⟩ := h M tag j₀
  exact ⟨b, hb.home, fun p ↦ hr (hb.region p), hb.hits, hp _ _ _ hb.cost⟩

/-- Opposite packets: `false` returns within r of z, `true` within r of -z. -/
structure IsOpposite (E : IntermediateField ℚ ℂ) (z : ℂ) (k η r : ℝ)
    (L : Leaf Bool) (y : ℂ) : Prop where
  home : L.Has false (RingEquiv.refl ℂ)
  le : E ≤ L.D
  fixes {i} (p : Pick L i) (x : E) : p.aut x = x
  mem : y ∈ L.D
  dist_le {i : Bool} (p : Pick L i) : dist (p.aut y) (if i then -z else z) ≤ r
  cost : 1 + Arith.height y ≤ L.δ * k ^ (1 - η)

def OppositeSupply (E : IntermediateField ℚ ℂ) (z : ℂ) (k η r : ℝ) : Prop :=
  ∃ L y, IsOpposite E z k η r L y

end OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates
