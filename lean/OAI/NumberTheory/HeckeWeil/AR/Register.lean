module

public import OAI.NumberTheory.HeckeWeil.AR.LatticeDefs
public import Mathlib.Algebra.BigOperators.WithTop

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.HeckeWeil.AR

universe u v

/-- A pooled lattice of windows. -/
class WindowLat (X : Type*) extends ConditionallyCompleteLattice X, ShiftLat X where
  strict : Strict X
  capped (x : X) : Capped x
attribute [instance] WindowLat.strict

/-- The specialization map (without heights). -/
structure IsSpec {L X : Type*} [RankLat L] [ShiftLat X]
    (S : L → ℝ → X) : Prop where
  rate : Axis.rate X = total L
  nonpos (x : L) {t : ℝ} (ht : t ≤ 0) : S x t = 0
  mono {x y : L} (h : x ≤ y) (t : ℝ) : S x t ≤ S y t
  bot (t : ℝ) : S ⊥ t = 0
  top {t : ℝ} (ht : 0 ≤ t) : S ⊤ t = anchor t
  len (x : L) {t : ℝ} (ht : 0 ≤ t) : AR.len (S x t) = t * AR.len x
  inf_anchor (x : L) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    S x t ⊓ anchor s = S x s
  sup_anchor (x : L) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    S x t ⊔ anchor s = shift (S x (t - s)) s

/-- Intersection defect in the product formula (not to be confused with
"defect" in the sense of a gap — length modulo a subobject). -/
def defect {L X : Type*} [RankLat L] [ShiftLat X] (S : L → ℝ → X)
    (x y : L) (t : ℝ) : ℝ := len (S x t ⊓ S y t) - t * len (x ⊓ y)

/-- Single arithmetic register. -/
structure Register {ι : Type v} (ν : ι → ℝ) where
  L : Type u
  [rankLat : RankLat L]
  X : ι → Type u
  [windowLat : ∀ i, WindowLat (X i)]
  ht : L → WithTop ℝ
  ht_nonneg (x : L) : 0 ≤ ht x
  ht_bot : ht ⊥ = 0
  ht_top : ht ⊤ = 0
  spec : (i : ι) → L → ℝ → X i
  isSpec (i : ι) : IsSpec (spec i)
  angle (x y : L) (s : Finset ι) (t : ι → ℝ) (ht₀ : ∀ i ∈ s, 0 ≤ t i) :
    ht (x ⊓ y) + ht (x ⊔ y) + (↑(∑ i ∈ s, ν i * defect (spec i) x y (t i) : ℝ) : WithTop ℝ) ≤
      ht x + ht y

attribute [instance] Register.rankLat Register.windowLat

end OAI.NumberTheory.HeckeWeil.AR
