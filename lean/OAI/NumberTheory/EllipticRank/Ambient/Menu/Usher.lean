module

public import OAI.NumberTheory.RankCircuits.Rectangle.Lanes

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits Square

namespace Usher

open NumberField
open scoped Classical

variable {K L J : Type} [Field K] [NumberField K]

abbrev Cols (K L J : Type) [Field K] [NumberField K] :=
  J → Gal(K/ℚ) → Matrix L L K

abbrev Letter (K L J : Type) [Field K] :=
  (J → L → 𝓞 K) × (L → 𝓞 K)

variable (A : Cols K L J) (d : 𝓞 K)

/-- A common denominator. -/
def Coherent : Prop :=
  d ≠ 0 ∧ ∀ j σ, Integral ((d : K) • A j σ)

variable [Fintype J] [Fintype L] (σ : Gal(K/ℚ))

/-- Act by the sum of cleared columns. -/
def columns : (J → L → 𝓞 K) →+ (L → 𝓞 K) where
  toFun x := ∑ j, Track.act ((d : K) • A j σ) (x j)
  map_zero' := by simp
  map_add' x y := by simp [Finset.sum_add_distrib]

/-- Vertical residual after clearing. -/
def form : Letter K L J →+ (L → 𝓞 K) where
  toFun xy := d • xy.2 - columns A d σ xy.1
  map_zero' := by simp
  map_add' := by intros; simp [smul_add]; abel

variable {A d}

theorem form_value (ok : Coherent A d) (p : Letter K L J) (i : L) :
    (form A d σ p i : K) =
      d * ((p.2 i : K) - ∑ j, (A j σ).mulVec (fun a => p.1 j a) i) := by
  rw [mul_sub,Finset.mul_sum]
  have h (j) := congrFun (Track.coe_act (ok.2 j σ) (p.1 j)) i
  simp [Matrix.smul_mulVec] at h
  simp [form,columns,h]
  rfl

end Usher
end OAI.NumberTheory.EllipticRank.Casting
