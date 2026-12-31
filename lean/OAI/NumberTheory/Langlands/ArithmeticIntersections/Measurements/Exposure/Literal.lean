module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.ProfileAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.DigitCutData.BasicProfile
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Cell.CellBasis
import Mathlib.LinearAlgebra.TensorProduct.RightExactness

/-!
# Cellwise formulae for profile agreement
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Exposure

open ArithmeticGeometry.Langlands

open Reading
open scoped TensorProduct ENNReal

variable {p : ℕ} [Fact p.Prime]
variable {N L X : Type} [Finite X] {holds : Book N → Set L → Prop}
variable (S : Spectrum p holds) (a : Apt N) (t : ℝ) (x : L → X)

section
variable {t x}

/-- Untilting. Sup of grades of projections (nonnegative part sufficient). -/
theorem physical_profile [ProfileAPI] (hx : Bits holds (0,t) x)
    (y : X → unitBall (Cp p)) (q : Plane) :
    S.profile a t x (physical y) q =
    ⨆ c, ⨆ (_ : q ∈ c), ⨆ b, ⨆ (_ : Grade
      ((S.cuts t a).proj c (S.signal t x (fun i => y i))) b),
      ENNReal.ofReal b := by
  simp_rw [S.physical_cell hx]
  refine le_antisymm ?_ (iSup₂_le fun _ hc => iSup₂_le fun _ g => g q hc)
  refine le_of_forall_lt_imp_le_of_dense fun z hz => ?_
  obtain ⟨b,-,hz,hb⟩ := ENNReal.lt_iff_exists_real_btwn.mp hz
  obtain ⟨c,hc,h⟩ := Cell.exists_mem_subset (S.profile_lsc a t x (valid_physical y) q _ hb)
  exact le_iSup₂_of_le c hc (le_iSup₂_of_le b (fun _ g => (h g).le) hz.le)

theorem physical_indicator [ProfileAPI] (hx : Bits holds (0,t) x)
    (u : Set X) (q : Plane) :
    S.profile a t x (physical (u.indicator 1)) q =
    ⨆ c, ⨆ (_ : q ∈ c), ⨆ b, ⨆ (_ : Grade
      ((S.cuts t a).proj c (DigitRing.theta (S.evalDigit t x (u.indicator 1)))) b),
      ENNReal.ofReal b := by
  have e : (fun i => (u.indicator 1 i : unitBall (Cp p)).val) =
      fun i => (Ainf.thetaIterate p (Cp p) 0 (u.indicator 1 i) : Cp p) := by
    funext i
    by_cases h : i ∈ u <;> simp [h]
  rw [physical_profile S a hx,e,← DigitRing.ghost_zero,S.evalDigit_ghost hx]
end

variable {K : Type} [Field K] [NumberField K]
local notation "R" => AinfC p
local notation "W" => DigitRing p (Spectrum.A S t)
local notation "T" => AinfOrder p K

def evalBranch (y : X → T) : T ⊗[R] W :=
  ∑ᶠ i, y i ⊗ₜ[R] S.weigh t x i

variable [DigitLaws]

def branchProj (c : Cell Plane) : T ⊗[R] W →ₗ[R] T ⊗[R] W :=
  ((S.cutData t a).digitProjLinear c).lTensor T

def Reduced (z : T ⊗[R] W) (I : Ideal T) :=
  z ∈ I.map (Algebra.TensorProduct.includeLeft : T →ₐ[R] T ⊗[R] W)

omit [NumberField K] in
lemma reduced_iff (y : X → T) (c : Cell Plane) (I : Ideal T) :
    Reduced S t (branchProj S a t c (evalBranch S t x y)) I ↔
    (∑ᶠ i, Ideal.Quotient.mk I (y i) ⊗ₜ[R] ((S.digitCuts t a).proj c (S.weigh t x i))) = 0 := by
  have h : RingHom.ker (Algebra.TensorProduct.map (Ideal.Quotient.mkₐ R I) (AlgHom.id R W)) =
      I.map (Algebra.TensorProduct.includeLeft : T →ₐ[R] T ⊗[R] W) := by
    rw [Algebra.TensorProduct.rTensor_ker _ (Ideal.Quotient.mkₐ_surjective _ _)]
    have k : RingHom.ker (Ideal.Quotient.mkₐ R I) = I := by
      ext yn
      exact Ideal.Quotient.eq_zero_iff_mem
    rw [k]
  rw [Reduced, ← h, RingHom.mem_ker]
  let := Fintype.ofFinite X
  simp only [evalBranch,branchProj,finsum_eq_sum_of_fintype,map_sum,
    LinearMap.lTensor_tmul,Algebra.TensorProduct.map_tmul]
  rfl

/-- Sup of depths of spectral projections: here slice ideal membership
is divisibility modulo branch power. -/
theorem branch_profile [ProfileAPI] (σ : K →+* Cp p) (m) (y : X → T) (q : Plane) :
    S.profile a t x (branch σ m y) q =
    ⨆ c, ⨆ (_ : q ∈ c), ⨆ r : ℚ, ⨆ (_ : Reduced S t
      (branchProj S a t c (evalBranch S t x y))
      (boxSlice p ((AinfOrder.branch p σ 0)^m) r)),
      ENNReal.ofReal (r * Real.log p) := by
  have e (c r) := (reduced_iff S a t x y c _).trans (S.branch_cell σ m y a t x c r)
  refine le_antisymm ?_ (iSup₂_le fun c hc => iSup₂_le fun r g => (e c r).mp g q hc)
  refine DigitRing.depth_order p fun r hr => ?_
  obtain ⟨c,hc,h⟩ := Cell.exists_mem_subset (S.profile_lsc a t x (valid_branch σ m y) q _ hr)
  exact le_iSup₂_of_le c hc (le_iSup₂_of_le r ((e c r).mpr fun _ g => (h g).le) le_rfl)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Exposure
