module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Higher.Exhibit
import OAI.NumberTheory.BirchSwinnertonDyer.Frobenius

/-!
# Weight intervals
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Higher
open Plate Plate.ExtQ Plate.Rzn TensorProduct Filter Module
open scoped Topology

open Weight (wt Fr)
open Function

theorem eventually_cycl₂ : ∀ᶠ fr in Fr.filter, cycl₂ fr.g = fr.q := by
  filter_upwards [Fr.eventually_ne_p 2] with fr hp
  have h : fr.v.p ≠ ⟨2,Nat.prime_two⟩ := fun e => hp.symm (congrArg Subtype.val e)
  rw [Fr.g,map_pow,cycl₂_apply,cycl₂unit,Common.cyc_arithFrob _ h,
    PadicInt.coe_natCast,←Nat.cast_pow,fr.q_eq]

theorem eventually_cycC : ∀ᶠ fr in Fr.filter, cycC fr.g = fr.q := by
  filter_upwards [eventually_cycl₂] with fr h
  simp [cycC_apply,h]

section
variable {M : Type} [AddCommGroup M] [Module ℂ M]
  {N : Type} [AddCommGroup N] [Module ℂ N]
  {A : End ℂ M} {B : End ℂ N} {f : M →ₗ[ℂ] N} {z : ℂ}

theorem eigen_inj (h : ∀ x, f (A x) = B (f x)) (inj : Injective f)
    (hz : A.HasEigenvalue z) : B.HasEigenvalue z := by
  obtain ⟨x,hx⟩ := hz.exists_hasEigenvector
  have he : B.HasEigenvector z (f x) :=
    ⟨End.mem_eigenspace_iff.mpr (by rw [←h,hx.apply_eq_smul,map_smul]),
      (map_ne_zero_iff f inj).mpr hx.2⟩
  exact End.hasEigenvalue_of_hasEigenvector he

theorem eigen_surj [FiniteDimensional ℂ M] [FiniteDimensional ℂ N]
    (h : ∀ x, f (A x) = B (f x)) (surj : Surjective f)
    (hz : B.HasEigenvalue z) : A.HasEigenvalue z := by
  rw [End.hasEigenvalue_iff,End.eigenspace_def,Ne,LinearMap.ker_eq_bot,
    LinearMap.injective_iff_surjective] at hz ⊢
  intro ha
  apply hz
  rintro y
  obtain ⟨x,rfl⟩ := surj y
  obtain ⟨x,rfl⟩ := ha x
  exact ⟨f x,by simp [h]⟩

theorem eigen_smul {c : ℂ} (hc : c ≠ 0) (hz : (c • A).HasEigenvalue z) :
    A.HasEigenvalue (z/c) := by
  obtain ⟨x,hx⟩ := hz.exists_hasEigenvector
  refine End.hasEigenvalue_of_hasEigenvector (x := x) ⟨End.mem_eigenspace_iff.mpr ?_,hx.2⟩
  rw [div_eq_inv_mul,mul_smul,←hx.apply_eq_smul,LinearMap.smul_apply,inv_smul_smul₀ hc]

end

variable {V : Type} [AddCommGroup V] [Module ℚ V]
  {W : Type} [AddCommGroup W] [Module ℚ W] {X : Rzn V} {Y : Rzn W}

/-- Weight bounds, allowing ε-error. -/
def RangeWt (X : Rzn V) (lo hi : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ fr in Fr.filter, ∀ z, (X.rhoC fr.g).HasEigenvalue z →
    lo - ε ≤ wt fr.q z ∧ wt fr.q z ≤ hi + ε

theorem eventually_injective_rhoC (X : Rzn V) :
    ∀ᶠ g in 𝓝 1, Injective (X.rhoC g) := by
  obtain ⟨G,o,_,h⟩ := X.exists_acts
  filter_upwards [o.mem_nhds G.one_mem] with g hg
  have e : X.rhoC g⁻¹ * X.rhoC g = 1 := by
    rw [←h.rhoC_mul (G.inv_mem hg) hg,inv_mul_cancel,rhoC_one]
  exact LeftInverse.injective (show LeftInverse (X.rhoC g⁻¹) (X.rhoC g) from DFunLike.congr_fun e)

theorem eventually_eigen_ne_zero (X : Rzn V) :
    ∀ᶠ g in 𝓝 1, ∀ z, (X.rhoC g).HasEigenvalue z → z ≠ 0 := by
  filter_upwards [eventually_injective_rhoC X] with g hg
  rintro z hz rfl
  obtain ⟨x,hx⟩ := hz.exists_hasEigenvector
  exact hx.2 (hg (by simp [hx.apply_eq_smul]))

namespace RangeWt

variable {lo hi : ℝ} {f : V →ₗ[ℚ] W}

theorem inj (h : RangeWt Y lo hi) (hf : X.Hom Y f) (inj : Injective f) :
    RangeWt X lo hi := by
  intro ε hε
  filter_upwards [h ε hε,Fr.tendsto_g.eventually hf.galC] with fr hr he z hz
  exact hr z (eigen_inj he ((BC.injective_bc ℂ).mpr inj) hz)

theorem surj (h : RangeWt X lo hi) (hf : X.Hom Y f) (surj : Surjective f) :
    RangeWt Y lo hi := by
  have := X.finite
  have := Y.finite
  intro ε hε
  filter_upwards [h ε hε,Fr.tendsto_g.eventually hf.galC] with fr hr he z hz
  exact hr z (eigen_surj he ((BC.surjective_bc ℂ).mpr surj) hz)

theorem piece (h : RangeWt Y lo hi) (hp : X.Piece Y) :
    RangeWt X lo hi := by
  obtain ⟨_,_,_,hi,hf,inj',surj'⟩ := hp
  exact (h.inj hi inj').surj hf surj'

theorem mono (h : RangeWt X lo hi) {a b} (ha : a ≤ lo) (hb : hi ≤ b) :
    RangeWt X a b := by
  intro ε hε
  filter_upwards [h ε hε] with fr hr z hz
  exact ⟨(sub_le_sub ha le_rfl).trans (hr z hz).1,(hr z hz).2.trans (by gcongr)⟩

theorem twist (h : RangeWt X lo hi) (m : ℤ) :
    RangeWt (X.twist m) (lo - 2*m) (hi - 2*m) := by
  intro ε hε
  filter_upwards [h ε hε,eventually_cycC,
    Fr.tendsto_g.eventually (eventually_eigen_ne_zero (X.twist m))]
    with fr hr hc hn z hz
  have nz := hn z hz
  rw [rhoC_twist,hc] at hz
  have nq : (fr.q : ℂ)^m ≠ 0 := zpow_ne_zero _ (by exact_mod_cast fr.q_pos.ne')
  have k := hr _ (eigen_smul nq hz)
  rw [Weight.wt_div _ nz nq,Weight.wt_self_zpow fr.one_lt_q] at k
  constructor <;> linarith

theorem spectralGood (h : RangeWt X lo hi) {b : ℕ} (hb : hi-lo ≤ 2*b-2) :
    SpectralGood b X.rhoC := by
  filter_upwards [h (1/4) (by norm_num)] with _ hr
  exact clear_interval _ _ (by linarith) hr

theorem period_mem (h : RangeWt X lo hi) (hx : X.Eligible)
    {b : ℕ} (hb : hi-lo ≤ 2*b-2) {z} (hz : X.Period z) : z ∈ exhibitField b :=
  (exhibit_period hx (h.spectralGood hb) hz).mem

end RangeWt

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Higher
