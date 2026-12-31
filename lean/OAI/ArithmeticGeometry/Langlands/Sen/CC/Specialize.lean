module

public import OAI.ArithmeticGeometry.Langlands.Sen.CC.Boundary
public import OAI.ArithmeticGeometry.Langlands.Sen.CC.CCAPI
public import OAI.NumberTheory.Langlands.PeriodRealization
import OAI.NumberTheory.Langlands.BdRPlus.Jet

/-!
# Specialization and truncated jets

Basic algebra for projecting a band or finite stage into de Rham periods.
We use topology on period jets only through closedness of finite-dimensional
subspaces.
-/

@[expose] public noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.Sen.CC

open NumberTheory.Langlands

open FF

section Root

variable {K A : Type*} [Field K] [CharZero K] [CommRing A] [Algebra K A]

omit [CharZero K] [Algebra K A] in
private lemma diff_power {x y : A} (hy : x-1 ∣ y-1) (N : ℕ) :
    (x-y)*(x-1) ∣ x^N - y^N - N*(x-y) := by
  induction N with
  | zero => simp
  | succ N ih =>
    have h : x-1 ∣ y^N-1 := hy.trans (sub_one_dvd_pow_sub_one _ _)
    rw [pow_succ, pow_succ, Nat.cast_succ, show
      x^N*x - y^N*y - (↑N+1)*(x-y) =
        (x^N-y^N-N*(x-y))*x + N*((x-y)*(x-1)) + (x-y)*(y^N-1) by ring]
    exact dvd_add (dvd_add (dvd_mul_of_dvd_left ih _) (dvd_mul_left ..))
      (mul_dvd_mul_left _ h)

lemma mem_of_pow (S : Subalgebra K A) {x : A} (hx : IsNilpotent (x-1))
    {N : ℕ} (hn : N ≠ 0) (h : x^N ∈ S) : x ∈ S := by
  have step (i : ℕ) : ∃ y ∈ S, (x-1)^(i+1) ∣ x-y := by
    induction i with
    | zero => exact ⟨1, S.one_mem, by simp⟩
    | succ i ih =>
      obtain ⟨y, hy, he⟩ := ih
      have hy1 : x-1 ∣ y-1 := by
        rw [show y-1 = (x-1) - (x-y) by ring]
        exact dvd_sub (dvd_refl _) ((dvd_pow_self _ (Nat.succ_ne_zero i)).trans he)
      refine ⟨_, S.add_mem hy (S.toSubmodule.smul_mem (N : K)⁻¹ (S.sub_mem h (S.pow_mem hy N))), ?_⟩
      have d : (x-1)^(i+1+1) ∣ x^N-y^N-N*(x-y) := by
        rw [pow_succ]
        exact (mul_dvd_mul_right he _).trans (diff_power hy1 N)
      rw [← nsmul_eq_mul, ← Nat.cast_smul_eq_nsmul K] at d
      have d' : (x-1)^(i+1+1) ∣ (N : K)⁻¹ • (x^N-y^N-(N : K) • (x-y)) := by
        rw [Algebra.smul_def]; exact dvd_mul_of_dvd_right d _
      rw [smul_sub, inv_smul_smul₀ (Nat.cast_ne_zero.mpr hn)] at d'
      rw [← sub_sub, ← dvd_neg, neg_sub]
      exact d'
  obtain ⟨i, hi⟩ := hx
  obtain ⟨y, hy, d⟩ := step i
  rw [pow_succ, hi, zero_mul, zero_dvd_iff, sub_eq_zero] at d
  exact d.symm ▸ hy

end Root

variable [PeriodRings] {p : ℕ} [Fact p.Prime]

namespace Trunc

variable [PeriodRingModel]

def gal (J : ℕ) (g : Gp p) : Trunc p J →ₐ[ℚ_[p]] Trunc p J :=
  lift ((proj p J).comp (MulSemiringAction.toAlgHom ℚ_[p] _ g)) (by
    change proj p J (g • BdRPlus.t p ^ J) = 0
    rw [proj_eq_zero, smul_pow', BdRPlus.smul_t, Algebra.smul_def, mul_pow]
    exact dvd_mul_left ..)

lemma gal_proj (J : ℕ) (g : Gp p) (x : BdRPlus p) :
    gal J g (proj p J x) = proj p J (g • x) := by rw [gal, lift_proj]; rfl

lemma gal_bar (J : ℕ) (g : Gp p) (x : QpBar p) :
    gal J g (algebraMap _ _ x) = algebraMap _ _ (g x) :=
  (gal_proj ..).trans (congrArg (proj p J) (BdRPlus.smul_bar g x))

lemma gal_t (J : ℕ) (g : Gp p) :
    gal J g (t p J) = cycloQ ℚ_[p] p g • t p J := by
  rw [t, gal_proj, BdRPlus.smul_t, map_smul]

end Trunc

variable [Theory] [Theta] [PeriodRingModel] [PeriodRealization]

namespace Band

variable (b : Band p)

def period : b.R →ₐ[ℚ_[p]] BdRPlus p :=
  (BdRPlus.ofCircle p).comp b.center

abbrev trunc (J : ℕ) : b.R →ₐ[ℚ_[p]] Trunc p J :=
  b.truncate (BdRPlus.ofCircle p) J

lemma smul_period (g : Gp p) (x : b.R) :
    g • b.period x = b.period (g • x) := by
  rw [period, AlgHom.comp_apply, AlgHom.comp_apply,
    BdRPlus.smul_ofCircle, center, B.res_smul]

lemma gal_trunc (J : ℕ) (g : Gp p) (x : b.R) :
    Trunc.gal J g (b.trunc J x) = b.trunc J (g • x) :=
  (Trunc.gal_proj _ _ (b.period x)).trans
    (congrArg (Trunc.proj p J) (b.smul_period g x))

variable [TLaws]

lemma period_t : b.period (t p (Cp p) b.I) = BdRPlus.t p := by
  rw [period, AlgHom.comp_apply, center, res_t, BdRPlus.ofCircle_t]

lemma trunc_t (J : ℕ) : b.trunc J (t p (Cp p) b.I) = Trunc.t p J :=
  congrArg (Trunc.proj p J) b.period_t

private def compare (J : ℕ) : Trunc p J →ₐ[ℚ_[p]] BdRPlus.Jet p J :=
  Trunc.lift (BdRPlus.jet p J) (by rw [BdRPlus.jet_eq_zero])

lemma closed_preimage (J : ℕ) (S : Submodule ℚ_[p] (Trunc p J))
    [FiniteDimensional ℚ_[p] S] :
    IsClosed {x : b.R | b.trunc J x ∈ S} := by
  let f := compare (p := p) J
  have hf (x : BdRPlus p) : f (Trunc.proj p J x) = BdRPlus.jet p J x :=
    Trunc.lift_proj ..
  have inj : Function.Injective f := by
    refine (injective_iff_map_eq_zero _).mpr (fun x hx ↦ ?_)
    obtain ⟨y, rfl⟩ := Trunc.proj_surjective p J x
    rwa [hf, BdRPlus.jet_eq_zero, ← Trunc.proj_eq_zero] at hx
  have cont : Continuous (f ∘ b.trunc J) := by
    have e : f ∘ b.trunc J = BdRPlus.proj p J ∘ b.center :=
      funext fun x ↦ (hf _).trans (BdRPlus.jet_ofCircle ..)
    rw [e]
    exact (BdRPlus.continuous_proj p J).comp B.continuous_res
  let U := S.map f.toLinearMap
  have e : {x : b.R | b.trunc J x ∈ S} = (f ∘ b.trunc J) ⁻¹' (U : Set _) :=
    Set.ext fun x ↦ ⟨fun hx ↦ ⟨_, hx, rfl⟩,
      fun ⟨_, hy, he⟩ ↦ show b.trunc J x ∈ S from (inj he) ▸ hy⟩
  rw [e]
  exact U.closed_of_finiteDimensional.preimage cont

lemma closed_kernel (J : ℕ) : IsClosed {x : b.R | b.trunc J x = 0} :=
  b.closed_preimage J ⊥

end Band
end OAI.ArithmeticGeometry.Langlands.Sen.CC
