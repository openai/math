module

public import OAI.AlgebraicGeometry.Langlands.Betti.Hilbert
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
Partial derivatives and flat exterior differentials.
-/

@[expose] public section
noncomputable section
namespace OAI.AlgebraicGeometry.Langlands.Betti

open Filter Topology
open scoped ContDiff

section Partial
variable {E F G : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  (v w : E) {x : E} {f g : E → F}

/-- Constant-direction partial derivative. -/
def pd (v : E) (f : E → F) (x : E) :=
  fderiv ℝ f x v

lemma cdDeriv (hf : ContDiffAt ℝ ∞ f x) :
    ContDiffAt ℝ ∞ (fderiv ℝ f) x :=
  hf.fderiv_right (by simp)

lemma cdDiff (hf : ContDiffAt ℝ ∞ f x) :
    DifferentiableAt ℝ f x :=
  hf.differentiableAt (by simp)

lemma pd_cd (hf : ContDiffAt ℝ ∞ f x) :
    ContDiffAt ℝ ∞ (pd v f) x :=
  (cdDeriv hf).clm_apply contDiffAt_const

lemma pd_congr (h : f =ᶠ[𝓝 x] g) :
    pd v f x = pd v g x := by rw [pd, h.fderiv_eq]; rfl

lemma pd_const (c : F) (x : E) :
    pd v (fun _ => c) x = 0 := by simp [pd]

lemma pd_add (hf : ContDiffAt ℝ ∞ f x) (hg : ContDiffAt ℝ ∞ g x) :
    pd v (fun y => f y + g y) x = pd v f x + pd v g x := by
  rw [pd, fderiv_fun_add (cdDiff hf) (cdDiff hg)]
  rfl

lemma pd_sum {ι : Type*} {s : Finset ι} {f : ι → E → F}
    (h : ∀ i ∈ s, ContDiffAt ℝ ∞ (f i) x) :
    pd v (fun y => ∑ i ∈ s, f i y) x = ∑ i ∈ s, pd v (f i) x := by
  rw [pd, fderiv_fun_sum (fun i hi => cdDiff (h i hi)),
    sum_apply]
  rfl

lemma pd_clm (L : F →L[ℝ] G) (hf : ContDiffAt ℝ ∞ f x) :
    pd v (fun y => L (f y)) x = L (pd v f x) := by
  change pd v (L ∘ f) x = _
  rw [pd, (L.hasFDerivAt.comp x (cdDiff hf).hasFDerivAt).fderiv]
  rfl

lemma pd_lin [FiniteDimensional ℝ F]
    (L : F →ₗ[ℝ] G) (hf : ContDiffAt ℝ ∞ f x) :
    pd v (fun y => L (f y)) x = L (pd v f x) :=
  pd_clm v L.toContinuousLinearMap hf

lemma pd_smul [Module ℂ F] [IsScalarTower ℝ ℂ F] [IsBoundedSMul ℂ F]
    {c : E → ℂ} (hc : ContDiffAt ℝ ∞ c x) (hf : ContDiffAt ℝ ∞ f x) :
    pd v (fun y => c y • f y) x = pd v c x • f x + c x • pd v f x := by
  rw [pd, fderiv_fun_smul (cdDiff hc) (cdDiff hf)]
  exact add_comm _ _

lemma pd_apply {L : E → F →L[ℝ] G} (hL : ContDiffAt ℝ ∞ L x)
    (hf : ContDiffAt ℝ ∞ f x) :
    pd v (fun y => L y (f y)) x = pd v L x (f x) + L x (pd v f x) := by
  rw [pd, fderiv_clm_apply (cdDiff hL) (cdDiff hf)]
  exact add_comm _ _

lemma pd_pd (hf : ContDiffAt ℝ ∞ f x) :
    pd v (pd w f) x = (fderiv ℝ (fderiv ℝ f) x v) w :=
  pd_clm v (ContinuousLinearMap.apply ℝ F w) (cdDeriv hf)

lemma pd_comm (hf : ContDiffAt ℝ ∞ f x) :
    pd v (pd w f) x = pd w (pd v f) x := by
  rw [pd_pd v w hf, pd_pd w v hf]
  exact (hf.isSymmSndFDerivAt (by simp)).eq v w

end Partial

/-- Real axes in coordinate space; any real basis works. -/
abbrev Axis (n : ℕ) := Fin (Module.finrank ℝ (V n))

variable {n : ℕ}

def vec : Module.Basis (Axis n) ℝ (V n) :=
  Module.finBasis ℝ (V n)

def dual (i : Axis n) : Cot n :=
  Complex.ofRealCLM.comp (vec.coord i).toContinuousLinearMap

lemma dual_apply (i : Axis n) (x : V n) :
    dual i x = ↑(vec.repr x i) := rfl

lemma dual_repr (u : Cot n) :
    ∑ i, u (vec i) • dual i = u := by
  ext x : 1
  conv_rhs => rw [← vec.sum_repr x, map_sum]
  simp [dual_apply, mul_comm]

namespace Blade

lemma pd_mul {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (v : E) {a b : E → Blade n} {x : E}
    (ha : ContDiffAt ℝ ∞ a x) (hb : ContDiffAt ℝ ∞ b x) :
    pd v (fun y => a y * b y) x = pd v a x * b x + a x * pd v b x := by
  have h : ContDiffAt ℝ ∞ (fun y => mulL (a y)) x :=
    mulL.contDiff.contDiffAt.comp _ ha
  have eqn := pd_apply v h hb
  rw [pd_clm v mulL ha] at eqn
  exact eqn

/-- Constant-coefficient exterior differential twisting by a map of
covectors. In particular `δ .id` is the usual exterior derivative. -/
def δ (t : Cot n →ₗ[ℂ] Cot n) (a : V n → Blade n) (x : V n) : Blade n :=
  ∑ i, cov (t (dual i)) * pd (vec i) a x

variable (t s : Cot n →ₗ[ℂ] Cot n) {a b : V n → Blade n} {x : V n}

lemma δ_cd (ha : ContDiffAt ℝ ∞ a x) : ContDiffAt ℝ ∞ (δ t a) x :=
  ContDiffAt.sum fun _ _ => cdMul contDiffAt_const (pd_cd _ ha)

lemma δ_congr (h : a =ᶠ[𝓝 x] b) : δ t a x = δ t b x := by
  simp only [δ, pd_congr _ h]

lemma δ_const (r : Blade n) (x : V n) : δ t (fun _ => r) x = 0 := by
  simp [δ, pd_const]

lemma δ_add (ha : ContDiffAt ℝ ∞ a x) (hb : ContDiffAt ℝ ∞ b x) :
    δ t (fun y => a y + b y) x = δ t a x + δ t b x := by
  simp only [δ, pd_add _ ha hb, mul_add, Finset.sum_add_distrib]

lemma δ_sum {ι : Type*} {u : Finset ι} {a : ι → V n → Blade n}
    (h : ∀ i ∈ u, ContDiffAt ℝ ∞ (a i) x) :
    δ t (fun y => ∑ i ∈ u, a i y) x = ∑ i ∈ u, δ t (a i) x := by
  simp only [δ, pd_sum _ h, Finset.mul_sum]
  exact Finset.sum_comm

lemma δ_mul (ha : ContDiffAt ℝ ∞ a x) (hb : ContDiffAt ℝ ∞ b x) :
    δ t (fun y => a y * b y) x =
      δ t a x * b x + flip (a x) * δ t b x := by
  simp only [δ, pd_mul _ ha hb, mul_add, Finset.sum_add_distrib,
    Finset.mul_sum, Finset.sum_mul, ← mul_assoc, cov_mul _ (a x)]

lemma δ_smul {f : V n → ℂ} (hf : ContDiffAt ℝ ∞ f x) (ha : ContDiffAt ℝ ∞ a x) :
    δ t (fun y => f y • a y) x =
      cov (t (fderiv ℝ f x)) * a x + f x • δ t a x := by
  conv_rhs => rw [← dual_repr (fderiv ℝ f x)]
  simp only [δ, pd_smul _ hf ha, mul_add, Finset.sum_add_distrib,
    Finset.smul_sum, map_sum, Finset.sum_mul, mul_smul_comm, map_smul,
    smul_mul_assoc]
  rfl

lemma δ_smul_const {f : V n → ℂ} (hf : ContDiffAt ℝ ∞ f x) (a : Blade n) :
    δ t (fun y => f y • a) x = cov (t (fderiv ℝ f x)) * a := by
  rw [δ_smul t hf contDiffAt_const, δ_const, smul_zero, add_zero]

lemma δ_const_smul (r : ℂ) (ha : ContDiffAt ℝ ∞ a x) :
    δ t (fun y => r • a y) x = r • δ t a x := by
  rw [δ_smul t contDiffAt_const ha]
  simp

lemma pd_δ (v : V n) (ha : ContDiffAt ℝ ∞ a x) :
    pd v (δ t a) x = δ t (pd v a) x := by
  unfold δ
  rw [pd_sum]
  · refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [pd_mul v contDiffAt_const (pd_cd _ ha), pd_const, zero_mul, zero_add, pd_comm _ _ ha]
  · exact fun i _ => cdMul contDiffAt_const (pd_cd _ ha)

lemma δ_swap (ha : ContDiffAt ℝ ∞ a x) :
    δ t (δ s a) x = - δ s (δ t a) x := by
  rw [δ]
  conv_rhs =>
    arg 1
    arg 2
    unfold δ
  rw [δ_sum s, ← Finset.sum_neg_distrib]
  · refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [pd_δ s _ ha, δ_mul s contDiffAt_const (pd_cd _ ha),
      δ_const, flip_cov, zero_mul, zero_add, neg_mul, neg_neg]
  · exact fun i _ => cdMul contDiffAt_const (pd_cd _ ha)

lemma δ_δ (ha : ContDiffAt ℝ ∞ a x) : δ t (δ t a) x = 0 := by
  have h : (2 : ℂ) • δ t (δ t a) x = 0 := by
    rw [← one_add_one_eq_two, add_smul, one_smul]
    exact eq_neg_iff_add_eq_zero.mp (δ_swap t t ha)
  exact (smul_eq_zero.mp h).resolve_left (by norm_num)

lemma d_cc (ha : ContDiffAt ℝ ∞ a x) :
    δ .id (fun y => cc (a y)) x = cc (δ .id a x) := by
  unfold δ
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, LinearMap.id_apply, cc_cov]
  have e : Complex.conjCLE.toContinuousLinearMap.comp (dual i) = dual i := by
    ext y : 1
    simp [dual_apply]
  rw [e]
  congr 1
  exact pd_lin _ ccLin ha

end Blade
end OAI.AlgebraicGeometry.Langlands.Betti
