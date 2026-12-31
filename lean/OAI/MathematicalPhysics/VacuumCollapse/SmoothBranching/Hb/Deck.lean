module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Hb.Box
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Hb.Make.Flight
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsIFT
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsCompact
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Linear data and preliminary coordinates for a bridge

These are two parts of the bridge construction (Hb3.1).

* Linear and quadratic data of a bridge. Covariance, and reading off
  the parabolic behavior on any invariant central curve.
* Turning the recurrence solutions of `Hb.Flight` into actual coordinates.
  We prove the laws of the chart that are already available at this level
  (before imposing contact and performing the final normalization).
  We give the open tests for these coordinates, and their success
  for ready systems having the linear model as germ.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Hb

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open Set Filter
open scoped Topology ContDiff FastInstances FastInstances.Normed

/-! Internal build note: `Snappy` is an opt-in further shortcut to instances
in these files. Cache instances at our common spaces and prefer paths
through normed groups even for, e.g., `TopologicalSpace` (so only use in
contexts where the expected diamonds commute). -/

section
namespace Snappy

@[reducible] scoped instance (priority := 1010) : NormedAddCommGroup Side := inferInstance
@[reducible] scoped instance (priority := 1010) : NormedSpace ℝ Side := inferInstance
scoped instance (priority := 1010) : FiniteDimensional ℝ Side := inferInstance
scoped instance (priority := 1010) : ProperSpace Side := inferInstance
@[reducible] scoped instance (priority := 1010) : NormedAddCommGroup BP := inferInstance
@[reducible] scoped instance (priority := 1010) : NormedSpace ℝ BP := inferInstance
scoped instance (priority := 1010) : FiniteDimensional ℝ BP := inferInstance
scoped instance (priority := 1010) : ProperSpace BP := inferInstance
@[reducible] scoped instance (priority := 1010) : NormedAddCommGroup Phase := inferInstance
@[reducible] scoped instance (priority := 1010) : NormedSpace ℝ Phase := inferInstance
scoped instance (priority := 1010) : FiniteDimensional ℝ Phase := inferInstance
scoped instance (priority := 1010) : ProperSpace Phase := inferInstance

section
variable (E : Type*) [NormedAddCommGroup E]
@[reducible] scoped instance (priority := 1002) : TopologicalSpace E := inferInstance
@[reducible] scoped instance (priority := 1002) : Norm E := inferInstance
@[reducible] scoped instance (priority := 1002) : Zero E := inferInstance
@[reducible] scoped instance (priority := 1002) : Sub E := inferInstance
@[reducible] scoped instance (priority := 1002) : Add E := inferInstance
@[reducible] scoped instance (priority := 1002) : AddZeroClass E := inferInstance
@[reducible] scoped instance (priority := 1002) : AddGroup E := inferInstance
@[reducible] scoped instance (priority := 1002) : SeminormedAddGroup E := inferInstance
@[reducible] scoped instance (priority := 1002) : NormedAddGroup E := inferInstance
end

section
variable (E F : Type*) [NormedAddCommGroup E] [NormedAddCommGroup F]
  [NormedSpace ℝ E] [NormedSpace ℝ F]
scoped instance (priority := 1002) : ZeroHomClass (E →L[ℝ] F) E F := inferInstance
scoped instance (priority := 1002) : MulActionHomClass (E →L[ℝ] F) ℝ E F := inferInstance
end

end Snappy
end
open scoped Snappy

section

/-! ## Linear preliminaries -/

open Make

namespace LA

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ E]

lemma bij_of_ker (L : E →L[ℝ] E) (h : ∀ x, L x = 0 → x = 0) : Function.Bijective L := by
  have hi : Function.Injective L.toLinearMap :=
    LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr h)
  exact ⟨hi, LinearMap.injective_iff_surjective.mp hi⟩

lemma det_ne_iff (L : E →L[ℝ] E) : L.det ≠ 0 ↔ Function.Bijective L :=
  isUnit_iff_ne_zero.symm.trans
    ((LinearMap.isUnit_iff_isUnit_det L.toLinearMap).symm.trans (Module.End.isUnit_iff _))

def equiv (L : E →L[ℝ] F) (h : Function.Bijective L) : E ≃L[ℝ] F :=
  (LinearEquiv.ofBijective L.toLinearMap h).toContinuousLinearEquiv

open ContinuousLinearMap

def dotL : V 2 →L[ℝ] V 2 →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    (LinearMap.toContinuousLinearMap.toLinearMap.comp (dotProductBilin ℝ ℝ))

/-- `pair` bundled. -/
def cov (x : Phase) : Phase →L[ℝ] ℝ :=
  ((fst ..).comp (fst ..)) -
    (dotL x.2).comp ((snd ..).comp (fst ..))

lemma cov_apply (x v) : cov x v = pair x v := rfl

lemma cov_contDiff {n} : ContDiff ℝ n cov :=
  contDiff_const.sub ((dotL.contDiff.comp contDiff_snd).clm_comp contDiff_const)

end LA

open LA

namespace Hyperbolic

variable {b : Block × Block} (h : Hyperbolic b)

private lemma op_lt (L : Block) (hlt : ∀ v, v ≠ 0 → ‖L v‖ < ‖v‖) :
    ‖L‖ < 1 := by
  obtain ⟨v, hv, hm⟩ := (isCompact_sphere 0 1).exists_isMaxOn
    (NormedSpace.sphere_nonempty.mpr zero_le_one) L.continuous.norm.continuousOn
  rw [mem_sphere_zero_iff_norm] at hv
  have hm' : ‖L‖ ≤ ‖L v‖ :=
    ContinuousLinearMap.opNorm_le_of_unit_norm (norm_nonneg _) fun _ hx =>
      hm (mem_sphere_zero_iff_norm.mpr hx)
  rw [← hv]
  exact hm'.trans_lt (hlt v (norm_ne_zero_iff.mp (hv.symm ▸ one_ne_zero)))

include h

lemma rates : ∃ H, ∃ r : ℚ, Rates b.1 b.2 H r := by
  let e := equiv b.2 ((det_ne_iff _).mp h.unstable_det)
  let H : Block := e.symm
  have hHU v : H (b.2 v) = v := e.symm_apply_apply v
  have hUH v : b.2 (H v) = v := e.apply_symm_apply v
  have hH : ‖H‖ < 1 := by
    apply op_lt
    intro v hv
    simpa only [hUH] using h.unstable (H v) (show e.symm v ≠ 0 by simpa)
  let s := max ‖b.1‖ ‖H‖
  have hs : s < 1 := max_lt (op_lt _ h.stable) hH
  have hs' : 0 ≤ s := (norm_nonneg _).trans (le_max_left _ _)
  obtain ⟨r, hr, hr'⟩ := exists_rat_btwn (show (s+1)/2 < 1 by linarith only [hs])
  have hsq : s ≤ (r:ℝ)^2 := by linarith only [hr, sq_nonneg ((r:ℝ) - 1)]
  exact ⟨H, r, hHU, hUH, le_trans (le_max_left ..) hsq,
    le_trans (le_max_right ..) hsq, by linarith only [hr, hs'], hr'⟩

lemma stable_fixed {v} (hv : b.1 v = v) : v = 0 := by
  by_contra he
  exact (h.stable v he).ne (congrArg _ hv)

lemma unstable_fixed {v} (hv : b.2 v = v) : v = 0 := by
  by_contra he
  exact (h.unstable v he).ne' (congrArg _ hv)

lemma lin_bij : Function.Bijective (lin b.1 b.2) :=
  (Function.bijective_id.prodMap ((det_ne_iff _).mp h.stable_det)).prodMap
    ((det_ne_iff _).mp h.unstable_det)

end Hyperbolic

lemma smul_longitudinal (t : ℝ) : t • longitudinal = axis t := by
  rw [longitudinal, ← axisL_apply, ← map_smul, smul_eq_mul, mul_one, axisL_apply]

namespace IsBasis

variable {f : Phase → Phase} {x} {e : BP ≃L[ℝ] Phase} {b} (h : IsBasis f x e b)

include h

lemma fixed_longitudinal : fderiv ℝ f x (e longitudinal) = e longitudinal := by
  rw [longitudinal, axis, h.step, map_zero, map_zero]

lemma fixed_span {v} (hv : fderiv ℝ f x v = v) : ∃ t : ℝ, v = t • e longitudinal := by
  obtain ⟨⟨⟨a, p⟩, q⟩, rfl⟩ := e.surjective v
  have he : bp a (b.1 p) (b.2 q) = bp a p q :=
    e.injective ((h.step ..).symm.trans hv)
  have hp := h.hyper.stable_fixed (congrArg (fun u => u.1.2) he)
  have hq := h.hyper.unstable_fixed (congrArg Prod.snd he)
  exact ⟨a, by rw [← map_smul, smul_longitudinal, hp, hq]; rfl⟩

lemma pairing (hu : UnitFixed f x) (v) :
    pair x (e v) = v.1.1 * pair x (e longitudinal) := by
  obtain ⟨p, hp⟩ := (bij_of_ker (b.1 - 1)
    (fun _ he => h.hyper.stable_fixed (sub_eq_zero.mp he))).2 v.1.2
  obtain ⟨q, hq⟩ := (bij_of_ker (b.2 - 1)
    (fun _ he => h.hyper.unstable_fixed (sub_eq_zero.mp he))).2 v.2
  have he : v = ((v.1.1 • longitudinal) + (bp 0 (b.1 p) (b.2 q) - bp 0 p q)) := by
    simp only [smul_longitudinal, axis, bp, Prod.mk_sub_mk, Prod.mk_add_mk,
      sub_self, add_zero, zero_add]
    exact Prod.ext (Prod.ext rfl hp.symm) hq.symm
  change cov x (e v) = _
  conv_lhs => rw [he]
  simp only [map_add, map_sub, map_smul, ← h.step, cov_apply, hu.2, sub_self,
    add_zero, smul_eq_mul]

lemma neg_of_fixed {v} (hv : fderiv ℝ f x v = v) (hp : pair x v ≠ 0) :
    pair x (fderiv ℝ (fderiv ℝ f) x v v) < 0 := by
  obtain ⟨t, rfl⟩ := h.fixed_span hv
  have ht : t ≠ 0 := by
    rintro rfl
    exact hp (by rw [zero_smul, ← cov_apply, map_zero])
  change cov x _ < _
  rw [map_smul, map_smul (fderiv ℝ (fderiv ℝ f) x), smul_apply, smul_smul, map_smul, smul_eq_mul]
  exact mul_neg_of_pos_of_neg (mul_self_pos.mpr ht) h.neg

end IsBasis

/-! ### Independence of exponent -/

private lemma no_mixing {b : Block × Block} (hb : Hyperbolic b)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (T : Side →L[ℝ] F)
    (h : ∀ v, ‖T (b.2 v)‖ ≤ ‖T v‖) :
    T = 0 := by
  obtain ⟨H, r, hr⟩ := hb.rates
  have hH : ‖H‖ < 1 := hr.unstable.trans_lt (pow_lt_one₀ hr.rate.1.le hr.rate.2 (by decide))
  by_contra hne
  have hlt : ‖T‖ * ‖H‖ < ‖T‖ := mul_lt_of_lt_one_right (norm_pos_iff.mpr hne) hH
  apply hlt.not_ge
  refine T.opNorm_le_bound (by positivity) fun v => ?_
  calc
    _ = ‖T (b.2 (H v))‖ := by rw [hr.inv']
    _ ≤ ‖T (H v)‖ := h _
    _ ≤ _ := by rw [mul_assoc]; exact T.le_opNorm_of_le (H.le_opNorm v)

lemma Hyperbolic.exponent_conj {b b'} (h : Hyperbolic b) (h' : Hyperbolic b')
    (e : BP ≃L[ℝ] BP) (he : ∀ v, e (lin b.1 b.2 v) = lin b'.1 b'.2 (e v)) :
    exponent b = exponent b' := by
  let X : Side →L[ℝ] BP := e.toContinuousLinearMap.comp (ContinuousLinearMap.inr ..)
  have hs v : X (b.2 v) = bp (X v).1.1 (b'.1 (X v).1.2) (b'.2 (X v).2) := by
    change e (bp 0 0 (b.2 v)) = lin b'.1 b'.2 (e (bp 0 0 v))
    rw [← he]
    change _ = e (bp 0 (b.1 0) (b.2 v))
    rw [map_zero]
  let T := (ContinuousLinearMap.fst ..).comp X
  have hT : T = 0 := no_mixing h T fun v => by
    change ‖(X _).1‖ ≤ ‖(X v).1‖
    rw [hs]
    refine max_le_max le_rfl ?_
    change ‖b'.1 _‖ ≤ _
    by_cases he : (X v).1.2 = 0
    · rw [he, map_zero]
    exact (h'.stable _ he).le
  let Z : Block := (ContinuousLinearMap.snd ..).comp X
  have hz : Z.det ≠ 0 := by
    apply (det_ne_iff _).mpr
    refine bij_of_ker Z fun v hv => ?_
    have ht : T v = 0 := by rw [hT]; rfl
    have hx : X v = 0 := Prod.ext ht hv
    have he : bp 0 0 v = 0 := e.injective (hx.trans (map_zero e).symm)
    exact congrArg Prod.snd he
  have hc : Z.toLinearMap * b.2.toLinearMap = b'.2.toLinearMap * Z.toLinearMap :=
    LinearMap.ext fun v => congrArg Prod.snd (hs v)
  have hd := congrArg LinearMap.det hc
  rw [map_mul, map_mul, mul_comm _ (LinearMap.det Z.toLinearMap)] at hd
  rw [exponent, exponent, show b.2.det = b'.2.det from mul_left_cancel₀ hz hd]

lemma IsBasis.step_lin {f x l b} (h : IsBasis f x l b) (v) :
    fderiv ℝ f x (l v) = l (lin b.1 b.2 v) := h.step ..

lemma IsBasis.same_exponent {f x l b l' b'}
    (h : IsBasis f x l b) (h' : IsBasis f x l' b') :
    exponent b = exponent b' :=
  h.hyper.exponent_conj h'.hyper (l.trans l'.symm) fun v => by
    change l'.symm (l _) = lin _ _ (l'.symm (l v))
    apply l'.injective
    rw [l'.apply_symm_apply, ← h'.step_lin, l'.apply_symm_apply, h.step_lin]

/-! ## Quadratic coefficient -/

namespace LA

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]

def quad (f : E → F) (x v : E) : F :=
  fderiv ℝ (fderiv ℝ f) x v v

lemma quad_comp {f : E → F} {g : F → G} {x}
    (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g (f x)) (v) :
    quad (g ∘ f) x v = fderiv ℝ g (f x) (quad f x v) + quad g (f x) (fderiv ℝ f x v) := by
  have he : fderiv ℝ (g ∘ f) =ᶠ[𝓝 x] fun y =>
      ((fderiv ℝ g ∘ f) y).comp (fderiv ℝ f y) := by
    filter_upwards [hf.eventually (by decide),
      hf.continuousAt.eventually (hg.eventually (by decide))] with y hf hg
    exact fderiv_comp _ (hg.differentiableAt (by decide)) (hf.differentiableAt (by decide))
  have hf' := hf.differentiableAt (by decide)
  have hf'' := (hf.fderiv_right (m := 1) le_rfl).differentiableAt (by decide)
  have hg'' := (hg.fderiv_right (m := 1) le_rfl).differentiableAt (by decide)
  rw [quad, he.fderiv_eq, fderiv_clm_comp (hg''.comp x hf') hf'', fderiv_comp _ hg'' hf']
  rfl

lemma quad_one {f : ℝ → F} {t} (hf : ContDiffAt ℝ 2 f t) :
    quad f t 1 = deriv (deriv f) t := by
  let L := ContinuousLinearMap.apply ℝ F (1 : ℝ)
  have hf'' := (hf.fderiv_right (m := 1) le_rfl).differentiableAt (by decide)
  have he : deriv f = L ∘ fderiv ℝ f := funext fun _ => fderiv_apply_one_eq_deriv.symm
  rw [he, ← fderiv_apply_one_eq_deriv, fderiv_comp _ L.differentiableAt hf'', L.fderiv]
  rfl

variable {f : E → E} {g : F → F} {P : E → F} {x}
    (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g (P x)) (hP : ContDiffAt ℝ 2 P x)
    (he : P ∘ f =ᶠ[𝓝 x] g ∘ P) (hx : f x = x)

include hf hg hP he hx

lemma linear_semi (v) :
    fderiv ℝ g (P x) (fderiv ℝ P x v) = fderiv ℝ P x (fderiv ℝ f x v) := by
  have h₁ := he.symm.fderiv_eq (𝕜 := ℝ)
  have hP' := hP.differentiableAt (by decide)
  rw [fderiv_comp _ (hg.differentiableAt (by decide)) hP',
    fderiv_comp _ (by simpa only [hx]) (hf.differentiableAt (by decide)), hx] at h₁
  exact DFunLike.congr_fun h₁ v

/-- Projecting along the invariant form kills Hessian terms of the conjugacy. -/
lemma quad_semi (α : F →L[ℝ] ℝ)
    (ha : ∀ w, α (fderiv ℝ g (P x) w) = α w)
    {v} (hv : fderiv ℝ f x v = v) :
    α (quad g (P x) (fderiv ℝ P x v)) = α (fderiv ℝ P x (quad f x v)) := by
  have he' : α (quad (P ∘ f) x v) = α (quad (g ∘ P) x v) := by
    rw [quad, quad, he.fderiv.fderiv_eq]
  rw [quad_comp hf (by simpa only [hx]), quad_comp hP hg,
    hv, hx, map_add, map_add, ha, add_comm] at he'
  exact add_left_cancel he'.symm

end LA

/-- Reading off the quadratic coefficient along an invariant curve. -/
lemma UnitFixed.curve {f : ℝ → ℝ} {P : ℝ → Phase} {g : Phase → Phase} {t}
    (hu : UnitFixed g (P t)) (hg : ContDiffAt ℝ 2 g (P t))
    (hf : ContDiffAt ℝ 2 f t) (hP : ContDiffAt ℝ 2 P t)
    (he : P ∘ f =ᶠ[𝓝 t] g ∘ P) (ht : f t = t)
    (hv : pair (P t) (deriv P t) ≠ 0) :
    deriv f t = 1 ∧
      fderiv ℝ g (P t) (deriv P t) = deriv P t ∧
      pair (P t) (quad g (P t) (deriv P t)) =
        deriv (deriv f) t * pair (P t) (deriv P t) := by
  have dx (z : ℝ) : fderiv ℝ P t z = z • deriv P t := by
    rw [← fderiv_apply_one_eq_deriv, ← map_smul, smul_eq_mul, mul_one]
  have h₁ := linear_semi hf hg hP he ht 1
  rw [fderiv_apply_one_eq_deriv, fderiv_apply_one_eq_deriv, dx] at h₁
  have hd : deriv f t = 1 := by
    apply mul_right_cancel₀ hv
    rw [one_mul, ← cov_apply, ← smul_eq_mul, ← map_smul, ← h₁]
    exact hu.2 _
  refine ⟨hd, by rw [h₁, hd, one_smul], ?_⟩
  have h₂ := quad_semi hf hg hP he ht (cov (P t)) hu.2 (v := 1)
    (by rw [fderiv_apply_one_eq_deriv, hd])
  rw [fderiv_apply_one_eq_deriv, quad_one hf, dx, map_smul] at h₂
  exact h₂

lemma IsBasis.curve {f : ℝ → ℝ} {P : ℝ → Phase} {g : Phase → Phase} {t e b}
    (hb : IsBasis g (P t) e b)
    (hu : UnitFixed g (P t)) (hg : ContDiffAt ℝ 2 g (P t))
    (hf : ContDiffAt ℝ 2 f t) (hP : ContDiffAt ℝ 2 P t)
    (he : P ∘ f =ᶠ[𝓝 t] g ∘ P) (ht : f t = t)
    (hv : 0 < pair (P t) (deriv P t)) :
    deriv f t = 1 ∧ deriv (deriv f) t < 0 := by
  obtain ⟨hd, hf', he'⟩ := hu.curve hg hf hP he ht hv.ne'
  have hn : pair (P t) (quad g (P t) (deriv P t)) < 0 := hb.neg_of_fixed hf' hv.ne'
  rw [he'] at hn
  exact ⟨hd, neg_of_mul_neg_left hn hv.le⟩

/-! ### Transport and iteration -/

lemma IsBasis.change {f : Phase → Phase} {x l b}
    (h : IsBasis f x l b) (hf : UnitFixed f x) (hcd : ContDiffAt ℝ 2 f x)
    {H g : Phase → Phase}
    (hH : ContactAt H x) (hd : Function.Bijective (fderiv ℝ H x))
    (hHc : ContDiffAt ℝ 2 H x) (hg : ContDiffAt ℝ 2 g (H x))
    (he : H ∘ f =ᶠ[𝓝 x] g ∘ H) :
    UnitFixed g (H x) ∧ ∃ L, IsBasis g (H x) L b ∧ ∀ u, L u = fderiv ℝ H x (l u) := by
  obtain ⟨m, hm, ha⟩ := hH.2
  have h₁ := linear_semi hcd hg hHc he hf.1
  have hu : UnitFixed g (H x) := by
    refine ⟨he.symm.self_of_nhds.trans (congrArg H hf.1), ?_⟩
    intro v
    obtain ⟨w, rfl⟩ := hd.2 v
    rw [h₁, ha, ha, hf.2]
  let L := l.trans (equiv _ hd)
  have hL (u) : L u = fderiv ℝ H x (l u) := rfl
  refine ⟨hu, L, ⟨h.hyper, fun a p q => ?_, ?_, ?_⟩, hL⟩
  · rw [hL, hL, h₁, h.step]
  · rw [hL, ha]
    exact mul_pos hm h.positive
  · change cov (H x) (quad g _ _) < _
    rw [hL, quad_semi hcd hg hHc he hf.1 (cov (H x)) hu.2 h.fixed_longitudinal, cov_apply, ha]
    exact mul_neg_of_pos_of_neg hm h.neg

lemma IsBasis.power {f : Phase → Phase} {x l b}
    (h : IsBasis f x l b) (hf : UnitFixed f x) (hcd : ContDiffAt ℝ 2 f x)
    {k : ℕ} (hk : 0 < k) :
    ContDiffAt ℝ 2 (f^[k]) x ∧ UnitFixed (f^[k]) x ∧
      IsBasis (f^[k]) x l (b.1 ^ k, b.2 ^ k) := by
  induction k, hk using Nat.le_induction with
  | base => simpa using And.intro hcd (And.intro hf h)
  | succ k hk ih =>
    obtain ⟨hd, hu, hb⟩ := ih
    rw [Function.iterate_succ]
    have hd' : ContDiffAt ℝ 2 (f^[k]) (f x) := by rw [hf.1]; exact hd
    have h₁ v : fderiv ℝ (f^[k] ∘ f) x v =
        fderiv ℝ (f^[k]) x (fderiv ℝ f x v) := by
      rw [fderiv_comp x (hd'.differentiableAt (by decide)) (hcd.differentiableAt (by decide)), hf.1]
      rfl
    refine ⟨hd'.comp x hcd, ⟨by rw [Function.comp_apply, hf.1, hu.1],
      fun v => by rw [h₁, hu.2, hf.2]⟩, h.hyper.pow _ (Nat.zero_lt_succ _),
      fun a p q => ?_, h.positive, ?_⟩
    · rw [h₁, h.step, hb.step, pow_succ, pow_succ]; rfl
    · change cov x (quad _ _ _) < _
      rw [quad_comp hcd hd', hf.1, h.fixed_longitudinal, map_add, cov_apply, hu.2]
      exact add_neg h.neg hb.neg

end

/-! ## Open slope tests -/

namespace Make
open SmoothBranching.Extensions

open LA
open Stencil

/-- Fixed controls for the recurrence and model blocks. -/
structure Rail where
  tests : Set (Block × Block)
  c : Control
  A : Block
  B : Block
  H : Block
  r : ℝ
  rates : Rates A B H r
  rational : ∃ x : ℚ, ↑x = r
  base : 22 ≤ c.k

namespace Rail

open ContinuousLinearMap

def P : BP →L[ℝ] Side := (snd ..).comp (fst ..)
def Q : BP →L[ℝ] Side := snd ..
def inP : Side →L[ℝ] BP := (inl ..).comp (inr ..)
def inQ : Side →L[ℝ] BP := inr ..

lemma norm_inP (v) : ‖inP v‖ = ‖v‖ :=
  (norm_wing .stable 0 v).trans (by simp)

lemma norm_inQ (v) : ‖inQ v‖ = ‖v‖ :=
  (norm_wing .unstable 0 v).trans (by simp)

def blocks (L : BP →L[ℝ] BP) : Block × Block :=
  (P.comp (L.comp inP), Q.comp (L.comp inQ))

lemma chart_blocks (c : Chart) (hd : DifferentiableAt ℝ c.step 0) :
    c.blocks = blocks (fderiv ℝ c.step 0) := by
  refine Prod.ext ?_ ?_
  · have hu : HasFDerivAt c.step (fderiv ℝ c.step 0) (inP 0) :=
      by simpa using hd.hasFDerivAt
    exact (P.hasFDerivAt.comp _ (hu.comp _ inP.hasFDerivAt)).fderiv
  · have hu : HasFDerivAt c.step (fderiv ℝ c.step 0) (inQ 0) :=
      by simpa using hd.hasFDerivAt
    exact (Q.hasFDerivAt.comp _ (hu.comp _ inQ.hasFDerivAt)).fderiv

structure Slope (R : Rail) (L : BP →L[ℝ] BP) : Prop where
  jac : Function.Bijective L
  stable : ‖P.comp L‖ < R.r
  unstable : ‖Q - R.H.comp (Q.comp L)‖ < 1 - R.r
  stable_det : (blocks L).1.det ≠ 0
  test : blocks L ∈ interior R.tests

variable {R : Rail}

lemma isOpen_slope (R : Rail) : IsOpen {L | R.Slope L} := by
  apply isOpen_iff_eventually.mpr
  intro L h
  have hp : Continuous (fun L : BP →L[ℝ] BP => P.comp L) :=
    continuous_const.clm_comp continuous_id
  have hq : Continuous (fun L : BP →L[ℝ] BP => Q.comp L) :=
    continuous_const.clm_comp continuous_id
  have hb : Continuous blocks :=
    (hp.clm_comp continuous_const).prodMk (hq.clm_comp continuous_const)
  have hu : Continuous (fun L : BP →L[ℝ] BP => Q - R.H.comp (Q.comp L)) :=
    continuous_const.sub (continuous_const.clm_comp hq)
  filter_upwards [
    (continuous_det.tendsto L).eventually_ne ((det_ne_iff _).mpr h.jac),
    (hp.norm.tendsto L).eventually (gt_mem_nhds h.stable),
    (hu.norm.tendsto L).eventually (gt_mem_nhds h.unstable),
    ((continuous_det.comp hb.fst).tendsto L).eventually_ne h.stable_det,
    (hb.tendsto L).eventually (isOpen_interior.eventually_mem h.test)] with
    _ hj hp hu hd ht
  exact ⟨(det_ne_iff _).mp hj, hp, hu, hd, ht⟩

lemma slope_lin (h : Hyperbolic (R.A, R.B)) (ht : (R.A, R.B) ∈ interior R.tests) :
    R.Slope (lin R.A R.B) := by
  have he : blocks (lin R.A R.B) = (R.A, R.B) :=
    Prod.ext (ContinuousLinearMap.ext fun _ => rfl) (ContinuousLinearMap.ext fun _ => rfl)
  refine ⟨h.lin_bij, ?_, ?_, by rw [he]; exact h.stable_det, by rwa [he]⟩
  · have hlt : R.r^2 < R.r := by
      rw [sq]; exact mul_lt_of_lt_one_right R.rates.rate.1 R.rates.rate.2
    refine lt_of_le_of_lt ?_ hlt
    refine ContinuousLinearMap.opNorm_le_bound _ (sq_nonneg _) fun v => ?_
    change ‖R.A v.1.2‖ ≤ _
    exact (R.A.le_of_opNorm_le R.rates.stable _).trans (mul_le_mul_of_nonneg_left
      ((norm_snd_le v.1).trans (norm_fst_le v)) (sq_nonneg _))
  · have hm : R.H.comp (Q.comp (lin R.A R.B)) = Q :=
      ContinuousLinearMap.ext fun _ => R.rates.inv _
    rw [hm, sub_self, norm_zero]
    exact sub_pos.mpr R.rates.rate.2

lemma expansion (R : Rail) {x y : Side} (h : ‖x - R.H y‖ ≤ (1 - R.r) * ‖x‖) :
    ‖x‖ ≤ R.r * ‖y‖ := by
  apply le_of_mul_le_mul_left _ R.rates.rate.1
  linarith only [h, norm_sub_norm_le x (R.H y),
    R.H.le_of_opNorm_le R.rates.unstable y]

lemma Slope.hyper {L} (h : R.Slope L) : Hyperbolic (blocks L) := by
  refine ⟨h.stable_det, fun v hv => ?_, fun v hv => ?_⟩
  · have := (P.comp L).le_of_opNorm_le h.stable.le (inP v)
    rw [norm_inP] at this
    exact this.trans_lt (mul_lt_of_lt_one_left (norm_pos_iff.mpr hv) R.rates.rate.2)
  · have hx : ‖v‖ ≤ R.r * ‖(blocks L).2 v‖ := by
      have := (Q - R.H.comp (Q.comp L)).le_of_opNorm_le h.unstable.le (inQ v)
      rw [norm_inQ] at this
      exact R.expansion this
    have hv' := pos_of_mul_pos_right ((norm_pos_iff.mpr hv).trans_le hx) R.rates.rate.1.le
    exact hx.trans_lt (mul_lt_of_lt_one_left hv' R.rates.rate.2)

end Rail

/-! ## Inverting the disk parametrization -/

section

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

omit [NormedSpace ℝ F] in
lemma compact_disk [ProperSpace F] (R : ℝ) : IsCompact {x : F | ‖x‖ ≤ R} := by
  simpa only [Metric.closedBall, dist_zero_right] using isCompact_closedBall (0:F) R

lemma convex_disk (R : ℝ) : Convex ℝ {x : F | ‖x‖ ≤ R} := by
  simpa only [Metric.closedBall, dist_zero_right] using convex_closedBall (0:F) R

def readDisk (X : F → F) (R : ℝ) (y : F) : F :=
  Classical.epsilon fun u => ‖u‖ ≤ R ∧ X u = y

structure Disk (X : F → F) (R : ℝ) : Prop where
  zero : ‖X 0‖ < R / 4
  near : ∀ u, ‖u‖ ≤ R → DifferentiableAt ℝ X u ∧ ‖fderiv ℝ X u - 1‖ < 1/4

namespace Disk

variable {X : F → F} {R : ℝ} {u v : F}
variable (h : Disk X R)
include h

lemma shift (hu : ‖u‖ ≤ R) (hv : ‖v‖ ≤ R) :
    ‖X u - X v - (u - v)‖ ≤ 1/4 * ‖u - v‖ :=
  (convex_disk R).norm_image_sub_le_of_norm_fderiv_le'
    (fun w hw => (h.near w hw).1) (fun w hw => (h.near w hw).2.le) hv hu

lemma bound (hu : ‖u‖ ≤ R) (hv : ‖v‖ ≤ R) :
    ‖u - v‖ ≤ 2 * ‖X u - X v‖ := by
  have hs := h.shift hu hv
  rw [norm_sub_rev] at hs
  linarith only [norm_sub_norm_le (u-v) (X u - X v), hs, norm_nonneg (X u - X v)]

lemma left (hu : ‖u‖ ≤ R) : readDisk X R (X u) = u := by
  have hv : ‖readDisk X R (X u)‖ ≤ R ∧ X (readDisk X R (X u)) = X u :=
    Classical.epsilon_spec (p := fun v => ‖v‖ ≤ R ∧ X v = X u) ⟨u, hu, rfl⟩
  simpa [hv.2, sub_eq_zero] using h.bound hv.1 hu

variable [FiniteDimensional ℝ F]

lemma invertible (hu : ‖u‖ ≤ R) : (fderiv ℝ X u).IsInvertible := by
  refine ⟨equiv (fderiv ℝ X u) (bij_of_ker _ ?_), ?_⟩
  · intro v hv
    have hq := (fderiv ℝ X u - 1).le_of_opNorm_le (h.near u hu).2.le v
    simp only [sub_apply, hv, one_apply_eq_self, zero_sub, norm_neg] at hq
    exact norm_le_zero_iff.mp (by linarith only [hq])
  · exact ContinuousLinearMap.ext fun _ => rfl

/-- The disk covers a smaller disk, by contraction (or minimizing residual). -/
lemma read {y} (hy : ‖y‖ ≤ R / 4) :
    ‖readDisk X R y‖ < R ∧ X (readDisk X R y) = y := by
  have hz : ‖(0 : F)‖ ≤ R := by
    rw [norm_zero]
    linarith only [norm_nonneg y, hy]
  have hc : ContinuousOn (fun u => ‖X u - y‖) {u | ‖u‖ ≤ R} :=
    fun u hu => (((h.near u hu).1.continuousAt.sub continuousAt_const).norm).continuousWithinAt
  obtain ⟨u, hu, hm⟩ := (compact_disk R).exists_isMinOn ⟨0, hz⟩ hc
  change ‖u‖ ≤ R at hu
  let v := u - (X u - y)
  have hv : ‖v‖ < R := by
    have hs := h.shift hu hz
    rw [sub_zero] at hs
    rw [show v = (y - X 0) - (X u - X 0 - u) by unfold v; abel]
    refine (norm_sub_le ..).trans_lt ?_
    linarith only [norm_sub_le y (X 0), hs, h.zero, hy, hu, norm_nonneg y]
  have hfix : X u = y := by
    have hs := h.shift hv.le hu
    rw [show v-u = -(X u-y) by unfold v; abel, norm_neg,
      show X v - X u - -(X u-y) = X v - y by abel] at hs
    have hm' : ‖X u-y‖ ≤ ‖X v-y‖ := hm hv.le
    exact sub_eq_zero.mp (norm_le_zero_iff.mp (by linarith only [hm', hs]))
  rw [← hfix, h.left hu]
  exact ⟨by simpa [v, hfix] using hv, rfl⟩

end Disk

variable [FiniteDimensional ℝ F]
    {I E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

namespace Disk

variable {R : ℝ} {m : ℕ∞ω} {l : Filter I} {e : E}
    {X : I → E → F → F} {X₀ : E → F → F}
    (h : Disk (X₀ e) R)
    (hm : 1 ≤ m)
    (t : ∀ u, ‖u‖ ≤ R →
      TendsCAt m l (fun i z => X i z.1 z.2) (fun z => X₀ z.1 z.2) (e, u))
include h hm t

lemma persists : ∀ᶠ i in l ×ˢ 𝓝 e, Disk (X i.1 i.2) R := by
  have hz : ‖(0:F)‖ ≤ R := by
    rw [norm_zero]; linarith only [h.zero, norm_nonneg (X₀ e 0)]
  have h₁ := ((freeze (t 0 hz)).tendsto_apply tendsto_const_nhds).norm.eventually
    (gt_mem_nhds h.zero)
  have h₂ : ∀ᶠ i in l ×ˢ 𝓝 e, ∀ u, ‖u‖ ≤ R →
      DifferentiableAt ℝ (X i.1 i.2) u ∧ ‖fderiv ℝ (X i.1 i.2) u - 1‖ < 1/4 :=
    (compact_disk _).eventually_all fun u hu =>
      let tu := freeze (t u hu)
      (tu.eventually_differentiableAt hm).and (((tu.tendsto_fderiv hm).sub_const 1).norm.eventually
        (gt_mem_nhds (h.near u hu).2))
  exact (h₁.and h₂).mono fun _ hp => ⟨hp.1, hp.2⟩

lemma variation [CompleteSpace E] {y} (hy : ‖y‖ ≤ R/4) :
    TendsCAt m l (fun i z => readDisk (X i z.1) R z.2)
      (fun z => readDisk (X₀ z.1) R z.2) (e, y) := by
  let u := readDisk (X₀ e) R y
  obtain ⟨hu, he⟩ : ‖u‖ < R ∧ X₀ e u = y := h.read hy
  have tu := t u hu.le
  let g (S : E → F → F) (z : E × F) := (z.1, readDisk (S z.1) R z.2)
  have hz : ∀ᶠ z : E × F in 𝓝 (e, u), ‖z.2‖ < R :=
    (continuous_snd.norm.tendsto _).eventually (gt_mem_nhds hu)
  have t₀ := Disk.persists (X := fun (_ : Unit) => X₀) (l := pure ()) h hm
    (fun w hw => (t w hw).contDiffAt.tendsCAt)
  suffices tg : TendsCAt m l (fun i => g (X i)) (g X₀) (e, X₀ e u) from he ▸ tg.snd
  refine (tendsCAt_fst.prodMk tu).inverse hm ?_ ?_ ?_
  · have hd := (tu.of_le hm).contDiffAt.differentiableAt_one
    rw [differentiableAt_fst.fderiv_prodMk hd, fderiv_fst]
    apply invertible_triangular
    rw [← fderiv_slice2 hd]
    exact h.invertible hu.le
  · filter_upwards [tendsto_snd.eventually hz,
      (tendsto_fst.prodMk ((continuous_fst.tendsto (e, u)).comp tendsto_snd)).eventually
        (h.persists hm t)] with z hz hd
    exact Prod.ext rfl (hd.left hz.le)
  · filter_upwards [hz, (tendsto_const_pure.prodMk (continuous_fst.tendsto (e, u))).eventually
      t₀] with z hz hd
    exact Prod.ext rfl (hd.left hz.le)

end Disk
end

/-! ## Preliminary coordinates, and their open tests -/

/-- Fixed sizes for the operations. -/
structure Deck extends Rail where
  /-- Disk radius. -/
  R : ℝ
  /-- Preliminary domain radius. -/
  S : ℝ
  pos : 0 < S
  fits : S < R
  small : R < toRail.r
  code : ∃ x : ℚ, ↑x = R

def Clear (D : System) : Prop :=
  ∀ u, ‖u‖ ≤ 4 → ContDiffAt ℝ 24 D.F u

namespace Deck

variable (d : Deck)

lemma R1 : d.R < 1 := d.small.trans d.rates.rate.2
lemma S1 : d.S < 1 := d.fits.trans d.R1
lemma Rpos : 0 < d.R := d.pos.trans d.fits
lemma R4 : d.R / 4 ≤ 4 := by linarith only [d.R1]

def X (D : System) (u : BP) : BP := (D.embed d.r u).1
def gauge (D : System) (u : BP) : ℝ := (D.embed d.r u).2
def back (D : System) : BP → BP := readDisk (d.X D) d.R
def step (D : System) (u : BP) : BP := d.back D (D.F (d.X D u)).1

structure Tests (D : System) (u : BP) : Prop where
  small : ‖d.X D u‖ < d.R / 4
  returns : ‖(D.F (d.X D u)).1‖ < d.R / 4
  slope : d.toRail.Slope (fderiv ℝ (d.step D) u)

def WingTest (D : System) (z : ℝ × Side) : Prop :=
  ‖D.next d.r z.1‖ < d.R ∧
    ‖D.out d.r .stable z.1 z.2‖ < d.R ∧ ‖D.out d.r .unstable z.1 z.2‖ < d.R

structure Pass (D : System) : Prop where
  clear : Clear D
  ready : Ready D d.r d.c
  disk : Disk (d.X D) d.R
  tests {u} : ‖u‖ ≤ d.S → d.Tests D u
  wingTest {z} : ‖z‖ ≤ d.S → d.WingTest D z

end Deck

/-! ## Variation

We reserve 24 derivatives in `Motion` for baseline regularity (after two
lost through recurrence and two more through quadratic normalization,
this leaves 20 for making clocks).
-/

lemma Clear.still {D} (h : Clear D) :
    Motion 24 (pure ()) (fun _ _ => D) (fun _ => D) (0:ℝ) :=
  ⟨fun u hu => tendsCAt_snd.andThen (h u hu).tendsCAt, tendsCAt_fixed⟩

section

variable {I E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {l : Filter I} {e : E} {D : I → E → System} {D₀ : E → System}
    {d : Deck}

lemma Motion.clear (t : Motion 24 l D D₀ e) :
    ∀ᶠ i in l ×ˢ 𝓝 e, Clear (D i.1 i.2) :=
  (compact_disk _).eventually_all fun u hu =>
    (freeze (t.step u hu)).eventually_contDiffAt le_rfl (by decide)

lemma Motion.ready {r c} (t : Motion 24 l D D₀ e) (h : Ready (D₀ e) r c) :
    ∀ᶠ i in l ×ˢ 𝓝 e, Ready (D i.1 i.2) r c := by
  have hd : (D₀ e).H.det ≠ 0 := (det_ne_iff _).mpr
    (bij_of_ker _ (fun _ he => h.inj (he.trans (map_zero _).symm)))
  filter_upwards [(t.plot (m := 23) r).tests (by decide) h.tests,
    (ContinuousLinearMap.continuous_det.continuousAt.tendsto.comp
      t.block.tendsto).eventually_ne hd] with _ ht hd
  exact ⟨h.rate, ((det_ne_iff _).mp hd).1, ht⟩

namespace Deck.Pass

section

variable {m : ℕ} (h : d.Pass (D₀ e))
    (t : Motion (m+24) l D D₀ e) (hm : m+22 ≤ d.c.k)
include h t hm

lemma variation_X {u} (hu : ‖u‖ ≤ d.R) :
    TendsCAt (m+22 : ℕ) l (fun i z => d.X (D i z.1) z.2)
      (fun z => d.X (D₀ z.1) z.2) (e, u) :=
  (t.embed hm h.ready (hu.trans_lt d.R1)).fst

lemma variation_gauge {u} (hu : ‖u‖ ≤ d.R) :
    TendsCAt (m+22 : ℕ) l (fun i z => d.gauge (D i z.1) z.2)
      (fun z => d.gauge (D₀ z.1) z.2) (e, u) :=
  (t.embed hm h.ready (hu.trans_lt d.R1)).snd

lemma variation_return {u} (hu : ‖u‖ ≤ d.S) :
    TendsCAt (m+22 : ℕ) l (fun i z => (D i z.1).F (d.X (D i z.1) z.2))
      (fun z => (D₀ z.1).F (d.X (D₀ z.1) z.2)) (e, u) :=
  (tendsCAt_fst.prodMk (h.variation_X t hm (hu.trans d.fits.le))).andThen
    ((t.of_le (show m+22 ≤ m+24 by omega)).step _ ((h.tests hu).small.le.trans d.R4))

variable [CompleteSpace E]

lemma variation_back {y} (hy : ‖y‖ ≤ d.R/4) :
    TendsCAt (m+22 : ℕ) l (fun i z => d.back (D i z.1) z.2)
      (fun z => d.back (D₀ z.1) z.2) (e, y) :=
  h.disk.variation (X₀ := fun z => d.X (D₀ z)) (X := fun i z => d.X (D i z))
    (by exact_mod_cast (show 1 ≤ m+22 by omega))
    (fun _ => h.variation_X t hm) hy

lemma variation_step {u} (hu : ‖u‖ ≤ d.S) :
    TendsCAt (m+22 : ℕ) l (fun i z => d.step (D i z.1) z.2)
      (fun z => d.step (D₀ z.1) z.2) (e, u) :=
  (tendsCAt_fst.prodMk (h.variation_return t hm hu).fst).andThen
    (h.variation_back t hm (h.tests hu).returns.le)

end

lemma persists [CompleteSpace E] (h : d.Pass (D₀ e)) (t : Motion 24 l D D₀ e) :
    ∀ᶠ i in l ×ˢ 𝓝 e, d.Pass (D i.1 i.2) := by
  have tx u := h.variation_X (u := u) (m := 0) t d.base
  have disk := h.disk.persists (X₀ := fun z => d.X (D₀ z)) (X := fun i z => d.X (D i z))
    (show 1 ≤ (22:ℕ∞ω) by decide) tx
  have tests : ∀ᶠ i in l ×ˢ 𝓝 e, ∀ u, ‖u‖ ≤ d.S → d.Tests (D i.1 i.2) u :=
    (compact_disk _).eventually_all fun u hu => by
      have hu' := h.tests hu
      have tr := freeze (h.variation_return (m := 0) t d.base hu)
      have ts := freeze (h.variation_step (m := 0) t d.base hu)
      filter_upwards [
        (freeze (tx u (hu.trans d.fits.le))).tendsto.norm.eventually (gt_mem_nhds hu'.small),
        tr.fst.tendsto.norm.eventually (gt_mem_nhds hu'.returns),
        (ts.tendsto_fderiv (by decide)).eventually
          (d.isOpen_slope.eventually_mem hu'.slope)] with _ hx hr hs
      exact ⟨hx, hr, hs⟩
  have wing : ∀ᶠ i in l ×ˢ 𝓝 e, ∀ z, ‖z‖ ≤ d.S → d.WingTest (D i.1 i.2) z :=
    (compact_disk _).eventually_all fun z hz => by
      have ht := (norm_fst_le z).trans_lt (hz.trans_lt d.S1)
      have hv := (norm_snd_le z).trans_lt (hz.trans_lt d.S1)
      have tn := (freeze (t.next d.base h.ready ht)).fst' (y := z.2)
      have to' s := (freeze (t.out d.base h.ready ht hv s)).tendsto.norm
      obtain ⟨hn, hs, hu⟩ := h.wingTest hz
      exact (tn.tendsto.norm.eventually (gt_mem_nhds hn)).and
        (((to' _).eventually (gt_mem_nhds hs)).and ((to' _).eventually (gt_mem_nhds hu)))
  filter_upwards [t.clear, t.ready h.ready, disk, tests, wing] with _ hc hr hd ht hw
  exact ⟨hc, hr, hd, ht _, hw _⟩

end Deck.Pass
end

namespace Deck.Pass

variable {d : Deck} {D} (h : d.Pass D) {u : BP}

include h

lemma cd_X (hu : ‖u‖ ≤ d.R) : ContDiffAt ℝ 22 (d.X D) u :=
  (freeze (variation_X (D₀ := fun _ => D) (m := 0) h h.clear.still d.base hu)).contDiffAt

lemma cd_step (hu : ‖u‖ ≤ d.S) : ContDiffAt ℝ 22 (d.step D) u :=
  (freeze (variation_step (D₀ := fun _ => D) (m := 0) h h.clear.still d.base hu)).contDiffAt

/-! ## Dynamics -/

lemma ret_step (hu : ‖u‖ ≤ d.S) : (D.F (d.X D u)).1 = d.X D (d.step D u) :=
  (h.disk.read (h.tests hu).returns.le).2.symm

lemma affine {a} (ha : |a| ≤ 1) : (d.X D (axis a)).1.1 = a := by
  rw [X, h.ready.embed_axis ha]
  exact (h.ready.centered ha).start

lemma wing_step {s a v} (hw : ‖wing s a v‖ ≤ d.S) :
    (∃ v', d.step D (wing s a v) = wing s (D.next d.r a) v') ∧
    d.gauge D (wing s a v) + (D.F (d.X D (wing s a v))).2 -
      d.gauge D (d.step D (wing s a v)) =
        (D.F (d.X D (axis a))).2 := by
  rw [norm_wing] at hw
  have wt := h.wingTest (z := (a, v)) hw
  have ha : ‖a‖ ≤ 1 := (le_max_left ..).trans (hw.trans d.S1.le)
  have hv : ‖v‖ ≤ d.r := (le_max_right ..).trans (hw.trans (d.fits.trans d.small).le)
  have ho : ‖D.out d.r s a v‖ < d.R := by cases s; exact wt.2.1; exact wt.2.2
  let v' := side s (D.out d.r s a v).1
  let w' := wing s (D.next d.r a) v'
  have hw' : ‖w'‖ ≤ d.R := by
    unfold w'
    rw [norm_wing]
    exact max_le wt.1.le (((norm_snd_le (s.project (D.out d.r s a v).1)).trans
      (s.norm_project_le _)).trans ((norm_fst_le _).trans ho.le))
  have he := h.ready.embed_next ha (wt.1.trans d.R1).le hv (ho.trans d.R1).le
  have hs : d.step D (wing s a v) = w' := by
    have hx : d.X D w' = (D.F (d.X D (wing s a v))).1 :=
      (congrArg Prod.fst he).trans (add_zero _)
    rw [step, ← hx]
    exact h.disk.left hw'
  refine ⟨⟨v', hs⟩, ?_⟩
  rw [hs, gauge, gauge, X, X, h.ready.embed_axis ha]
  unfold w' v'
  rw [he, Prod.snd_add]
  dsimp only
  abel

lemma axis_step {a} (ha : |a| ≤ d.S) :
    d.step D (axis a) = axis (D.next d.r a) := by
  have hw : ‖axis a‖ ≤ d.S := by simpa
  obtain ⟨p, hp⟩ := (h.wing_step (s := .stable) (a := a) (v := 0) hw).1
  obtain ⟨q, hq⟩ := (h.wing_step (s := .unstable) (a := a) (v := 0) hw).1
  have h₁ := congrArg Prod.fst hq
  have h₂ := congrArg Prod.snd hp
  exact Prod.ext h₁ h₂

open Rail

lemma transverse (hu : ‖u‖ ≤ d.S) :
    ‖(d.step D u).1.2‖ ≤ d.r * ‖u.1.2‖ ∧ ‖u.2‖ ≤ d.r * ‖(d.step D u).2‖ := by
  have hw (s : End) : ‖wing s u.1.1 (side s u)‖ ≤ d.S :=
    ((s.norm_embed (s.project u)).le.trans (s.norm_project_le u)).trans hu
  have hd v hv := ((h.cd_step (u := v) hv).differentiableAt (by decide)).hasFDerivAt
  constructor
  · have hw : ‖wing .unstable u.1.1 u.2‖ ≤ d.S := hw _
    obtain ⟨q, hq⟩ := (h.wing_step hw).1
    have hl := (convex_disk _).norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun v hv => (P.hasFDerivAt.comp v (hd v hv)).hasFDerivWithinAt)
      (fun v hv => (h.tests hv).slope.stable.le) hw hu
    have he : ‖u - wing .unstable u.1.1 u.2‖ = ‖u.1.2‖ := by
      simp [wing, bp, Prod.norm_def]
    rw [he, Function.comp_apply, Function.comp_apply, hq] at hl
    change ‖(d.step D u).1.2 - 0‖ ≤ _ at hl
    rwa [sub_zero] at hl
  · have hw : ‖wing .stable u.1.1 u.1.2‖ ≤ d.S := hw _
    obtain ⟨p, hp⟩ := (h.wing_step hw).1
    have hl := (convex_disk _).norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun v hv => (Q.hasFDerivAt.sub
        (d.H.hasFDerivAt.comp v (Q.hasFDerivAt.comp v (hd v hv)))).hasFDerivWithinAt)
      (fun v hv => (h.tests hv).slope.unstable.le) hw hu
    have he : ‖u - wing .stable u.1.1 u.1.2‖ = ‖u.2‖ := by
      simp [wing, bp, Prod.norm_def]
    simp only [Pi.sub_apply, Function.comp_apply, he, hp] at hl
    change ‖u.2 - d.H (d.step D u).2 - (0 - d.H 0)‖ ≤ _ at hl
    rw [map_zero, sub_zero, sub_zero] at hl
    exact d.expansion hl

lemma fixed (hu : ‖u‖ ≤ 1) (hf : (D.F u).1 = u) :
    d.X D (axis u.1.1) = u ∧ D.next d.r u.1.1 = u.1.1 := by
  have ht := (norm_fst_le u.1).trans ((norm_fst_le u).trans hu)
  have hc : D.center d.r u.1.1 = fun _ => u := by
    apply h.ready.center_eq ht
    refine ⟨fun _ => hf, rfl, fun i => mem_box.mpr ?_⟩
    exact ⟨⟨ht.trans ((show (1:ℝ) ≤ 2 by norm_num).trans (limitA_ge _)),
      (norm_snd_le u.1).trans ((norm_fst_le u).trans hu)⟩,
      (norm_snd_le u).trans hu⟩
  rw [X, h.ready.embed_axis ht, System.next, hc]
  exact ⟨rfl, by rw [hf]⟩
end Deck.Pass

lemma exists_radius {F : Type*} [NormedAddCommGroup F] {P : F → Prop}
    (h : ∀ᶠ u in 𝓝 0, P u) {a : ℝ} (ha : 0 < a) :
    ∃ q : ℚ, (0 : ℝ) < q ∧ (q:ℝ) < a ∧ ∀ u, ‖u‖ ≤ q → P u := by
  obtain ⟨ε, he, hs⟩ := Metric.eventually_nhds_iff_ball.mp h
  obtain ⟨q, hq, hu⟩ := exists_rat_btwn (lt_min ha he)
  obtain ⟨h₁, h₂⟩ := lt_min_iff.mp hu
  exact ⟨q, hq, h₁, fun u hu => hs u (by simpa using hu.trans_lt h₂)⟩

/-! ## Achieving the open tests, given the linear germ -/

namespace Deck

variable {D : System} (d : Deck)

private lemma wing_near (hc : Clear D) (hr : Ready D d.r d.c)
    (hn : D.next d.r 0 = 0) :
    ∀ᶠ z in 𝓝 0, d.WingTest D z := by
  have ht : ‖(0 : ℝ)‖ < 1 := by simp
  have t := hc.still
  have hu : ‖D.next d.r 0‖ < d.R := by rw [hn, norm_zero]; exact d.Rpos
  have hw (s) : ‖D.out d.r s 0 0‖ < d.R := by
    rw [System.out, hr.offset_zero ht.le (tail_zero _)]
    simpa [System.carry] using d.Rpos
  have cn := ((freeze (t.next d.base hr ht)).fst'
    (y := (0 : Side))).contDiffAt.continuousAt
  have co s := (freeze (t.out d.base hr ht (by simp : ‖(0 : Side)‖ < 1)
    s)).contDiffAt.continuousAt
  exact (cn.norm.eventually (gt_mem_nhds hu)).and
    (((co _).norm.eventually (gt_mem_nhds (hw _))).and
     ((co _).norm.eventually (gt_mem_nhds (hw _))))

private lemma tests_near (hl : d.toRail.Slope (lin d.A d.B))
    (he : (fun u => (D.F u).1) =ᶠ[𝓝 0] lin d.A d.B)
    (hx : d.X D =ᶠ[𝓝 0] id) (hd : Disk (d.X D) d.R) :
    ∀ᶠ u in 𝓝 0, d.Tests D u := by
  let L := lin d.A d.B
  have ht : Tendsto L (𝓝 0) (𝓝 0) := by simpa using L.continuous.tendsto 0
  have hs : d.step D =ᶠ[𝓝 0] L := by
    filter_upwards [he, hx, ht.eventually hx,
      ht.norm.eventually (gt_mem_nhds (by simpa using d.Rpos))] with u he hx hy hu
    rw [step, hx, id_eq, he]
    exact (congrArg (d.back D) hy.symm).trans (hd.left hu.le)
  have hz : ‖(0 : BP)‖ < d.R/4 := by rw [norm_zero]; exact div_pos d.Rpos (by norm_num)
  filter_upwards [he, hx, hs.fderiv (𝕜 := ℝ), ht.norm.eventually (gt_mem_nhds hz),
    (continuous_norm.tendsto _).eventually (gt_mem_nhds hz)] with u he hx hs h₁ h₂
  exact ⟨by rwa [hx], by rwa [hx, id_eq, he], by rwa [hs, L.fderiv]⟩

/-- Choosing a deck when the germ agrees with the linear model. -/
lemma of_model (r : Rail)
    (hh : Hyperbolic (r.A, r.B)) (ht : (r.A, r.B) ∈ interior r.tests)
    (hc : Clear D) (hr : Ready D r.r r.c) {θ}
    (he : D.F =ᶠ[𝓝 0] fun u => (lin r.A r.B u, θ)) :
    ∃ d : Deck, d.toRail = r ∧ d.Pass D ∧
      ∀ u, ‖u‖ ≤ d.R → d.X D =ᶠ[𝓝 u] id := by
  have hx : (fun u => (D.embed r.r u).1) =ᶠ[𝓝 0] id :=
    (r.rates.embed_model hr he).mono fun _ hh => congrArg Prod.fst hh
  obtain ⟨q, hq, hqr, heq⟩ := exists_radius hx.eventually_nhds r.rates.rate.1
  let d : Deck := ⟨r, q, ↑q / 2, half_pos hq, half_lt_self hq, hqr, q, rfl⟩
  have hx' : d.X D =ᶠ[𝓝 0] id := hx
  have hd : Disk (d.X D) d.R := by
    refine ⟨?_, fun u hu => ?_⟩
    · rw [hx'.self_of_nhds, id_eq, norm_zero]
      exact div_pos d.Rpos (by norm_num)
    · have hu : d.X D =ᶠ[𝓝 u] id := heq u hu
      refine ⟨differentiableAt_id.congr_of_eventuallyEq hu, ?_⟩
      rw [hu.fderiv_eq, fderiv_id, show ContinuousLinearMap.id ℝ BP = 1 from rfl]
      norm_num
  have hn : D.next d.r 0 = 0 := by
    have hz : D.center r.r 0 0 = 0 := by
      have := congrArg Prod.fst (hr.embed_axis (by simp : ‖(0:ℝ)‖ ≤ 1))
      exact this.symm.trans hx.self_of_nhds
    change D.next r.r 0 = 0
    simp [System.next, hz, he.self_of_nhds]
  obtain ⟨a, ha, ha', haT⟩ := exists_radius
    (d.tests_near (r.slope_lin hh ht)
      (he.mono fun _ he => congrArg Prod.fst he) hx' hd) d.Rpos
  obtain ⟨b, hb, hb', hbT⟩ := exists_radius (d.wing_near hc hr hn) ha
  refine ⟨{d with S := b, pos := hb, fits := hb'.trans ha'}, rfl,
    ⟨hc, hr, hd, ?_, fun hw => hbT _ hw⟩, heq⟩
  intro u hu
  have ht := haT u (hu.trans hb'.le)
  exact ⟨ht.small, ht.returns, ht.slope⟩

end Deck

end Make

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Hb
