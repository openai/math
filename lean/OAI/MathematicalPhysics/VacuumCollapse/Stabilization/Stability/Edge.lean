module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.GaugeCube
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Seeley.ManSeeley
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Gauge.Hahn
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManJNormOps
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.CubeRegularity
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.StabRegAPI
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.TietzeExtension
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Stability.Edge

open Stabilization

/-!
# Finite-order time extension

Uniform extension from [0,b], b ≥ 1, without losing a time cube order.

* Use Seeley's extension at both ends, tested against dual gauge
  functionals. On smooth scalars cube bounds are jet bounds.
* On general scalars with positive cube order k, approximate by mean
  values over contracted segments. This gives Cᵏ functions: the input
  itself is Cᵏ⁻¹, and its primitive has one more derivative.
  The cube bound is preserved. Extension is pointwise continuous, cube
  balls closed.
-/

set_option autoImplicit false

noncomputable section

open SmoothBranching
open Stabilization.Branching

open Set SmoothBranching.Gauge SmoothBranching.Seeley Filter
open scoped Topology ContDiff

variable {b : ℝ}

section
variable {E : Type} [AddCommGroup E] [Module ℝ E]

/-- Properties of an extension operator from a slab to the line.
Continuity in pointwise topology. -/
public structure Extension [TopologicalSpace E] (k : ℕ) (C b : ℝ)
    (R : (ℝ → E) → (ℝ → E)) : Prop where
  agrees (f) : EqOn (R f) f (Icc 0 b)
  congr {f g} : EqOn f g (Icc 0 b) → R f = R g
  continuous : Continuous R
  subspace (p : Submodule ℝ E) {f : ℝ → E} :
    (∀ t ∈ Icc 0 b, f t ∈ p) → ∀ t, R f t ∈ p
  cube {p : Gauge E} {j : ℕ} {f : ℝ → E} {A : ℝ} (hp : p.Valid) (hj : j ≤ k) :
    p.cube j (Icc 0 b) f A → p.cube j univ (R f) (C*A)

def fill (b : ℝ) (f : ℝ → E) (x : ℝ) :=
  Seeley.line (fun y => Seeley.line f (b-y)) (b-x)

lemma scope (hb : 1 ≤ b) {x y z} (hy : y ∈ touch (b-x)) (hz : z ∈ touch (b-y)) :
    z ∈ Icc 0 b := by
  refine ⟨nonneg_of_mem hz, ?_⟩
  rcases le_or_gt 0 (b-y) with h|h
  · rw [touch_nonneg h, mem_singleton_iff] at hz
    exact hz.trans_le (sub_le_self _ (nonneg_of_mem hy))
  · exact (touch_bounds h hz).2.1.trans ((by norm_num : (1:ℝ)/8 ≤ 1).trans hb)

lemma fill_congr (hb : 1 ≤ b) {f g : ℝ → E} (h : EqOn f g (Icc 0 b)) :
    fill b f = fill b g :=
  funext fun _ => line_congr fun _ hy => line_congr fun _ hz => h (scope hb hy hz)

lemma fill_map {F : Type} [AddCommGroup F] [Module ℝ F] (L : E →ₗ[ℝ] F)
    (f : ℝ → E) : fill b (L ∘ f) = L ∘ fill b f := by
  have h (g : ℝ → E) (x : ℝ) : Seeley.line (L ∘ g) x = L (Seeley.line g x) :=
    extend_map L (fun p : ℝ × ℝ => g p.2) (0,x)
  exact funext fun x => (line_congr (fun _ _ => h f _)).trans (h _ (b-x))

variable [TopologicalSpace E] [ContinuousAdd E] [ContinuousConstSMul ℝ E]

lemma fill_tendsto {ι : Type} {l : Filter ι} (hb : 1 ≤ b) {g : ι → ℝ → E} {f : ℝ → E}
    (h : ∀ x ∈ Icc 0 b, Tendsto (g · x) l (𝓝 (f x))) :
    Tendsto (fill b ∘ g) l (𝓝 (fill b f)) := by
  have one {G : ι → ℝ → E} {F : ℝ → E} {t}
      (h : ∀ y ∈ touch t, Tendsto (G · y) l (𝓝 (F y))) :
      Tendsto (fun i => Seeley.line (G i) t) l (𝓝 (Seeley.line F t)) := by
    unfold Seeley.line
    split_ifs with ht
    · exact h _ (by rw [touch_nonneg ht]; exact rfl)
    · exact tendsto_finsetSum _ (fun _ hi => (h _ (sample_mem hi)).const_smul _)
  unfold Function.comp fill
  exact tendsto_pi_nhds.mpr fun x => one fun y hy => one fun z hz => h _ (scope hb hy hz)

end

variable {k : ℕ} {A : ℝ}

def Jet {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (k : ℕ) (f : E → ℝ) (x : E) (A : ℝ) :=
  ContDiffAt ℝ k f x ∧ jnorm k f x ≤ A

lemma Jet.comp {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → ℝ} {x : F} (L : F →L[ℝ] E) (hl : ‖L‖ ≤ 1)
    (h : Jet k f (L x) A) : Jet k (f ∘ L) x A :=
  ⟨h.1.comp x L.contDiff.contDiffAt, (jnorm_comp_clm L h.1).trans
    (by rw [max_eq_left hl, one_pow, one_mul]; exact h.2)⟩

lemma Jet.turn {f : ℝ → ℝ} {x} (h : Jet k f (b-x) A) :
    Jet k (fun z => f (b-z)) x A := by
  simp only [sub_eq_add_neg] at *
  exact Jet.comp (-ContinuousLinearMap.id ℝ ℝ) (by simp)
    (f := (fun z => f (b+z))) (x := x)
    ⟨h.1.comp _ (contDiffAt_const.add contDiffAt_id),
      (jnorm_comp_add_left ..).trans_le h.2⟩

lemma jet_line [Theory] {f : ℝ → ℝ} {t}
    (h : ∀ x ∈ touch t, Jet k f x A) (ha : 0 ≤ A) :
    Jet k (Seeley.line f) t (cost k*A) := by
  let P := ContinuousLinearMap.snd ℝ ℝ ℝ
  let I := ContinuousLinearMap.inr ℝ ℝ ℝ
  have hP := P.opNorm_le_bound zero_le_one (fun x => by rw [one_mul]; exact le_max_right ..)
  have hI := I.opNorm_le_bound zero_le_one
    (fun x => by change ‖((0:ℝ),x)‖ ≤ _; simp [Prod.norm_def])
  have p x (hx : x ∈ touch t) : Jet k (f ∘ P) (0,x) A := Jet.comp P hP (h x hx)
  refine Jet.comp (x := t) (f := Seeley.extend (f ∘ P)) I hI ?_
  have cd := fun x hx => (p x hx).1.contDiffWithinAt (s := univ ×ˢ Ici 0)
  refine ⟨contDiffAt_extend (WithTop.coe_le_coe.mpr le_top) cd, jnorm_extend_le cd ha fun x hx => ?_⟩
  exact (jnormWithin_eq_jnorm (s := univ ×ˢ Ici 0) (x := ((0:ℝ),x))
    (uniqueDiffOn_univ.prod (uniqueDiffOn_Ici _))
    ⟨mem_univ _, nonneg_of_mem hx⟩ (p x hx).1).trans_le (p x hx).2

open SmoothBranching.Ultra in
/-- Mean values on short intervals placed strictly inside the slab. -/
lemma average {f G : ℝ → ℝ} (hb : 1 ≤ b)
    (hf : ofNorm.cube k (Icc 0 b) f A)
    (hd : ∀ x ∈ Icc 0 b, HasDerivAt G (f x) x)
    (hc : ContDiffOn ℝ k G (Ioo 0 b)) {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1/5) :
    let h x (t : ℝ) := (1-5*r)*x + t
    ∀ x ∈ Icc 0 b, Jet k (fun x => r⁻¹ • (G (h x (3*r)) - G (h x (2*r)))) x A := by
  intro h
  let Y x := r⁻¹ • (G (h x (3*r)) - G (h x (2*r)))
  have p : 2*r ≤ 3*r := mul_le_mul_of_nonneg_right (by norm_num) hr.le
  have ge : 0 ≤ 1-5*r := by linarith only [hr']
  have inside {x t} (hx : x ∈ Ioo (-r) (b+r)) (ht : t ∈ Icc (2*r) (3*r)) :
      h x t ∈ Ioo 0 b := by
    dsimp [h]
    constructor
    · linarith only [mul_le_mul_of_nonneg_left hx.1.le ge, ht.1, hr, sq_nonneg r]
    · linarith only [mul_le_mul_of_nonneg_left hx.2.le ge, ht.2, hr, sq_nonneg r,
        mul_le_mul_of_nonneg_left hb hr.le]
  have g {t} (ht : t ∈ Icc (2*r) (3*r)) :=
    hc.comp (f := fun x => h x t) (by dsimp [h]; fun_prop)
      (show MapsTo _ (Ioo (-r) (b+r)) _ from fun _ hx => inside hx ht)
  have cy : ContDiffOn ℝ k Y (Ioo (-r) (b+r)) :=
    (contDiffOn_const (c := r⁻¹)).smul ((g ⟨p, le_rfl⟩).sub (g ⟨le_rfl,p⟩))
  suffices ofNorm.cube k (Ioo (-r) (b+r)) Y A by
    intro x hx
    have h' : x ∈ Ioo (-r) (b+r) :=
      ⟨(neg_lt_zero.mpr hr).trans_le hx.1, hx.2.trans_lt (lt_add_of_pos_right _ hr)⟩
    exact ⟨cy.contDiffAt (isOpen_Ioo.mem_nhds h'),
      ((Ground.cube_jnorm_open_iff (convex_Ioo ..) isOpen_Ioo cy).mp this).2 x h'⟩
  refine ⟨hf.1, fun q hq x ha hx => ?_⟩
  have sub t (ht : t ∈ Icc (2*r) (3*r)) : q.At (h x t ∈ Icc 0 b) :=
    fun _ hi => Ioo_subset_Icc_self (inside (hx hi) ht)
  let L t := cdif q.axes (G (h x t))
  have d t (ht : t ∈ Icc (2*r) (3*r)) :
      HasDerivWithinAt L (cdif q.axes (f (h x t))) (Icc (2*r) (3*r)) t :=
    hasDerivWithinAt_cdif fun _ hi => ((hd _ (sub t ht hi)).comp_const_add _).hasDerivWithinAt
  have bd t (ht : t ∈ Icc (2*r) (3*r)) : ‖cdif q.axes (f (h x t))‖ ≤ A * q.step q.axes :=
    hf.2 q hq _ (((ha.smul _).add_const _).mono (by
      rw [mul_one, Real.norm_of_nonneg ge]; exact sub_le_self _ (by positivity))) (sub t ht)
  have le := (convex_Icc ..).norm_image_sub_le_of_norm_hasDerivWithin_le d bd
    ⟨le_rfl,p⟩ ⟨p,le_rfl⟩
  rw [show 3*r - 2*r = r by ring] at le
  dsimp only [Y]
  rw [cdif_const_smul, cdif_sub]
  change ‖r⁻¹ • (L (3*r)-L (2*r))‖ ≤ _
  rwa [norm_smul, norm_inv, inv_mul_le_iff₀ (norm_pos_iff.mpr hr.ne'), mul_comm ‖r‖]

/-- Test extension bounds on classical inputs by approximation. -/
lemma approximate (hb : 1 ≤ b) {f : ℝ → ℝ} (hf : ofNorm.cube k (Icc 0 b) f A) :
    ∃ (ι : Type) (l : Filter ι) (g : ι → ℝ → ℝ), l.NeBot ∧
      (∀ x ∈ Icc 0 b, Tendsto (g · x) l (𝓝 (f x))) ∧
      ∀ᶠ i in l, ∀ x ∈ Icc 0 b, Jet k (g i) x A := by
  have hb' : 0 < b := one_pos.trans_le hb
  cases k with
  | zero =>
    -- No continuity. Approximate pointwise via finite sets.
    have step (s : Finset ℝ) : ∃ g : C(ℝ,ℝ), (∀ x, g x ∈ Icc (-A) A) ∧
        ∀ x ∈ s, x ∈ Icc 0 b → g x = f x := by
      let y := (s:Set ℝ) ∩ Icc 0 b
      have fy : y.Finite := s.finite_toSet.inter_of_left _
      let F : C(y,ℝ) := ⟨fun x => f x, (fy.continuousOn f).domRestrict⟩
      obtain ⟨g,hg,e⟩ := F.exists_restrict_eq_forall_mem_of_closed (t := Icc (-A) A)
        (fun x => abs_le.mp (cube_apply hf x.2.2))
        ⟨0,neg_nonpos.mpr hf.1,hf.1⟩ fy.isClosed
      exact ⟨g, hg, fun x hx hx' => DFunLike.congr_fun e ⟨x,hx,hx'⟩⟩
    choose g hg e using step
    refine ⟨_, atTop, fun s => g s, inferInstance, fun x hx =>
      tendsto_const_nhds.congr' ((eventually_finset_mem_atTop x).mono fun s hs => (e s x hs hx).symm),
      .of_forall fun s x _ => ?_⟩
    exact ⟨by simpa using (contDiff_zero.mpr (g s).continuous).contDiffAt (x := x),
      by rw [jnorm_zero]; exact abs_le.mpr (hg s x)⟩
  | succ k =>
    -- Primitive is classically C^(k+1) on the interior.
    have cd : ContDiffOn ℝ k f (Icc 0 b) :=
      (cube_ofNorm_iff.mp hf).2.contDiffOn zero_lt_one zero_lt_one
        (.inr ⟨convex_Icc ..,by rw [interior_Icc]; exact nonempty_Ioo.mpr hb'⟩)
        (Nat.lt_succ_self k)
    let g := IccExtend hb'.le (fun x => f x)
    have cg : Continuous g := cd.continuousOn.domRestrict.comp continuous_projIcc
    let G x := ∫ y in (0:ℝ)..x, g y
    have hd x (hx : x ∈ Icc 0 b) : HasDerivAt G (f x) x :=
      (cg.integral_hasStrictDerivAt 0 x).hasDerivAt.congr_deriv (IccExtend_of_mem _ _ hx)
    have hc : ContDiffOn ℝ (k.succ:ℕ) G (Ioo 0 b) := by
      rw [Nat.cast_succ, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
      exact ⟨fun x hx => (hd _ (Ioo_subset_Icc_self hx)).differentiableAt.differentiableWithinAt,
        by simp, (cd.mono Ioo_subset_Icc_self).congr fun x hx =>
          (hd _ (Ioo_subset_Icc_self hx)).deriv⟩
    refine ⟨_, 𝓝[>] 0, fun r x => r⁻¹ • (G ((1-5*r)*x + 3*r) - G ((1-5*r)*x + 2*r)),
      inferInstance, fun x hx => ?_, eventually_of_mem
        (Ioc_mem_nhdsGT (by norm_num : (0:ℝ) < 1/5))
        fun _ hr => average hb hf hd hc hr.1 hr.2⟩
    have d (c : ℝ) := (hd x hx).comp_of_eq (x := 0)
      ((((hasDerivAt_id' (0:ℝ)).const_mul 5).const_sub 1).mul_const x |>.add
        ((hasDerivAt_id' _).const_mul c)) (by simp)
    have h := ((d 3).sub (d 2)).congr_deriv (show _ = f x by ring)
    simpa using h.tendsto_slope_zero.mono_left (nhdsGT_le_nhdsNE _)

variable [Theory]

lemma scalar (hb : 1 ≤ b) {f : ℝ → ℝ} (hf : ofNorm.cube k (Icc 0 b) f A) :
    ofNorm.cube k univ (fill b f) (cost k*(cost k*A)) := by
  have hp := zero_le_one.trans (cost_one_le k)
  obtain ⟨ι,l,g,hl,t,e⟩ := approximate hb hf
  refine (isClosed_cube (fun _ => isClosed_le continuous_norm continuous_const)).mem_of_tendsto
    (fill_tendsto hb t) (e.mono fun i hi => ?_)
  have h x : Jet k (fill b (g i)) x (cost k*(cost k*A)) :=
    Jet.turn (jet_line (fun _ hy => Jet.turn
      (jet_line (fun _ hz => hi _ (scope hb hy hz)) hf.1)) (mul_nonneg hp hf.1))
  exact (Ground.cube_jnorm_open_iff convex_univ isOpen_univ
    (fun x _ => (h x).1.contDiffWithinAt)).mpr
      ⟨mul_nonneg hp (mul_nonneg hp hf.1), fun x _ => (h x).2⟩

public theorem extension (E : Type) [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [ContinuousAdd E] [ContinuousConstSMul ℝ E] (k : ℕ) :
    ∃ C > (0 : ℝ), ∀ b ≥ (1 : ℝ), ∃ R, Extension (E := E) k C b R := by
  obtain ⟨D,hD⟩ := ((finite_Iic k).image (fun j => cost j * cost j)).bddAbove
  refine ⟨max 1 D, lt_max_of_lt_left one_pos, fun b hb =>
    ⟨fill b, ?_, fun e => fill_congr hb e,
      continuous_iff_continuousAt.mpr (fun f => fill_tendsto hb
        (fun x _ => (continuous_apply x).continuousAt)), ?_, ?_⟩⟩
  · intro f x hx
    simp only [fill, Seeley.line, ite_eq_left (sub_nonneg.mpr hx.2), sub_sub_cancel, ite_eq_left hx.1]
  · intro p f hf x
    have e := fill_congr hb (f := p.mkQ ∘ f) (g := (0 : E →ₗ[ℝ] E ⧸ p) ∘ f)
      (fun _ hx => Submodule.Quotient.mk_eq_zero _ |>.mpr (hf _ hx))
    rw [fill_map, fill_map] at e
    exact (Submodule.Quotient.mk_eq_zero _).mp (congrFun e x)
  · intro p j f A hp hj hf
    refine ⟨mul_nonneg (zero_le_one.trans (le_max_left ..)) hf.1,
      fun q hq x hx hs => hp.ball_iff_dual.mpr fun L hL => ?_⟩
    have h := scalar hb (f := L ∘ f) (cube_map L hL hf)
    rw [one_mul, fill_map, ← mul_assoc] at h
    have h' := (cube_pull_iff L).mpr ((ofNorm_valid.cube ..).mono h
      (mul_le_mul_of_nonneg_right ((hD ⟨j,hj,rfl⟩).trans (le_max_right 1 _)) hf.1))
    exact le_of_abs_le (h'.2 q hq x hx hs)

end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Stability.Edge
