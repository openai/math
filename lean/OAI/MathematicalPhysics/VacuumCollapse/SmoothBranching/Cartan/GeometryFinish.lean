module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cartan.GeometryCore
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cartan.Cap
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.TensorRing.Gen
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManODEBanach

/-!
# Cartan geometry conclusions (Zc2)

Physical Ricci relation. Cone vanishing via Weyl transport. Gauge lift
of conformal relation; Cartan ODE.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cartan

set_option autoImplicit false

@[expose] public section
noncomputable section
open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix TensorRing.Gen

open _root_.Set _root_.Filter
open scoped Topology _root_.ContDiff _root_.Matrix Matrix.Norms.Elementwise

open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

open _root_.Matrix

variable {A B : Conn} {x : V 4} {I J : V 4 → V 6} {κ : ℝ}

/-! ## Einstein correspondence -/

def Par (A : Conn) (I : V 4 → V 6) (κ : ℝ) (x : V 4) : Prop :=
  D A I x = 0 ∧ pair (I x) (I x) = κ

def Reduced (A : Conn) (g : V 4 → Mat 4 4) (κ : ℝ) (x : V 4) : Prop :=
  Coord.ricci g x = zCurv A x - (3*κ) • g x

namespace Regular

lemma reduced_iff (ha : Regular A 2 x) (hk : ∀ᶠ z in 𝓝 x, K A z = 0) :
    Reduced A (toMetric A) κ x ↔ sch A x = (-(κ/2)) • toMetric A x := by
  rw [Reduced, ha.zCurv_form hk, sub_sub,
    eq_sub_iff_add_eq, add_eq_left, add_eq_zero_iff_eq_neg]
  have hs : (toMetric A x).IsSymm := isSymm_metric _
  conv_rhs => rw [← (ricSlot_injective hs ha.good.det).eq_iff]
  rw [ricSlot_const hs ha.good.det,
    show (6 * -(κ/2)) = -(3*κ) by ring, neg_smul]

def modelI (A : Conn) (κ : ℝ) (z : V 4) : V 6 :=
  Y (A z) + (κ/2) • X

lemma modelI_top (ha : Regular A 1 x) : omegaOf (modelI A κ) x = 1 := by
  have f := ha.good.basis
  rw [omegaOf, ← pair_X_left (modelI A κ x), modelI, pair_add_right, pair_smul_right,
    f.unit, f.null, mul_zero, add_zero]

lemma par_modelI_iff (ha : Regular A 2 x) (hk : ∀ᶠ z in 𝓝 x, K A z = 0) :
    Par A (modelI A κ) κ x ↔ Reduced A (toMetric A) κ x := by
  have a : Regular A 1 x := ha.of_le (by decide)
  have f := ha.good.basis
  have norm : pair (modelI A κ x) (modelI A κ x) = κ := by
    simp only [modelI, pair_add_left, pair_add_right, pair_smul_left, pair_smul_right, f.null,
      f.unit, f.unit', f.null_y]
    ring
  have d (i : Fin 4) : D A (modelI A κ) x i =
      D A (fun z => Y (A z)) x i + (κ/2) • e (A x) i := by
    unfold modelI
    rw [D_add a.diff_Y (differentiableAt_const _), D_const, mulVec_smul]
    rfl
  have e' (i j : Fin 4) : pair (e (A x) j) (D A (modelI A κ) x i) = 0 ↔
      sch A x i j = ((-(κ/2)) • toMetric A x) i j := by
    rw [d, pair_add_right, a.D_Y_frame, pair_smul_right, pair_comm, pair_frame,
      add_eq_zero_iff_eq_neg, Matrix.smul_apply, smul_eq_mul, neg_mul]
  rw [Par, and_iff_left norm, ha.reduced_iff hk]
  constructor
  · intro h
    ext i j
    rw [← e', h, Pi.zero_apply, pair_zero_right]
  · intro h
    funext i
    rw [Pi.zero_apply]
    apply f.ext_pair
    · rw [d, pair_add_right, a.D_Y_X, pair_smul_right, f.orth, pair_zero_right, mul_zero, add_zero]
    · rw [d, pair_add_right, a.D_Y_Y, pair_smul_right, f.orth_y, pair_zero_right, mul_zero,
        add_zero]
    · intro j
      rw [pair_zero_right, e', h]

lemma eq_modelI (ha : Regular A 1 x)
    (hi : DifferentiableAt ℝ I x) (ho : omegaOf I =ᶠ[𝓝 x] fun _ => 1)
    (hp : Par A I κ x) :
    I x = modelI A κ x := by
  have f := ha.good.basis
  have hx : pair X (I x) = 1 := (pair_X_left _).trans ho.eq_of_nhds
  have he (i : Fin 4) : pair (e (A x) i) (I x) = 0 := by
    rw [pair_comm, ← pd_omegaOf ha.good.sk hi hp.1, ho.pd_eq, pd_const]
  have h := hp.2
  rw [f.expansion, hx] at h
  simp only [he, mul_zero, Finset.sum_const_zero, add_zero, one_mul, mul_one] at h
  unfold modelI
  apply f.ext_pair
  · rw [hx, pair_add_right, f.unit, pair_smul_right, f.null, mul_zero, add_zero]
  · rw [pair_add_right, f.null_y, pair_smul_right, f.unit', zero_add, mul_one, ← h,
      add_self_div_two]
  · intro i
    rw [he, pair_add_right, f.orth_y', pair_smul_right, f.orth', mul_zero, add_zero]

lemma par_iff_eq {I J : V 4 → V 6} (he : I =ᶠ[𝓝 x] J) :
    (∀ᶠ z in 𝓝 x, Par A I κ z) ↔ (∀ᶠ z in 𝓝 x, Par A J κ z) := by
  apply eventually_congr
  filter_upwards [he, eventually_eventually_nhds.mpr he] with z hz hz'
  rw [Par, Par, D_congr rfl hz', hz]

lemma par_iff_unit (ha : Regular A 2 x) (hk : ∀ᶠ z in 𝓝 x, K A z = 0)
    (hi : ContDiffAt ℝ 1 I x) (ho : omegaOf I =ᶠ[𝓝 x] fun _ => 1)
    (hw : ∀ᶠ z in 𝓝 x, WeakScale A I z) :
    (∀ᶠ z in 𝓝 x, Par A I κ z) ↔ (∀ᶠ z in 𝓝 x, Reduced A (toMetric A) κ z) := by
  have e₁ : ∀ᶠ z in 𝓝 x, Regular A 1 z :=
    (ha.of_le (by decide : (1 : ℕ∞ω) ≤ 2)).eventually (by decide)
  have hc : ContDiffAt ℝ 1 (modelI A κ) x :=
    (cd_Y e₁.self_of_nhds.cd ha.good.det).add contDiffAt_const
  have e : (∀ᶠ z in 𝓝 x, Par A (modelI A κ) κ z) ↔ _ :=
    eventually_congr (by
      filter_upwards [ha.eventually (by decide), eventually_eventually_nhds.mpr hk] with z h k
      exact h.par_modelI_iff k)
  rw [← e]
  constructor
  · intro hp
    refine (par_iff_eq ?_).mp hp
    filter_upwards [hp, e₁, hi.eventually (by decide), eventually_eventually_nhds.mpr ho]
      with z p a i o
    exact a.eq_modelI (i.differentiableAt one_ne_zero) o p
  · intro hp
    refine (par_iff_eq ?_).mpr hp
    have eg : omegaOf I =ᶠ[𝓝 x] omegaOf (modelI A κ) :=
      ho.trans (e₁.mono fun _ q => q.modelI_top.symm)
    filter_upwards [eventually_eventually_nhds.mpr hp, e₁, hk, hi.eventually (by decide),
      hc.eventually (by decide), eventually_eventually_nhds.mpr eg,
      eventually_eventually_nhds.mpr hw] with z p a k i c g w
    exact a.weakScale_unique k i c w (p.mono fun _ q => .of_parallel q.1) g

end Regular

lemma par_gauge_iff {H : V 4 → Mat 6 6} (hh : DifferentiableAt ℝ H x) (hg : IsGauge (H x))
    (hi : DifferentiableAt ℝ I x) :
    Par (changeGauge A H) (fun z => H z *ᵥ I z) κ x ↔ Par A I κ x := by
  simp only [Par, hg.ortho.pair_map]
  refine and_congr ?_ Iff.rfl
  rw [funext_iff]
  conv_rhs => rw [funext_iff]
  refine forall_congr' fun i => ?_
  rw [D_changeGauge hg.det_ne hh hi, Pi.zero_apply]
  conv_lhs => rw [← mulVec_zero (H x)]
  exact (mulVec_injective_iff_det_ne.mpr hg.det_ne).eq_iff

lemma reduced_congr {g g' : V 4 → Mat 4 4} (hz : zCurv A x = zCurv B x)
    (he : g =ᶠ[𝓝 x] g') :
    Reduced A g κ x ↔ Reduced B g' κ x := by
  rw [Reduced, Reduced, Coord.ricci_congr he, he.eq_of_nhds, hz]

private lemma defect_germ {g g' : V 4 → Mat 4 4} (he : g =ᶠ[𝓝 x] g') :
    defect κ g x = defect κ g' x := by
  unfold defect
  rw [Coord.riemann_congr he, he.eq_of_nhds]

lemma reduced_w (ha : Regular A 2 x) (hk : ∀ᶠ z in 𝓝 x, K A z = 0)
    (hr : Reduced A (toMetric A) κ x) :
    wCurv A x = defect κ (toMetric A) x := by
  rw [ha.wCurv_form hk, (ha.reduced_iff hk).mp hr]
  funext l k i j
  simp only [Pi.sub_apply, kulkarni, Matrix.smul_apply, smul_eq_mul, defect]
  ring

/-- Einstein correspondence, stated locally so no global extension assumptions enter.
Passing to the physical scale uses gauge covariance of the two curvature tensors
and scale tractors. -/
lemma physical_correspondence {g : V 4 → Mat 4 4}
    (ha : Regular A 2 x) (hi : ContDiffAt ℝ 1 I x)
    (ho : ContDiffAt ℝ 3 (omegaOf I) x) (hne : omegaOf I x ≠ 0)
    (hg : g =ᶠ[𝓝 x] phys (toMetric A) (omegaOf I))
    (hk : ∀ᶠ z in 𝓝 x, K A z = 0)
    (hw : ∀ᶠ z in 𝓝 x, WeakScale A I z) (κ : ℝ) :
    ((∀ᶠ z in 𝓝 x, Par A I κ z) ↔ (∀ᶠ z in 𝓝 x, Reduced A g κ z)) ∧
    (Reduced A g κ x → wCurv A x = omegaOf I x ^ 2 • defect κ g x) := by
  let H (z : V 4) := parabolic (omegaOf I z)⁻¹ 1 0
  have fh (z : V 4) : factor (H z) = (omegaOf I z)⁻¹ := parabolic_factor ..
  let B := changeGauge A H
  let J := fun z => H z *ᵥ I z
  have c : ContDiffAt ℝ 3 H x :=
    cd_parabolic (ho.inv hne) (inv_ne_zero hne) contDiffAt_const contDiffAt_const
  have ne := ho.continuousAt.eventually_ne hne
  have b : ∀ᶠ z in 𝓝 x, IsGauge (H z) := by
    filter_upwards [ne] with z hz
    exact isGauge_parabolic _ (inv_ne_zero hz) (by simp [pull])
  have hb : Regular B 2 x := ha.changeGauge c b
  have j : ContDiffAt ℝ 1 J x := (c.of_le (by decide)).matrix_mulVec hi
  have a : ∀ᶠ z in 𝓝 x, Regular A 1 z :=
    (ha.of_le (by decide)).eventually (by decide)
  have c₂ : ∀ᶠ z in 𝓝 x, ContDiffAt ℝ 2 H z :=
    (c.of_le (by decide)).eventually (by decide)
  have dc := c₂.mono fun _ h => h.differentiableAt (by decide)
  have di := (hi.eventually (by decide)).mono fun _ h => h.differentiableAt (by decide)
  have b' := eventually_eventually_nhds.mpr b
  have m : toMetric B =ᶠ[𝓝 x] g := by
    refine EventuallyEq.trans ?_ hg.symm
    filter_upwards [a, dc, b'] with z az cz bz
    rw [phys, ← fh]
    exact metric_changeGauge az.good.sk cz bz
  have k : ∀ᶠ z in 𝓝 x, K B z = 0 := by
    filter_upwards [a, c₂, b', hk] with z az cz bz kz
    exact az.changeGauge_k cz bz kz
  have hr : ∀ᶠ z in 𝓝 x, Reduced B (toMetric B) κ z ↔ Reduced A g κ z := by
    filter_upwards [a, c₂, b', hk, eventually_eventually_nhds.mpr m] with z az cz bz kz mz
    exact reduced_congr (az.changeGauge_zCurv cz bz kz) mz
  constructor
  · have w : ∀ᶠ z in 𝓝 x, WeakScale B J z := by
      filter_upwards [a, di, dc, b', hw] with z az iz cz bz wz
      exact wz.gauge az.good.sk iz cz bz
    have o : omegaOf J =ᶠ[𝓝 x] fun _ => 1 := by
      filter_upwards [b, ne] with z bz nz
      change (H z *ᵥ I z) 0 = 1
      rw [bz.top, fh]
      exact inv_mul_cancel₀ nz
    rw [← eventually_congr hr, ← hb.par_iff_unit k j o w]
    apply eventually_congr
    filter_upwards [dc, b, di] with z cz bz iz
    exact (par_gauge_iff cz bz iz).symm
  · intro hx
    have hc : wCurv B x = _ :=
      a.self_of_nhds.changeGauge_wCurv c₂.self_of_nhds b hk.self_of_nhds
    rw [← defect_germ m, ← reduced_w hb k (hr.self_of_nhds.mpr hx), hc, fh, smul_smul,
      ← mul_pow, mul_inv_cancel₀ hne, one_pow, one_smul]

/-! ## Vacuum and closure -/

lemma ricci_vac (ha : Regular A 2 x) (hi : ContDiffAt ℝ 3 I x)
    (hv : ∀ᶠ z in 𝓝 x, Vac A I κ z) (ho : omegaOf I x ≠ 0) :
    Coord.ricci (phys (toMetric A) (omegaOf I)) x =
      (-3*κ) • phys (toMetric A) (omegaOf I) x := by
  have h := (physical_correspondence ha (hi.of_le (by decide)) (cd_omegaOf hi) ho
    .rfl (hv.mono fun _ v => v.normal.k)
    (hv.mono fun _ v => .of_parallel v.parallel) κ).1
  have r := (h.mp (hv.mono fun _ v => ⟨v.parallel, v.normEq⟩)).self_of_nhds
  rw [Reduced, (ha.of_le (by decide)).zCurv_zero hv.self_of_nhds.normal.l, zero_sub] at r
  rw [r, neg_mul, neg_smul]

lemma eq_limit {α β : Type*} [TopologicalSpace α] [TopologicalSpace β] [T2Space β]
    {x : α} {l : Filter α} [l.NeBot] (hl : l ≤ 𝓝 x) {f g : α → β}
    (hf : ContinuousAt f x) (hg : ContinuousAt g x) (e : f =ᶠ[l] g) :
    f x = g x :=
  tendsto_nhds_unique_of_eventuallyEq (hf.mono_left hl) (hg.mono_left hl) e

lemma vac_limit {l : Filter (V 4)} [l.NeBot] (hl : l ≤ 𝓝 x)
    (ha : Regular A 1 x) (hi : ContDiffAt ℝ 1 I x)
    (hv : ∀ᶠ z in l, Vac A I κ z) :
    Vac A I κ x := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · exact eq_limit hl (cd_K (k := 0) ha.cd).continuousAt continuousAt_const
      (hv.mono fun _ v => v.normal.k)
  · exact eq_limit hl (cd_L (k := 0) ha.cd ha.good.det).continuousAt continuousAt_const
      (hv.mono fun _ v => v.normal.l)
  · exact eq_limit hl (cd_D (k := 0) (ha.cd.of_le zero_le_one) hi).continuousAt continuousAt_const
      (hv.mono fun _ v => v.parallel)
  · exact eq_limit hl (cd_pair hi hi).continuousAt continuousAt_const
      (hv.mono fun _ v => v.normEq)

lemma vac_closed (ha : Regular A 1 x) (hi : ContDiffAt ℝ 1 I x)
    (hx : x ∈ closure {z | Vac A I κ z}) :
    Vac A I κ x := by
  have := mem_closure_iff_nhdsWithin_neBot.mp hx
  exact vac_limit (l := 𝓝[{z | Vac A I κ z}] x) nhdsWithin_le_nhds ha hi self_mem_nhdsWithin

lemma Framed.canon_vac [CurvatureAPI] [BianchiAPI]
    {g m : V 4 → Mat 4 4} {u : V 4 → ℝ} (hg : Framed g m 4 x) (hu : ContDiffAt ℝ 4 u x)
    (hv : x ∈ einClosure g u κ) :
    Vac (canon g m) (canonI g m u) κ x := by
  let S := {z | u z ≠ 0 ∧ Coord.ricci (phys g u) z = (-3*κ) • phys g u z}
  change x ∈ closure (interior S) at hv
  have := mem_closure_iff_nhdsWithin_neBot.mp hv
  have a := Framed.canon_reg (k := 2) hg
  have i := Framed.canonI_reg (k := 2) hg hu
  refine vac_limit (l := 𝓝[interior S] x) nhdsWithin_le_nhds (a.of_le (by decide))
    (i.of_le (by decide)) ?_
  rw [eventually_nhdsWithin_iff]
  filter_upwards [hg.eventually (by decide), hu.eventually (by decide)] with y gy uy sy
  have s : ∀ᶠ z in 𝓝 y, z ∈ S := mem_interior_iff_mem_nhds.mp sy
  have ge := gy.eventually (by decide)
  have h := (physical_correspondence (Framed.canon_reg gy)
    (Framed.canonI_reg (gy.of_le (by decide)) (uy.of_le (by decide)))
    (by rw [omegaOf_canonI]; exact uy.of_le (by decide))
    (by rw [omegaOf_canonI]; exact s.self_of_nhds.1)
    (g := phys g u) (by
      rw [omegaOf_canonI]
      filter_upwards [ge] with z gz
      rw [phys, phys, toMetric, gz.canon_metric])
    (ge.mono fun _ g => g.canon_normal.k) (by
      filter_upwards [ge, uy.eventually (by decide)] with z gz uz
      exact Framed.weakScale_canon (gz.of_le (by decide)) (uz.of_le (by decide)))
    κ).1
  have r := (h.mpr (by
    filter_upwards [ge, s] with z gz sz
    rw [Reduced, ((Framed.canon_reg (k := 1) (gz.of_le (by decide))).zCurv_zero
      gz.canon_normal.l), zero_sub, sz.2, neg_mul, neg_smul])).self_of_nhds
  exact ⟨gy.canon_normal, r.1, r.2⟩

lemma vac_edge (ha : Regular A 2 x) (hi : ContDiffAt ℝ 2 I x)
    (hx : x ∈ closure (interior {z | Vac A I κ z})) :
    Vac A I κ x ∧
    sch A x = Coord.schouten (toMetric A) x ∧
    wCurv A x = Coord.weyl (toMetric A) x ∧
    Coord.hessian (toMetric A) (omegaOf I) x =
      -(pair (I x) (Y (A x)) • metric (A x) + omegaOf I x • sch A x) ∧
    ∀ i j, F A x i j *ᵥ I x = 0 := by
  let l := 𝓝[interior {z | Vac A I κ z}] x
  have : l.NeBot := mem_closure_iff_nhdsWithin_neBot.mp hx
  have hl : l ≤ 𝓝 x := nhdsWithin_le_nhds
  have hv : ∀ᶠ z in l, ∀ᶠ y in 𝓝 z, Vac A I κ y :=
    (eventually_mem_nhdsWithin).mono fun _ hz => mem_interior_iff_mem_nhds.mp hz
  have a := ha.of_le (by decide : (1 : ℕ∞ω) ≤ 2)
  have ea := (ha.eventually (by decide)).filter_mono hl
  have ei := (hi.eventually (by decide)).filter_mono hl
  have hc : ∀ᶠ z in l, sch A z = Coord.schouten (toMetric A) z ∧
      wCurv A z = Coord.weyl (toMetric A) z := by
    filter_upwards [ea, hv] with z az vz
    exact az.curvature_nf (vz.mono fun _ v => v.normal.k) vz.self_of_nhds.normal.l
  have cs := (cd_sch (k := 1) ha.cd ha.good.det).continuousAt
  have cy := cd_Y ha.cd ha.good.det
  refine ⟨vac_limit hl a (hi.of_le (by decide)) (hv.mono fun _ e => e.self_of_nhds),
    eq_limit hl cs (ha.met.schouten_contDiffAt (s := 0) (by decide)).continuousAt
      (hc.mono fun _ e => e.1),
    eq_limit hl (cd_wCurv (k := 1) ha.cd).continuousAt
      (ha.met.weyl_contDiffAt (s := 0) (by decide)).continuousAt (hc.mono fun _ e => e.2),
    ?_, fun i j => ?_⟩
  · refine eq_limit hl (a.met.hessian_contDiffAt (r := 0) (cd_omegaOf hi)).continuousAt
      ((((cd_pair hi cy).smul (cd_metric ha.cd)).continuousAt.add
        ((cd_omegaOf hi).continuousAt.smul cs)).neg) ?_
    filter_upwards [ea, ei, hv] with z az iz vz
    exact (az.of_le (by decide)).hessian_eq vz.self_of_nhds.normal.k (iz.of_le (by decide))
      (vz.mono fun _ v => v.parallel)
  · have cf := contDiffAt_pi.mp (contDiffAt_pi.mp (cd_F (k := 1) ha.cd) i) j
    refine eq_limit hl (cf.matrix_mulVec (hi.of_le (by decide))).continuousAt continuousAt_const ?_
    filter_upwards [ea, ei, hv] with z az iz vz
    exact F_mulVec_of_parallel (az.of_le (by decide)).diff iz (vz.mono fun _ v => v.parallel) i j

/-! ## Cone -/

lemma vacCloser {x : V 4} (hx : x ∈ vacClosure A I κ) :
    x ∈ closure (interior {z | Vac A I κ z}) :=
  closure_mono (interior_mono (fun _ h => h.2)) hx

lemma apex_zero {c : ℝ} (ha : Regular A 2 x) (hi : ContDiffAt ℝ 2 I x)
    (hx : x ∈ vacClosure A I 0) (hc : c ≠ 0) (hv : I x = c • X) :
    F A x = 0 := by
  let S := interior {z | Vac A I 0 z}
  have : (𝓝[S] x).NeBot := mem_closure_iff_nhdsWithin_neBot.mp (vacCloser hx)
  have v := (vac_edge ha hi (vacCloser hx)).1
  have a := ha.of_le (by decide : (1 : ℕ∞ω) ≤ 2)
  funext i j
  change F A x i j = 0
  refine ha.good.basis.skew_ext (a.skew_F i j) skew_zero ?_ (fun k => ?_)
  · rw [zero_mulVec]
    exact congrFun (congrFun v.normal.k i) j
  · have cf := contDiffAt_pi.mp (contDiffAt_pi.mp (cd_F (k := 1) ha.cd) i) j
    have cg : ContDiffAt ℝ 1 (fun z => I z - c • X) x :=
      (hi.of_le (by decide)).sub contDiffAt_const
    have h : pd k (fun z => F A z i j *ᵥ (I z - c • X)) x = 0 := by
      refine eq_limit (l := 𝓝[S] x) nhdsWithin_le_nhds
        ((cf.matrix_mulVec cg).pd (m := 0) k (by decide)).continuousAt continuousAt_const ?_
      rw [EventuallyEq, eventually_nhdsWithin_iff]
      filter_upwards [a.eventually (by decide), hi.eventually (by decide)] with z az iz sz
      have vz : ∀ᶠ y in 𝓝 z, Vac A I 0 y := mem_interior_iff_mem_nhds.mp sz
      have eq : (fun y => F A y i j *ᵥ (I y - c • X)) =ᶠ[𝓝 z] fun _ => 0 := by
        filter_upwards [az.eventually (by decide), iz.eventually (by decide),
          eventually_eventually_nhds.mpr vz] with y ay iy vy
        have ky : F A y i j *ᵥ X = 0 := congrFun (congrFun vy.self_of_nhds.normal.k i) j
        rw [mulVec_sub, F_mulVec_of_parallel ay.diff iy (vy.mono fun _ v => v.parallel),
          mulVec_smul, ky, smul_zero, sub_self]
      rw [eq.pd_eq, pd_const]
    have d : pd k I x = -(c • e (A x) k) := by
      have q := congrFun v.parallel k
      rw [D, hv, mulVec_smul] at q
      exact eq_neg_of_add_eq_zero_left q
    rw [pd_matrix_mulVec (cf.differentiableAt one_ne_zero) (cg.differentiableAt one_ne_zero),
      pd_fun_sub (hi.differentiableAt (by decide)) (differentiableAt_const _),
      pd_const, d, hv, sub_self, mulVec_zero, zero_add, sub_zero, mulVec_neg,
      mulVec_smul, neg_eq_zero, smul_eq_zero] at h
    rw [zero_mulVec]
    exact h.resolve_left hc

lemma ode_zero {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {s : Set ℝ} {u : ℝ → E}
    (f : ℝ → E → E) (hs : IsPreconnected s) {a : ℝ} (ha : a ∈ s) (hz : u a = 0)
    (add : ∀ t x y, f t (x+y) = f t x + f t y)
    (smul : ∀ t (r : ℝ) x, f t (r • x) = r • f t x)
    (cont : ∀ x, ContinuousOn (f · x) s)
    (hd : ∀ t ∈ s, HasDerivWithinAt u (f t (u t)) s t) :
    EqOn u 0 s := by
  let A (t : ℝ) : E →L[ℝ] E := LinearMap.toContinuousLinearMap ⟨⟨f t, add t⟩, smul t⟩
  refine unique_homogeneous_ode (A := A) hs ?_ hd ?_ ha hz
  · exact continuousOn_clm_apply.mpr cont
  · intro t _
    rw [Pi.zero_apply, map_zero]
    exact hasDerivWithinAt_const _ _ _

def connection4 (Γ : T3 4) (v : V 4) (T : T4 4) : T4 4 :=
  fun i j k l => ∑ m, v m * ∑ a, (Γ a m i * T a j k l +
    Γ a m j * T i a k l + Γ a m k * T i j a l + Γ a m l * T i j k a)

lemma connection4_cont {X : Type*} [TopologicalSpace X] {x : X}
    {Γ : X → T3 4} {v : X → V 4} {T : X → T4 4}
    (hg : ContinuousAt Γ x) (hv : ContinuousAt v x) (ht : ContinuousAt T x) :
    ContinuousAt (fun z => connection4 (Γ z) (v z) (T z)) x := by
  have a := continuousAt_pi.mp hg
  have b := continuousAt_pi.mp ht
  simp only [continuousAt_pi] at a b hv
  simp only [continuousAt_pi, connection4]
  exact fun _ _ _ _ => tendsto_finsetSum _ fun _ _ =>
    (hv _).mul (tendsto_finsetSum _ fun _ _ =>
      (((((a ..).mul (b ..)).add ((a ..).mul (b ..))).add
        ((a ..).mul (b ..))).add ((a ..).mul (b ..))))

lemma nabla4_eq {g : V 4 → Mat 4 4} {T : V 4 → T4 4} {v : V 4}
    (h : ∀ i j k l, ∑ m, v m * Coord.nabla4 g T x m i j k l = 0) :
    fderiv ℝ T x v = connection4 (Coord.christ g x) v (T x) := by
  funext i j k l
  rw [fderiv_apply_eq_sum_pd]
  simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, connection4,
    Coord.nabla4, mul_sub, Finset.sum_sub_distrib, sub_eq_zero] using h i j k l

lemma along_zero {g : V 4 → Mat 4 4} {T : V 4 → T4 4} {γ : ℝ → V 4} {b : ℝ} (hb : 0 ≤ b)
    (hg : ∀ t ∈ Icc 0 b, Coord.IsMetricAt 1 g (γ t))
    (ht : ∀ t ∈ Icc 0 b, ContDiffAt ℝ 1 T (γ t))
    (hc : ∀ t ∈ Icc 0 b, ContDiffAt ℝ 1 γ t)
    (h : ∀ t ∈ Ioc 0 b, ∀ i j k l,
      ∑ m, deriv γ t m * Coord.nabla4 g T (γ t) m i j k l = 0)
    (hz : T (γ 0) = 0) :
    T (γ b) = 0 := by
  rcases eq_or_ne 0 b with he|he
  · rwa [← he]
  have v t s : ContinuousAt (deriv γ) t :=
    ((hc t s).continuousAt_fderiv one_ne_zero).clm_apply continuousAt_const
  have c t s := ((hg t s).christ_contDiffAt (s := 0) (by decide)).continuousAt.comp
    (hc t s).continuousAt
  refine ode_zero (u := T ∘ γ) (fun t => connection4 (Coord.christ g (γ t)) (deriv γ t))
    isPreconnected_Icc (left_mem_Icc.mpr hb) hz ?_ ?_ ?_ ?_ (right_mem_Icc.mpr hb)
  · intro t U W
    funext i j k l
    simp only [connection4, Pi.add_apply]
    tensor_ring
  · intro t r U
    funext i j k l
    simp only [connection4, Pi.smul_apply, smul_eq_mul]
    tensor_ring
  · intro U t s
    exact (connection4_cont (c t s) (v t s) continuousAt_const).continuousWithinAt
  · intro t s
    have : (𝓝[Ioc 0 b] t).NeBot := mem_closure_iff_nhdsWithin_neBot.mp (by
      rwa [closure_Ioc he])
    have eq : fderiv ℝ T (γ t) (deriv γ t) =
        connection4 (Coord.christ g (γ t)) (deriv γ t) ((T ∘ γ) t) :=
      eq_limit (l := 𝓝[Ioc 0 b] t) nhdsWithin_le_nhds
        ((((ht t s).continuousAt_fderiv one_ne_zero).comp (hc t s).continuousAt).clm_apply
          (v t s))
        (connection4_cont (c t s) (v t s) ((ht t s).continuousAt.comp (hc t s).continuousAt))
        (eventually_mem_nhdsWithin.mono fun r hr => nabla4_eq (h r hr))
    rw [← eq]
    exact (((ht t s).differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt t
      ((hc t s).differentiableAt one_ne_zero).hasDerivAt).hasDerivWithinAt

lemma interior_approach (ha : Regular A 2 x) (hi : ContDiffAt ℝ 3 I x)
    (hx : x ∈ vacClosure A I 0) :
    let g := toMetric A
    let u := omegaOf I
    let h := phys g u
    ∃ᶠ y in 𝓝 x, u y ≠ 0 ∧ Coord.IsMetricAt 2 h y ∧
      (∀ᶠ z in 𝓝 y, g z = u z ^ 2 • h z) ∧ (∀ᶠ z in 𝓝 y, Coord.ricci h z = 0) := by
  intro g u h
  have gi (y) : (g y).IsSymm := isSymm_metric _
  refine ((mem_closure_iff_frequently.mp hx).and_eventually
    ((ha.eventually (by decide)).and (hi.eventually (by decide)))).mono ?_
  rintro y ⟨sy, ay, iy⟩
  have vy : ∀ᶠ z in 𝓝 y, u z ≠ 0 ∧ Vac A I 0 z := mem_interior_iff_mem_nhds.mp sy
  have ny := vy.self_of_nhds.1
  have dy : (g y).det ≠ 0 := ay.good.det
  refine ⟨ny, ⟨((((cd_omegaOf iy).of_le (by decide)).inv ny).pow 2).smul ay.met.contDiffAt,
    .of_forall (fun z => (gi z).smul _), ?_⟩, ?_, ?_⟩
  · change (((u y)⁻¹ ^ 2) • g y).det ≠ 0
    rw [det_smul]
    exact mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ (inv_ne_zero ny))) dy
  · filter_upwards [vy] with z vz
    rw [show h z = (u z)⁻¹ ^ 2 • g z by rfl, smul_smul,
      ← mul_pow, mul_inv_cancel₀ vz.1, one_pow, one_smul]
  · filter_upwards [ay.eventually (by decide), iy.eventually (by decide),
      eventually_eventually_nhds.mpr vy] with z az iz vz
    simpa only [mul_zero, zero_smul] using
      ricci_vac az iz (vz.mono fun _ v => v.2) vz.self_of_nhds.1

lemma wedge_of_w_zero (ha : Regular A 1 x) (hk : K A x = 0)
    (hw : wCurv A x = 0) (i j : Fin 4) :
    ∃ u : V 6, pair X u = 0 ∧ F A x i j = wedge X u := by
  have f := ha.good.basis
  have s := ha.skew_F i j
  have k : F A x i j *ᵥ X = 0 := congrFun (congrFun hk i) j
  have c v : pair X (F A x i j *ᵥ v) = 0 := by
    rw [s.pair_right, k, pair_zero_left, neg_zero]
  let u := -(F A x i j *ᵥ Y (A x))
  have e : pair X u = 0 := by rw [pair_neg_right, c, neg_zero]
  refine ⟨u, e, f.skew_ext s (skew_wedge _ _) ?_ ?_⟩
  · rw [k, wedge_mulVec, pair_comm, e, f.null, zero_smul, zero_smul, sub_self]
  · intro k
    rw [wedge_mulVec, f.orth, zero_smul, sub_zero, pair_neg_left, s.pair_left, neg_neg]
    exact f.eq_smul (c _) (fun l => congrFun (congrFun (congrFun (congrFun hw l) k) i) j)

lemma generator_zero [CurvatureAPI] [BianchiAPI]
    {A : Conn} {I : V 4 → V 6} {γ : ℝ → V 4} {b c : ℝ} (hb : 0 ≤ b)
    (ha : ∀ t ∈ Icc 0 b, Regular A 4 (γ t))
    (hi : ∀ t ∈ Icc 0 b, ContDiffAt ℝ 3 I (γ t))
    (hx : ∀ t ∈ Icc 0 b, γ t ∈ vacClosure A I 0)
    (hc : c ≠ 0) (hv : I (γ 0) = c • X)
    (hγ : ∀ t ∈ Icc 0 b, ContDiffAt ℝ 1 γ t)
    (ho : ∀ t ∈ Icc 0 b, omegaOf I (γ t) = 0)
    (hvel : ∀ t ∈ Ioc 0 b, ∃ r : ℝ,
      deriv γ t = r • Coord.gradUp (toMetric A) (omegaOf I) (γ t)) :
    wCurv A (γ b) = 0 ∧
      ∀ i j, ∃ u : V 6, pair X u = 0 ∧ F A (γ b) i j = wedge X u := by
  have s₀ := left_mem_Icc.mpr hb
  have s := right_mem_Icc.mpr hb
  have a t s : Regular A 2 (γ t) := (ha t s).of_le (by decide)
  have i t s : ContDiffAt ℝ 2 I (γ t) := (hi t s).of_le (by decide)
  have edge t s := vac_edge (a t s) (i t s) (vacCloser (hx t s))
  suffices w : wCurv A (γ b) = 0 from ⟨w,
    wedge_of_w_zero ((a b s).of_le (by decide)) (edge b s).1.normal.k w⟩
  rw [(edge b s).2.2.1]
  refine along_zero hb (fun t s => (ha t s).met.of_le (by decide))
    (fun t s => (ha t s).met.weyl_contDiffAt (by decide)) hγ ?_ ?_
  · intro t st l k i j
    obtain ⟨r, e⟩ := hvel t st
    have s := Ioc_subset_Icc_self st
    simp only [e, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum,
      (ha t s).met.weyl_transport (cd_omegaOf (hi t s)) (ho t s)
        (interior_approach (a t s) (hi t s) (hx t s)), mul_zero]
  · rw [← (edge 0 s₀).2.2.1]
    have f := apex_zero (a _ s₀) (i _ s₀) (hx _ s₀) hc hv
    funext l k i j
    rw [wCurv, f, Pi.zero_apply, Pi.zero_apply, zero_mulVec, pair_zero_right]
    rfl

/-! ## Gauge lift -/

lemma lift_of_gauge {H : V 4 → Mat 6 6}
    (ha : Good (A x)) (hh : DifferentiableAt ℝ H x)
    (hg : ∀ᶠ z in 𝓝 x, IsGauge (H z))
    (he : changeGauge A H x = B x) :
    gaugeLift A B (fun z => factor (H z)) x = H x := by
  have g := hg.self_of_nhds
  have ne := g.factor_ne
  let dr := fun i => pd i (fun z => factor (H z)) x
  rw [gaugeLift, ← he]
  refine (scale_basis ha ne dr).ortho_ext
    (liftPoint_isGauge ha ne (good_changeGauge ha hh hg) (metric_changeGauge ha.sk hh hg)
      dr).ortho g.ortho ?_ ?_
  · rw [liftPoint_map_scaled_X ha ne, g.map_smul_X]
  · intro i
    rw [frameScale, liftPoint_map_scaled_e ha ne]
    exact e_changeGauge hh hg i

lemma lift_agree {r : V 4 → ℝ}
    (ha : Regular A 3 x) (hb : Regular B 3 x)
    (hr : ContDiffAt ℝ 4 r x) (hne : r x ≠ 0)
    (hn : ∀ᶠ z in 𝓝 x, Normal A z) (hn' : ∀ᶠ z in 𝓝 x, Normal B z)
    (hg : ∀ᶠ z in 𝓝 x, metric (B z) = r z ^ 2 • metric (A z)) :
    changeGauge A (gaugeLift A B r) x = B x := by
  let H := gaugeLift A B r
  have c := cd_gaugeLift ha hb hr hne
  have ne := hr.continuousAt.eventually_ne hne
  have g : ∀ᶠ z in 𝓝 x, IsGauge (H z) := by
    filter_upwards [ha.eventually_good, hb.eventually_good, ne, hg] with z a b n m
    exact liftPoint_isGauge a n b m _
  have f : (fun z => factor (H z)) =ᶠ[𝓝 x] r := by
    filter_upwards [ha.eventually_good, ne] with z a n
    exact liftPoint_factor a n _
  refine Regular.normal_unique' ((ha.of_le (by decide)).changeGauge c g)
    (hb.of_le (by decide)) ?_ hn' ?_
  · filter_upwards [ha.eventually (by decide), c.eventually (by decide),
      eventually_eventually_nhds.mpr g, hn] with z az cz gz nz
    exact (az.of_le (by decide)).changeGauge_normal (cz.of_le (by decide)) gz nz
  · filter_upwards [ha.eventually_good, ne, c.eventually (by decide),
      eventually_eventually_nhds.mpr g, eventually_eventually_nhds.mpr f] with z az nz cz gz fz
    change (fun z => factor (H z)) =ᶠ[𝓝 z] r at fz
    funext i
    rw [e_changeGauge (cz.differentiableAt (by decide)) gz, fz.pd_eq]
    have fzz : factor (gaugeLift A B r z) = r z := fz.eq_of_nhds
    rw [fzz]
    exact liftPoint_map_scaled_e az nz _ i

lemma lift_interior {r : V 4 → ℝ}
    (ha : Regular A 3 x) (hb : Regular B 3 x)
    (hi : ContDiffAt ℝ 3 I x) (hj : ContDiffAt ℝ 3 J x)
    (hr : ContDiffAt ℝ 4 r x) (hne : r x ≠ 0)
    (hx : ∀ᶠ z in 𝓝 x, Vac A I κ z ∧ Vac B J κ z ∧
      metric (B z) = r z ^ 2 • metric (A z) ∧ omegaOf J z = r z * omegaOf I z) :
    changeGauge A (gaugeLift A B r) x = B x ∧
    gaugeLift A B r x *ᵥ I x = J x := by
  let H := gaugeLift A B r
  have c := cd_gaugeLift ha hb hr hne
  have ne := hr.continuousAt.eventually_ne hne
  have g : ∀ᶠ z in 𝓝 x, IsGauge (H z) := by
    filter_upwards [ha.eventually_good, hb.eventually_good, ne, hx] with z a b n m
    exact liftPoint_isGauge a n b m.2.2.1 _
  have e : changeGauge A H =ᶠ[𝓝 x] B := by
    filter_upwards [ha.eventually (by decide), hb.eventually (by decide),
      hr.eventually (by decide), ne, eventually_eventually_nhds.mpr hx] with z a b r n h
    exact lift_agree a b r n (h.mono fun _ q => q.1.normal) (h.mono fun _ q => q.2.1.normal)
      (h.mono fun _ q => q.2.2.1)
  refine ⟨e.eq_of_nhds, (hb.of_le (by decide)).weakScale_unique hx.self_of_nhds.2.1.normal.k
    ((c.matrix_mulVec hi).of_le (by decide)) (hj.of_le (by decide)) ?_
    (hx.mono fun _ q => .of_parallel q.2.1.parallel) ?_⟩
  · filter_upwards [hx, hi.eventually (by decide), ha.eventually_good, c.eventually (by decide),
      eventually_eventually_nhds.mpr g, e] with z q i a c g e
    exact ((WeakScale.of_parallel q.1.parallel).gauge a.sk (i.differentiableAt (by decide))
      (c.differentiableAt (by decide)) g).congr e.symm
  · filter_upwards [hx, ha.eventually_good, ne, g] with z q a n g
    have f : factor (H z) = r z := liftPoint_factor a n _
    change (H z *ᵥ I z) 0 = _
    rw [q.2.2.2, g.top, f]; rfl

lemma lift_closed {r : V 4 → ℝ}
    (ha : Regular A 3 x) (hb : Regular B 3 x)
    (hi : ContDiffAt ℝ 3 I x) (hj : ContDiffAt ℝ 3 J x)
    (hr : ContDiffAt ℝ 4 r x) (hne : r x ≠ 0)
    (hx : x ∈ closure (interior {z | Vac A I κ z ∧ Vac B J κ z ∧
        metric (B z) = r z ^ 2 • metric (A z) ∧ omegaOf J z = r z * omegaOf I z})) :
    IsGauge (gaugeLift A B r x) ∧ factor (gaugeLift A B r x) = r x ∧
    changeGauge A (gaugeLift A B r) x = B x ∧
    gaugeLift A B r x *ᵥ I x = J x := by
  let S := {z | Vac A I κ z ∧ Vac B J κ z ∧
    metric (B z) = r z ^ 2 • metric (A z) ∧ omegaOf J z = r z * omegaOf I z}
  let l := 𝓝[interior S] x
  have : l.NeBot := mem_closure_iff_nhdsWithin_neBot.mp hx
  have hl : l ≤ 𝓝 x := nhdsWithin_le_nhds
  let H := gaugeLift A B r
  have g : IsGauge (H x) :=
    liftPoint_isGauge ha.good hne hb.good
      (eq_limit hl (cd_metric hb.cd).continuousAt
        ((hr.continuousAt.pow 2).smul (cd_metric ha.cd).continuousAt)
        (eventually_mem_nhdsWithin.mono fun _ q => (interior_subset q).2.2.1)) _
  have c := cd_gaugeLift ha hb hr hne
  have e : ∀ᶠ z in l, changeGauge A H z = B z ∧ H z *ᵥ I z = J z := by
    unfold l
    rw [eventually_nhdsWithin_iff]
    filter_upwards [ha.eventually (by decide), hb.eventually (by decide),
      hi.eventually (by decide), hj.eventually (by decide), hr.eventually (by decide),
      hr.continuousAt.eventually_ne hne] with z a b i j r n s
    exact lift_interior a b i j r n (κ := κ) (mem_interior_iff_mem_nhds.mp s)
  exact ⟨g, liftPoint_factor ha.good hne _,
    eq_limit hl (cd_changeGauge (k := 2) (ha.cd.of_le (by decide)) c g.det_ne).continuousAt
      hb.cd.continuousAt (e.mono fun _ q => q.1),
    eq_limit hl (c.matrix_mulVec hi).continuousAt hj.continuousAt (e.mono fun _ q => q.2)⟩

/-! ## Infinitesimal gauge lift -/

def verticalRate (a : Fiber) (b h : Mat 6 6) (v : V 4) : Mat 6 6 :=
  evalOne a v - adj h * b * h

section

variable {a : Fiber} {b h : Mat 6 6}

lemma vertical_eq (hh : IsOrtho h) (a : Fiber) (b : Mat 6 6) (v : V 4) :
    h * verticalRate a b h v = h * evalOne a v - b * h := by
  rw [verticalRate, mul_sub, hh.adj_eq, ← mul_assoc, ← mul_assoc, mul_nonsing_inv _
    (isUnit_iff_ne_zero.mpr hh.det_ne), one_mul]

lemma vertical_skew (ha : Good a) (hb : skew b) (h : Mat 6 6) (v : V 4) :
    skew (verticalRate a b h v) := by
  refine (skew_evalOne _ ha.sk _).sub ?_
  rw [skew_iff_adj, adj_mul, adj_mul, adj_adj, hb.adj_eq, neg_mul, mul_neg, mul_assoc]

lemma vertical_vel (ha : Good a) (b h : Mat 6 6) (v : V 4) :
    v = cartanVel a b h ↔ middle (verticalRate a b h v *ᵥ X) = 0 := by
  rw [← (mulVec_injective_iff_det_ne.mpr ha.det_coframe).eq_iff, cartanVel, mulVec_mulVec,
    mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr ha.det_coframe), one_mulVec, verticalRate,
    sub_mulVec, middle_sub, sub_eq_zero, coframe_mulVec, evalOne_e]

lemma vel_middle_iff (ha : Good a) (hb : skew b) (hh : IsGauge h) (v : V 4) :
    v = cartanVel a b h ↔ middle ((h * evalOne a v - b * h) *ᵥ X) = 0 := by
  rw [vertical_vel ha, ← vertical_eq hh.ortho, ← mulVec_mulVec,
    hh.middle_map (vertical_skew ha hb h v).mulVec_X_zero]
  conv_rhs => rhs; rw [← mulVec_zero (quotientMap h)]
  rw [(mulVec_injective_iff_det_ne.mpr hh.det_quotientMap).eq_iff]

lemma vel_middle (ha : Good a) (hb : skew b) (hh : IsGauge h) (v : V 4) :
    v = cartanVel a b h ↔
      factor h • middle (h *ᵥ evalOne (e a) v) = middle (b *ᵥ X) := by
  rw [vel_middle_iff ha hb hh, sub_mulVec, middle_sub, sub_eq_zero,
    ← mulVec_mulVec, ← mulVec_mulVec, ← evalOne_e, hh.map_X, mulVec_smul, middle_smul]
  constructor
  · intro e; rw [e, smul_smul, mul_inv_cancel₀ hh.factor_ne, one_smul]
  · intro e; rw [← e, smul_smul, inv_mul_cancel₀ hh.factor_ne, one_smul]

end

def adjL : Mat 6 6 →L[ℝ] Mat 6 6 :=
  LinearMap.toContinuousLinearMap ⟨⟨adj, adj_add⟩, adj_smul⟩

def clip (v : V 6) := v - v 1 • X

def clipL : V 6 →L[ℝ] V 6 :=
  LinearMap.toContinuousLinearMap ⟨⟨clip, by
    intro x y
    unfold clip
    rw [Pi.add_apply, add_smul, add_sub_add_comm]⟩, by
    intro r x
    change clip (r • x) = r • clip x
    unfold clip
    rw [Pi.smul_apply, smul_sub, smul_eq_mul, mul_smul]⟩

lemma IsGauge.clip_zero {h : Mat 6 6} (hh : IsGauge h) :
    clipL (h *ᵥ X) = 0 := by
  change clip (h *ᵥ X) = 0
  rw [clip, hh.map_X, Pi.smul_apply, X_one, smul_eq_mul, mul_one, sub_self]

variable {s : Set ℝ} {t : ℝ} {H : ℝ → Mat 6 6}

lemma clip_deriv {d : Mat 6 6} (hd : HasDerivWithinAt H d s t) :
    HasDerivWithinAt (fun z => clipL (H z *ᵥ X)) (clipL (d *ᵥ X)) s t :=
  let m : Mat 6 6 →L[ℝ] V 6 := (mulVecB (m := Fin 6) (n := Fin 6)).flip X
  (clipL.comp m).hasFDerivAt.comp_hasDerivWithinAt t hd

lemma forced_vel (ht : t ∈ s) (hs : UniqueDiffWithinAt ℝ s t)
    {a : Fiber} {b : Mat 6 6} {v : V 4}
    (ha : Good a) (hb : skew b) (hg : ∀ᶠ r in 𝓝[s] t, IsGauge (H r))
    (dH : HasDerivWithinAt H (H t * evalOne a v - b * H t) s t) :
    v = cartanVel a b (H t) := by
  rw [vel_middle_iff ha hb (hg.self_of_nhdsWithin ht)]
  have h : (fun _ => 0) =ᶠ[𝓝[s] t] (fun z => clipL (H z *ᵥ X)) :=
    hg.mono fun _ g => g.clip_zero.symm
  have d := ((clip_deriv dH).congr_of_eventuallyEq_of_mem h ht).derivWithin hs
  rw [(hasDerivWithinAt_const _ _ _).derivWithin hs] at d
  have e := sub_eq_zero.mp (show clip _ = 0 from d.symm)
  rw [e, middle_smul, middle_X, smul_zero]

lemma ortho_ode {k b : ℝ → Mat 6 6}
    (hs : IsPreconnected s)
    (hk : ∀ t ∈ s, skew (k t)) (hb : ∀ t ∈ s, skew (b t))
    (ck : ContinuousOn k s)
    (d : ∀ t ∈ s, HasDerivWithinAt H (H t * k t - b t * H t) s t)
    (ht : t ∈ s) (init : IsOrtho (H t)) :
    ∀ z ∈ s, IsOrtho (H z) := by
  intro z hz
  rw [isOrtho_iff_adj, ← sub_eq_zero]
  refine ode_zero (u := fun z => adj (H z) * H z - 1) (fun z u => u * k z - k z * u)
    hs ht (sub_eq_zero.mpr (isOrtho_iff_adj.mp init)) ?_ ?_ ?_ ?_ hz
  · intro z u v
    rw [add_mul, mul_add, add_sub_add_comm]
  · intro z r u
    rw [smul_mul_assoc, mul_smul_comm, smul_sub]
  · intro u
    exact (continuousOn_const.matrix_mul ck).sub (ck.matrix_mul continuousOn_const)
  · intro z hz
    have da : HasDerivWithinAt (fun t => adj (H t)) (adj (H z * k z - b z * H z)) s z :=
      adjL.hasFDerivAt.comp_hasDerivWithinAt _ (d z hz)
    have dm : HasDerivWithinAt (fun t => adj (H t) * H t)
        (adj (H z) * (H z * k z - b z * H z) + adj (H z * k z - b z * H z) * H z) s z :=
      ContinuousLinearMap.hasDerivWithinAt_of_bilinear
        (B := matrixMulB (m := Fin 6) (n := Fin 6) (p := Fin 6)) da (d z hz)
    rw [adj_sub, adj_mul, adj_mul, (hk z hz).adj_eq, (hb z hz).adj_eq] at dm
    convert dm.sub_const 1 using 1
    rw [sub_mul, one_mul, mul_sub, mul_one, mul_sub, sub_mul, neg_mul, neg_mul, mul_neg, neg_mul]
    simp only [mul_assoc]
    abel

lemma gauge_ode (hs : OrdConnected s)
    {a : ℝ → Fiber} {b : ℝ → Mat 6 6}
    (ca : ContinuousOn a s) (cb : ContinuousOn b s)
    (ha : ∀ t ∈ s, Good (a t)) (hb : ∀ t ∈ s, skew (b t))
    (dH : ∀ t ∈ s, HasDerivWithinAt H (cartanField (a t) (b t) (H t)).2 s t)
    (ht : t ∈ s) (init : IsGauge (H t)) :
    ∀ z ∈ s, IsGauge (H z) := by
  let v z := cartanVel (a z) (b z) (H z)
  let k z := evalOne (a z) (v z)
  let p z := verticalRate (a z) (b z) (H z) (v z)
  have cH : ContinuousOn H s := fun t h => (dH t h).continuousWithinAt
  have ck : ContinuousOn k s := by
    intro z h
    have d : ContDiffAt ℝ 0 (fun q : Fiber × Mat 6 6 × Mat 6 6 =>
        evalOne q.1 (cartanVel q.1 q.2.1 q.2.2)) (a z, b z, H z) :=
      cd_evalOne contDiffAt_fst
        (cd_cartanVel contDiffAt_fst (ha z h).det_coframe contDiffAt_snd.fst contDiffAt_snd.snd)
    exact d.continuousAt.comp_continuousWithinAt (f := fun z => (a z, b z, H z))
      ((ca z h).prodMk ((cb z h).prodMk (cH z h)))
  have o := ortho_ode hs.isPreconnected (fun t h => skew_evalOne _ (ha t h).sk _) hb ck
    dH ht init.ortho
  let q z := (p z *ᵥ X) 1
  have cp : ContinuousOn p s :=
    ck.sub (((adjL.continuous.comp_continuousOn cH).matrix_mul cb).matrix_mul cH)
  have cq : ContinuousOn q s :=
    continuousOn_pi.mp (cp.matrix_mulVec continuousOn_const) 1
  intro z hz
  refine ⟨o z hz, (H z *ᵥ X) 1, sub_eq_zero.mp ?_⟩
  refine ode_zero (u := fun z => clipL (H z *ᵥ X)) (fun z u => q z • u)
    hs.isPreconnected ht init.clip_zero (fun _ => smul_add _)
    (fun _ _ _ => smul_comm ..) (fun _ => cq.smul continuousOn_const) ?_ hz
  intro t h
  have e : p t *ᵥ X = q t • X :=
    eq_smul_X (vertical_skew (ha t h) (hb t h) _ _).mulVec_X_zero
      ((vertical_vel (ha t h) _ _ _).mp rfl)
  have d : HasDerivWithinAt H (H t * p t) s t := by
    rw [show H t * p t = _ from vertical_eq (o t h) _ _ _]
    exact dH t h
  have dc := clip_deriv d
  rw [← mulVec_mulVec, e, mulVec_smul, map_smul] at dc
  exact dc

/-! ## Assembly -/

theorem geometry [CurvatureAPI] [BianchiAPI] : GeometryAPI where
  D_e := Regular.diffE_eq
  D_e_of_K := Regular.diffE_of_K
  sch_antisym := Regular.sch_anti
  D_Y := Regular.D_Y_eq
  wCurv_eq := Regular.wCurv_form
  hessian_omegaOf ha hi hp hk := ha.hessian_eq hk (hi.of_le (by decide)) hp
  normal_to_curvature := Regular.curvature_nf
  regular_build := Framed.build_reg
  cd_buildI := Framed.buildI_reg
  regular_canon := Framed.canon_reg
  cd_canonI := Framed.canonI_reg
  canon_congr hg hm := build_congr hg hm (Coord.schouten_congr hg)
  canonI_congr hg hm hu := buildI_congr hg hm.eq_of_nhds (Coord.schouten_congr hg) hu
  normal_canon := Framed.canon_normal
  normal_unique := Regular.normal_unique'
  vac_canon := Framed.canon_vac
  ricci_phys := ricci_vac
  vac_of_mem_closure := vac_closed
  vac_boundary := vac_edge
  curvature_canon := Framed.canon_curvature
  apex_F := apex_zero
  generator_F := generator_zero

theorem gauge [CurvatureAPI] [BianchiAPI] : GaugeAPI where
  F_pullback := pullback_F
  F_changeGauge := changeGauge_F
  normal_pullback := pullback_normal
  normal_changeGauge := Regular.changeGauge_normal
  canon_pullback := coordinate_canon
  canonI_pullback := coordinate_canonI
  canon_const hg hh h₀ := by rw [rotate_canon hg hh h₀, changeGauge_const]
  canonI_const hg hu hh := rotate_canonI hg hu hh
  lift_normal := lift_agree
  lift_unique := lift_of_gauge
  lift_vac := lift_closed
  isGauge_of_ode hs _ _ _ ca cb ha hb d _ ht init := gauge_ode hs ca cb ha hb d ht init
  cartanVel_iff := vel_middle
  eq_cartanVel ht hs _ _ _ _ ha hb hg d := forced_vel ht hs ha hb hg d

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Cartan.geometry SmoothBranching.Cartan.gauge

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cartan
