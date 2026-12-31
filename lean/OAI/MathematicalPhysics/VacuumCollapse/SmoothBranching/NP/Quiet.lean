module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP.Reference
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cartan.GeometryAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP.ROrder
import Mathlib.Data.Set.Finite.List

/-!
# The reference marking at all scales

On the clock collar we have uniform jets for marked time and weight measured
in scale units. The corresponding estimate for the round frame is less
immediate: we use the intrinsic rows and a uniformly normalized seed for
the transverse null.

These bounds, together with fourth order comparison to the flat connection
on vertex scales, give the needed decay at the early end.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP.Quiet

open scoped VacuumCollapse.Extensions.Matrix

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false
sb_fix_matrix

noncomputable section
open SmoothBranching.Extensions

open Cartan _root_.Filter _root_.Set News G Clock Ultra Vertex
open scoped Topology _root_.ContDiff _root_.Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

variable {r : Rig} {P : V 4 → Mat 6 6} (q : Quiet r P)

/-! ## From the clock collar to the marked cylinder -/

abbrev angle (c : V 4) := dir (sp c)
abbrev pairTime (c : V 4) : Point := (tick (c 0), angle c)

def s (P : V 4 → Mat 6 6) (c) := U P (pairTime c)
def w (P : V 4 → Mat 6 6) (c) := W P (pairTime c)

def point (P : V 4 → Mat 6 6) (c) := tx (s P c) (angle c)

/-- The same retraction without projecting the output angle back to the
sphere. This is also useful off the cylinder, since news is estimated
in an ambient extension. -/
def raw (P : V 4 → Mat 6 6) (c) := tx (s P c) (sp c)

section

variable {c : V 4}

lemma pairTime_z (c) : put (pairTime c) = cz (toCyl c) := by
  unfold cz toCyl
  rw [sp_tx]
  rfl

lemma point_mem (h : sp c ≠ 0) : point P c ∈ cyl := by
  rw [point, mem_cyl, sp_tx]
  exact rad_dir h

lemma raw_cyl (c) : toCyl (raw P c) = point P c := by
  rw [toCyl, raw, Function.comp_apply, sp_tx]; rfl

lemma cd_angle (h : sp c ≠ 0) : ContDiffAt ℝ ∞ angle c :=
  (contDiffAt_dir h).comp c contDiff_sp.contDiffAt

lemma cd_pairTime (h : sp c ≠ 0) : ContDiffAt ℝ ∞ pairTime c :=
  ((cd_tick.comp (contDiff_apply ℝ ℝ (0 : Fin 4))).contDiffAt).prodMk (cd_angle h)

lemma tick_mem (t) : tick t ∈ Ioo 0 topTime := ⟨tick_pos _, tick_lt _⟩

include q

lemma cd_s (h : sp c ≠ 0) : ContDiffAt ℝ ∞ (s P) c :=
  (q.dev.cd_U (tick_mem (c 0)) (rad_dir h)).comp c (cd_pairTime h)

lemma cd_w (h : sp c ≠ 0) : ContDiffAt ℝ ∞ (w P) c :=
  (q.dev.cd_W (tick_mem (c 0)) (rad_dir h)).comp c (cd_pairTime h)

lemma cd_point (h : sp c ≠ 0) : ContDiffAt ℝ ∞ (point P) c :=
  (q.cd_s h).tx (cd_angle h)

lemma point_map (h : sp c ≠ 0) : param P (point P c) = cz (toCyl c) :=
  (q.dev.param_left (tick_mem (c 0)) (rad_dir h)).trans (pairTime_z c)

lemma point_weight (h : sp c ≠ 0) : Vertex.weight P (point P c) = w P c := by
  rw [Vertex.weight, q.point_map h, ← pairTime_z]
  rfl

lemma point_left {p} (hp : p ∈ cyl) : point P (zc (param P p)) = p := by
  have z := q.dev.param_along q.len hp
  have t := slab_of_scri z.mem z.ne
  have c := (zc_mem_cyl t).mpr z.mem
  apply (q.dev.parametrizes q.len).bij.2.1 (point_mem (cyl_sp_ne c)) hp
  rw [q.point_map (cyl_sp_ne c), toCyl_eq c, cz_zc t]

lemma w_pos (h : sp c ≠ 0) : 0 < w P c := by
  have e := Face.along (tick_mem (c 0)) (rad_dir h)
  exact q.dev.markWeight_pos e.mem e.ne

/-- Clock speed of marked time is read off by differentiating position on
a ray and testing with the dual of a time covector. This avoids needing
a delicate derivative asymptotic just for the speed lower bound. -/
lemma speed (h : sp c ≠ 0) :
    pd 0 (s P) c * pace r (toCyl c) = w P c := by
  let k := toCyl c
  have hk : k ∈ cyl := toCyl_mem h
  have dc := cd_cz.differentiable (n := ∞) (by simp) k
  have ht : Developed.Tangent (cz k) (pd 0 cz k) 0 := by
    have d := dc.hasFDerivAt.comp_hasDerivAt_of_eq (k 0) (hasDerivAt_tx_left' ..) (tx_sp k).symm
    refine ⟨_, _, _, ?_, d, hasDerivAt_const _ (sp k), .of_forall fun t => ?_⟩
    · simp only [Function.comp_apply, tx_sp]
    · simp only [Function.comp_apply, cz, sp_tx]; exact Face.along (tick_mem _) hk
  obtain ⟨m, n⟩ := ht.face
  rw [show s P = markTime P ∘ (cz ∘ toCyl) from
    funext fun c => congrArg (markTime P) (pairTime_z c)]
  rw [pd_comp _ (dc.comp c (df_toCyl h)),
    pd_comp dc (df_toCyl h), pd0_toCyl h, ← pd, w, W, pairTime_z]
  swap
  · exact (q.dev.cd_markTime m n).differentiableAt (by simp)
  let g := metric (r.A0 (cz k))
  let v := g⁻¹ *ᵥ Pi.single 0 1
  have hd : g.det ≠ 0 := (q.dev.good m).det
  have slot (w) : bil g w v = w 0 := by
    rw [bil, show v = _ from rfl, Matrix.mulVec_mulVec, mat_mul_inv hd, Matrix.one_mulVec,
      dotProduct_single_one]
  rw [pace, ← mul_div_assoc, div_eq_iff (mesh_pos _).ne']
  have e := q.dev.gradient ht v
  have pc : pd 0 cz k 0 = mesh (k 0) := by
    rw [CollarCalc.pd_cz, Pi.smul_apply, smul_eq_mul, cz_time, div_mul_cancel₀ _ (tick_pos _).ne']
  rw [← Face.raise hd _ _ v, bil_comm (q.dev.sliced m).isSymm v, slot, slot, pc] at e
  exact e.symm

lemma pd_ne (h : sp c ≠ 0) : pd 0 (s P) c ≠ 0 :=
  left_ne_zero_of_mul (by rw [q.speed h]; exact (q.w_pos h).ne')

end

/-! ## Estimates for s and w -/

structure Probe (r : Rig) (P : V 4 → Mat 6 6) (d : Hy ℝ) (c : Hy (V 4)) : Prop where
  q : Quiet r P
  pos : Ev (0 < d)
  scale : d ≐ mesh (c 0)
  tube : ∃ κ, Band r κ ∧ Ev (c ∈ tube κ)

namespace Probe

variable {d : Hy ℝ} {c : Hy (V 4)} (h : Probe r P d c)
include h

lemma nz : Ev (d ≠ 0) := h.pos.mono fun e => e.ne'

lemma bound : d ≲ 1 := h.scale.1.trans (mesh_bound _)

lemma angle_ne : Ev (sp c ≠ 0) := by
  obtain ⟨_, b, e⟩ := h.tube
  exact e.mono fun e => tube_sp_ne b.lt_one e

lemma nbd : Ev (∀ᶠ x in 𝓝 c, sp x ≠ 0) :=
  h.angle_ne.mono fun e => continuous_sp.continuousAt.eventually_ne e

lemma shadow : ∃ x, x ≠ 0 ∧ Near (𝓝 x) (sp c) := by
  obtain ⟨_, b, e⟩ := h.tube
  obtain ⟨x, -, n⟩ := tube_shadow b.lt_one e
  exact ⟨x, n⟩

lemma sp_jets : AllJetAt .base 1 sp c := by
  obtain ⟨_, b, e⟩ := h.tube
  exact jets_sp b.lt_one e

end Probe

/-- Joint notation for unit-scale jets and the scalar (or vector) shadow. -/
structure Sees {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c : Hy (V 4)) (f : Hy (V 4 → E)) (a : E) : Prop where
  jets : AllJetAt .base 1 f c
  near : Near (𝓝 a) (f c)

section
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {c : Hy (V 4)} {f g : Hy (V 4 → E)} {a : E}

lemma Sees.congr (h : Sees c f a) (e : Ev (g =ᶠ[𝓝 c] f)) : Sees c g a :=
  ⟨h.jets.congr e, h.near.congr (e.mono fun e => e.eq_of_nhds.symm)⟩

lemma Sees.const {x : Hy E} (h : Near (𝓝 a) x) : Sees c (fun _ => x) a :=
  ⟨.const (Budget.bound_base.mpr h.boundOne_norm), h⟩

lemma Sees.map {u : E → F} (h : Sees c f a) (d : ContDiffAt ℝ ∞ u a) :
    Sees c (fun y => u (f y)) (u a) :=
  ⟨h.jets.comp_left (.of_near d h.near), h.near.map_nhds d.continuousAt⟩

lemma Sees.prod {u : Hy (V 4 → F)} {b : F} (h : Sees c f a) (g : Sees c u b) :
    Sees c (fun y => (f y, u y)) (a, b) :=
  ⟨h.jets.prodMk g.jets, h.near.prodMk g.near⟩
end

variable {d : Hy ℝ} {c : Hy (V 4)}

section
variable {f g : Hy (V 4 → ℝ)} {a b : ℝ}

lemma Sees.mul (h : Sees c f a) (k : Sees c g b) : Sees c (fun y => f y * g y) (a * b) :=
  (h.prod k).map (contDiffAt_fst.mul contDiffAt_snd)

lemma Sees.add (h : Sees c f a) (k : Sees c g b) : Sees c (fun y => f y + g y) (a + b) :=
  (h.prod k).map (contDiffAt_fst.add contDiffAt_snd)

lemma Sees.div (h : Sees c f a) (k : Sees c g b) (n : b ≠ 0) :
    Sees c (fun y => f y / g y) (a / b) :=
  (h.prod k).map (contDiffAt_fst.div contDiffAt_snd n)

end

lemma measured {f : ℝ → ℝ} (hd : Ev (0 < d)) (p : ∀ t, 0 < f t) (hf : f (c 0) ≐ d)
    (j : AllJetAt .base 1 (fun t => f t / f (c 0)) (c 0)) :
    ∃ a, 0 < a ∧ Sees c (fun y => f (y 0) / d) a := by
  obtain ⟨a, pa, h⟩ := (hf.divOne (hd.mono fun h => h.ne')).shadowOne_pos
    (hd.mono fun h => div_pos (p _) h)
  refine ⟨a, pa, ?_, h⟩
  have k := j.comp_centered (f := fun x : V 4 => x 0) ((jets_delta c).apply 0)
  simpa only [one_mul, ← mul_div_assoc, div_mul_cancel₀ _ (p _).ne'] using k.mul (Sees.const h).jets

namespace Probe
variable (h : Probe r P d c)
include h

lemma direction : ∃ n ∈ sky, Sees c angle n := by
  obtain ⟨x, b, e⟩ := h.shadow
  have j : Sees c sp x := ⟨h.sp_jets, e⟩
  exact ⟨_, rad_dir b, j.map (contDiffAt_dir b)⟩

lemma early (t : Near atBot (c 0)) :
    (∃ a, 0 < a ∧ Sees c (fun y => d * s P y) a) ∧
    (∃ a, 0 < a ∧ Sees c (fun y => d * w P y) a) := by
  obtain ⟨n, -, hn⟩ := h.direction
  obtain ⟨t', ht, T⟩ :=
    measured h.pos tick_pos ((tick_mesh t).trans h.scale.symm) (jets_tick_ratio _)
  have D : Near (𝓝 0) d := near_zero_iff.mpr (h.scale.1.trans_strict (mesh_early t))
  have see : Sees c pairTime (0, n) := by
    have u := T.mul (Sees.const D)
    rw [mul_zero] at u
    exact (u.prod hn).congr (h.nz.mono fun e => .of_forall fun y => by
      simp only [pairTime, div_mul_cancel₀ _ e])
  obtain ⟨u, v, cu, cv, pu, pv, e⟩ := h.q.dev.early n
  refine ⟨⟨_, div_pos pu ht, ((see.map cu).div T ht.ne').congr ?_⟩,
     _, div_pos pv ht, ((see.map cv).div T ht.ne').congr ?_⟩
  all_goals
    filter_upwards [see.near.ev e.eventually_nhds, h.angle_ne] with i e n
    filter_upwards [(cd_pairTime n).continuousAt.eventually e] with y ey
  · rw [s, ey.1, mul_div_left_comm, div_div_eq_mul_div, mul_div_assoc]
  · rw [w, ey.2, mul_div_left_comm, div_div_eq_mul_div, mul_div_assoc]

lemma late (t : Near atTop (c 0)) :
    (∃ a, a < 0 ∧ Sees c (fun y => d * s P y) a) ∧
    (∃ a, 0 < a ∧ Sees c (fun y => d * w P y) a) := by
  have hd := h.scale.1.trans_strict (mesh_late t)
  have D := near_zero_iff.mpr hd
  obtain ⟨t', ht, T⟩ := measured h.pos (fun y => sub_pos.mpr (tick_lt y))
    ((tail_mesh t).trans h.scale.symm) (jets_tail_ratio _)
  let R : Hy (V 4 → ℝ) := fun y => (topTime - tick (y 0)) / d / 1.4
  have RR : Sees c R (t' / 1.4) := T.div (Sees.const (Near.const _)) (by norm_num)
  have rp : 0 < t' / 1.4 := by positivity
  have hz : Near (𝓝[>] 0) (d * R c) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa only [zero_mul] using! D.mul RR.near
    · exact (h.pos.and (RR.near.ev (lt_mem_nhds rp))).mono fun e => mul_pos e.1 e.2
  have sta := h.q.good.stationary
  obtain ⟨j, o, -⟩ := sta.2 d (R c) h.pos hd (RR.near.ev (lt_mem_nhds rp)) (RR.near.orderOne rp.ne')
  obtain ⟨m, hm, nm⟩ := o.shadowOne
  have H : Sees c (fun y => d * r.h (d * R y)) m := ⟨RR.jets.comp_left j, nm⟩
  have hm' : m < 0 := by
    have hn := hz.map (Developed.limit_h sta)
    exact lt_of_le_of_ne (nm.le (Near.const 0) ((h.pos.and (hn.ev (eventually_le_atBot 0))).mono
      fun e => mul_nonpos_of_nonneg_of_nonpos e.1.le e.2)) hm
  obtain ⟨a, pa, k, l, kl⟩ := h.q.dev.late h.q.good.sky sta
  obtain ⟨n, en, see⟩ := h.direction
  obtain ⟨kp, ck, cl, -⟩ := kl n en
  have K := see.map ck
  have v := (K.mul H).add ((Sees.const D).mul (see.map cl))
  rw [zero_mul, add_zero] at v
  refine ⟨⟨_, mul_neg_of_pos_of_neg kp hm', v.congr ?_⟩,
    _, div_pos kp rp, (K.div RR rp.ne').congr ?_⟩
  all_goals
    filter_upwards [hz.ev (Ioo_mem_nhdsGT pa), h.nz, h.nbd] with i hz ne nbd
    have co : ContinuousAt (fun y => d * R y) c :=
      continuousAt_const.mul ((continuousAt_const.sub
        ((cd_tick (m := ∞)).continuous.continuousAt.comp
          (continuous_apply 0).continuousAt)).div_const _ |>.div_const _)
    filter_upwards [co (isOpen_Ioo.mem_nhds hz), nbd] with y hy ny
    obtain ⟨hw, hu⟩ := (kl (angle y) (rad_dir ny)).2.2.2 (d * R y) hy
    rw [show Developed.tEnd (d * R y) = tick (y 0) by
      unfold Developed.tEnd R; field_simp; ring] at hw hu
  · rw [s, pairTime, hu, mul_add, mul_left_comm d]
  · rw [w, pairTime, hw, mul_comm d, div_mul_eq_mul_div, mul_comm _ d, mul_div_mul_left _ _ ne]

lemma finite {a} (t : Near (𝓝 a) (c 0)) :
    d ≐ 1 ∧ ∃ y, sp y ≠ 0 ∧ Near (𝓝 y) c := by
  obtain ⟨x, b, e⟩ := h.shadow
  refine ⟨h.scale.trans (mesh_finite t), tx a x, by rwa [sp_tx], ?_⟩
  simpa only [tx_sp] using (t.prodMk e).map_nhds (continuousAt_fst.tx continuousAt_snd)

lemma unit : (∃ a, Sees c (fun y => d * s P y) a ∧ (d ≐ 1 ∨ a ≠ 0)) ∧
    ∃ a, 0 < a ∧ Sees c (fun y => d * w P y) a := by
  rcases time_cases (c 0) with e|e|⟨_, e⟩
  · obtain ⟨⟨_, ha, b⟩, v⟩ := h.early e
    exact ⟨⟨_, b, .inr ha.ne'⟩, v⟩
  · obtain ⟨⟨_, ha, b⟩, v⟩ := h.late e
    exact ⟨⟨_, b, .inr ha.ne⟩, v⟩
  obtain ⟨hd, y, n, b⟩ := h.finite e
  obtain ⟨_, p, D⟩ := hd.shadowOne_pos h.pos
  have j : Sees c id y := ⟨.of_near contDiffAt_id b, b⟩
  exact ⟨⟨_, (Sees.const D).mul (j.map (h.q.cd_s n)), .inl hd⟩,
    _, mul_pos p (h.q.w_pos n), (Sees.const D).mul (j.map (h.q.cd_w n))⟩

lemma s_jets : AllJetAt .base 1 (fun y => d * s P y) c := h.unit.1.choose_spec.1.jets

lemma w_jets : AllJetAt .base 1 (fun y => d * w P y) c := h.unit.2.choose_spec.2.jets

lemma w_order : d * w P c ≐ 1 := by
  obtain ⟨_, p, n⟩ := h.unit.2; exact n.near.orderOne p.ne'

lemma s_order : d * (1 + |s P c|) ≐ 1 := by
  obtain ⟨a, n, p⟩ := h.unit.1
  obtain ⟨b, u⟩ := h.bound.shadowOne
  have hb := (Near.const 0).le u (h.pos.mono fun e => e.le)
  have v : Near (𝓝 (b + |a|)) (d * (1 + |s P c|)) := by
    refine (u.add (n.near.map_nhds continuousAt_id.abs)).congr ?_
    filter_upwards [h.pos] with i e
    simp [abs_mul, abs_of_pos e, mul_add]
  apply v.orderOne
  rcases p with p|p
  · exact (add_pos_of_pos_of_nonneg (lt_of_le_of_ne hb (u.orderOne_iff.mp p).symm)
      (abs_nonneg _)).ne'
  · exact (add_pos_of_nonneg_of_pos hb (abs_pos.mpr p)).ne'

lemma early_sign (t : Near atBot (c 0)) : Ev (0 < s P c) := by
  obtain ⟨_, p, n⟩ := (h.early t).1
  exact (h.pos.and (n.near.ev (lt_mem_nhds p))).mono fun e => pos_of_mul_pos_right e.2 e.1.le

lemma pd_order : pd 0 (fun y => d * s P y) c ≐ 1 := by
  obtain ⟨_, b, _⟩ := h.tube
  have m := h.angle_ne.mono fun e => toCyl_mem e
  have k := (b.pace_jets _ m).2
  have z := m.mono fun e => b.pace_ne _ e
  refine SameOrder.trans (.of_ev_eq ?_) ((h.w_order.trans k.symm).divOne z)
  filter_upwards [z, h.angle_ne] with i z n
  rw [eq_div_iff z, pd_const_mul, mul_assoc, h.q.speed n]

end Probe

/-! ## Tangential differentiation in the pulled-back estimates -/

def rate (d : ℝ) (i : Fin 4) := if i = 0 then d⁻¹ else (1 : ℝ)

/-- Pull a coordinate direction back by `raw`. The marked time direction
is pulled back with factor `1/d`. Thus if `f ∘ raw` has jets under control,
we can also control marked derivatives of `f` on exactly the right scale.
Multiplying by spatial radius also gives lifts of `da` for `point`. -/
def lift (P : V 4 → Mat 6 6) (d : ℝ) (i : Fin 4) (y : V 4) :=
  let t x := d * s P x
  (Pi.single i 1 : V 4) + (((Pi.single i 1 : V 4) 0 - pd i t y) / pd 0 t y) • (Pi.single 0 1 : V 4)

def horiz (P : V 4 → Mat 6 6) (d : ℝ) (i : Fin 3) (y : V 4) :=
  rad (sp y) • lift P d i.succ y

lemma pd_succ {p : V 4} (hp : sp p ≠ 0) (i : Fin 3) :
    rad (sp p) • pd i.succ toCyl p = ea i (toCyl p) := by
  have hd := differentiableAt_dir hp
  unfold toCyl
  rw [pd_tx (differentiableAt_apply 0 p) (hd.comp p (differentiable_sp p)), pd_proj,
    ite_eq_right (Fin.succ_ne_zero i).symm, pd_comp hd (differentiable_sp p), pd_sp,
    sp_single_succ, fderiv_dir hp, ← tx_smul, mul_zero, smul_inv_smul₀ (rad_pos_iff.mpr hp).ne',
    dotProduct_single_one, ea]
  congr 1
  funext j
  rw [Pi.sub_apply, Pi.single_apply, Pi.smul_apply, smul_eq_mul, q_apply, mul_comm]
  rw [sp_tx]; rfl

section
variable {a : ℝ} {y : V 4}
include q

lemma df_raw (n : sp y ≠ 0) : DifferentiableAt ℝ (raw P) y :=
  (((q.cd_s n).tx contDiff_sp.contDiffAt).differentiableAt (by simp))

lemma map_lift (ha : a ≠ 0) (n : sp y ≠ 0) (i) :
    fderiv ℝ (raw P) y (lift P a i y) = rate a i • (Pi.single i 1 : V 4) := by
  have ds := (q.cd_s n).differentiableAt (by simp)
  simp only [lift, pd_const_mul]
  unfold raw
  rw [map_add, map_smul, ← pd, ← pd, pd_tx ds (differentiable_sp y), pd_tx ds (differentiable_sp y),
    pd0_sp, pd_sp, ← tx_smul, ← tx_add, smul_zero, add_zero]
  conv_rhs => rw [← tx_sp (Pi.single i _), ← tx_smul]
  have h := q.pd_ne n
  by_cases e : i = 0
  · subst i
    rw [sp_single_zero, smul_zero, rate, ite_eq_left rfl]
    congr 1
    field_simp; ring
  · rw [rate, ite_eq_right e, Pi.single_eq_of_ne (Ne.symm e), one_smul]
    congr 1
    field_simp; ring

lemma map_horiz (ha : a ≠ 0) (n : sp y ≠ 0) (i) :
    fderiv ℝ (point P) y (horiz P a i y) = ea i (point P y) := by
  have v : sp (raw P y) = sp y := sp_tx ..
  have n' : sp (raw P y) ≠ 0 := v.symm ▸ n
  rw [show point P = toCyl ∘ raw P from (funext raw_cyl).symm,
    fderiv_comp y (df_toCyl n') (q.df_raw n),
    ContinuousLinearMap.comp_apply, horiz, map_smul, q.map_lift ha n,
    rate, ite_eq_right (Fin.succ_ne_zero i), one_smul, map_smul, ← pd, ← v, pd_succ n']
  rfl
end

/-! ## Frame estimates -/

-- A few jet wrappers for the unit budget.

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

variable {f : Hy (V 4 → ℝ)} {g : Hy (V 4 → E)} {R : Hy ℝ}

abbrev Jet (c : Hy (V 4)) (g : Hy (V 4 → E)) := AllJetAt .base 1 g c

lemma inv_jet (j : Jet c f) (v : f c ≐ 1) : Jet c (fun y => (f y)⁻¹) := by
  obtain ⟨_, n, h⟩ := v.shadowOne
  exact j.comp_left (.of_near (contDiffAt_id.inv n) h)

lemma smul_jet (j : Jet c f) (k : Jet c g) : Jet c (fun y => f y • g y) := by
  simpa only [one_mul, Jet] using j.smul k

lemma fixed (x : E) : Jet c (fun _ => x) := .const (Budget.bound_base.mpr (.const _))

lemma act (j : AllJetAt .base R g c) {X : Hy (V 4 → V 4)} (k : Jet c X) :
    AllJetAt .base R (fun y => fderiv ℝ g y (X y)) c := by
  simpa only [mul_one] using j.fderiv.clm_apply k

namespace Probe
variable (h : Probe r P d c)
include h

lemma lift_jet (i) : Jet c (lift P d i) := by
  unfold lift
  simp only [div_eq_mul_inv]
  exact (fixed _).add (smul_jet (smul_jet ((fixed _).sub (h.s_jets.pd i))
    (inv_jet (h.s_jets.pd 0) h.pd_order)) (fixed _))

lemma horiz_jet (i) : Jet c (horiz P d i) := by
  obtain ⟨_, n, v⟩ := h.shadow
  exact smul_jet (h.sp_jets.comp_left (.of_near (contDiffAt_rad n) v)) (h.lift_jet i.succ)
end Probe

lemma eval_jet {u : Hy Conn} {v : Hy (V 4 → V 4)}
    (j : AllJetAt .base R u c) (k : Jet c v) :
    AllJetAt .base R (fun y => evalOne (u y) (v y)) c := by
  unfold evalOne
  apply AllJetAt.sum
  intro i _
  simpa only [one_mul] using (k.apply i).smul (j.apply i)

lemma mv_jet {u : Hy (V 4 → Mat 6 6)} {v : Hy (V 4 → V 6)}
    (j : AllJetAt .base R u c) (k : Jet c v) :
    AllJetAt .base R (fun y => u y *ᵥ v y) c := by
  have h := j.bilinear mulVecB k
  simp only [mul_one] at h
  exact h

lemma pair_jet {u v : Hy (V 4 → V 6)} (j : Jet c u) (k : AllJetAt .base R v c) :
    AllJetAt .base R (fun y => pair (u y) (v y)) c := by
  have l : AllJetAt .base R (fun y => tau *ᵥ v y) c := k.map (mulVecB tau)
  unfold pair bil dotProduct
  apply AllJetAt.sum
  intro i _
  simpa only [one_mul] using (j.apply i).mul (l.apply i)

/-- angular component of a connection in boosted frame. -/
def letter (P : V 4 → Mat 6 6) (a : ℝ) (A : Conn) (i) (y) :=
  boostAdj a (alongE A (param P) (point P y) i)

include q in
lemma letter_eq {a : ℝ} {y : V 4} {f x : V 4 → V 4} (ha : a ≠ 0) (n : sp y ≠ 0)
    (e : param P ∘ point P =ᶠ[𝓝 y] f ∘ (a • x))
    (df : DifferentiableAt ℝ f (a • x y)) (dx : DifferentiableAt ℝ x y)
    (A : Conn) (i) :
    letter P a A i y = evalOne (boostA a (pullback A f (a • x y)))
      (fderiv ℝ x y (horiz P a i y)) := by
  have du := (q.dev.cd_param q.len (point_mem (P := P) n)).differentiableAt (by simp)
  have dp := (q.cd_point n).differentiableAt (by simp)
  have ds : DifferentiableAt ℝ (a • x) y := dx.const_smul a
  have ez : param P (point P y) = f (a • x y) := e.eq_of_nhds
  rw [letter, alongE, ez, da, ← q.map_horiz ha n,
    ← ContinuousLinearMap.comp_apply, ← fderiv_comp y du dp, e.fderiv_eq,
    fderiv_comp y df ds, fderiv_const_smul_field, ContinuousLinearMap.comp_apply]
  simp only [Pi.smul_apply, smul_apply]
  rw [← jacmat_mulVec, ← evalOne_pullback]
  unfold evalOne
  let L : Mat 6 6→ₗ[ℝ]Mat 6 6 := (lin_boostAdj a).mk' _
  change L (_) = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, Pi.smul_apply, smul_eq_mul, mul_comm a, mul_smul]
  rfl

namespace Probe
variable (h : Probe r P d c)
include h

lemma sample : ∃ a f, ∃ x : Hy (V 4 → V 4),
    Sample r a d f (x c) ∧ Jet c x ∧
    Ev (ContDiffAt ℝ ∞ x c ∧ param P ∘ point P =ᶠ[𝓝 c] f ∘ (d • x)) := by
  obtain ⟨_, b, hb⟩ := h.tube
  have m := h.angle_ne.mono fun e => cyl_subset_tube b.pos.le (toCyl_mem e)
  obtain ⟨a, k⟩ := exists_fits (toCyl c 0)
  obtain ⟨f, x, s, j, e⟩ := b.sample _ m a k d h.pos h.scale
  refine ⟨a, f, x ∘ toCyl, s, j.comp_centered (jets_toCyl b.lt_one hb), ?_⟩
  filter_upwards [e, h.angle_ne, h.nbd] with i e n u
  have cd := cd_toCyl (m := ∞) n
  refine ⟨e.1.comp c cd, ?_⟩
  filter_upwards [cd.continuousAt.eventually e.2, u] with y ey n
  exact (h.q.point_map n).trans ey.symm

lemma letter_est {A : Conn}
    (j : ∀ {a f} {v : Hy (V 4)}, Sample r a d f v →
      Ev (param P (point P c) = f (d • v)) →
      AllJetAt .base R (fun y => boostA d (pullback A f (d • y))) v)
    (i) : AllJetAt .base R (letter P d A i) c := by
  obtain ⟨_, _, _, s, k, e⟩ := h.sample
  refine (eval_jet (k.comp_left (j s
    (e.mono fun e => e.2.eq_of_nhds))) (act k (h.horiz_jet i))).congr ?_
  filter_upwards [s.local_chart h.q.good, e, h.nbd, h.nz] with i chart e n ne
  have cx := (e.1.of_le (show (1 : ℕ∞ω) ≤ ∞ from by simp)).eventually (by simp)
  filter_upwards [(e.1.continuousAt.const_smul d).eventually chart,
    cx, e.2.eventually_nhds, n] with y f dx eq n
  exact h.q.letter_eq ne n eq (f.1.differentiableAt (by simp)) (dx.differentiableAt (by simp)) ..

end Probe

attribute [local instance] Scale.samples

def boosted (P : V 4 → Mat 6 6) (a : ℝ) (Y : V 4 → V 6) (y) := boost a *ᵥ Y (point P y)

namespace Probe
variable (h : Probe r P d c)
include h

/-- Angular covariant differentiation preserves bounds: the ordinary
part can be taken on the clock tube using `horiz`; for the connection part
we test in a spacetime sample chart. -/
lemma angular_row (Y : V 4 → V 6) (j : Jet c (boosted P d Y))
    (cd : ∀ p ∈ cyl, ContDiffAt ℝ ∞ Y p) (i) :
    Jet c (boosted P d (fun p => da i Y p + alongE r.A0 (param P) p i *ᵥ Y p)) := by
  have k := h.letter_est (A := r.A0) (fun s _ => (SampleAPI.bounds h.q.good s).1) i
  refine ((act j (h.horiz_jet i)).add (mv_jet k j)).congr ?_
  filter_upwards [h.nz, h.nbd] with a ne n
  filter_upwards [n] with y n
  have dp := (h.q.cd_point n).differentiableAt (by simp)
  have dy := (cd _ (point_mem (P := P) n)).differentiableAt (by simp)
  change _ = fderiv ℝ ((mulVecB (boost d)) ∘ (Y ∘ point P)) y _ + letter P d r.A0 i y *ᵥ
    (boost d *ᵥ Y (point P y))
  rw [letter, boostAdj_mulVec ne, fderiv_comp _ (mulVecB (boost d)).differentiableAt (dy.comp y dp),
    ContinuousLinearMap.fderiv, fderiv_comp y dy dp, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, h.q.map_horiz ne n, boosted, Matrix.mulVec_add]
  rfl

end Probe

variable [GeometryAPI] [GAPI]

include q in
lemma traced : Traced r.A0 r.I0 P (param P)
    (Vertex.weight P) (transverse r.A0 P) (frame r.A0 P) (shear r.A0 P) :=
  q.dev.traced q.len

namespace Probe
variable (h : Probe r P d c)
include h

lemma ξ_jet : Jet c (boosted P d (frame r.A0 P).ξ) := by
  refine (smul_jet h.w_jets (fixed X)).congr ?_
  filter_upwards [h.nbd] with _ k
  filter_upwards [k] with y n
  rw [boosted, (h.q.traced.config (point_mem n)).adapted.ξ, h.q.point_weight n,
    Matrix.mulVec_smul, boost_X, smul_smul, mul_comm]

lemma E_jet (i) : Jet c (boosted P d ((frame r.A0 P).E i)) := by
  refine (h.angular_row _ h.ξ_jet (fun _ hp => (h.q.traced.config hp).smooth.cdξ) i).congr ?_
  filter_upwards [h.nbd] with _ k
  filter_upwards [k] with y n
  rw [boosted, boosted, (h.q.traced.config (point_mem n)).rows.eξ]

lemma Y_jet : Jet c (boosted P d (frame r.A0 P).Y) := by
  have k i := h.angular_row _ (h.E_jet i)
    (fun _ hp => (h.q.traced.config hp).smooth.cdE i) i
  refine (smul_jet (fixed (-(2⁻¹ : ℝ)))
    (h.ξ_jet.add (AllJetAt.sum (s := Finset.univ) (fun i _ => k i)))).congr ?_
  filter_upwards [h.nbd] with _ j
  filter_upwards [j] with y n
  have b := h.q.traced.config (point_mem (P := P) n)
  rw [boosted, FrameRows.Y_trace b.basis b.rows]
  · rw [Matrix.mulVec_smul, Matrix.mulVec_add, Matrix.mulVec_sum]; rfl
  · filter_upwards [self_mem_nhdsWithin] with p hp
    exact h.q.traced.angular_σ p hp

lemma L_jet : Jet c (fun y => boostI d ((frame r.A0 P).L (point P y))) := by
  obtain ⟨_, _, _, s, j, e⟩ := h.sample
  refine (j.comp_left (SampleAPI.bounds h.q.good s).2.1).congr ?_
  filter_upwards [h.nbd, e] with _ n e
  filter_upwards [n, e.2] with y n e
  rw [h.q.traced.L (point_mem n)]
  rw [Function.comp_apply] at e
  rw [e]
  rfl
end Probe

section
omit [GAPI] [GeometryAPI]

lemma rescale_basis {J : SkyFrame} {p a} (b : BasisAt J p) (ne : a ≠ (0 : ℝ)) :
    BasisAt { J with L := fun p => a⁻¹ • J.L p, N := fun p => a • J.N p } p := by
  refine { b with
    ξL := ?_, ξN := ?_, YL := ?_, YN := ?_, LL := ?_, LN := ?_, LE := ?_, NN := ?_, NE := ?_ }
  all_goals simp only [pair_smul_right, pair_smul_left]
  · rw [b.ξL, mul_zero]
  · rw [b.ξN, mul_zero]
  · rw [b.YL, mul_zero]
  · rw [b.YN, mul_zero]
  · rw [b.LL, mul_zero, mul_zero]
  · rw [b.LN, mul_one, mul_inv_cancel₀ ne]
  · intro i; rw [b.LE, mul_zero]
  · rw [b.NN, mul_zero, mul_zero]
  · intro i; rw [b.NE, mul_zero]

lemma transverse_jet {x y l t : Hy (V 4 → V 6)} {e : Hy (Fin 3 → V 4 → V 6)}
    (j : Jet c x) (k : Jet c y) (m : Jet c l) (n : ∀ i, Jet c (e i)) (b : Jet c t) :
    Jet c (fun p => FrameRows.transverse (x p) (y p) (l p) (fun i => e i p) (t p)) := by
  have u := ((b.sub (smul_jet (pair_jet k b) j)).sub (smul_jet (pair_jet j b) k)).sub
    (AllJetAt.sum (s := Finset.univ) (fun i _ => smul_jet (pair_jet (n i) b) (n i)))
  simp only [FrameRows.transverse, div_eq_mul_inv]
  exact u.sub (smul_jet (smul_jet (pair_jet u u) (fixed _)) m)
end

namespace Probe
variable (h : Probe r P d c)
include h

lemma slot (hd : d ≺ 1) : boostI d ((frame r.A0 P).L (point P c)) 1 ≐ 1 := by
  obtain ⟨a, f, x, s, _, e⟩ := h.sample
  have j := ((SampleAPI.ends h.q.good s hd).2.1.apply 1).val
  have z := ((Budget.bound_base.mp j).trans_strict (near_zero_iff.mp (Scale.rate hd)))
  have v := tendsto_zero_iff_norm_tendsto_zero.mpr (near_zero_iff.mpr z)
  have v' := Near.add v (Near.const (-r.coeff a))
  rw [zero_add] at v'
  refine (v'.congr ?_).orderOne (neg_ne_zero.mpr (SampleAPI.model h.q.good a).2.2.2)
  filter_upwards [h.angle_ne, e] with _ n e
  have k : param P (point P c) = _ := e.2.eq_of_nhds
  rw [Pi.sub_apply, h.q.traced.L (point_mem n), k]
  exact sub_add_cancel _ (-r.coeff a)

/-- The last vector in the frame can be recovered using the bottom
component of the scale tractor at both ends. -/
lemma N_jet : Jet c (fun y => d • boosted P d (frame r.A0 P).N y) := by
  by_cases hd : d ≺ 1
  · have s := h.slot hd
    have j := h.L_jet.apply 1
    refine (transverse_jet h.ξ_jet h.Y_jet h.L_jet h.E_jet
      (smul_jet (inv_jet j s) (fixed Y₀))).congr ?_
    filter_upwards [h.nbd, h.nz, s.2.nz (.of_forall one_ne_zero), (j 0).cd] with i n ne z cd
    filter_upwards [n, cd.continuousAt.eventually_ne z] with y n z
    have b := FrameRows.basis_map (H := fun _ => boost d)
      (h.q.traced.config (point_mem (P := P) n)).basis (isGauge_boost ne).ortho
    exact FrameRows.N_proj (rescale_basis b ne)
      ((boostI d ((frame r.A0 P).L (point P y)) 1)⁻¹ • Y₀) (by
        rw [pair_smul_right, pair_Y₀_right]; exact inv_mul_cancel₀ z)
  obtain t|t|⟨_, t⟩ := time_cases (c 0)
  · exact (hd (h.scale.1.trans_strict (mesh_early t))).elim
  · exact (hd (h.scale.1.trans_strict (mesh_late t))).elim
  obtain ⟨d1, y, n, v⟩ := h.finite t
  obtain ⟨_, ne, a⟩ := d1.shadowOne
  have k := (h.q.traced.config (point_mem (P := P) n)).smooth.cdN.comp y (h.q.cd_point n)
  exact smul_jet (Sees.const a).jets (mv_jet
    (Sees.const (a.map_nhds (cd_boost (k := 0) contDiffAt_id ne).continuousAt)).jets (.of_near k v))

/-! ## The fourth order shear estimate -/

omit [GeometryAPI] [GAPI] in
lemma early_image (t : Near atBot (c 0)) : Near (𝓝 0) (param P (point P c)) := by
  obtain ⟨n, -, k⟩ := h.direction
  have v := (t.map tick_bot).prodMk k.near
  have j := v.map_nhds cd_put.continuous.continuousAt
  rw [put_zero] at j
  exact j.congr (h.angle_ne.mono fun e => (pairTime_z c).trans (h.q.point_map e).symm)

omit [GAPI] in
lemma delta_letter (t : Near atBot (c 0)) (i) :
    AllJetAt .base (d ^ 4) (letter P d (r.A0 - pureConn P) i) c := by
  apply h.letter_est
  intro _ _ _ s e
  obtain ⟨hd, rfl, -⟩ := s.early ((h.early_image t).congr e)
  rw [pullback_id]
  exact Contact.jets h.nz hd s.unit.1 h.q.conn_order
end Probe

include q in
lemma shear_eq {a : ℝ} {y} (ne : a ≠ 0) (n : sp y ≠ 0) (i j) :
    a * shear r.A0 P (point P y) i j =
    -pair (a • boosted P a (frame r.A0 P).N y)
      (letter P a (r.A0 - pureConn P) i y *ᵥ boosted P a ((frame r.A0 P).E j) y) := by
  rw [boosted, letter, boosted, boostAdj_mulVec ne, pair_smul_left, pair_boost ne, ← mul_neg]
  congr 1
  set p := point P y
  have hp : p ∈ cyl := point_mem n
  have k := q.traced.config hp
  have b := k.basis
  have e : alongE (r.A0 - pureConn P) (param P) p i =
      alongE r.A0 (param P) p i - alongE (pureConn P) (param P) p i := by
    simp only [alongE, evalOne, Pi.sub_apply, smul_sub, Finset.sum_sub_distrib]
  rw [e, Matrix.sub_mulVec,
    ← add_sub_add_left_eq_sub _ _ (da i ((frame r.A0 P).E j) p), k.rows.eE,
    (q.dev.pure_config q.len hp).rows.eE,
    Cartan.pair_comm]
  simp only [pair_sub_left, pair_smul_left, b.LN, b.ξN, b.YN, mul_one, mul_zero, sub_zero,
    Pi.zero_apply, Matrix.zero_apply]
  abel

lemma Probe.shear_jet (h : Probe r P d c) (t : Near atBot (c 0)) :
    AllJetAt .base (d ^ 4) (fun y => d • shear r.A0 P (point P y)) c := by
  change AllJetAt .base (d ^ 4) (fun y i j => d * Vertex.shear r.A0 P (point P y) i j) c
  apply AllJetAt.pi
  intro i
  apply AllJetAt.pi
  intro j
  refine (pair_jet h.N_jet (mv_jet (h.delta_letter t i) (h.E_jet j))).neg.congr ?_
  filter_upwards [h.nz, h.nbd] with _ ne n
  filter_upwards [n] with y n
  exact h.q.shear_eq ne n i j

/-! ## The quiet news -/

def report (r : Rig) (P : V 4 → Mat 6 6) (p : V 4) : Mat 3 3 :=
  if sp p = 0 then 0 else (-2 : ℝ) • pd 0 (shear r.A0 P) (toCyl p)

include q

lemma angular_pd : Angular (pd 0 (shear r.A0 P)) := by
  intro p hp
  apply GAPI.angular_pd0 hp
  filter_upwards [self_mem_nhdsWithin] with x hx
  exact q.traced.angular_σ x hx

lemma cd_report {p} (n : sp p ≠ 0) : ContDiffAt ℝ ∞ (report r P) p := by
  refine ((contDiffAt_const (c := (-2 : ℝ))).smul
    ((q.angular_pd _ (toCyl_mem n)).cd.comp p (cd_toCyl n))).congr_of_eventuallyEq ?_
  filter_upwards [continuous_sp.continuousAt.eventually_ne n] with p e
  exact ite_eq_right e

omit q [GeometryAPI] [GAPI] in
lemma report_eq {p} (hp : p ∈ cyl) :
    report r P p = (-2 : ℝ) • pd 0 (shear r.A0 P) p := by
  rw [report, ite_eq_right (cyl_sp_ne hp), toCyl_eq hp]

lemma smooth : News.Smooth (report r P) where
  angular p hp := by
    have b := q.angular_pd p hp
    refine ⟨q.cd_report (cyl_sp_ne hp), ?_, ?_, ?_⟩ <;> rw [report_eq hp]
    · exact b.symm.smul _
    · rw [Matrix.smul_mulVec, b.tangent, smul_zero]
    · rw [Matrix.trace_smul, b.trace, smul_zero]
  degree p := by
    by_cases n : sp p = 0
    · simp [report, n]
    · exact ((ite_eq_right n).trans (report_eq (toCyl_mem n)).symm)
  zero u := by simp [report]

omit [GeometryAPI] [GAPI] in
lemma raw_action {f : V 4 → E} {y a} (n : sp y ≠ 0) (ne : a ≠ 0) (k : ℝ) (i)
    (df : DifferentiableAt ℝ f (raw P y)) :
    fderiv ℝ (fun y => k • f (raw P y)) y (lift P a i y) =
      (k * rate a i) • pd i f (raw P y) := by
  change fderiv ℝ (k • (f ∘ raw P)) y _ = _
  rw [fderiv_const_smul_field, Pi.smul_apply, smul_apply, fderiv_comp _ df (q.df_raw n),
    ContinuousLinearMap.comp_apply, q.map_lift ne n, map_smul, mul_smul]
  rfl

omit q [GeometryAPI] [GAPI] in
lemma raw_ne {y} (n : sp y ≠ 0) : sp (raw P y) ≠ 0 := by rwa [raw, sp_tx]

omit q

namespace Probe
variable (h : Probe r P d c)
include h

lemma early_jet (t : Near atBot (c 0)) : AllJetAt .base (d ^ 4) (report r P ∘ raw P) c := by
  have j := (fixed (-2 : ℝ)).smul (act (h.shear_jet t) (h.lift_jet 0))
  simp only [one_mul] at j
  refine j.congr ?_
  filter_upwards [h.nz, h.nbd] with i ne n
  filter_upwards [n] with y n
  have m := raw_ne (P := P) n
  have df := (h.q.traced.angular_σ _ (toCyl_mem m)).cd.differentiableAt (by simp)
  have e := h.q.raw_action n ne d 0 (df.comp _ (df_toCyl m))
  simp only [Function.comp_apply, raw_cyl] at e
  rw [e, pd_comp df (df_toCyl m), pd0_toCyl m, Function.comp_apply, report, ite_eq_right m]
  rw [rate, ite_eq_left rfl, mul_inv_cancel₀ ne, one_smul, pd]

omit [GeometryAPI] [GAPI] in
lemma late_limit (t : Near atTop (c 0)) : Near atBot (s P c) := by
  obtain ⟨a, p, v⟩ := (h.late t).1
  have u := near_zero_iff.mpr (h.scale.1.trans_strict (mesh_late t))
  apply tendsto_atBot.mpr
  intro x
  filter_upwards [h.pos, v.near.ev_lt (u.mul (Near.const x)) (by simpa)] with i hd e
  exact (lt_of_mul_lt_mul_left e hd.le).le

/-- Fourth order jets for the news follow from the fourth order shear
at the vertex end; at the other end the stationarity argument gave exact
vanishing. No stationarity is required in any perturbed spacetime. -/
lemma report_jet : AllJetAt .base (d ^ 4) (report r P ∘ raw P) c := by
  rcases time_cases (c 0) with t|t|⟨_, t⟩
  · exact h.early_jet t
  · obtain ⟨u, k⟩ := h.q.quiet_end
    refine AllJetAt.zero.congr ?_
    filter_upwards [h.nbd, (h.late_limit t).ev (eventually_lt_atBot u)] with i n e
    filter_upwards [n, (h.q.cd_s n.self_of_nhds).continuousAt.eventually (gt_mem_nhds e)] with y n e
    rw [Function.comp_apply, report, ite_eq_right (raw_ne n), raw_cyl, k _ (point_mem n) e, smul_zero]
  · obtain ⟨o, y, n, e⟩ := h.finite t
    have cd : ContDiffAt ℝ ∞ (raw P) y := (h.q.cd_s n).tx contDiff_sp.contDiffAt
    refine (AllJetAt.of_near ((h.q.cd_report (raw_ne n)).comp y cd) e).mono
      (Budget.bound_base.mpr ?_)
    simpa only [one_pow] using o.2.pow 4

lemma derivatives (l : List (Fin 4)) : AllJetAt .base (d ^ 4)
    (fun y => d⁻¹ ^ (l.count 0) • pds l (report r P) (raw P y)) c := by
  induction l with
  | nil =>
    simp only [List.count_nil, pow_zero, one_smul, pds_nil]
    exact h.report_jet
  | cons i l ih =>
    refine (act ih (h.lift_jet i)).congr ?_
    filter_upwards [h.nbd, h.nz] with _ n ne
    filter_upwards [n] with y n
    have k := ((h.q.cd_report (raw_ne (P := P) n)).pds l (m := ∞)
      (WithTop.coe_le_coe.mpr le_top)).differentiableAt (by simp)
    rw [pds_cons, h.q.raw_action n ne _ _ k, List.count_cons, pow_add]
    simp [rate, pow_ite]

def seminorm (l : List (Fin 4)) (f : News) (p : V 4) :=
  ‖pds l f p‖ * (1 + |p 0|) ^ (4 + (l.count 0 : ℝ))

lemma control (l) : seminorm l (report r P) (raw P c) ≲ 1 := by
  have v := Budget.bound_base.mp (h.derivatives l).val
  have j := v.mul ((Bound.refl (d⁻¹ ^ 4)).mul (h.s_order.1.pow (4 + l.count 0)))
  refine j.congr ?_ ?_
  · filter_upwards [h.pos] with _ hd
    rw [seminorm, norm_smul, Real.norm_of_nonneg (by positivity), mul_pow,
      show (4 : ℝ) + (l.count 0 : ℝ) = ((4 + l.count 0 : ℕ) : ℝ) by norm_cast, Real.rpow_natCast]
    have e : raw P c 0 = s P c := rfl
    rw [e, pow_add d, inv_pow, inv_pow]
    field_simp
  · filter_upwards [h.pos] with _ hd
    rw [one_pow, mul_one, inv_pow, mul_inv_cancel₀ (by positivity)]

omit [GeometryAPI] [GAPI] in
lemma is_early (u : Near atTop (s P c)) : Near atBot (c 0) := by
  rcases time_cases (c 0) with e|e|⟨_, e⟩
  · exact e
  · exact ((h.late_limit e).tendsto.not_tendsto disjoint_atBot_atTop u).elim
  · obtain ⟨_, _, n, m⟩ := h.finite e
    exact ((not_tendsto_atTop_of_tendsto_nhds
      (m.map_nhds (h.q.cd_s n).continuousAt)) u).elim

lemma zero_limit (u : Near atTop (s P c)) : Near (𝓝 0) (shear r.A0 P (point P c)) := by
  have t := h.is_early u
  have k := (Budget.bound_base.mp (h.shear_jet t).val).mul (Bound.refl d⁻¹)
  have j : ‖shear r.A0 P (point P c)‖ ≲ d ^ 3 := by
    refine k.congr ?_ ?_
    · filter_upwards [h.pos] with _ hd
      rw [norm_smul, Real.norm_of_nonneg hd.le]
      field_simp
    · filter_upwards [h.pos] with _ hd
      field_simp
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have v := (near_zero_iff.mpr (h.scale.1.trans_strict (mesh_early t))).pow 3
  rw [zero_pow (by decide)] at v
  exact near_zero_iff.mpr (j.trans_strict (near_zero_iff.mp v))

end Probe

include q

omit [GeometryAPI] [GAPI] in
lemma probe {p : Hy (V 4)} (hp : Ev (p ∈ cyl)) :
    ∃ (d : Hy ℝ) (c : Hy (V 4)), Probe r P d c ∧ Ev (point P c = p) ∧ Ev (raw P c = p) := by
  let c : Hy (V 4) := zc (param P p)
  have m : Ev (c ∈ cyl) := hp.mono fun hp =>
    have z := q.dev.param_along q.len hp
    (zc_mem_cyl (slab_of_scri z.mem z.ne)).mpr z.mem
  have e : Ev (point P c = p) := hp.mono fun hp => q.point_left hp
  obtain ⟨k, b⟩ := Scale.band q.good
  refine ⟨mesh (c 0), c, ⟨q, .of_forall (mesh_pos _), .rfl,
    k, b, m.mono fun m => cyl_subset_tube b.pos.le m⟩, e, ?_⟩
  filter_upwards [m, e] with _ m e
  rw [← e, point, angle, dir_eq (mem_cyl.mp m)]
  rfl

lemma primitive : Primitive (shear r.A0 P) (report r P) := by
  refine ⟨?_, fun _ hp => report_eq hp⟩
  intro n hn
  rw [tendsto_iff_near]
  intro t ht
  obtain ⟨_, c, h, e, _⟩ := q.probe (p := tx t n) (.of_forall (tx_mem_cyl.mpr hn))
  have u : Near atTop (s P c) := ht.congr (e.mono fun e => congrFun e.symm 0)
  exact (h.zero_limit u).congr (e.mono fun e => congrArg _ e)

lemma single (l) : ∃ C, ∀ p ∈ cyl, Probe.seminorm l (report r P) p ≤ C := by
  have k (p : Hy (V 4)) (hp : Ev (p ∈ cyl)) : Probe.seminorm l (report r P) p ≲ 1 := by
    obtain ⟨_, _, h, _, e⟩ := q.probe hp
    exact (h.control l).congr (e.mono fun e => congrArg _ e) (.of_forall rfl)
  obtain ⟨C, -, m⟩ := uniformizeBound _ _ (fun _ => 1) k
  obtain ⟨_, b⟩ := Eventually.exists m
  simp only [abs_one, mul_one] at b
  exact ⟨C, fun p hp => (le_abs_self _).trans (b p hp)⟩

lemma control (n : ℕ) : ∃ C, Control n 4 (report r P) C := by
  choose B k using q.single
  obtain ⟨C, h⟩ := ((List.finite_length_le (Fin 4) n).image B).bddAbove
  exact ⟨C, fun l e p hp => (k l p hp).trans (h ⟨l, e, rfl⟩)⟩

/-! ## Reference assembled -/

def marking (r : Rig) (P : V 4 → Mat 6 6) (k : ℝ) : Reference :=
  ⟨report r P, param P, Vertex.weight P, transverse r.A0 P, frame r.A0 P, star r P, k, point P⟩

omit q in
lemma Probe.scaled (h : Probe r P d c) (k : ℝ) : (marking r P k).Scaled d c where
  time := h.s_order
  w := SameOrder.trans (.of_ev_eq (h.angle_ne.mono fun n =>
    congrArg (d * ·) (h.q.point_weight n))) h.w_order
  early t := (h.early_sign t).mono fun e => e.le
  jets_time := h.s_jets
  jets_sp := h.direction.choose_spec.2.jets.congr (.of_forall (.of_forall fun _ => sp_tx ..))
  jets_w := h.w_jets.congr (h.nbd.mono fun u => u.mono fun _ n =>
    congrArg (d * ·) (h.q.point_weight n))
  jets_ξ := h.ξ_jet
  jets_E := h.E_jet
  jets_L := h.L_jet
  jets_N := h.N_jet

lemma valid [YMAPI] {k} (b : Band r k) : (marking r P k).Valid r where
  smooth := q.smooth
  control := q.control
  parametrizes := q.traced.par
  L_eq := fun _ hp => q.traced.L hp
  reference a p h n _ hp :=
    let t := q.traced.change a (primitive_unique q.traced.angular_σ a q.primitive p)
    ⟨t.config hp, t.mixed h n _ hp⟩
  flat := q.flat
  order _ _ p e h := Contact.jets (p.mono fun e => e.ne') e h q.order
  tip := q.tip
  band := b
  point_mem := fun _ h => point_mem (tube_sp_ne b.lt_one h)
  point_cd := fun _ h => q.cd_point (tube_sp_ne b.lt_one h)
  point_map := fun _ h => q.point_map (tube_sp_ne b.lt_one h)
  point_left := fun _ => q.point_left
  scaled _ _ m p e := Probe.scaled ⟨q, p, e, k, b, m⟩ k

/-- The actual developed reference. At the negative end of marked time
the emitted news stops entirely, due to exact staticity. -/
public theorem marked [YMAPI] :
    ∃ k : Reference, k.Valid r ∧ k.z = param P ∧ k.w = Vertex.weight P ∧
      k.v = transverse r.A0 P ∧ k.T = frame r.A0 P ∧
      ∃ u : ℝ, ∀ p ∈ cyl, p 0 < u → k.f p = 0 := by
  obtain ⟨_, b⟩ := Scale.band q.good
  obtain ⟨u, h⟩ := q.quiet_end
  refine ⟨_, q.valid b, rfl, rfl, rfl, rfl, u, fun p hp e => ?_⟩
  change report _ _ _ = _
  rw [report_eq hp, h p hp e, smul_zero]

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP.Quiet
