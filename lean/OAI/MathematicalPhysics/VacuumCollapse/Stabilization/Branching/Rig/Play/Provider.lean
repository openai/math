module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Play.Edges
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Lens
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Corr
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Play

/-!
# Mid view and assembly

For a short leg, we analyze actual variations at mid leg. In wave
frames we get, to leading order in the limit, flat Jacobi fields:
midpoint position variation is the average and if it is zero, angular
variation is a (signed) multiple of initial transverse variation.
Uses the model comparison concentrated at midpoint from `Test.diff`
in `Edges`. No full high-derivative bounds on midflight maps in the
presence of pulses are needed. This is the mid law required for the
strong leg solver (Nd).

Then prove continuous dependence on the parameters and assemble
the results required of our playing data in `Play.API`.
-/

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open scoped Extensions.Matrix SmoothBranching.Ultra.Grow

section
open SmoothBranching.Extensions
open SmoothBranching SmoothBranching.Rig

open _root_.Set _root_.Filter SmoothBranching.Bichar SmoothBranching.Ultra
open SmoothBranching.Cyl (Fabric met gi)
open scoped Topology _root_.ContDiff _root_.Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

/-! ## Axial frames at a point -/

structure Frame (G : Mat 4 4) (p : V 3) (v : Vertex) : Prop extends Seat (fun _ => G) v where
  unit : v.L = 1
  axis_p : sp (v.k axis) = p

/-- Transverse coordinates on the spatial slice. -/
def strip (v : Vertex) : V 3 →L[ℝ] V 2 :=
  (ContinuousLinearMap.snd ℝ ℝ (V 2)).comp v.sectionMap

lemma strip_eq (v : Vertex) (y : V 3) :
    strip v y = sp (sp (seam v y)) := by
  change sp (v.axialMat *ᵥ y) = _
  rw [Vertex.axialMat_mulVec]; rfl

lemma section_inj [SectionAPI] {g : Met} {v : Vertex} (h : Seat g v) :
    Function.Injective v.sectionMap := by
  have hl := ((global_cut h).here 0).d_left
  simp only [Vertex.d_cut_space, Vertex.d_cut_coord] at hl
  exact Function.LeftInverse.injective hl

namespace Frame

variable {G : Mat 4 4} {p : V 3} {v r : Vertex} (h : Frame G p v)
include h

lemma ne : p ≠ 0 := h.axis_p ▸ h.toSeat.sp_k_ne rad_axis

lemma right [SectionAPI] (y) : v.sectionMap (v.fromSection y) = y := by
  simpa only [Vertex.d_cut_space, Vertex.d_cut_coord] using
    ((global_cut h.toSeat).there 0).d_right y

lemma fst (y) : (v.sectionMap y).1 = p ⬝ᵥ y := by
  change (v.axialMat *ᵥ y) 0 = _
  rw [Vertex.axialMat_first, h.unit, inv_one, one_mul, h.axis_p]

lemma section_eq (y) : v.sectionMap y = (p ⬝ᵥ y, strip v y) := Prod.ext (h.fst y) rfl

lemma lift [SectionAPI] (y) : p ⬝ᵥ v.fromSection y = y.1 := by
  rw [← h.fst, h.right]

lemma strip_lift [SectionAPI] (y) : strip v (v.fromSection y) = y.2 :=
  congrArg Prod.snd (h.right y)

lemma out (y) : v.E *ᵥ seam v y = tx 0 y := by
  change v.E *ᵥ v.into (tx 0 y) = _
  rw [Vertex.into, h.unit, inv_one, one_smul, mulVec_inv_mulVec₀ h.toSeat.det_ne]

lemma time (y) : seam v y 0 = -bil G (v.E.col 0) (tx 0 y) := by
  rw [← h.out y, ← Matrix.mulVec_single_one, ← bil_pull, h.pull,
    bil_single_left, eta_mulVec_apply, ite_eq_left rfl, neg_neg]

lemma first (y) : sp (seam v y) 0 = seam v y 0 - p ⬝ᵥ y := by
  rw [← h.fst]
  change _ = _ - (v.axialMat *ᵥ y) 0
  rw [Vertex.axialMat_mulVec]
  exact (sub_sub_self ..).symm

omit h in
private lemma split_dot (x y : V 3) : x ⬝ᵥ y = x 0 * y 0 + sp x ⬝ᵥ sp y := by
  rw [dotProduct, Fin.sum_univ_succ]; rfl

lemma pairing (x y) :
    bil G (tx 0 x) (tx 0 y) =
      -(seam v x 0 * seam v y 0) +
      ((seam v x 0 - p ⬝ᵥ x) * (seam v y 0 - p ⬝ᵥ y) + strip v x ⬝ᵥ strip v y) := by
  rw [← h.out x, ← h.out y, ← bil_pull, h.pull, bil_eta, split_dot,
    h.first x, h.first y, strip_eq, strip_eq]

lemma strip_dot (k : Frame G p r) (he : v.E.col 0 = r.E.col 0) (x) :
    strip v x ⬝ᵥ strip v x = strip r x ⬝ᵥ strip r x := by
  have := (h.pairing x x).symm.trans (k.pairing x x)
  rw [h.time, k.time, he] at this
  exact add_left_cancel (add_left_cancel this)

lemma matrix [SectionAPI] (k : Frame G p r) (he : v.E.col 0 = r.E.col 0) :
    ∃ R : Mat 2 2, R.det ≠ 0 ∧ ∀ y, strip v y = R *ᵥ strip r y := by
  let L := (strip v).comp (r.fromSection.comp (ContinuousLinearMap.inr ℝ ℝ (V 2)))
  have eq (x) : (LinearMap.toMatrix' L.toLinearMap) *ᵥ x = strip v (r.fromSection (0, x)) :=
    L.toLinearMap.toMatrix'_mulVec x
  refine ⟨LinearMap.toMatrix' L.toLinearMap,
    mulVec_injective_iff_det_ne.mp (mulVec_injective_iff.mpr ?_), ?_⟩
  · intro x hx
    rw [eq] at hx
    have hp := h.strip_dot k he (r.fromSection (0, x))
    rw [k.strip_lift, hx, zero_dotProduct] at hp
    exact dotProduct_self_eq_zero.mp hp.symm
  intro y
  rw [eq, ← sub_eq_zero, ← map_sub, ← dotProduct_self_eq_zero, h.strip_dot k he, map_sub,
    k.strip_lift, sub_self, zero_dotProduct]

/-- Angular variation from a vertical momentum variation. -/
lemma angle [SectionAPI] (y : V 3) (hy : p ⬝ᵥ y = 0) (i : Fin 2) :
    -(fderiv ℝ dir p y ⬝ᵥ v.fromSection (0, Pi.single i 1)) /
        (dir p ⬝ᵥ v.fromSection (1, 0)) =
      -aff G p * strip v (fderiv ℝ (Bichar.vel G) p y) i := by
  obtain ⟨c, hc⟩ := vert_factor h.sliced h.ne y
  have hk : (rad p)⁻¹ ≠ 0 := inv_ne_zero (rad_pos_iff.mpr h.ne).ne'
  rw [fderiv_dir h.ne, dir, smul_dotProduct _ p y, hy, smul_zero,
    zero_smul, sub_zero, smul_dotProduct, hc, smul_dotProduct,
    h.pairing, vert_image h.sliced h.ne, h.lift, h.lift, h.strip_lift]
  simp only [dotProduct_single_one, smul_eq_mul, mul_one, sub_zero, mul_zero,
    neg_add_cancel_left, zero_add]
  rw [neg_div, mul_div_cancel_left₀ _ hk, neg_mul]

end Frame

/-! ## The snapshots and short-leg scales -/

structure Snap extends Env where
  t : Tick
  q : Hb.Ends
  u : ℝ

namespace Snap

variable (m : Snap)

def lft := m.p.stamp m.t
def rgt := m.p.stamp m.t.succ
def len := m.p.duration m.t
def src := m.m.src m.t

def flow := ray (gi m.d.g) m.lft m.src
def here := m.state m.t m.u m.q
def tipPost (k : Half) := m.t.tip k

def vtx (k : Half) := m.p.v (m.tipPost k)
def T (k : Half) := m.p.T (m.tipPost k)
def U (k : Half) := m.p.U m.t k
end Snap

lemma location {p : Hy Drum} {s : Hy Tune} {g : Hy Met}
    (h : Drum.Setting p s g) (hs : Tune.Style s) {t : Hy Tick} (ht : Ev (s.Corner t)) :
    Near (𝓝 0) (sp (p.z t)) := by
  apply near_nhds_iff.mpr
  have := h.location ht
  unfold Tune.ρ at this
  vgrow [this, hs.cavity]

/-- A time in the leg, with its limiting fraction of elapsed time. -/
structure Ratio (m : Hy Snap) (w : Hy ℝ) (c : ℝ) : Prop where
  span : Ev (w ∈ m.p.span m.t)
  near : Near (𝓝 c) ((w - m.lft) / m.len)
  lt : Ev (m.lft < w)

/-- Model metric converges to `g` after centering time at the start. -/
structure Short (m : Hy Snap) (M : ℝ) (g : Met) : Prop
    extends Test m.toEnv M, ModelLimit m.toEnv m.lft g where
  step : Ev (m.s.Step m.t)
  mid : Ev (m.p.Mid m.s m.t m.u)
  box : Ev (m.Open m.q)

lemma zero_arena : 0 ∈ Player.arena := by
  show rad (sp 0) < _
  rw [sp_zero, rad_zero]; norm_num

lemma near_tx {n} {w : Hy ℝ} {x : Hy (V n)} {t y}
    (hw : Near (𝓝 t) w) (hx : Near (𝓝 y) x) : Near (𝓝 (tx t y)) (tx w x) :=
  ((continuous_fst.tx continuous_snd).tendsto _).comp (hw.prodMk hx)

lemma near_close {E : Type*} [NormedAddCommGroup E] {x y : Hy E} {x₀}
    (hx : Near (𝓝 x₀) x) (hy : dist y x ≺ 1) : Near (𝓝 x₀) y := by
  rw [near_nhds_iff] at *
  have ht : Ev (dist y x₀ ≤ dist y x + dist x x₀) := .of_forall (dist_triangle ..)
  vgrow [ht, hy, hx]

namespace Short

variable {m : Hy Snap} {M : ℝ} {g : Met} (h : Short m M g)
include h

lemma leg : Ev (m.s.Leg m.t) := h.step.mono (·.leg)

lemma corner (k : Half) : Ev (m.s.Corner (m.tipPost k)) := by
  cases k
  · exact h.step.mono (·.finish)
  · exact h.step.mono (·.start)

lemma len_pos : Ev (0 < m.len) := h.duration_pos h.leg

lemma len : Near (𝓝 0) m.len := by
  apply near_zero_iff.mpr
  unfold Snap.len
  ugrow [h.drum.short h.step, h.tune.bend, h.tune.cavity]

lemma gain_one : Near (𝓝 1) (m.p.gain m.t) := by
  apply near_nhds_iff.mpr
  have he := h.drum.step_gain h.step
  unfold Tune.ε at he
  simp only [Real.dist_eq]
  ugrow [he, h.L, h.tune.bend]

lemma ratio_end : Ratio m m.rgt 1 where
  span := (h.stage.and h.leg).mono fun a => a.1.span_end a.2
  near := (Near.const _).congr (h.len_pos.mono fun h => (div_self h.ne').symm)
  lt := h.len_pos.mono (fun h => sub_pos.mp h)

lemma ratio_mid : Ratio m m.u (1 / 2) where
  span := h.mid_span h.leg h.mid
  near := by
    apply near_nhds_iff.mpr
    have hb : Ev (dist ((m.u - m.lft) / m.len) (1 / 2) ≤ m.s.a) := by
      filter_upwards [h.mid, h.len_pos] with i hm hp
      rw [Real.dist_eq, div_sub' hp.ne', abs_div, abs_of_pos hp, div_le_iff₀ hp]
      unfold Snap.lft Snap.len Drum.duration
      unfold Drum.Mid Drum.duration at hm
      rw [show m.u - m.p.stamp m.t - (m.p.stamp m.t.succ - m.p.stamp m.t) * (1 / 2)
        = m.u - (m.p.stamp m.t + m.p.stamp m.t.succ) / 2 by ring]
      exact hm
    vgrow [hb, h.tune.cavity]
  lt := by
    filter_upwards [h.mid, h.len_pos, h.stage, h.leg] with i hm hp hs hl
    exact sub_pos.mp ((div_pos hp (by norm_num : (0 : ℝ) < 3)).trans_le (hs.mid_margin hl hm).1)

lemma elapsed {w : Hy ℝ} {c} (hr : Ratio m w c) : Near (𝓝 0) (w - m.lft) := by
  have hw := hr.near.mul h.len
  rw [mul_zero] at hw
  exact hw.congr (h.len_pos.mono fun hh => div_mul_cancel₀ _ hh.ne')

lemma regular : Regular g 0 := h.plus.regular _ zero_arena

lemma metric {w : Hy ℝ} {x : Hy (V 3)} (hw : Near (𝓝 0) (w - m.lft)) (hx : Near (𝓝 0) x) :
    Near (𝓝 (g 0)) (gi m.d.g (tx w x)) := by
  have hz := near_tx hw hx
  rw [tx_zero_zero] at hz
  refine Near.congr (x := m.recenter m.lft (tx (w - m.lft) x))
    ((h.plus.metric _ zero_arena).tendsto_apply hz) ?_
  apply Ev.of_forall
  intro i
  unfold Env.recenter Bichar.shift
  rw [← tx_add, add_zero, sub_add_cancel]

end Short

/-! ## Frame shadows -/

def centered (v : Vertex) : Vertex := { v with x := 0 }

/-- Limit frame at one end of a step. -/
structure End (m : Hy Snap) (g : Met) (k : Half) (p : V 3) (v : Vertex) : Prop
    extends Frame (g 0) p v where
  upright : v.E.col 0 = upright g 0
  vtx : Near (𝓝 v) (centered (m.vtx k))
  U : Near (𝓝 p) (m.U k)
  T : Near (𝓝 (strip v)) (m.T k)

lemma tendsto_strip {w : Hy Vertex} {G p v} (h : Frame G p v)
    (hw : Near (𝓝 v) w) : Near (𝓝 (strip v)) (strip w) := by
  apply tendsto_clm
  intro y
  simp only [strip_eq]
  exact ((continuous_sp.comp continuous_sp).tendsto _).comp
    (Vertex.tendsto_into hw tendsto_const_nhds h.toSeat.det_ne h.pos.ne')

namespace Short

variable {m : Hy Snap} {M : ℝ} {g : Met} (h : Short m M g) (k : Half)
include h

lemma position : Near (𝓝 0) (sp (m.p.z (m.tipPost k))) :=
  location h.setting h.tune (h.corner k)

lemma end_metric : Near (𝓝 (g 0)) (gi m.d.g (m.p.z (m.tipPost k))) := by
  have ht : Near (𝓝 0) (m.p.z (m.tipPost k) 0 - m.lft) := by
    cases k
    · exact h.len
    · change Near _ (m.lft - m.lft)
      simp only [sub_self]
      exact Near.const _
  simpa only [tx_sp] using h.metric ht (h.position k)

lemma end_vertical : Near (𝓝 (upright g 0)) ((m.vtx k).E.col 0) := by
  have hp : 0 < -(g 0 0 0) :=
    neg_pos.mpr (by simpa only [tx_zero_zero] using h.vertical 0)
  apply near_close (x := upright (gi m.d.g) (m.p.z (m.tipPost k)))
  · exact near_tx (((h.end_metric k).tendsto.matrix_elem 0 0).neg.sqrt.inv₀
      (Real.sqrt_pos.mpr hp).ne') (Near.const _)
  · simp only [dist_eq_norm]
    exact h.setting.vertical (h.corner k)

lemma limits : ∃ p v, End m g k p v := by
  obtain ⟨E, hd, hE, hL⟩ := frame_shadow (h.drum.frame (h.corner k))
  let v : Vertex := ⟨0, E, 1⟩
  let p := sp (v.k axis)
  have hv : Near (𝓝 v) (centered (m.vtx k)) :=
    Vertex.tendsto_mk tendsto_const_nhds hE hL
  have hu : v.E.col 0 = upright g 0 :=
    tendsto_nhds_unique (hE.tendsto.matrix_col 0) (h.end_vertical k)
  have hf : Frame (g 0) p v := by
    refine ⟨⟨zero_lt_one, ?_, ?_, h.regular.sliced⟩, rfl, rfl⟩
    · refine Near.unique (x := pull (gi m.d.g (m.vtx k).x) (m.vtx k).E)
        ((hE.tendsto.matrix_transpose.matrix_mul (h.end_metric k)).matrix_mul hE)
        ((Near.const _).congr ?_)
      filter_upwards [h.stage, h.corner k] with i hs hc
      exact (hs.positions.seat hc).pull.symm
    · change 0 < v.E.col 0 0
      rw [hu, upright, tx_zero]
      apply inv_pos.mpr
      exact Real.sqrt_pos.mpr (neg_pos.mpr (by simpa only [tx_zero_zero] using h.vertical 0))
  refine ⟨p, v, hf, hu, hv, ?_, (tendsto_strip hf hv).congr ?_⟩
  · have hn : Near (𝓝 axis) (m.p.n m.t k) := by
      apply near_nhds_iff.mpr
      simp only [dist_eq_norm]
      vgrow [(h.drum.tip h.leg k).n (h.corner k), h.tune.bend]
    have hi : Near (𝓝 p) (sp ((centered (m.vtx k)).k (m.p.n m.t k))) :=
      (continuous_sp.tendsto _).comp (Vertex.tendsto_k hv hn hd)
    have hz := (hL.inv one_ne_zero).smul hi
    rw [inv_one, one_smul] at hz
    refine hz.congr ?_
    filter_upwards [h.stage, h.corner k, h.leg] with i hs hc hl
    exact Stage.eq_of_dot fun y =>
      (Stage.pitch_dot ..).trans (hs.drum.pitch hl hc y).symm
  · filter_upwards [h.stage, h.corner k] with i hs hc
    apply ContinuousLinearMap.ext
    intro x
    rw [strip_eq]
    exact (hs.drum.transverse hc x).symm

end Short

structure Base (m : Hy Snap) (M : ℝ) (g : Met) (p : V 3) (l : Vertex) : Prop
    extends Short m M g where
  first : End m g .future p l

namespace Base

variable {m : Hy Snap} {M : ℝ} {g : Met} {p : V 3} {l : Vertex} (h : Base m M g p l)
include h

lemma src : Near (𝓝 (0, p)) m.src := by
  apply near_close ((h.position .future).prodMk h.first.U)
  have hb : Ev (dist m.src (sp (m.p.z (m.tipPost .future)), m.U .future)
      ≤ m.s.r / m.s.b ^ 4000) :=
    (h.stage.and h.leg).mono fun a => a.1.wick.start a.2
  vgrow [hb, h.tune.width, h.tune.bend, h.base]

lemma through : Through g Player.arena 0 (0, p) 0 := by
  have he := tx_zero_zero (n := 3)
  exact through_refl ⟨he.symm ▸ h.regular, h.first.ne⟩ (he.symm ▸ zero_arena)

lemma flow {w : Hy ℝ} {c} (hr : Ratio m w c) : Near (𝓝 (0, p)) (m.flow w) := by
  simpa only [Env.recenter_ray, ray_self] using!
    h.plus.tendsto_ray h.through tendsto_const_nhds h.src (h.elapsed hr)

lemma second : ∃ r, End m g .past p r := by
  obtain ⟨p', r, hk⟩ := h.limits .past
  have hx := (h.gain_one.inv one_ne_zero).smul hk.U
  rw [inv_one, one_smul] at hx
  have he : Near (𝓝 (0, p')) (m.flow m.rgt) := by
    apply near_close ((h.position .past).prodMk hx)
    have hb : Ev (dist (m.flow m.rgt)
        (sp (m.p.z (m.tipPost .past)), (m.p.gain m.t)⁻¹ • m.U .past)
        ≤ m.s.r / m.s.b ^ 4000) :=
      (h.stage.and h.leg).mono fun a => a.1.wick.finish a.2
    vgrow [hb, h.tune.width, h.tune.bend, h.base]
  exact ⟨r, (show p' = p from he.snd.unique (h.flow h.ratio_end).snd) ▸ hk⟩

lemma rayD {w : Hy ℝ} {c} (hr : Ratio m w c) :
    Near (𝓝 (ContinuousLinearMap.id ℝ Phase))
      (phaseD (ray (gi m.d.g)) m.lft m.src w) := by
  simpa only [Env.recenter, cRay_unit, phaseD_shift, zero_add, sub_add_cancel, phaseD_self] using!
    h.plus.c_phaseD h.through tendsto_const_nhds h.src (h.elapsed hr)

lemma projD {w : Hy ℝ} {c} (hr : Ratio m w c) :
    Near (𝓝 (fderiv ℝ normed (0, p)))
      (phaseD (pRay (gi m.d.g)) m.lft m.src w) := by
  simpa only [Env.recenter, pcRay_unit, phaseD_p_shift, zero_add, sub_add_cancel,
    phaseD_p_self] using!
    h.plus.pc_phaseD h.through tendsto_const_nhds h.src (h.elapsed hr)

lemma lives {w : Hy ℝ} {c} (hr : Ratio m w c) :
    Ev (Lives (gi m.d.g) m.lft m.src w) := by
  filter_upwards [h.stage, h.leg, hr.span] with i hs hl hu using (hs.span_through hl hu).lives

end Base

/-! ## Short-leg Jacobi comparison with scaled angular variations -/

def slope (m : Snap) (w : ℝ) (p : V 3) : V 3 :=
  secVel (m.recenter m.lft) 0 (m.src.1, p) (w - m.lft)

lemma slopeD (m : Snap) (w : ℝ) (hw : m.lft < w)
    (hl : Lives (gi m.d.g) m.lft m.src w) (y : V 3) :
    fderiv ℝ (slope m w) m.src.2 y =
      (w - m.lft)⁻¹ • (phaseD (ray (gi m.d.g)) m.lft m.src w (0, y)).1 := by
  have hd := (cd_phase hl.cd1).differentiableAt (by decide)
  have hv := hd.hasFDerivAt.comp (f := fun p => (m.src.1, p))
    m.src.2 ((hasFDerivAt_const m.src.1 m.src.2).prodMk (hasFDerivAt_id m.src.2))
  have he : slope m w = fun p =>
      (w - m.lft)⁻¹ • ((ray (gi m.d.g) m.lft (m.src.1, p) w).1 - m.src.1) := by
    funext p
    rw [slope, secVel, ite_eq_right (sub_pos.mpr hw).ne, sub_zero, Env.recenter_ray]
  rw [he]
  exact DFunLike.congr_fun
    (((hv.fst.sub_const m.src.1).const_smul (w - m.lft)⁻¹).fderiv) y

/-- Parametrize initial Jacobi data for the model by a scaled
phase variation: input (x,y) opens to (x,y/len). -/
def openOut (m : Snap) : Phase →L[ℝ] Phase :=
  (ContinuousLinearMap.fst ℝ _ _).prod (m.len⁻¹ • ContinuousLinearMap.snd ℝ _ _)

def D (g : Met) (p : V 3) := fderiv ℝ (Bichar.vel (g 0)) p

namespace Base

variable {m : Hy Snap} {M : ℝ} {g : Met} {p : V 3} {l : Vertex}
  (h : Base m M g p l) {w : Hy ℝ} {c : ℝ} (hr : Ratio m w c)
include h hr

lemma projective {b : Hy Phase} {b₀} (hb : Near (𝓝 b₀) b) :
    Near (𝓝 (fderiv ℝ dir p b₀.2))
      (m.len • (m.target m.t w (openOut m b)).2) := by
  have hx := h.len.smul hb.fst
  rw [zero_smul] at hx
  have hx' : Near (𝓝 (0, b₀.2)) (m.len • openOut m b) := by
    refine (hx.prodMk hb.snd).congr ?_
    filter_upwards [h.len_pos] with i hp
    exact Prod.ext rfl (smul_inv_smul₀ hp.ne' _).symm
  have hm := (h.projD hr).clm_apply hx'
  rw [fderiv_normed h.first.ne] at hm
  simp only [map_smul] at hm
  exact hm.snd

variable [LensAPI]

lemma slope_limit : Near (𝓝 (D g p)) (fderiv ℝ (slope m w) m.src.2) := by
  have ht := h.plus.secant h.through tendsto_const_nhds (h.elapsed hr) h.src.fst
  simp only [secVel, tx_zero_zero, ↓reduceIte] at ht
  exact (ht.fderiv_right (m := 0) le_rfl).tendsto_apply h.src.snd

/-- Horizontal Jacobi field from a scaled variation: a horizontal
shift persists, and an angular variation contributes via the velocity
differential (compute using convergence of secants with one derivative). -/
lemma positionD {b : Hy Phase} {b₀} (hb : Near (𝓝 b₀) b) :
    Near (𝓝 (b₀.1 + c • D g p b₀.2))
      (phaseD (ray (gi m.d.g)) m.lft m.src w (openOut m b)).1 := by
  have hx := ((h.rayD hr).clm_apply (hb.fst.prodMk (Near.const 0))).fst
  have hy := hr.near.smul ((h.slope_limit hr).clm_apply hb.snd)
  refine (hx.add hy).congr ?_
  filter_upwards [hr.lt, h.lives hr] with i hw hl
  rw [slopeD _ _ hw hl, smul_smul, div_mul_eq_mul_div, mul_inv_cancel₀ (sub_pos.mpr hw).ne',
    one_div, ← Prod.smul_fst, ← map_smul, ← Prod.fst_add, ← map_add]
  have he : (b.1, (0 : V 3)) + m.len⁻¹ • (0, b.2) = openOut m b :=
    Prod.ext (by simp; rfl) (zero_add _)
  rw [he]

end Base

/-! ## Solving the **model** linearized endpoint conditions -/

open ContinuousLinearMap (fst snd)

/-- Scaled initial Jacobi data to linear endpoint data (launch
pitch, transverse launch and land positions) plus a radial coordinate
to give a square system. The limit is `flat`. -/
def pack (m : Snap) : Phase →L[ℝ] Hb.Ends × ℝ :=
  let left := (dotProductB (m.U .future)).prod (m.T .future)
  let right := m.T .past
  let J := phaseD (ray (gi m.d.g)) m.lft m.src m.rgt
  ((left ∘L fst ℝ _ _).prod (right ∘L fst ℝ _ _ ∘L J ∘L openOut m)).prod
    (dotProductB m.src.2 ∘L snd ℝ _ _)

/-- Player's target kick. -/
def Snap.vector (m : Snap) (z : Hb.Ends) : Hb.Ends := ((z.1.1 / m.s.L, z.1.2), z.2)

lemma pack_tangent (m : Snap) (b : Phase) :
    m.tangent m.t (openOut m b) = m.vector (pack m b).1 := rfl

def flat (g : Met) (p : V 3) (l r : Vertex) : Phase →L[ℝ] Hb.Ends × ℝ :=
  let left := (dotProductB p).prod (strip l)
  let right := strip r
  ((left ∘L fst ℝ _ _).prod (right ∘L (fst ℝ _ _ + D g p ∘L snd ℝ _ _))).prod
    (dotProductB p ∘L snd ℝ _ _)

lemma flat_apply (g : Met) (p : V 3) (l r : Vertex) (b : Phase) :
    flat g p l r b =
      (((p ⬝ᵥ b.1, strip l b.1), strip r (b.1 + D g p b.2)), p ⬝ᵥ b.2) := rfl

lemma flat_inv [SectionAPI] {g : Met} {p : V 3} {l r : Vertex}
    (hl : Frame (g 0) p l) (hr : Frame (g 0) p r) : (flat g p l r).IsInvertible := by
  apply invertible (by simp [Phase, Hb.Ends, V])
  rintro ⟨x, y⟩ h
  rw [flat_apply] at h
  have hlx : (p ⬝ᵥ x, strip l x) = 0 := congrArg Prod.fst (congrArg Prod.fst h)
  have hrx : strip r (x + D g p y) = 0 := congrArg Prod.snd (congrArg Prod.fst h)
  have hy : p ⬝ᵥ y = 0 := congrArg Prod.snd h
  have hx : x = 0 := section_inj hl.toSeat (by rw [hl.section_eq, map_zero]; exact hlx)
  subst x
  rw [zero_add] at hrx
  have hd : D g p y = 0 := section_inj hr.toSeat (by
    rw [hr.section_eq, map_zero]; exact Prod.ext (vert_image hr.sliced hr.ne _) hrx)
  refine Prod.ext rfl (dotProduct_self_eq_zero.mp ?_)
  obtain ⟨c, hc⟩ := vert_factor hr.sliced hr.ne y
  rw [hc, hy]
  unfold D at hd
  rw [hd, tx_zero_zero]
  simp [bil]

lemma near_dot {x y : Hy (V 3)} {x₀ y₀} (hx : Near (𝓝 x₀) x) (hy : Near (𝓝 y₀) y) :
    Near (𝓝 (x₀ ⬝ᵥ y₀)) (x ⬝ᵥ y) := hx.tendsto.dotProduct hy

namespace Base

variable {m : Hy Snap} {M : ℝ} {g : Met} {p : V 3} {l r : Vertex}
  (h : Base m M g p l) (hr : End m g .past p r)
include h hr

lemma solve [SectionAPI] [LensAPI] {z : Hy Hb.Ends} {z₀} (hz : Near (𝓝 z₀) z) :
    ∃ (b : Hy Phase) (b₀ : Phase),
      Near (𝓝 b₀) b ∧ flat g p l r b₀ = (z₀, 0) ∧
      Ev (m.tangent m.t (openOut m b) = m.vector z) := by
  have hp : Near (𝓝 (flat g p l r)) (pack m) := by
    apply tendsto_clm
    intro b
    have hx := h.positionD h.ratio_end (Near.const b)
    rw [one_smul] at hx
    exact (((near_dot h.first.U (.const b.1)).prodMk
      (h.first.T.clm_apply (.const b.1))).prodMk (hr.T.clm_apply hx)).prodMk
      (near_dot h.src.snd (.const b.2))
  have hi := flat_inv (g := g) h.first.toFrame hr.toFrame
  have hc := (hi.contDiffAt_map_inverse (n := 0)).continuousAt
  refine ⟨(pack m).inverse (z, 0), _, Near.clm_apply ?_ (hz.prodMk (.const 0)),
    hi.self_apply_inverse _, ?_⟩
  · exact hc.tendsto.comp hp
  have hi' : Ev ((pack m).IsInvertible) :=
    hp.tendsto (ContinuousLinearEquiv.isOpen.mem_nhds hi)
  filter_upwards [hi'] with i hi
  rw [pack_tangent, hi.self_apply_inverse]

end Base

/-! ## Taking the actual view -/

/-- Angle differential at alignment. -/
def look (v : Vertex) (p y : V 3) : V 2 :=
  fun i => -(y ⬝ᵥ v.fromSection (0, Pi.single i 1)) / (p ⬝ᵥ v.fromSection (1, 0))

lemma look_smul (v : Vertex) (p : V 3) (c : ℝ) (y) :
    look v p (c • y) = c • look v p y := by
  funext i
  simp only [look, smul_dotProduct, Pi.smul_apply, smul_eq_mul, mul_neg, mul_div_assoc, neg_div]

lemma chartD [SectionAPI] {g : Met} {e : Phase} {v : Vertex} (ha : Aligned g e v) (y : Phase) :
    fderiv ℝ v.cut.chart e y = (v.sectionMap y.1, look v e.2 y.2) := by
  obtain ⟨c, rfl, hc⟩ := exists_curve e y
  apply ((ha.valid.cd_chart.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt _ hc).unique
  simp only [Function.comp_def, Cut.chart, Cut.omega, Vertex.d_cut_space]
  apply HasDerivAt.prodMk
  · exact v.sectionMap.hasFDerivAt.comp_hasDerivAt _ (hc.fst.sub_const _)
  apply hasDerivAt_pi.mpr
  intro i
  have dot (x) : HasDerivAt (fun t => (c t).2 ⬝ᵥ x) (y.2 ⬝ᵥ x) 0 := by
    have hd : HasDerivAt (fun t => (c t).2) y.2 0 :=
      (snd ℝ (V 3) (V 3)).hasFDerivAt.comp_hasDerivAt _ hc
    simpa only [dotProduct_zero, add_zero] using hd.dotProduct (hasDerivAt_const 0 x)
  have hp := ha.valid.pos.ne'
  rw [Cut.omega, Vertex.d_cut_space] at hp
  have hz := congrFun (congrArg Prod.snd ha.center) i
  simp only [Cut.chart, Cut.omega, Vertex.d_cut_space, Prod.snd_zero, Pi.zero_apply] at hz
  rw [div_eq_zero_iff] at hz
  have hd := (dot (v.fromSection (0, Pi.single i 1))).neg.div
    (dot (v.fromSection (1, 0))) hp
  simp only [Pi.neg_apply] at hd
  rw [hz.resolve_right hp, zero_mul, sub_zero, pow_two, mul_div_mul_right _ _ hp] at hd
  exact hd

def Snap.der (m : Snap) (v : Vertex) (z : Hb.Ends) : Hb.Phase :=
  m.player.viewD m.s (gi m.G) m.t m.u v m.q z.1.1 z.1.2 z.2

def Snap.strike (m : Snap) (z : Hb.Ends) := m.kick m.t m.q m.u (m.vector z)

lemma read_view [SectionAPI] {m : Snap} {v : Vertex}
    (h : Active m.toEnv m.t m.q) (hu : m.u ∈ m.p.span m.t)
    (ha : Aligned (gi m.G) m.here v) (z : Hb.Ends) :
    m.der v z = (v.sectionMap (m.strike z).1, look v m.here.2 (m.strike z).2) := by
  rw [← chartD ha]
  change m.s.r⁻¹ • fderiv ℝ (v.cut.chart ∘ m.state m.t m.u) _ _ =
    fderiv ℝ v.cut.chart m.here (m.s.r⁻¹ • _)
  unfold Snap.here at ha
  rw [fderiv_comp _ (ha.valid.cd_chart.differentiableAt (by decide))
    ((h.cd_state hu).differentiableAt (by decide)), map_smul]
  rfl

lemma Frame.near_angle [SectionAPI] {G p l} (h : Frame G p l)
    {v : Hy Vertex} (hv : Near (𝓝 l) (centered v))
    {q : Hy (V 3)} (hq : Near (𝓝 (dir p)) q)
    {x : Hy (V 3)} {y : V 3} (hy : p ⬝ᵥ y = 0) (hx : Near (𝓝 (fderiv ℝ dir p y)) x) :
    Near (𝓝 ((-aff G p) • strip l (fderiv ℝ (Bichar.vel G) p y))) (look v q x) := by
  apply tendsto_pi_nhds.mpr
  intro i
  have hn (d) : Near (𝓝 (l.fromSection d)) (v.fromSection d) :=
    ((Vertex.tendsto_axialMat hv h.toSeat.det_ne h.pos.ne').matrix_inv
      h.toSeat.axialMat_det_ne).matrix_mulVec tendsto_const_nhds
  rw [Pi.smul_apply, smul_eq_mul, ← h.angle y hy]
  apply (near_dot hx (hn _)).tendsto.neg.div (near_dot hq (hn _))
  rw [dir, smul_dotProduct, h.lift, smul_eq_mul, mul_one]
  exact inv_ne_zero (rad_pos_iff.mpr h.ne).ne'

structure Sees (m : Hy Snap) (l : Vertex) (v : Hy Vertex) : Prop where
  near : Near (𝓝 l) (centered v)
  time : Ev (v.x 0 = m.u)
  aligned : Ev (Aligned (gi m.G) m.here v)

namespace Base

variable [ChangeAPI] {m : Hy Snap} {M : ℝ} {g : Met} {p : V 3} {l : Vertex}
  (h : Base m M g p l)
include h

lemma here : Near (𝓝 (0, dir p)) m.here := by
  have hl : Near (𝓝 (normed (0, p))) (normed (m.flow m.u)) :=
    (cd_normed (n := 0) h.first.ne).continuousAt.tendsto.comp (h.flow h.ratio_mid)
  apply near_close hl
  have hb : Ev (dist m.here (normed (m.flow m.u)) ≤ m.s.b ^ (0.09 : ℝ)) :=
    h.near_state h.leg h.box h.ratio_mid.span
  vgrow [hb, h.base, h.tune.bend]

lemma sees : ∃ v, Sees m l v := by
  let z : Hy (V 4) := tx m.u m.here.1
  have hz : Ev (z ∈ Player.arena) := by
    have hx := (continuous_rad.tendsto _).comp h.here.fst
    simp only [rad_zero] at hx
    filter_upwards [hx.eventually (gt_mem_nhds (show (0 : ℝ) < 0.116 by norm_num))]
      with i hi
    show rad (sp (tx _ _)) < _
    rw [sp_tx]
    exact hi
  have hg : Near (𝓝 (g 0)) (gi m.G z) :=
    near_close (h.metric (h.elapsed h.ratio_mid) h.here.fst) (h.close z hz)
  have hp := h.first
  obtain ⟨F, he, hc, ha⟩ := hp.toSeat.track (p := dir p) rad_axis
    ⟨_, inv_pos.mpr (rad_pos_iff.mpr hp.ne), by rw [hp.axis_p]; rfl⟩
  have ht := hg.prodMk h.here.snd
  have hzero := Vertex.tendsto_x hp.vtx
  refine ⟨⟨z, F (gi m.G z, m.here.2), l.L⟩,
    Vertex.tendsto_mk hzero ?_ tendsto_const_nhds,
    .of_forall (tx_zero m.u m.here.1), ?_⟩
  · exact he ▸ hc.continuousAt.tendsto.comp ht
  filter_upwards [ht.tendsto.eventually ha, h.stage, hz] with i hi hs hz
  obtain ⟨hw, hm⟩ := hi (hs.actual.safe _ hz).sliced
  exact ⟨⟨hw.pos, hw.pull, hw.future, hw.sliced⟩, hp.unit, sp_tx .., hm⟩

variable [SectionAPI] [LensAPI]
  {r : Vertex} (hr : End m g .past p r)
  {v : Hy Vertex} (hv : Sees m l v)
include hr hv

/-- Actual linearized midpoint data, in terms of a model-limit
Jacobi field matching both endpoints. -/
lemma jacobi {z : Hy Hb.Ends} {z₀} (hz : Near (𝓝 z₀) z) :
    ∃ x y,
      let d := D g p y
      (((p ⬝ᵥ x, strip l x), strip r (x + d)), p ⬝ᵥ y) = (z₀, 0) ∧
      Near (𝓝 (l.sectionMap (x + (1 / 2 : ℝ) • d))) (m.der v z).1 ∧
      (Ev ((m.der v z).1 = 0) →
        Near (𝓝 ((-aff (g 0) p) • strip l d)) (m.len • (m.der v z).2)) := by
  obtain ⟨b, b₀, hb, hf, he⟩ := h.solve hr hz
  rw [flat_apply] at hf
  have hw : ‖m.vector z‖ ≲ 1 := by
    unfold Snap.vector Tune.L
    vgrow [limited hz, h.tune.cavity, h.early]
  obtain ⟨hpos, hang⟩ := h.diff h.leg h.box h.mid hw he
  have hrw : Ev (m.der v z = (v.sectionMap (m.strike z).1, look v m.here.2 (m.strike z).2)) := by
    filter_upwards [h.active h.leg h.box, h.ratio_mid.span, hv.aligned] with i ha hu hv
    exact read_view ha hu hv z
  refine ⟨b₀.1, b₀.2, hf, ?_, ?_⟩
  · have hx : Near (𝓝 (b₀.1 + (1 / 2 : ℝ) • D g p b₀.2)) (m.strike z).1 :=
      near_close ((h.positionD h.ratio_mid hb).congr ((h.lives h.ratio_mid).mono fun hh =>
        (hh.p_phaseD_fst _).symm)) hpos
    have hs := Vertex.tendsto_axialMat hv.near h.first.toSeat.det_ne h.first.pos.ne'
    refine Near.congr (x := v.sectionMap (m.strike z).1) ?_
      (hrw.mono fun hh => congrArg Prod.fst hh.symm)
    exact ((txCLE 2).symm.continuous.tendsto _).comp (hs.matrix_mulVec hx)
  intro hh
  have hx : Ev ((m.strike z).1 = 0) := by
    filter_upwards [hh, hrw, hv.aligned] with i hh hrw ha
    rw [hrw] at hh
    exact section_inj ha.seat (by rw [map_zero]; exact hh)
  have han : Near (𝓝 (fderiv ℝ dir p b₀.2)) (m.len • (m.strike z).2) :=
    near_close (h.projective h.ratio_mid hb) (hang hx)
  refine (h.first.near_angle hv.near h.here.snd (congrArg Prod.snd hf) han).congr ?_
  filter_upwards [hrw] with i hrw
  rw [look_smul, hrw]

lemma law {R : Mat 2 2} (hR : ∀ y, strip l y = R *ᵥ strip r y)
    {z : Hy Hb.Ends} {z₀} (hz : Near (𝓝 z₀) z) :
    (m.der v z).1.1 - z.1.1 ≺ 1 ∧
    ‖(2 : ℝ) • (m.der v z).1.2 - (z.1.2 + R *ᵥ z.2)‖ ≺ 1 ∧
    (Ev ((m.der v z).1 = 0) →
      ‖m.len • (m.der v z).2 + (-2 * aff (g 0) p) • z.1.2‖ ≺ 1) := by
  obtain ⟨x, y, he, hpos, hang⟩ := h.jacobi hr hv hz
  let d := D g p y
  have hz₀ : ((p ⬝ᵥ x, strip l x), strip r (x + d)) = z₀ := congrArg Prod.fst he
  subst z₀
  rw [h.first.section_eq, dotProduct_add, dotProduct_smul] at hpos
  have hd : p ⬝ᵥ D g p y = 0 := vert_image h.first.sliced h.first.ne y
  rw [hd, smul_zero, add_zero, map_add, map_smul] at hpos
  refine ⟨near_zero_iff.mp ?_, near_zero_iff.mp ?_, ?_⟩
  · simpa only [sub_self] using hpos.fst.sub hz.fst.fst
  · have hrz : Near (𝓝 (strip l x + strip l d)) (R *ᵥ z.2) := by
      rw [← map_add, hR]
      exact tendsto_const_nhds.matrix_mulVec hz.snd
    have hs := (((Near.const (2 : ℝ)).smul hpos.snd).sub (hz.fst.snd.add hrz)).norm
    have hs' : (2 : ℝ) • (strip l x + (1 / 2 : ℝ) • strip l d) -
        (strip l x + (strip l x + strip l d)) = 0 := by
      rw [smul_add, smul_smul]
      norm_num
      rw [two_smul, add_assoc, sub_self]
    simpa only [d, hs', norm_zero] using hs
  intro hh
  have hz' : strip l x + (1 / 2 : ℝ) • strip l d = 0 :=
    hpos.snd.unique ((Near.const 0).congr (hh.mono fun e => congrArg Prod.snd e.symm))
  have hs' : (-aff (g 0) p) • strip l d + (-2 * aff (g 0) p) • strip l x = 0 := by
    rw [eq_neg_of_add_eq_zero_left hz', smul_neg, smul_smul,
      show -2 * aff (g 0) p * (1 / 2) = -aff (g 0) p by ring, add_neg_cancel]
  have hs := ((hang hh).add ((Near.const (-2 * aff (g 0) p)).smul hz.fst.snd)).norm
  apply near_zero_iff.mp
  unfold d at hs'
  simpa only [hs', norm_zero] using hs

end Base

variable [ChangeAPI] [SectionAPI] [LensAPI]

lemma Short.result {m : Hy Snap} {M : ℝ} {g : Met} (h : Short m M g) :
    ∃ v, Player.MidView m.player m.s (gi m.G) m.t m.u m.q v := by
  obtain ⟨p, l, hl⟩ := h.limits .future
  have hb : Base m M g p l := ⟨h, hl⟩
  obtain ⟨r, hr⟩ := hb.second
  obtain ⟨R, hdet, hR⟩ := hl.matrix hr.toFrame (hl.upright.trans hr.upright.symm)
  obtain ⟨v, hv⟩ := hb.sees
  have hc : 0 < -2 * aff (g 0) p :=
    mul_pos_of_neg_of_neg (by norm_num) (aff_neg hl.sliced hl.ne)
  refine ⟨v, hv.time, hv.aligned, ?_, R, -2 * aff (g 0) p, limited (.const R),
    ?_, ?_, .of_forall hc, ?_⟩
  · apply near_zero_iff.mp
    have h₁ : Near (𝓝 l.E) v.E := by
      have := Vertex.tendsto_E hv.near
      exact this
    have h₂ := (h₁.sub (Vertex.tendsto_E hl.vtx)).norm
    rw [sub_self, norm_zero] at h₂
    exact h₂
  · ugrow [hdet]
  · ugrow [hc]
  intro w x y hw hx hy
  let z : Hy Hb.Ends := ((w, x), y)
  obtain ⟨z₀, hz⟩ := shadow (x := z) (by unfold z; vgrow [hw, hx, hy])
  have hn := hb.law hr hv hR hz
  exact hn

lemma Test.mid {a : Hy Env} {M : ℝ} (h : Test a M)
    {t : Hy Tick} {u : Hy ℝ} {q : Hy Hb.Ends}
    (ht : Ev (a.s.Step t)) (hu : Ev (a.p.Mid a.s t u)) (hq : Ev (a.Open q)) :
    ∃ v, Player.MidView a.player a.s (gi a.G) t u q v := by
  obtain ⟨g, hg⟩ := h.limit (a.p.stamp t)
  exact Short.result (m := ⟨a, t, q, u⟩) (M := M) (g := g) ⟨h, hg, ht, hu, hq⟩

end

/-!
# Assembly of the playing data

The legs, chosen as physical solvers, depend continuously on the
parameters. Indeed the launch is the inverse of a joint map by the
ordinary generating-function relation; near a reference launch,
including at nearby parameters, it is still a left inverse by sharp
midpoint comparisons and uniqueness. The implicit function theorem
thus gives continuity with jets.

For the assembly we also collect the tests already proved and set up
the ultrafilter arguments on the parameter family.
-/

open SmoothBranching SmoothBranching.Rig

open Set Filter SmoothBranching.Bichar SmoothBranching.Ultra
open SmoothBranching.Cyl (Fabric met gi)
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

/-! ## Single layout -/

structure Reaches (a : Env) (t : Tick) (q : Hb.Ends) : Prop extends Active a t q where
  near : a.player.Near a.m a.s (gi a.d.g) (gi a.G) t q
  jet :
    jnorm 6 (fun w => a.player.E t w - a.player.E t 0 - a.p.gain t * w.1.1) q ≤
      a.s.b ^ 900000

structure Done (a : Env) (t : Tick) : Prop where
  charts (k) : Global a t k
  solution : a.solution (a.leg t) (a.player.E t)
  reaches {q} : a.Open q → Reaches a t q

structure Book (a : Env) : Prop extends Stage a where
  done {t} : a.s.Leg t → Done a t

lemma Test.book [ChangeAPI] {a : Hy Env} {M : ℝ} (h : Test a M) : Ev (Book a) := by
  have hd : Ev (∀ t, a.s.Leg t → Done a t) := by
    refine ev_forall.mpr fun t => ev_imp.mpr fun ht => ?_
    have hc : Ev (∀ k, Global a t k) := ev_forall.mpr (h.global_ok ht)
    have hr : Ev (∀ q, a.Open q → Reaches a t q) := by
      refine ev_forall.mpr fun q => ev_imp.mpr fun hq => ?_
      filter_upwards [h.active ht hq, h.near ht hq, h.jet ht hq] with i ha hn hj
        using ⟨ha, hn, hj⟩
    filter_upwards [hc, h.sol ht, hr] with i hc hs hr using ⟨hc, hs, hr _⟩
  filter_upwards [h.stage, hd] with i hs hd using ⟨hs, hd _⟩

namespace Stage

variable {a : Env} (h : Stage a)
include h

lemma b_lt : a.s.b < 1 := h.small.trans_lt (by norm_num)

lemma box {q} (hq : ‖q‖ ≤ a.s.box) : a.Open q :=
  hq.trans_lt (one_div_lt_one_div_of_lt (pow_pos h.good.b_pos _)
    (pow_lt_pow_right_of_lt_one₀ h.good.b_pos h.b_lt (by decide)))

end Stage

namespace Book

variable {a : Env} (h : Book a)
include h

lemma reaches {t q} (ht : a.s.Leg t) (hq : ‖q‖ ≤ a.s.box) : Reaches a t q :=
  (h.done ht).reaches (h.box hq)

variable [ChangeAPI]

lemma valid : a.player.Valid a.s (gi a.G) where
  toValid := h.drum
  echo_cut := h.cut_echo
  echo_E := h.E_echo
  safe := h.actual.safe
  cd := h.actual.cd
  echo := h.actual.echo
  charts ht k := ((h.done ht).charts k).cut
  center := h.center
  coord_T _ _ _ := congrArg Prod.snd (h.cut_at ..)
  gate _ hn y := congrArg Prod.fst (h.gate hn y)
  lin_error := h.error
  leg ht hq := (h.reaches ht hq).leg
  flies ht hq := (h.reaches ht hq).flies
  through ht hq := (h.reaches ht hq).through
  cd_E ht hq := (h.reaches ht hq).sol.cd
  jet ht hq := (h.reaches ht hq).jet

lemma pulses : a.player.Pulses a.s a.P a.β a.shim where
  corner {t} ht := by
    obtain ⟨A, hA, hh⟩ := h.pulse_data ht
    exact ⟨A, _, hA, hh,
      h.hit (h.good.score.outgoing_corner ht) ht (a.s.place_outgoing t),
      h.hit (h.good.score.incoming_corner ht) ht (a.s.place_incoming t)⟩
  delay ht := h.delay_of ht (h.done ht).solution

end Book

lemma Test.live [ChangeAPI] {a : Hy Env} {M : ℝ} (h : Test a M) :
    Live a.player a.m a.s (gi a.d.g) (gi a.G) where
  near := h.book.mono fun hb _ ht _ hq => (hb.reaches ht hq).near
  outer hl ht ho := h.outer ht ho hl
  tiny hl ht := h.tiny ht hl

lemma Test.style [ChangeAPI] [SectionAPI] [LensAPI] {a : Hy Env} {M : ℝ} (h : Test a M) :
    Player.Style a.player a.s M (gi a.G) where
  toStyle := h.drum
  mid ht hu hq := h.mid ht hu ((h.stage.and hq).mono fun hh => hh.1.box hh.2)

/-! ## Near launches -/

def Env.returnMap (a : Env) (t : Tick) := a.player.flight (gi a.G) t

def Env.joint (a : Env) (t : Tick) := Hb.joint (a.returnMap t)
def Env.halfway (a : Env) (t : Tick) (d : Hb.Phase) :=
  pRay (gi a.G) (a.p.stamp t) (a.lift t d) (a.p.middle t)

def Env.error (a : Env) (t : Tick) (d : Hb.Phase) :=
  dist (a.halfway t d) (a.wick t (a.p.middle t))

lemma Reaches.error {a : Env} {t q} (h : Reaches a t q) :
    a.error t (a.toss t q) < a.s.b ^ 20000 :=
  (h.near.sharp (Or.inl (h.mid_center h.ht))).trans_lt
    (pow_lt_pow_right_of_lt_one₀ h.good.b_pos h.b_lt (by decide))

lemma read_start {a : Env} {t} (hc : (a.cut t .future).Global) {d}
    (hd : a.Goes t (a.lift t d)) :
    (a.cut t .future).chart (normed (a.lift t d)) = d :=
  ((a.cut t .future).chart_rescale
    (inv_ne_zero (rad_pos_iff.mpr hd.lives.start.2).ne') _).trans (hc.there d.1).chart

lemma Book.left {a : Env} (h : Book a) {t} (ht : a.s.Leg t) {d}
    (hd : a.Goes t (a.lift t d)) (he : a.error t d ≤ a.s.b ^ 20000)
    (ho : a.Open (a.joint t d)) : a.toss t (a.joint t d) = d := by
  have hr := (h.done ht).reaches ho
  have hnorm : normed (a.lift t d) = normed (a.lift t (a.toss t (a.joint t d))) :=
    hr.near.unique hd (hr.row.there d.1).eq rfl he
  calc
    _ = (a.cut t .future).chart (normed (a.lift t (a.toss t (a.joint t d)))) :=
      (read_start hr.row hr.through).symm
    _ = d := by rw [← hnorm]; exact read_start hr.row hd

/-! ## Continuous dependence -/

namespace MetricFamily

variable {K : Set Param} {s : Tune} {g : Param → Fabric}
  (h : MetricFamily K s g) {x : Param} (hx : x ∈ K)
include h hx

lemma base : BaseLimit (𝓝[K] x) (fun y => gi (g y)) (gi (g x)) Player.inner where
  op := inner_open
  regular _ hz := h.safe hx _ (inner_arena hz)
  eventually_regular z hz := by
    filter_upwards [tendsto_fst.eventually self_mem_nhdsWithin,
      tendsto_snd.eventually (inner_open.eventually_mem hz)]
      with y hy hu using h.safe hy _ (inner_arena hu)
  metric _ hz := (h.metric x hx _ (inner_arena hz)).of_le (by decide)

lemma lite : Lite (𝓝[K] x) (fun y => gi (g y)) (gi (g x)) Player.inner :=
  (plus_of_tends (h.base hx) fun _ hz =>
    (h.metric x hx _ (inner_arena hz)).of_le (by decide)).toLite

variable {u v : ℝ} {e : Phase} (hr : Through (gi (g x)) Player.inner u e v)
include hr

lemma rays : TendsCAt 6 (𝓝[K] x) (fun y => inputs (ray (gi (g y))))
    (inputs (ray (gi (g x)))) (u, e, v) :=
  (hr.lives.tends (by decide) (by decide)
    (fun _ hw => (h.metric x hx _ (inner_arena (hr.mem _ hw))).of_le (by decide))
    (fun _ hw => (h.base hx).eventually_regular _ (hr.mem _ hw))).1

lemma proj : TendsCAt 6 (𝓝[K] x) (fun y => inputs (pRay (gi (g y))))
    (inputs (pRay (gi (g x)))) (u, e, v) :=
  (h.rays hx hr).post (cd_normed hr.lives.finish.2)

end MetricFamily

structure Works (F : Farm) : Prop extends Charts F where
  book {x} : x ∈ F.K → Book (F.run x)

namespace Works

variable {F : Farm} (h : Works F) {x : Param} (hx : x ∈ F.K)
include h hx

local notation "a₀" => F.run x
local notation "loc" => 𝓝[F.K] x

lemma stamp {t} (ht : F.s.Post t) :
    Tendsto (fun y => (F.run y).p.stamp t) loc (𝓝 ((a₀).p.stamp t)) :=
  tendsto_pi_nhds.mp (Vertex.tendsto_x (h.model.drum.v ht x hx)) 0

variable {t : Tick} (ht : F.s.Leg t)
include ht

lemma left : Tendsto (fun y => (F.run y).p.stamp t) loc (𝓝 ((a₀).p.stamp t)) :=
  h.stamp hx (post_tip ht .future)

lemma right : Tendsto (fun y => (F.run y).p.stamp t.succ) loc (𝓝 ((a₀).p.stamp t.succ)) :=
  h.stamp hx (post_tip ht .past)

lemma middle : Tendsto (fun y => (F.run y).p.middle t) loc (𝓝 ((a₀).p.middle t)) :=
  ((h.left hx ht).add (h.right hx ht)).div_const 2

lemma cut (k : Half) (y : V 3) :
    Cut.Tends (6 + 1) loc (fun z (_ : ℝ) => (F.run z).cut t k) (fun _ => (a₀).cut t k) 0 y :=
  ⟨tendsCAt_id.snd.andThen ((h.coord hx ht k _).of_le (by decide)),
    tendsCAt_id.snd.andThen ((h.space hx ht k _).of_le (by decide))⟩

lemma lift (d : Hb.Phase) :
    TendsCAt 6 loc (fun z => (F.run z).lift t) ((a₀).lift t) d :=
  ((tendsCAt_fixed (c := (0 : ℝ))).prodMk tendsCAt_id).andThen
    ((h.cut hx ht .future _).ofChart ((h.charts hx ht .future).cut.there d.1))

lemma wick : Tendsto (fun z => (F.run z).wick t ((F.run z).p.middle t))
    loc (𝓝 ((a₀).wick t ((a₀).p.middle t))) := by
  have hb := h.book hx
  have hu := hb.mid_span ht (hb.mid_center ht)
  have hi : pit ⊆ Player.inner :=
    fun _ hz => lt_of_le_of_lt hz (by norm_num : (0.113 : ℝ) < 0.114)
  have htends := (h.model.metric.proj hx
    (((hb.wick.through ht).sub (hb.span ht ▸ hu)).mono hi)).tendsto_apply
    ((h.left hx ht).prodMk_nhds ((h.model.wick.src ht x hx).prodMk_nhds (h.middle hx ht)))
  exact htends

lemma inputs (d : Hb.Phase) {w : ℝ} {u : Param → ℝ} (hu : Tendsto u loc (𝓝 w)) :
    TendsCAt 6 loc
      (fun z d => ((F.run z).p.stamp t, (F.run z).lift t d, u z))
      (fun d => ((a₀).p.stamp t, (a₀).lift t d, w)) d :=
  (tendsCAt_const (h.left hx ht)).prodMk ((h.lift hx ht d).prodMk (tendsCAt_const hu))

variable {q : Hb.Ends} (hq : ‖q‖ ≤ F.s.box)
include hq

local notation "d₀" => Env.toss a₀ t q

lemma goes :
    ∀ᶠ z in loc ×ˢ 𝓝 d₀, (F.run z.1).Goes t ((F.run z.1).lift t z.2) :=
  (tendsto_fst.prodMk (h.inputs hx ht (d₀) (h.right hx ht)).tendsto).eventually
    ((h.place.metric.lite hx).eventually_through ((h.book hx).reaches ht hq).through)

lemma error :
    ∀ᶠ z in loc ×ˢ 𝓝 d₀, (F.run z.1).error t z.2 < F.s.b ^ 20000 := by
  have hr := (h.book hx).reaches ht hq
  have hm := (h.inputs hx ht d₀ (h.middle hx ht)).andThen
    (h.place.metric.proj hx (hr.sub (hr.mid_span ht (hr.mid_center ht))))
  have he := hm.tendsto.dist ((h.wick hx ht).comp tendsto_fst)
  have he' := he.eventually (gt_mem_nhds hr.error)
  exact he'

variable [ChangeAPI]

lemma returns : TendsCAt 6 loc (fun z => (F.run z).returnMap t) ((a₀).returnMap t) d₀ := by
  have hr := (h.book hx).reaches ht hq
  have he := (h.inputs hx ht d₀ (h.right hx ht)).andThen
    (h.place.metric.rays hx hr.through)
  have hc := ((tendsCAt_fixed (c := (0 : ℝ))).prodMk he).andThen
    ((h.cut hx ht .past _).chart hr.flies.finish.pos.ne')
  exact hc

lemma joint : TendsCAt 6 loc (fun z => (F.run z).joint t) ((a₀).joint t) d₀ :=
  tendsCAt_id.fst.prodMk (h.returns hx ht hq).fst.snd

lemma constant : (a₀).joint t d₀ = q :=
  ((h.book hx).reaches ht hq).leg.joint_eq

lemma inverse :
    ∀ᶠ z in loc ×ˢ 𝓝 d₀, (F.run z.1).toss t ((F.run z.1).joint t z.2) = z.2 := by
  have hj := (h.joint hx ht hq).tendsto.norm
  rw [h.constant hx ht hq] at hj
  filter_upwards [tendsto_fst.eventually self_mem_nhdsWithin,
    h.goes hx ht hq, h.error hx ht hq, hj.eventually (gt_mem_nhds ((h.book hx).box hq))]
    with z hz hg he ho using (h.book hz).left ht hg he.le ho

lemma toss : TendsCAt 6 loc (fun z => (F.run z).toss t) ((a₀).toss t) q := by
  have hl := ((h.book hx).reaches ht hq).leg
  rw [← h.constant hx ht hq]
  exact (h.joint hx ht hq).inverse (by decide) hl.invertible (h.inverse hx ht hq) hl.left

lemma E : TendsCAt 6 loc (fun z => (F.run z).player.E t) ((a₀).player.E t) q := by
  have he := ((h.toss hx ht hq).andThen (h.returns hx ht hq)).fst.fst
  refine he.congr ?_ ?_
  · have ho : ∀ᶠ u in 𝓝 q, (a₀).Open u :=
      (continuous_norm.tendsto q).eventually (gt_mem_nhds ((h.book hx).box hq))
    filter_upwards [tendsto_fst.eventually self_mem_nhdsWithin, tendsto_snd.eventually ho]
      with z hz ho
    exact congrArg (fun u => u.1.1) (((h.book hz).done ht).reaches ho).leg.eq
  · filter_upwards [((h.book hx).reaches ht hq).leg.germ] with u hu
    exact congrArg (fun u => u.1.1) hu

end Works

def Farm.band (F : Farm) (x : Param) : Player := (F.run x).player

lemma Works.family [ChangeAPI] {F : Farm} (h : Works F) :
    PlayerFamily F.K F.band F.s F.P F.β F.shim (fun x => gi (F.G x)) where
  valid hx := (h.book hx).valid
  pulses hx := (h.book hx).pulses
  family := {
    toFamily := h.model.drum
    metric := h.place.metric.metric
    coord := fun ht _ hx _ _ => (h.coord hx ht _ _).of_le (by decide)
    space := fun ht _ hx _ _ => (h.space hx ht _ _).of_le (by decide)
    E := fun ht hq _ hx => h.E hx ht hq
  }

/-! ## Ultrafilter assembly -/

structure Complete (F : Hy Farm) (M : ℝ) : Prop where
  tune : Tune.Style F.s
  M_min : 2 ≤ M
  model : Ev (ModelFamily F.K F.p F.m F.s F.d F.index F.P F.β F.shim)
  style : ∀ x : Hy Param, Ev (x ∈ F.K) → Style (F.p x) (F.m x) F.s M (F.d x)
  pos : Ev (0 < F.B)
  huge : 1 ≺[Budget.level 1] F.B
  place : Ev (PlacementFamily F.K F.s F.d F.B F.H F.G)
  close : ∀ (x : Hy Param) (z : Hy (V 4)), Ev (x ∈ F.K) → Ev (z ∈ Player.arena) →
    dist (gi (F.G x) z) (gi (F.d x).g z) ≺ 1

namespace Complete

variable {F : Hy Farm} {M : ℝ} (h : Complete F M)
include h

lemma test {x : Hy Param} (hx : Ev (x ∈ F.K)) : Test (F.run x) M := by
  refine ⟨h.style x hx, ?_, h.tune, h.M_min, h.pos, h.huge, fun z => h.close x z hx⟩
  have ha : Ev (∀ t, F.s.Corner t → (F.p x).z t ∈ Player.arena) := by
    refine ev_forall.mpr fun t => ev_imp.mpr fun ht => ?_
    have hz := location (h.style x hx).setting h.tune ht
    have hp := (continuous_rad.tendsto _).comp hz
    exact hp.eventually (gt_mem_nhds (by rw [rad_zero]; norm_num))
  have hb : Ev (F.s.b ≤ 1 / 2) := by ugrow [h.tune.bend]
  have he : Ev (F.s.a ≤ 1 / 10) := by ugrow [h.tune.cavity]
  filter_upwards [h.tune.good, h.model, h.place, hx, ha, hb, he] with i hg hm hp hx ha hb he
  exact ⟨hm.ready hx, hm.metric.bg hx, hp.metric.bg hx, hp.power hx, hp.phases hx,
    hg, ha _, fun ht => Cyl.inside_frame (arena_inside (ha _ ht)), hb, he⟩

lemma works [ChangeAPI] : Ev (Works F) := by
  have hb : Ev (∀ x ∈ F.K, Book (F.run x)) :=
    ev_forall.mpr fun _ => ev_imp.mpr fun hx => (h.test hx).book
  filter_upwards [h.model, h.place, hb] with i hm hp hb
  exact ⟨⟨hm, hp, fun hx => (hb _ hx).toStage,
    fun hx ht => ((hb _ hx).done ht).charts⟩, hb _⟩

end Complete

theorem makeAPI [ChangeAPI] [LensAPI] [SectionAPI] : API where
  play {K p m s M d index P β shim B H G} tune hm model style pos huge place close := by
    let F : Hy Farm := ⟨K, s, p, m, d, index, P, β, shim, B, H, G⟩
    have h : Complete F M := ⟨tune, hm, model, style, pos, huge, place, close⟩
    refine ⟨F.band, h.works.mono (fun hw => ⟨fun _ => rfl, hw.family⟩), ?_⟩
    intro x hx
    have ht := h.test (x := x) hx
    exact ⟨ht.style, ht.live⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] Stabilization.Branching.Rig.Play.makeAPI

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Play
