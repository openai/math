module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Strong.Tracks
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Hinge.Strong

/-!
# The banks at mid-leg (Nh)

The banks already have a contraction rate for a full period at any one leg
(`Show.Run`). Here we translate this to differential statements at any
candidate hinge on the bridge orbit. In particular any vector along a bank,
varying the transverse endpoint at fixed zero label, is transverse in the
sense of belonging to the contact plane. We use the fact that the bridge
returns with **full** frequency, so a longitudinal component wouldn't
decay.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Strong

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped VacuumCollapse.Extensions.Matrix

open Code Bichar Set Filter
open Hb hiding Phase
open scoped Matrix Matrix.Norms.Elementwise Topology ContDiff
sb_fix_matrix

open Hinge (Endom)
open Act

theorem chart_cd {v : Vertex} {e : Phase} (h : v.cut.Valid e) :
    ContDiffAt ℝ 2 v.cut.chart e := by
  have hc : Cut.Tends (2+1) (pure ()) (fun _ (_ : ℝ) => v.cut) (fun _ => v.cut) 0 e.1 :=
    Cut.tends_fixed v.cd_cut_coord.contDiffAt v.cd_cut_space.contDiffAt
  exact (((tendsCAt_fixed (c := (0:ℝ))).prodMk tendsCAt_id).andThen
    (hc.chart h.pos.ne')).contDiffAt

/-- View derivative on leg variations, divided by pulse width. -/
def Show.gaze (a : Show) (t : Tick) (v : Vertex) : Ends →L[ℝ] Hb.Phase :=
  a.s.r⁻¹ • fderiv ℝ (a.p.view a.g t (v.x 0) v) (a.X.chord t)

structure MidOrbit where
  a : Show
  j : Node
  i : ℤ
  v : Vertex

namespace MidOrbit

variable (m : MidOrbit)

def t : Tick := cy m.j m.i

def state : Ends → Phase := m.a.p.state m.a.g m.t (m.v.x 0)

def view : Ends → Hb.Phase := m.v.cut.chart ∘ m.state

def q : Ends := m.a.X.chord m.t

def axis : Phase := ray m.a.g 0 (m.a.bridge m.j) (m.v.x 0)

def bounce : Hb.Phase → Hb.Phase := m.v.bounce m.a.s.P m.a.g

def Y : Spindle := m.a.Y m.j

def curve : ℝ → Hb.Phase := m.view ∘ m.Y.center m.i

def base (s : End) := m.a.hub m.j s m.i 0

def bank (s : End) (x : V 2) := m.Y.bank s m.i (0, x)

def jac (s : End) : V 2 →L[ℝ] Ends := fderiv ℝ (m.bank s) (m.base s)

def A := m.a.gaze m.t m.v

def W (s : End) := m.A.comp (m.jac s)

def rate : ℝ := (1/2:ℝ) ^ m.a.s.N

structure Good : Prop extends m.a.Done where
  node : m.j ∈ m.a.s.c.nodes
  here : m.a.s.Here m.t
  isMid : m.a.p.Mid m.a.s m.t (m.v.x 0)
  aligned : Aligned m.a.g (m.state m.q) m.v

namespace Good

variable {m} (h : m.Good)
include h

theorem step : m.a.s.Step m.t := h.node
theorem l : m.a.s.Leg m.t := h.node

theorem trip : ClosedRay m.a.s.P m.a.g (m.a.bridge m.j) := h.closed h.node

theorem reg : Through m.a.g {z | ContDiffAt ℝ 4 m.a.g z} 0 (m.a.bridge m.j) m.a.s.P :=
  (h.loop h.node).through.mono fun _ hz =>
    (h.player.cd _ (inner_arena hz)).of_le (m := 4) (by decide)

theorem stock_q : m.a.Stock m.t m.q := h.safe h.l

theorem time : m.v.x 0 ∈ m.a.span m.t :=
  Ioo_subset_Icc_self (h.mid h.l h.isMid)

theorem inside : m.v.x 0 ∈ Ioo 0 m.a.s.P := by
  have hs := (h.stamp_cy_mono h.node).monotone
  have hlo : 0 ≤ m.a.p.stamp m.t := h.player.zero h.node ▸ hs h.here.1
  have hup : m.a.p.stamp m.t.succ ≤ m.a.s.P := by
    have e : m.a.p.stamp (cy m.j m.a.s.N) = m.a.s.P := by
      simpa using h.seam_stamp h.node 1
    rw [← e]
    exact hs (Int.add_one_le_iff.mpr h.here.2)
  exact Ioo_subset_Ioo hlo hup (h.mid h.l h.isMid)

theorem axis : normed m.axis = m.state m.q :=
  h.stock_q.along (h.cy_visit h.node m.i) h.time

theorem aligned_axis : Aligned m.a.g m.axis m.v := by
  obtain ⟨k, hk, he⟩ := scales ((congrArg normed h.axis).symm.trans (normed_normed _))
  obtain ⟨μ, hμ, he'⟩ := h.aligned.aim
  rw [he]
  exact ⟨h.aligned.seat, h.aligned.scale, h.aligned.pos, _, mul_pos hk hμ,
    by rw [rescale_snd, he', smul_smul]⟩

section
variable [EndAPI] [SectionAPI]

private theorem home : Lives m.a.g (m.v.x 0) (m.v.cut.ofChart 0) (m.v.x 0 + m.a.s.P) ∧
    ray m.a.g (m.v.x 0) (m.v.cut.ofChart 0) (m.v.x 0 + m.a.s.P) = m.v.cut.ofChart 0 := by
  have v := h.aligned_axis.valid
  have hp := inv_pos.mpr v.pos
  rw [← h.aligned_axis.center, v.ofChart, lives_rescale hp, ray_rescale hp]
  refine ⟨(h.trip.complete _).changeStart (h.trip.complete _), congrArg _ ?_⟩
  exact ((h.trip.complete _).comp (h.trip.complete _)).trans (h.trip.periodic_ray _)

private theorem flies :
    Cut.Flies m.a.g (m.v.x 0) (m.v.x 0 + m.a.s.P) m.v.cut m.v.cut 0 := by
  have ht : m.v.cut.There (0 : Hb.Phase).1 := (global_cut h.aligned.seat).there _
  exact ⟨ht, h.home.1, by rw [h.home.2]; exact ht.valid⟩

theorem bounce_zero : m.bounce 0 = 0 := by
  rw [MidOrbit.bounce, Vertex.bounce, Cut.flight, h.home.2]
  exact h.flies.start.chart

theorem diff : DifferentiableAt ℝ m.bounce 0 :=
  (h.flies.finish.cd_chart.comp (f := fun d => ray _ _ (m.v.cut.ofChart d) _) 0
    ((cd_phase h.home.1.cd1).comp _ h.flies.start.cd_ofChart)).differentiableAt one_ne_zero

theorem alpha (d : Hb.Phase) :
    (fderiv ℝ m.bounce 0 d).1.1 = d.1.1 := by
  have e := h.flies.freq d
  rw [h.home.2, h.flies.start.omega, one_mul] at e
  change pair (m.bounce 0) (fderiv ℝ m.bounce 0 d) = _ at e
  simpa [h.bounce_zero, pair] using e

end

private theorem transport {p r} (hp : m.a.Stock m.t p) (hr : m.a.Stock m.t r)
    (z : m.a.Skim m.j m.i p (m.i + m.a.s.N) r)
    (v : m.v.cut.Valid (m.state p)) :
    m.bounce (m.view p) = m.view r := by
  have he : cy m.j (m.i + m.a.s.N) = m.a.s.shift 1 m.t := by
    rw [Score.shift, one_mul]; rfl
  unfold Show.Skim Visit at z
  rw [he, h.stamp_shift h.l.start, h.start_shift h.l, Int.cast_one, one_mul] at z
  have hend : m.a.Reach (m.a.p.stamp m.t + m.a.s.P) (m.a.p.start m.t r)
      (m.v.x 0 + m.a.s.P) (m.state r) :=
    ⟨(lives_shift _).mp (by rw [h.player.echo]; exact (hr.state h.time).lives),
     by rw [← pRay_shift, h.player.echo]; exact (hr.state h.time).wave⟩
  have hall : m.a.Reach (m.v.x 0) (m.state p) (m.v.x 0 + m.a.s.P) (m.state r) :=
    (hp.state h.time).symm.trans (z.trans hend)
  obtain ⟨k, hk, he⟩ := scales hall.wave
  have ho := inv_pos.mpr v.pos
  rw [bounce, Vertex.bounce, view, Function.comp_apply, Function.comp_apply, Cut.flight,
    v.ofChart, ray_rescale ho, Cut.chart_rescale _ ho.ne', he, Cut.chart_rescale _ hk.ne']

theorem cd_state : ContDiffAt ℝ 2 m.state m.q :=
  (h.stock_q.cd_state h.time).of_le (by decide)

theorem spindle' : m.Y.Good m.a.X m.j m.a.K m.a.κ :=
  h.spindle h.node

theorem center_eq : m.Y.center m.i 0 = m.q :=
  h.spindle'.chord m.i

theorem cd_center : ContDiffAt ℝ 2 (m.Y.center m.i) 0 :=
  h.spindle'.cd_center m.i h.good.zero_small

theorem bounds (s : End) :
    m.Y.Bounds m.a.X m.j m.a.K m.a.κ s m.i (0, m.base s) :=
  h.spindle'.bounds s m.i (h.spindle'.root_mem _ _ h.good.zero_small)

theorem bank_eq (s : End) : m.bank s (m.base s) = m.q :=
  (h.spindle'.root_eq s m.i h.good.zero_small).trans h.center_eq

theorem bank_stock' {s : End} {x : V 2} (hx : ‖x‖ ≤ m.a.k.R) :
    m.a.Stock m.t (m.bank s x) :=
  h.bank_stock h.node ⟨h.good.zero_small, hx⟩ s m.i

theorem diff_bank (s : End) : DifferentiableAt ℝ (m.bank s) (m.base s) :=
  ((h.bounds s).cd.comp (f := fun x => (0, x)) _ (contDiffAt_const.prodMk contDiffAt_id)
    ).differentiableAt one_ne_zero

theorem base_lt (s : End) : ‖m.base s‖ < m.a.k.R :=
  h.root_lt h.node h.good.zero_small _ _

theorem jac_outer (s : End) (v : V 2) : outer s (m.jac s v) = v := by
  have he : ∀ᶠ x in 𝓝 (m.base s), outer s (m.bank s x) = x := by
    filter_upwards [continuous_norm.continuousAt.eventually (gt_mem_nhds (h.base_lt s))] with x hx
    exact (h.spindle'.bounds _ _ ⟨h.good.zero_small, le_of_lt hx⟩).outer_eq
  have hd := (h.diff_bank s).hasFDerivAt
  cases s
  · exact DFunLike.congr_fun (hd.fst.snd.unique ((hasFDerivAt_id _).congr_of_eventuallyEq he)) v
  · exact DFunLike.congr_fun (hd.snd.unique ((hasFDerivAt_id _).congr_of_eventuallyEq he)) v

theorem jac_hand (s : End) (v : V 2) : ‖hand s (m.jac s v)‖ ≤ m.a.κ * ‖v‖ := by
  have he : hand s (m.jac s v) = fderiv ℝ (m.Y.feed s m.i) (0, m.base s) (0, v) := by
    have hd := ((h.bounds s).cd_feed.differentiableAt one_ne_zero).hasFDerivAt.comp (m.base s)
      ((hasFDerivAt_const (0:ℝ) _).prodMk (hasFDerivAt_id _))
    have hb := (h.diff_bank s).hasFDerivAt
    cases s
    · exact DFunLike.congr_fun (hb.snd.unique hd) v
    · exact DFunLike.congr_fun (hb.fst.snd.unique hd) v
  rw [he]; exact (h.bounds s).contraction v

theorem jac_bound (s : End) (v : V 2) : ‖m.jac s v‖ ≤ m.a.K * ‖v‖ := by
  have e := ((h.bounds s).cd.differentiableAt one_ne_zero).hasFDerivAt.comp (m.base s)
    ((hasFDerivAt_const (0:ℝ) _).prodMk (hasFDerivAt_id _))
  rw [show m.jac s = _ from e.fderiv]
  apply ((fderiv ℝ (m.Y.bank s m.i) _) |>.le_opNorm (0, v)).trans
  rw [Prod.norm_def, norm_zero, max_eq_right (norm_nonneg _)]
  exact mul_le_mul_of_nonneg_right (h.bounds s).derivative (norm_nonneg _)

private theorem run_zero : m.a.Run m.j m.i 0 (m.i + m.a.s.N) 0 := by
  have e := (h.spindle h.node).zero
  simpa only [e] using h.period h.node h.good.zero_small (e.symm ▸ h.good.zero_small) m.i

private theorem base_period (s : End) :
    m.a.hub m.j s (m.i + m.a.s.N) 0 = m.base s := by
  change outer s (m.Y.center _ _) = outer s (m.Y.center _ _)
  rw [h.spindle'.periodic]

theorem rate_lt : m.rate < 1 :=
  zpow_lt_one₀ (by norm_num) (by norm_num) h.score.N_pos

variable [SectionAPI]

theorem valid : ∀ᶠ p in 𝓝 m.q, m.v.cut.Valid (m.state p) :=
  h.cd_state.continuousAt.eventually h.aligned.valid.eventually

theorem view_q : m.view m.q = 0 := h.aligned.center

theorem cd_view : ContDiffAt ℝ 2 m.view m.q :=
  (chart_cd h.aligned.valid).comp _ h.cd_state

theorem cd_curve : ContDiffAt ℝ 2 m.curve 0 :=
  (show ContDiffAt ℝ 2 m.view _ from h.center_eq.symm ▸ h.cd_view).comp _ h.cd_center

theorem curve_zero : m.curve 0 = 0 := by
  rw [curve, Function.comp_apply, h.center_eq, h.view_q]

theorem invariant : ∀ᶠ t in 𝓝 0, m.bounce (m.curve t) = m.curve (m.Y.f t) := by
  have ht := h.cd_center.continuousAt.tendsto
  rw [h.center_eq] at ht
  filter_upwards [ht.eventually h.valid, h.period_labels h.node] with t hv ht
  apply h.transport (h.center_stock h.node ht.1 _) (h.center_stock h.node ht.2 _) _ hv
  have hs := h.skim_center h.node (h.period h.node ht.1 ht.2 m.i) ht.1 ht.2
  rwa [(h.spindle h.node).periodic] at hs

theorem deriv_curve :
    m.A (deriv (m.Y.center m.i) 0) = m.a.s.r⁻¹ • deriv m.curve 0 := by
  rw [curve, deriv, deriv, fderiv_comp 0
      (h.center_eq.symm ▸ h.cd_view.differentiableAt (by decide))
      (h.cd_center.differentiableAt (by decide)), h.center_eq]
  rfl

variable [EndAPI]

private theorem passage {s : End} {f g : V 2 → V 2} {F G : Endom}
    (hf : f (m.base s) = m.base s) (hg : g (m.base s) = m.base s)
    (df : HasFDerivAt f F (m.base s)) (dg : HasFDerivAt g G (m.base s))
    (hp : ∀ x, ‖x‖ ≤ m.a.k.R → m.a.Skim m.j m.i (m.bank s (f x)) (m.i + m.a.s.N)
      (m.bank s (g x))) (v : V 2) :
    fderiv ℝ m.bounce 0 (m.W s (F v)) = m.W s (G v) := by
  have nf := df.continuousAt.tendsto
  have ng := dg.continuousAt.tendsto
  rw [hf] at nf
  rw [hg] at ng
  have nb := (h.diff_bank s).continuousAt.tendsto
  rw [h.bank_eq] at nb
  have ne : ∀ᶠ x in 𝓝 (m.base s), ‖x‖ ≤ m.a.k.R :=
    continuous_norm.continuousAt.eventually (ge_mem_nhds (h.base_lt s))
  have he : (m.bounce ∘ (m.view ∘ m.bank s) ∘ f) =ᶠ[𝓝 (m.base s)] (m.view ∘ m.bank s) ∘ g := by
    filter_upwards [ne, nf.eventually ne, ng.eventually ne, (nb.comp nf).eventually h.valid]
      with x hx fx gx vx using
      h.transport (h.bank_stock' fx) (h.bank_stock' gx) (hp x hx) vx
  have db : HasFDerivAt (m.view ∘ m.bank s)
      ((fderiv ℝ m.view m.q).comp (m.jac s)) (m.base s) :=
    HasFDerivAt.comp _ (by rw [h.bank_eq]; exact
      (h.cd_view.differentiableAt (by decide)).hasFDerivAt) (h.diff_bank s).hasFDerivAt
  have dz := h.diff.hasFDerivAt
  have ez : (((m.view ∘ m.bank s) ∘ f) (m.base s)) = 0 := by
    simp [hf, h.bank_eq, h.view_q]
  have ed := (ez.symm ▸ dz : HasFDerivAt m.bounce (fderiv ℝ m.bounce 0) _).comp _
    ((hf.symm ▸ db).comp _ df)
  have ew := DFunLike.congr_fun (ed.unique
    (((hg.symm ▸ db).comp _ dg).congr_of_eventuallyEq he)) v
  change fderiv ℝ m.bounce 0 (m.a.s.r⁻¹ • fderiv ℝ m.view m.q (m.jac s (F v))) =
    m.a.s.r⁻¹ • fderiv ℝ m.view m.q (m.jac s (G v))
  rw [map_smul]
  exact congrArg _ ew

/-- Stable return. -/
theorem stable :
    ∃ C : Endom, ‖C‖ ≤ m.rate ∧
      ∀ x, fderiv ℝ m.bounce 0 (m.W .stable x) = m.W .stable (C x) := by
  obtain ⟨G, hz⟩ := h.run_zero.stable
  rw [add_sub_cancel_left] at hz
  have hn := (h.base_lt .stable).le
  refine ⟨_, hz.rate hn, h.passage rfl (hz.hub.trans (h.base_period _))
    (hasFDerivAt_id _) (hz.diff hn).hasFDerivAt (fun x hx => ?_)⟩
  have k := hz.skim hx
  rwa [(h.spindle h.node).periodic_bank] at k

/-- Backward return. -/
theorem unstable :
    ∃ C : Endom, ‖C‖ ≤ m.rate ∧
      ∀ x, fderiv ℝ m.bounce 0 (m.W .unstable (C x)) = m.W .unstable x := by
  obtain ⟨G, hz⟩ := h.run_zero.unstable
  rw [add_sub_cancel_left] at hz
  have hn := (h.base_lt .unstable).le
  have he := hz.hub
  rw [h.base_period] at he
  refine ⟨_, hz.rate hn, h.passage he rfl (hz.diff hn).hasFDerivAt (hasFDerivAt_id _)
    (fun x hx => ?_)⟩
  have k := hz.skim hx
  rw [(h.spindle h.node).periodic_bank] at k
  exact k.symm

theorem contact (s : End) (x) : (m.W s x).1.1 = 0 := by
  let L := (ContinuousLinearMap.fst ..).comp ((ContinuousLinearMap.fst ..).comp (m.W s))
  obtain ⟨C, hc, he⟩ : ∃ C : Endom, ‖C‖ < 1 ∧ L.comp C = L := by
    cases s
    · obtain ⟨C, hc, he⟩ := h.stable
      refine ⟨C, hc.trans_lt h.rate_lt, ContinuousLinearMap.ext fun x => ?_⟩
      exact (congrArg (fun d => d.1.1) (he x)).symm.trans (h.alpha _)
    · obtain ⟨C, hc, he⟩ := h.unstable
      refine ⟨C, hc.trans_lt h.rate_lt, ContinuousLinearMap.ext fun x => ?_⟩
      exact (h.alpha _).symm.trans (congrArg (fun d => d.1.1) (he x))
  have hz : L = 0 := by
    by_contra hn
    have hb := (L.opNorm_comp_le C).trans_lt (mul_lt_of_lt_one_right (norm_pos_iff.mpr hn) hc)
    rw [he] at hb
    exact lt_irrefl _ hb
  exact DFunLike.congr_fun hz x

end Good

/-- Transverse position at the hinge of the bank directions. -/
def screen (s : End) : Endom :=
  (ContinuousLinearMap.snd ..).comp ((ContinuousLinearMap.fst ..).comp (m.W s))

def lift (s : End) := (m.jac s).comp (m.screen s).inverse

def slope (s : End) : Endom :=
  (ContinuousLinearMap.snd ..).comp ((m.W s).comp (m.screen s).inverse)

def stretch (s : End) : ℝ :=
  ‖m.screen s‖ * m.rate * ‖(m.screen s).inverse‖

namespace Good

variable [SectionAPI] [EndAPI] {m} (h : m.Good)
include h

theorem graph {s} (hi : (m.screen s).IsInvertible) (x : V 2) :
    Hinge.graph (m.slope s) x = m.W s ((m.screen s).inverse x) :=
  Prod.ext (Prod.ext (h.contact s _).symm (hi.self_apply_inverse x).symm) rfl

theorem lift {s} (hi : (m.screen s).IsInvertible) (x : V 2) :
    m.A (m.lift s x) = Hinge.graph (m.slope s) x :=
  (h.graph hi x).symm

/-- Exact splitting, once the projection is invertible and the center has
positive slope. The rates now include the condition numbers. -/
theorem splits (hi : ∀ s, (m.screen s).IsInvertible)
    (hp : 0 < (deriv m.curve 0).1.1) :
    ∃ G J : Endom, ‖G‖ ≤ m.stretch .stable ∧ ‖J‖ ≤ m.stretch .unstable ∧
      Hinge.Splits m.bounce (m.slope .stable) (m.slope .unstable) G J m.curve m.Y.f := by
  let f s (C : Endom) := ((m.screen s).comp C).comp (m.screen s).inverse
  have hf (s) {C} (hc : ‖C‖ ≤ m.rate) : ‖f s C‖ ≤ m.stretch s :=
    (ContinuousLinearMap.opNorm_comp_le ..).trans
      (mul_le_mul_of_nonneg_right
        (((m.screen s).opNorm_comp_le C).trans (mul_le_mul_of_nonneg_left hc (norm_nonneg _)))
        (norm_nonneg _))
  have he (s C x) :
      Hinge.graph (m.slope s) (f s C x) = m.W s (C ((m.screen s).inverse x)) := by
    rw [h.graph (hi s)]
    exact congrArg _ ((hi s).inverse_apply_self _)
  obtain ⟨C, hc, hc'⟩ := h.stable
  obtain ⟨D, hd, hd'⟩ := h.unstable
  refine ⟨_, _, hf _ hc, hf _ hd, ?_, ?_, h.cd_curve, h.spindle'.cd_f h.good.zero_small,
    h.invariant, h.curve_zero, h.spindle'.zero, h.spindle'.linear, hp, ?_⟩
  · intro x
    rw [he, h.graph (hi _)]
    exact hc' _
  · intro x
    rw [he, h.graph (hi _)]
    exact hd' _
  exact neg_pos.mp ((one_div_pos.mpr h.K_pos).trans_le
    (h.spindle'.bulge h.good.zero_small).1)

end Good
end MidOrbit

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Strong
