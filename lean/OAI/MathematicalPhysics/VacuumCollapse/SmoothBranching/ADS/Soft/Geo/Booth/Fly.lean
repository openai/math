module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyDistance
public import Mathlib.Data.Set.Finite.List
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.APIRegularity
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraNear
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Soft.Geo.Booth.Booth
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.PastSoftCapsGeoStageDuo
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.JPrice
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraChord

/-!
# Pump estimates

Rates and active comparison.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Soft.Geo.Booth

set_option autoImplicit false

@[expose] public section
noncomputable section

section
open Ultra.Extensions
open scoped VacuumCollapse.Extensions.Matrix

open Set
open Filter hiding map₂
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

open CEFE Action
open Recipe Reflection Years Ultra WGeo
set_option linter.unusedSectionVars false
open scoped Real

lemma translated [GeoExterior] [ReflectionAPI] [CovarianceAPI] [PairingAPI] [CurvatureAPI] {g r : Rep} {x : V 4} {t : ℝ}
    (h : disc.Fits g r (x + tx t 0)) : disc.Fits (fun y => g (y + tx t 0))
      (fun y => r (y + tx t 0)) x := by
  have m : disc.Transition disc (fun y => y + tx t 0) x :=
    ⟨disc_dom x, contDiffAt_id.add contDiffAt_const, .of_forall fun y => by simp [Skin.jacmat_shift],
      .of_forall fun y => disc.z_shift ..⟩
  have e (f : Rep) : Coord.pullback (fun y => y + tx t 0) f = (fun y => f (y + tx t 0)) :=
    funext fun _ => by simp [Coord.pullback, Skin.jacmat_shift, SmoothBranching.pull]
  rw [← e, ← e r]
  refine m.fits h ?_
  rw [e, Skin.Near, ← disc.toCoord_shift (disc_dom x) t]
  exact h.near

attribute [local instance] stage
variable [Request] [Design] [Scene] [Sparse]

lemma dy : Huge 0 d⁻¹ := by
  intro x h
  obtain ⟨c, e⟩ := std_zero_iff.mp h
  price [e]

abbrev cuff := Budget.poly 0 d⁻¹

lemma taperM : M ≺[cuff] 1 := by
  rw [dy.strict_poly_iff]
  intro x a; obtain ⟨c, e⟩ := std_zero_iff.mp a
  price [e]

lemma cap_rate (c : ℝ) : √M * d ^ (-c) ≲[cuff] √M := by
  price [dy.same_poly_rpow (.const c)]

lemma uniform {α : Type} [Nonempty α] (P : Hy (α → Prop)) (f : Hy (α → ℝ))
    (h : ∀ x : Hy α, Ev (P x) → f x ≲[cuff] √M) :
    ∃ c : ℝ, Ev (∀ x, P x → f x ≤ √M * d ^ (-c)) := by
  obtain ⟨C, ok, _, b⟩ := cuff.uniform P f (fun _ => √M) h
  obtain ⟨e, a, t⟩ := dy.poly_ok_iff.mp ok
  obtain ⟨c, e⟩ := std_zero_iff.mp a
  refine ⟨c, ?_⟩
  filter_upwards [b, t, e] with i b t e x hx
  rw [e, Real.inv_rpow d_pos.le, ← Real.rpow_neg d_pos.le] at t
  rw [mul_comm]
  have z := b x hx; rw [abs_of_nonneg (Real.sqrt_nonneg _)] at z
  exact le_trans (le_abs_self _) (z.trans (mul_le_mul_of_nonneg_right
    ((le_abs_self C).trans t) (Real.sqrt_nonneg _)))

lemma frame_ev {f : Hy Rep} {T : Hy ℝ} (h : Yard.Close f T) :
    Ev (∀ p, Close (framed f) p) := by
  obtain ⟨c, a⟩ := h.in_frame []
  have s : Ev (√M * d ^ (-c) < radius) := by price [safe_radius.1]
  filter_upwards [a, s] with i a s p; exact (a p).trans_lt s

variable [Yard] [YardOK]

lemma run : Ev Run := by
  have r : Ev (16*margin < Yperiod) := by
    unfold margin Yperiod Yradius
    price [Real.pi_pos]
  have k : Ev (4*margin < Yard.span) := by unfold margin Yard.span; price []
  have z : Ev (Yard.span < Yard.reach) := by unfold Yard.span Yard.reach; price []
  filter_upwards [YardOK.setup, frame_ev YardOK.long, frame_ev YardOK.circ,
    frame_ev YardOK.shadow, r, k, z] with _ a b c d r k z
  exact ⟨a, ⟨a.long.toNice, b⟩, ⟨a.circ.toNice, c⟩, ⟨a.shadow_nice, d⟩, r, k, z⟩

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
abbrev J (A : Hy ℝ) (f : Hy (V 4 → E)) (x : Hy (V 4)) := AllJetAt cuff A f x

lemma wash : √M ≲[cuff] 1 := by price []

variable [GeoExterior] [ReflectionAPI] [CovarianceAPI] [PairingAPI] [Atlas] [Theory]
  [Quantitative] [ConformalAPI] [Adapter.RawAPI] [InitialAPI] [CurvatureAPI]

lemma jlong (x : Hy (V 4)) : J √M (Yard.g - disc.bg) x := by
  intro k
  obtain ⟨c, b⟩ := YardOK.long.small.bound k
  apply JetAt.of_bound (cap_rate c)
  filter_upwards [b, YardOK.setup] with i b h
  exact ⟨(h.long.smooth.sub disc.cd_bg).contDiffAt.of_le Skin.finite_order, b x⟩

lemma jcircle (x : Hy (V 4)) : J √M (Yard.circle - disc.bg) x := by
  intro k
  obtain ⟨c, b⟩ := YardOK.circ.small.bound k
  apply JetAt.of_bound (cap_rate c)
  filter_upwards [b, YardOK.setup] with i b h
  exact ⟨(h.circ.smooth.sub disc.cd_bg).contDiffAt.of_le Skin.finite_order, b x⟩

variable {x : Hy (V 4)}
lemma ash {f : Hy (V 4 → E)} (h : J √M f x) : Near (𝓝 0) (f x) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  change Ev (dist (f x) 0 < ε)
  simp only [dist_zero_right]
  price [h.val, taperM, he]

abbrev foot := Skin.foot
lemma jfoot {z} (hz : Near (𝓝 z) (foot x)) : J 1 foot x := by
  have L : IsLinearMap ℝ foot := by
    constructor <;> intros <;> funext i <;> cases i using Fin.cases <;> simp [foot, Skin.foot, sp]
  obtain ⟨C, _, b⟩ := hz.bounded
  have t : ‖foot x‖ ≲[cuff] 1 := by price [b]
  let d := L.mk'.toContinuousLinearMap
  exact AllJetAt.of_clm (L := d) (by price []) t

lemma baseline {z} (hz : Near (𝓝 z) (foot x)) :
    J 1 disc.bg x ∧ Near (𝓝 (disc.bg z)) (disc.bg x) := by
  exact ⟨((jfoot hz).comp_left (.of_near disc.cd_bg.contDiffAt hz)).congr
    (.of_forall (.of_forall fun _ => (disc.foot_bg _).symm)),
    (hz.map_nhds disc.cd_bg.continuous.continuousAt).congr (.of_forall (disc.foot_bg _))⟩

lemma compare {g : Hy Rep} (h : J √M (g - disc.bg) x) {z}
    (hz : Near (𝓝 z) (foot x)) :
    J 1 g x ∧ Near (𝓝 (disc.bg z)) (g x) := by
  obtain ⟨a, b⟩ := baseline hz
  exact ⟨((h.mono wash).add a).congr (.of_forall (.of_forall fun _ => (sub_add_cancel ..).symm)),
    by simpa using (ash h).add b⟩

lemma limit (hx : Ev (x ∈ disc.stripe)) : ∃ z, Near (𝓝 z) (foot x) := by
  obtain ⟨z, _, h⟩ := disc.compact.exists_near (x := foot x) (hx.mono fun a => ⟨_, a, rfl⟩)
  exact ⟨z, h⟩

lemma remove [FiniteDimensional ℝ E] {f : Hy (V 4 → E)} (hx : Ev (x ∈ disc.stripe))
    (c : Ev (∀ y, ContDiffAt ℝ ∞ f y))
    (h : ∀ y : Hy (V 4), Ev (y ∈ disc.stripe) → J √M (fun z => disc.z z • f z) y) :
    J √M f x := by
  intro k
  obtain ⟨A, ok, _, b⟩ := jetAt_uniform cuff (· ∈ disc.stripe) (fun _ => k+1) (fun _ => √M)
    (fun _ z => disc.z z • f z) id fun y hy => h y hy _
  obtain ⟨C, _, m⟩ := disc.unweight E k 1
  have t : C * (A*|√M|) ≲[cuff] √M := by price [ok]
  apply JetAt.of_bound t
  filter_upwards [b, c, hx] with i b c a
  refine ⟨(c _).of_le Skin.finite_order, m a (fun _ _ => c _) (fun y hy => ?_)⟩
  simp only [pow_one]
  exact (b y (disc.checks_stripe a hy)).2

def head (v : V 4 × MM) := (disc.solderAt v.1 v.2, disc.scaleAt v.1 v.2)

lemma head_eq (g y) :
    head (foot y, g y) =
      let e := frame (framed g) (disc.showP y)
      (e, scaleNum (normal (disc.showP y)) e) := by
  dsimp only [head, foot]
  have k := disc.stationary (disc_dom y)
  rw [k.2.1, k.2.2.1, frame, framed_eq _ (disc.showP_off (disc_dom _)),
    disc.framed_showP _ (disc_dom _)]
  rfl

lemma head_bg (y) : head (foot y, disc.bg y) = (1, 0) := by
  have e : frame (framed disc.bg) (disc.showP y) = 1 := by
    rw [frame, framed_eq _ (disc.showP_off (disc_dom _)), disc.framed_bg (disc.showP_off (disc_dom _))]
    exact congrFun frame_empty (disc.showP y)
  rw [head_eq, e]
  simp [scaleNum_eq]

abbrev fg [UIdx] := framed Yard.circle

lemma jhead (hx : Ev (x ∈ disc.stripe)) :
    J √M (fun y => (frame fg (disc.showP y) - 1, disc.z y • scale fg (disc.showP y))) x := by
  obtain ⟨z, n⟩ := limit hx
  obtain ⟨a, b⟩ := compare (jcircle x) n
  obtain ⟨c, d⟩ := baseline n
  have h : ContDiffAt ℝ ∞ head (z, disc.bg z) :=
    (disc.cd_solder (disc_dom _) (disc.near_bg (disc_dom _))).prodMk
      (disc.cd_scale (disc_dom _) (disc.near_bg (disc_dom _)))

  refine (AllJetAt.comp_sub_of_near ?_ ((jfoot n).prodMk a) ((jfoot n).prodMk c) h
    (n.prodMk b) (n.prodMk d)).congr ?_
  · simp only [Prod.mk_sub_mk, sub_self]
    exact AllJetAt.zero.prodMk (jcircle x)
  filter_upwards [run] with _ r
  filter_upwards with y
  rw [head_bg, head_eq, Prod.mk_sub_mk, sub_zero, ← disc.z_showP]
  refine Prod.ext rfl ?_
  by_cases z : ESU.z (disc.showP y) = 0
  · rw [z, r.device.test _ z, zero_smul]
  exact z_scale_off _ z

lemma dim_rate (hx : Ev (x ∈ disc.stripe)) : J √M (dimmer fg ∘ disc.showP) x := by
  have s : J √M (fun y => scale fg (disc.showP y)) x := by
    refine remove hx ?_ (fun _ a => (jhead a).snd)
    filter_upwards [run] with _ r y
    exact cmAt_flat_iff.mp <| (r.device.toSingle.spin _).scale_cd.comp (M := flat 4) y
      (disc.at_showP (disc_dom y)).show_cd
  exact ((jhead hx).fst.prodMk s).map shade_lin.mk'.toContinuousLinearMap

lemma atTime {x y : V 4} (h : y ∈ disc.checks x) : y 0 = x 0 :=
  h.elim (fun e => by rw [e]) (·.2.2.1)

lemma small_long (a : Ev (Early x)) (k : ℕ) {r : ℝ} (hr : 0 < r) :
    Ev (disc.Small k r Yard.g x) := by
  obtain ⟨c, b⟩ := YardOK.long.small.bound (k+5)
  have z : Ev (√M * d ^ (-c) ≤ r) := by price [hr]
  filter_upwards [run, a, b, z] with _ t a b z y e
  exact ⟨t.fits_any (by rw [Early, atTime e]; exact a), (b y).trans z⟩

lemma canonical_rate (hx : Ev (x ∈ disc.stripe)) (a : Ev (Early x)) :
    J √M (disc.repIn Yard.g) x := by
  intro k
  obtain ⟨r, C, hr, _, bill⟩ := disc.costs k
  obtain ⟨c, b⟩ := YardOK.long.small.bound (k+5)
  have t : C*(√M * d ^ (-c)) ≲[cuff] √M := by price [cap_rate c]
  apply JetAt.of_bound t
  filter_upwards [small_long a k hr, hx, b] with i s hx b
  obtain ⟨_, f⟩ := (s _ (disc.checks_self x)).1
  exact ⟨f.cdIn.of_le Skin.finite_order, bill.rep hx s (fun _ _ => b _)⟩

lemma fade_rate (a : Ev (Early x)) : J 1 (fun y => fader (y 0)) x := by
  let L : V 4 →L[ℝ] ℝ := .proj 0
  let P : Hy (V 4 →L[ℝ] ℝ) := margin⁻¹ • L
  have e : Ev (∀ y, P y = y 0 / margin) := .of_forall fun _ => by rw [div_eq_inv_mul]; rfl
  have b : Ev (‖P x‖ ≤ 4) := by
    filter_upwards [e, a] with i e a
    rw [e, Real.norm_eq_abs, abs_div, abs_of_pos margin_pos, div_le_iff₀ margin_pos]
    exact a.le
  have j : J 1 (fun y => P y) x := by
    refine AllJetAt.of_clm ?_ (by price [b])
    simp only [P, norm_smul, margin]
    price []
  refine (j.comp_left (.of_compact (isCompact_closedBall 0 4)
    (fun _ _ => peak_cd.contDiffAt) (by simpa [Metric.mem_closedBall] using b))).congr ?_
  filter_upwards [e] with _ h
  filter_upwards with y
  simp only [h, fader]

lemma mixer_rate (hx : Ev (x ∈ disc.stripe)) (c : Ev (Center (disc.showP x))) :
    J √M (pump ∘ disc.showP) x := by
  have d := dim_rate hx
  by_cases a : Ev (Early x)
  swap
  · apply d.congr
    filter_upwards [run, c, ev_not.mpr a] with _ r c a
    exact (disc.eventually_showP (disc_dom x)).mp
      ((r.device.key_zero c a).mono fun _ => Mixer.off)

  have k := fade_rate a
  have one : J 1 (fun _ => (1:ℝ)) x := AllJetAt.const (by price [])
  have h := (k.smul (canonical_rate hx a)).add ((one.sub k).smul d)
  refine (h.mono (by price [])).congr ?_
  filter_upwards [run, c, a] with _ r c a
  filter_upwards [early_near a, (disc.eventually_showP (disc_dom x)).mp (r.device.key_near c)]
    with y ay t
  change mixer fg (disc.showP y) = _
  rw [mixer, t, lift_congr (r.frame_eq ay)]
  rfl

lemma south_zero [UIdx] (r : Run) {p : ESU} (z : ESU.z p < -0.4) : pump p = 0 := by
  have e : fg =ᶠ[𝓝 p] fun _ => ESU.eta := by
    filter_upwards [(ESU.cm_z (k := 0) p).continuousAt.eventually (gt_mem_nhds z)] with q a
    by_cases t : ESU.z q = -1
    · exact ite_eq_left t
    rw [fg, framed_eq _ t, ← disc.framed_bg t, Skin.framed,
      r.circ.south _ (by change disc.z _ ≤ _; rw [(disc.at_back t).z]; exact le_of_lt a)]
    rfl
  change mixer fg p = 0
  rw [mixer, lift_congr e, lift_empty, dimmer, (frame_congr e).self_of_nhds, scale_congr e, frame_empty, scale_empty]
  simp
  rw [show shade (0, 0) = 0 from shade_lin.map_zero]
  simp [blend]

lemma view [FiniteDimensional ℝ E] {p : Hy ESU} {f : Hy (ESU → E)}
    (w : List (Fin 4)) {A : Hy ℝ} (c : Ev (CmAt ESU ∞ f p))
    (north : ∀ y : Hy (V 4), Ev (y ∈ disc.stripe) → Ev (disc.showP y = p) →
      J A (f ∘ disc.showP) y)
    (south : Ev (ESU.z p < -0.4 → f =ᶠ[𝓝 p] 0)) :
    ‖Ederivs w f p‖ ≲[cuff] A := by
  by_cases z : Ev (ESU.z p < -0.4)
  · have e : Ev (‖Ederivs w f p‖ = 0) := by
      filter_upwards [z, south] with i z s
      rw [Ederivs, frDs_congr _ _ (s z), frDs_zero, Pi.zero_apply, norm_zero]
    price [e]
  let y : Hy (V 4) := disc.back p
  have e : Ev (y ∈ disc.stripe ∧ disc.showP y = p) := by
    filter_upwards [ev_not.mpr z] with i a
    have t := disc.at_back (p := p) (by linarith)
    exact ⟨⟨t.mem, by unfold y; rw [t.z]; linarith⟩, t.showP⟩
  obtain ⟨C, _, b⟩ := disc.ed_le_jnorm E w
  have k := (north y e.left e.right w.length).bound
  have t : Ev (‖Ederivs w f p‖ ≤ C * jnorm w.length (f ∘ disc.showP) y) := by
    filter_upwards [c, e] with i c e
    rw [← e.2]; exact b e.1 (by rwa [e.2])
  price [k, t]

lemma rate (w) : ∃ c : ℝ, Ev (∀ p, ‖Ederivs w pump p‖ ≤ √M * d ^ (-c)) := by
  suffices h : ∀ p : Hy ESU, ‖Ederivs w pump p‖ ≲[cuff] √M by
    simpa only [true_implies] using uniform (fun _ => True)
      (fun p => ‖Ederivs w pump p‖) (fun p _ => h p)
  intro p
  have e : Ev (‖Ederivs w pump (wrap p)‖ = ‖Ederivs w pump p‖) :=
    run.mono fun r => congrArg _ (deriv_wrap r.background.per _ _)
  have h : ‖Ederivs w pump (wrap p)‖ ≲[cuff] √M := by
    refine view w (run.mono fun r => r.background.smooth _) (fun y a t =>
      mixer_rate a (t.mono fun h => by rw [h]; exact center_wrap _)) ?_
    refine run.mono fun r z => ?_
    exact ((ESU.cm_z (k := 0) _).continuousAt.eventually (gt_mem_nhds z)).mono fun _ => south_zero r
  price [e, h]

abbrev hop := 2*π
def hopped [UIdx] (y) := Yard.g (y + tx hop 0)

lemma small_hop (a : Ev (Early (x + tx hop 0))) (k : ℕ) {r : ℝ} (hr : 0 < r) :
    Ev (disc.Small k r hopped x) := by
  filter_upwards [small_long a k hr] with i s y hy
  obtain ⟨⟨_, f⟩, b⟩ := s _ (disc.checks_shift hop hy)
  refine ⟨⟨_, translated f⟩, ?_⟩
  rw [← jnorm_comp_add_right] at b
  simp only [Pi.sub_apply, disc.bg_shift] at b
  exact b

def jump [UIdx] (p) := pump (ESU.shift hop p) - pump p

lemma margin2 [UIdx] {t} (h : |t| ≤ margin) : |t| < 2*margin := h.trans_lt (by linarith [margin_pos])

lemma margin4 [UIdx] {y : V 4} (h : |y 0| ≤ margin) : Early y :=
  h.trans_lt (by linarith [margin_pos])

lemma jump_rate (hx : Ev (x ∈ disc.stripe)) (a : Ev (|x 0| ≤ margin)) :
    J (M ^ (1.25 : ℝ)) (jump ∘ disc.showP) x := by
  have w : Ev (|hop| < margin) := by unfold margin; price []
  have b : Ev (|(x + tx hop 0 : V 4) 0| < 2*margin) := by
    filter_upwards [a, w] with i a w
    rw [Pi.add_apply]
    exact (abs_add_le ..).trans_lt (by change |x 0| + |hop| < _; linarith)
  have h : J (M ^ (1.25 : ℝ)) (disc.repIn hopped - disc.repIn Yard.g) x := by
    intro k
    obtain ⟨r, C, hr, _, z⟩ := disc.costs k
    have v : C * M ^ (1.25 : ℝ) ≲[cuff] M ^ (1.25 : ℝ) := by price []
    apply JetAt.of_bound v
    filter_upwards [small_long (a.mono margin4) k hr,
      small_hop (x := x) (b.mono fun h => h.trans (by linarith [margin_pos])) k hr,
      YardOK.long.small.delta (k+5), a, run, hx] with i s t d a r xmem
    obtain ⟨_, f⟩ := (s _ (disc.checks_self _)).1
    obtain ⟨_, g⟩ := (t _ (disc.checks_self _)).1
    refine ⟨(g.cdIn.sub f.cdIn).of_le Skin.finite_order, z.sub xmem t s (fun y hy => ?_)⟩
    have e := d y (by rw [atTime hy]; exact r.ok (margin4 a))
    change jnorm _ (fun y => (Yard.g _ - disc.bg _) - (Yard.g y - disc.bg y)) y ≤ _ at e
    simp only [disc.bg_shift, sub_sub_sub_cancel_right] at e
    exact e
  apply h.congr
  filter_upwards [run, a, b] with i r a b
  have t := r.mixer_germ b
  rw [disc.showP_shift] at t
  rw [EventuallyEq]
  filter_upwards [(disc.eventually_showP (disc_dom x)).mp (r.mixer_germ (margin2 a)),
    (disc.eventually_showP (disc_dom x)).mp ((ESU.cd_shift (k := ∞) _ _).continuousAt.eventually t)]
    with y c d
  rw [Function.comp_apply, jump, c, d, disc.rep_shift (disc_dom y)]
  rfl

lemma step (w) : Ev (∀ p : ESU, |p.1| ≤ margin →
    ‖Ederivs w jump p‖ ≤ M ^ (1.24 : ℝ)) := by
  refine ev_forall.mpr fun p => ev_imp.mpr fun a => ?_
  have h : ‖Ederivs w jump p‖ ≲[cuff] M ^ (1.25 : ℝ) := by
    refine view w ?_ (fun y b e => jump_rate b ?_) ?_
    · exact run.mono fun r => ((r.background.smooth _).comp p (ESU.cd_shift ..)).sub (r.background.smooth _)
    · filter_upwards [a, e] with i a e
      rw [← e] at a; exact a
    refine run.mono fun r z => ?_
    filter_upwards [(ESU.cm_z (k := 0) _).continuousAt.eventually (gt_mem_nhds z)] with q z
    rw [jump, south_zero r z, south_zero r (p := ESU.shift _ q) z, sub_self]; rfl
  price [h, taperM]

lemma wake_rate (hx : Ev (x ∈ disc.stripe)) (a : Ev (|x 0| < 2*margin ∧ 0 < disc.z x))
    (j : ℕ) :
    J (m ^ (j+1)) (residual pump ∘ disc.showP) x := by
  have r : J (m ^ (j+1)) Yard.resid x := by
    intro k
    apply JetAt.of_bound (.refl _)
    filter_upwards [a, run, YardOK.negligible k (j+1)] with i a t b
    have s := t.ok (x := x) (a.1.trans (by linarith [margin_pos]))
    exact ⟨(t.smooth_resid x s a.2.le).of_le Skin.finite_order, b x s a.2.le⟩
  obtain ⟨z, n⟩ := limit hx
  obtain ⟨g, v⟩ := compare (jlong x) n
  have q : Near (𝓝 0) (Yard.resid x) := ash (r.mono (by price []))
  refine (AllJetAt.comp_sub_of_near ?_ ((jfoot n).prodMk (g.prodMk (r.mono (by price []))))
    ((jfoot n).prodMk (g.prodMk AllJetAt.zero))
    (disc.cd_source (disc_dom z) (disc.near_bg (disc_dom _)) 0)
    (n.prodMk (v.prodMk q)) (n.prodMk (v.prodMk (.const _)))).congr ?_
  · simp only [Prod.mk_sub_mk, sub_self, sub_zero]
    exact AllJetAt.zero.prodMk (AllJetAt.zero.prodMk r)
  filter_upwards [a, run] with i a t
  filter_upwards [(continuous_apply 0).abs.continuousAt.eventually (gt_mem_nhds a.1),
    disc.cd_z.continuous.continuousAt.eventually (lt_mem_nhds a.2)] with y u w
  simp only [Function.comp_apply, foot, (disc.stationary (disc_dom y)).2.2.2]

  rw [t.residual u (le_of_lt w), (disc.source_linear ..).map_zero, sub_zero]

lemma error (w) (j : ℕ) : Ev (∀ p ∈ ESU.half, |p.1| ≤ margin →
    ‖Ederivs w (residual pump) p‖ ≤ m ^ j) := by
  have h : Ev (∀ p : ESU, |p.1| < 2*margin ∧ 0 < ESU.z p →
      ‖Ederivs w (residual pump) p‖ ≤ m ^ j) := by
    refine ev_forall.mpr fun p => ev_imp.mpr fun a => ?_
    have k : ‖Ederivs w (residual pump) p‖ ≲[cuff] m ^ (j+1) := by
      refine view w (run.mono fun r => residual_cm r.background.smooth _) (fun y b e =>
        wake_rate b ?_ j) (a.mono fun h z => by exfalso; linarith [h.2])
      filter_upwards [a, e] with i a e
      rw [← e, disc.z_showP] at a; exact a
    price [k, taperM]
  filter_upwards [h, run] with i b r p z a
  have : (𝓝[ESU.phys] p).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.mp (by rw [SlabLaw.closure_phys]; exact z)
  apply le_of_tendsto (((residual_cm r.background.smooth p).Ederivs w).continuousAt.norm.tendsto.mono_left
    (nhdsWithin_le_nhds (s := ESU.phys)))
  rw [eventually_nhdsWithin_iff]
  filter_upwards [continuous_fst.abs.continuousAt.eventually (gt_mem_nhds (margin2 a))] with q y z
  exact b q ⟨y, z⟩

lemma words {k : ℕ} {w : Hy (List (Fin 4))} (h : Ev (w.length ≤ k)) :
    ∃ a, Ev (w = a) :=
  std_zero_iff.mp (.of_mem_finite (.const _) (.of_forall (List.finite_length_le _ k)) h)

lemma price_pull {f g : Hy Rep} {A : Hy ℝ} (h : J A f x) (k : J 1 g x) :
    J A (fun y => SmoothBranching.pull (f y) (g y)) x := by
  let m : MM →L[ℝ] MM →L[ℝ] MM := LinearMap.toContinuousLinearMap
    (LinearMap.toContinuousLinearMap.toLinearMap.comp (LinearMap.mul ..))
  have z := k.map (Matrix.transposeLinearEquiv ..).toLinearMap.toContinuousLinearMap
  exact ((z.bilinear m h).bilinear m k).mono (by price [])

abbrev pole := Skin.polar

lemma polar_frame (hx : Ev (x ∈ pole.stripe)) :
    J √M (fun y => framed Yard.g (pole.showP y) - ESU.eta) x := by
  let f : Hy (ESU → MM) := fun p => framed Yard.g p - ESU.eta
  change J √M (f ∘ pole.showP) x
  intro k
  obtain ⟨c, b⟩ := uniform (fun w : List (Fin 4) => w.length ≤ k)
    (fun w => ‖Ederivs w f (pole.showP x)‖) fun w a => by
      obtain ⟨u, e⟩ := words a
      obtain ⟨c, t⟩ := YardOK.long.in_frame u
      refine .trans (.of_le (.of_forall (norm_nonneg _)) ?_) (cap_rate c)
      filter_upwards [t, e] with i t e; rw [e]; exact t _

  obtain ⟨C, _, e⟩ := pole.jnorm_le_ed MM k
  have t : C * (√M * d ^ (-c)) ≲[cuff] √M := by price [cap_rate c]
  apply JetAt.of_bound t
  filter_upwards [b, run, hx] with i b r hx
  have cf : CmAt ESU ∞ f (pole.showP x) := (r.long.smooth_frame _).sub cmAt_const
  exact ⟨(cmAt_flat_iff.mp (cf.comp (p := pole.showP) x (pole.at_showP hx.1).show_cd)).of_le Skin.finite_order, e hx cf b⟩

lemma polar_coord (hx : Ev (x ∈ pole.stripe)) :
    J √M (pole.read disc Yard.g - pole.bg) x := by
  have j : J 1 pole.jac x := by
    obtain ⟨_, ⟨y, a, rfl⟩, n⟩ := pole.compact.exists_near
      (x := foot x) (hx.mono fun a => ⟨_, a, rfl⟩)
    refine ((jfoot n).comp_left (.of_near
      (pole.at_showP (pole.foot_mem a.1)).jac_cd n)).congr ?_
    filter_upwards [hx] with i hx
    filter_upwards [pole.open_dom.mem_nhds hx.1] with y h
    exact (pole.foot_jac h).symm
  apply (price_pull (polar_frame hx) j).congr
  filter_upwards [hx] with i hx
  filter_upwards [pole.open_dom.mem_nhds hx.1] with y h
  rw [Pi.sub_apply, (pole.at_showP h).bg, sub_pull, framed_eq _ (pole.showP_off h),
    ← pole.pull_read disc h, ← pull_mul, pole.toCoord_mul_jac h]
  simp [SmoothBranching.pull]

lemma polar_stripe {y : V 4} (h : rad (sp y) ≤ π / 2) : y ∈ pole.stripe := by
  refine ⟨h.trans_lt (by linarith [Real.pi_pos]), (show -(3/5 : ℝ) ≤ 0 by norm_num).trans ?_⟩
  have e : pole.z y = Real.cos (rad (sp y)) := by simp [Skin.z, Canvas.factor]
  rw [e]
  exact Real.cos_nonneg_of_mem_Icc ⟨by linarith [rad_nonneg (sp y), Real.pi_pos], h⟩

lemma chamber [UIdx] {y : V 4} (h : |y 0| ≤ margin) :
    Early (pole.change disc y) := margin4 h

theorem match_stage : Match where
  metric := run.mono fun r => r.metric
  both := run.mono fun r => r.both
  canonical := run.mono fun r _ a => (r.mixer_germ (margin2 a)).self_of_nhds
  fits := run.mono fun r _ a => r.fits (margin4 a)
  step := step
  error := error
  rate := rate
  rate_polar j := uniform _ _ (fun _ hx => (polar_coord (hx.mono polar_stripe) j).bound)
  fits_polar := run.mono fun r _ hx a => by
    obtain ⟨_, f⟩ := r.fits_any (chamber a)
    exact ⟨_, pole.fits_read disc hx f⟩
  polar := run.mono fun r x hx a => by
    have h : |(pole.change disc x) 0| ≤ margin := a
    have e := (r.mixer_germ (margin2 h)).self_of_nhds
    rw [pole.showP_change disc hx] at e
    exact e.trans (pole.rep_read disc _ (pole.showP_off hx)).symm

  wall := run.mono fun r p a z => by
    have c := disc.at_back (show ESU.z p ≠ -1 by simp [z])
    have t := r.wall (x := disc.back p) (margin2 (by rwa [c.time])) (by rwa [c.z])
    rwa [c.showP] at t

theorem ok_stage : StageOK where
  background := run.mono fun r => r.background
  small w := by
    obtain ⟨c, b⟩ := rate w
    have t : Ev (√M * d ^ (-c) ≤ M ^ (0.483 : ℝ)) := by price []
    filter_upwards [b, t] with i b t p
    exact (b p).trans t

lemma save {u : Hy ℝ} (h : u ≲[cuff] √M) : Ev (u ≤ kitSize) := by
  obtain ⟨c, a, b⟩ := dy.bound_poly_iff.mp h
  obtain ⟨k, e⟩ := std_zero_iff.mp a
  unfold kitSize
  price [e, b]

lemma rate' (w) (p : Hy ESU) : ‖Ederivs w pump p‖ ≲[cuff] √M := by
  obtain ⟨c, b⟩ := rate w
  exact .trans (.of_le (.of_forall (norm_nonneg _)) (b.mono fun h => h p)) (cap_rate c)

theorem small_stage : StageSmall where
  small w := ev_forall.mpr fun p => save (rate' w p)

lemma room [Pace] [PaceOK] : Ev (∀ t ∈ active, |t| ≤ margin) := by
  obtain ⟨q, b⟩ := PaceOK.speed
  have h : Ev (2*L ≤ margin ∧ fullT + 3*L ≤ margin) := by
    unfold L margin fullT
    price [b, gam_pos]
  filter_upwards [h] with i h t a; exact abs_le.mpr ⟨by linarith [a.1, h.1], a.2.trans h.2⟩

theorem active_stage [Pace] [PaceOK] : StageActive where
  wall := by
    let := match_stage
    filter_upwards [room, Match.wall] with i r w p a; exact w p (r _ a)
  error w j := by
    filter_upwards [room, error w j] with i r e p a; exact e p a.2 (r _ a.1)

/-! ### Completion estimates -/

section Panels
variable [UIdx]

structure Screen (f : Bool → ESU → MM) (g : ESU → MM) : Prop extends Pair (f true) g where
  per : RM.Per (f true)
  twins : f false = fun p => f true (op p)
  flip (p) : turnSolder p.2 (f true (inversion.map p)) = f true p

namespace Screen
variable {f : Bool → ESU → MM} {g : ESU → MM} (h : Screen f g)
include h

lemma cmBoth (b) : Cm ESU ∞ (f b) := by
  cases b
  · rw [h.twins]; exact fun p => (h.cm _).comp _ (ESU.cd_opposite p)
  exact h.cm

lemma perBoth (b) : RM.Per (f b) := by
  cases b
  · rw [h.twins]; exact fun p => h.per (op p)
  exact h.per

lemma seam w (k : w.length ≤ 2) p (z : ESU.z p = 0) :
    Ederivs w (f true) p = Ederivs w (f false) p := by
  rw [h.twins]
  exact h.wall k z

lemma reflect (r : Reflection) (b : Bool) (p) :
    f (viaSide r b) (r.map p) = rot4 p.2 * f b p * (rot4 p.2)ᵀ := by
  have s (r : Reflection) (q) : rot4 (r.map q).2 = (rot4 q.2)ᵀ := ReflectionAPI.rot4_space _ _
  have i (q) : f true (inversion.map q) = rot4 q.2 * f true q * (rot4 q.2)ᵀ := by
    have e := h.flip (inversion.map q)
    rw [ReflectionAPI.map_inv, turnSolder, s,
      Matrix.transpose_transpose] at e
    exact e.symm
  have j : f true (Reflection.wall.map p) = rot4 p.2 * f true (op p) * (rot4 p.2)ᵀ := by
    have e := h.flip (Reflection.wall.map p)
    rw [op_eq, turnSolder, s,
      Matrix.transpose_transpose] at e
    exact e.symm
  cases r <;> cases b <;> simp only [viaSide, id_eq, Bool.not_false, Bool.not_true, h.twins]
  · exact j
  · rw [← op_eq, ReflectionAPI.map_inv, i]
  · rw [← op_eq, ReflectionAPI.map_comm Reflection.wall inversion, ReflectionAPI.map_inv, j]
  · exact i _

lemma choose (B : MM) (w) (k : w.length ≤ 2) (p) :
    ∃ q, Ederivs w (fun p => g p - B) p = Ederivs w (fun p => f true p - B) q := by
  have d : Pair (fun p => f true p - B) (fun p => g p - B) :=
    ⟨fun p => (h.cm p).sub cmAt_const, fun p => (h.cm2 p).sub cmAt_const,
      fun p z => by rw [h.north p z], fun p => by rw [h.opp]⟩
  rcases le_total 0 (ESU.z p) with z|z
  · exact ⟨_, d.top k z⟩
  refine ⟨op p, (d.bottom k z).trans (Ederivs_opposite w (fun p => f true p - B) _)⟩
end Screen

lemma Run.solder (r : Run) : Screen splitSolder (bothSolder pump) where
  toPair := r.solder_pair
  per p := congrArg Phase.solder (r.background.per p)
  twins := otherSolder_eq r.background.inversion
  flip p := (CovarianceAPI.solder_inversion ..).symm.trans (congrArg Phase.solder
    (congrFun r.background.inversion p))

lemma Run.split (r : Run) : splitMetric true = framed Yard.circle :=
  funext r.metric

lemma Run.screen (r : Run) : Screen splitMetric Yard.dome where
  cm := by rw [r.split]; exact r.circ.smooth_frame
  cm2 := r.device.cm2
  north p z := by rw [r.split]; exact r.device.north p z
  opp := r.device.pair
  per := by rw [r.split]; exact r.device.per
  twins := by
    funext p
    rw [splitMetric, r.solder.twins]
    rfl
  flip p := by
    rw [r.split]
    exact (r.device.inversion p).symm
end Panels

structure Panel (f : Hy (Bool → ESU → MM)) (g : Hy (ESU → MM)) (B : MM) : Prop where
  data : Ev (Screen f g)
  rate (w) (p : Hy ESU) : ‖Ederivs w (fun q => f true q - B) p‖ ≲[cuff] √M

lemma first : Panel splitSolder (bothSolder pump) 1 where
  data := run.mono Run.solder
  rate w p := by
    let L : Phase →L[ℝ] MM :=
      PairingAPI.legPart_lin.mk'.toContinuousLinearMap.comp (.fst ..)
    have k : Ev (‖Ederivs w (fun q => splitSolder true q - 1) p‖ ≤ ‖L‖ * ‖Ederivs w pump p‖) := by
      filter_upwards [run] with _ r
      have e : (fun q => splitSolder true q - 1) = fun q => L (pump q) := by
        funext q
        change (pump q).solder - 1 = _
        rw [PairingAPI.solder_eq, add_sub_cancel_left]
        rfl
      rw [e, Ederivs, ESU.isDFrame.frDs_clm _ ((r.background.smooth _).order _)]
      exact L.le_opNorm _
    price [k, rate' w p]

lemma second : Panel splitMetric Yard.dome ESU.eta where
  data := run.mono Run.screen
  rate w p := by
    obtain ⟨c, b⟩ := YardOK.circ.in_frame w
    refine .trans (.of_le (.of_forall (norm_nonneg _)) ?_) (cap_rate c)
    filter_upwards [run, b] with i r b
    rw [r.split]; exact b _

namespace Panel
variable {f : Hy (Bool → ESU → MM)} {g : Hy (ESU → MM)} {B : MM} (h : Panel f g B)
include h

lemma low (w) : Ev (∀ p, ‖Ederivs w (fun q => f true q - B) p‖ ≤ kitSize / 9) := by
  refine ev_forall.mpr fun p => ?_
  have t : Ev (9 * ‖Ederivs w (fun q => f true q - B) p‖ ≤ kitSize) :=
    save (by price [h.rate w p])
  price [t]

lemma coeff (b : Bool) : RM.Coeff .base kitSize (fun p => f b p - B) where
  per := h.data.mono fun r p => by dsimp only; rw [r.perBoth b p]
  cm k := h.data.mono fun r p => ((r.cmBoth b p).order k).sub cmAt_const
  bound w p := by
    have t : Ev (‖Ederivs w (fun q => f b q - B) p‖ ≤ kitSize / 9) := by
      filter_upwards [h.data, h.low w] with i r k
      cases b
      · rw [r.twins, Ederivs_opposite w (fun p => f true p - B) _]
        exact k _
      exact k _
    price [t]

lemma nine : Ev (∀ w : List (Fin 4), w.length ≤ 2 → ∀ p,
    ‖Ederivs w (fun q => g q - B) p‖ ≤ kitSize / 9) := by
  refine ev_forall.mpr fun w => ev_imp.mpr fun a => ?_
  obtain ⟨u, e⟩ := words a
  filter_upwards [h.low u, h.data, a, e] with i k r a e p
  obtain ⟨q, t⟩ := r.choose B w a p
  rw [t, e]; exact k q

lemma lip : Ev (∀ w : List (Fin 4), w.length ≤ 1 → ∀ p q,
    dist (Ederivs w g p) (Ederivs w g q) ≤ kitSize * dist p q) := by
  filter_upwards [h.data, h.nine] with i r n w a p q
  have c : Cm ESU 1 (Ederivs w g) :=
    r.cm2.frDs ESU.isDFrame w (by exact_mod_cast show 1+w.length ≤ 2 by omega)
  nth_rw 1 [show kitSize = 9 * (kitSize/9) by ring]
  refine ESU.dist_le_of_Ederiv c (fun j x => ?_) p q
  rw [← Ederivs_cons]
  have k : (j::w).length ≤ 2 := by rw [List.length_cons]; omega
  have t := n _ k x
  rwa [Ederivs, ESU.isDFrame.frDs_sub _ ((r.cm2 _).of_le (by exact_mod_cast k)) cmAt_const,
    frDs_const _ (by simp), Pi.zero_apply, sub_zero] at t
end Panel

theorem cost_stage : StageCost where
  solder := first.coeff
  metric := second.coeff
  solder_match := first.data.mono Screen.seam
  metric_match := second.data.mono Screen.seam
  solder_map := first.data.mono Screen.reflect
  metric_map := second.data.mono Screen.reflect

theorem duo_stage : StageDuo where
  cm := first.data.mono fun r => r.cm2
  bound := first.nine.mono fun t w k p => by linarith [t w k p, norm_nonneg (Ederivs w
    (fun q => bothSolder pump q - 1) p)]
  lip := first.lip
  split_cm b := first.data.mono fun r => r.cmBoth b
  metric_cm b := second.data.mono fun r => r.cmBoth b
end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance]
  SmoothBranching.ADS.Soft.Geo.Booth.match_stage
  SmoothBranching.ADS.Soft.Geo.Booth.ok_stage
  SmoothBranching.ADS.Soft.Geo.Booth.small_stage
  SmoothBranching.ADS.Soft.Geo.Booth.active_stage
  SmoothBranching.ADS.Soft.Geo.Booth.cost_stage
  SmoothBranching.ADS.Soft.Geo.Booth.duo_stage

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Soft.Geo.Booth
