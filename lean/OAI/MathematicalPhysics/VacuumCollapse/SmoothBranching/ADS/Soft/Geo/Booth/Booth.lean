module

import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.VRing
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyDNorm
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Soft.Geo.Skin
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Soft.Geo.Pump

/-!
# Pump construction

Build the phase for reversal. On the central long interval
use the canonical lift. Since for periodic extension the circle
metric needn't solve the approximate equations everywhere, further
out in time we taper to a purely algebraic phase. We also verify
doubling conditions at the wall.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Soft.Geo.Booth

set_option autoImplicit false

@[expose] public section
noncomputable section

section
open scoped VacuumCollapse.Extensions.Matrix PolyFamily VRing

open Set
open Filter hiding map₂
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

open CEFE Action
open Recipe Reflection Years Ultra WGeo
set_option linter.unusedSectionVars false
open scoped Real

abbrev MM := Mat 4 4

def shade (x : MM × Frm ℝ) : Phase :=
  ((fun i => (x.2 i, x.1.col i, -(1/2 : ℝ) • x.1.col i, 0)), 0, 0, 0)

lemma shade_lin : IsLinearMap ℝ shade := by
  unfold shade
  poly_fam

def dimmer (f : ESU → MM) (p) := shade (frame f p - 1, scale f p)

lemma dimmer_good {f : ESU → MM} {p} (h : Test1 f p) : (dimmer f p).Good p := by
  constructor
  · intro i
    have e : ESU.z p • scale f p = scaleNum (normal p) (frame f p) := by
      by_cases z : ESU.z p = 0
      · rw [z, zero_smul, h z]
      exact z_scale_off f z
    have e' : ESU.z p * scale f p i =
        mdot ((frame f p - 1).col i) (normal p) := by
      have l : (frame f p - 1).col i = (frame f p).col i - ESU.leg i := by
        ext j; simp [ESU.leg, Matrix.one_apply, Pi.single_apply]
      rw [l]
      exact congr_fun e i
    let v := (frame f p - 1).col i
    refine Prod.ext (sub_eq_zero.mpr ((mul_comm ..).trans e')) (Prod.ext ?_ ?_)
    · change _ • (_ • v) + LorAlg.act 0 _ + _ • v = 0
      vring
    · change -mdot (_ • v) (normal p) - scale f p i * (ESU.z p / 2) = 0
      have s (r : ℝ) : mdot (r • v) (normal p) = r * (ESU.z p * scale f p i) := by rw [e']; vring
      rw [s]
      ring
  · change 0 = conjugateB (_, _, 0, 0)
    vring

def blend (t : ℝ) (u v : Phase) := t • u + (1-t) • v

lemma pack_eq {p} {u : Phase} (h : u.Good p) (c : u.c = 0) :
    Recipe.pack (ESU.I₀ p) u.a u.F = u := by
  simpa only [add_sub_cancel_left] using (ofSplit_pack (ESU.I₀ p) (ESU.A₀ + u.a) u.F).symm.trans
    (show ofSplit _ = u from Prod.ext (add_sub_cancel_left ..) (Prod.ext
      (by simpa [Phase.split, c] using! h.dual.symm) (Prod.ext c.symm rfl)))

lemma blend_good {p} {u v : Phase} (h : u.Good p) (k : v.Good p)
    (c : u.c = 0) (d : v.c = 0) (t : ℝ) :
    (blend t u v).Good p ∧ (blend t u v).c = 0 := by
  let x := (u.a, u.F)
  let y := (v.a, v.F)
  let z := t • x + (1-t) • y
  have e : phase p (ESU.A₀ + z.1) z.2 = blend t u v := by
    rw [phase_pack, add_sub_cancel_left, blend]
    change Function.uncurry (Recipe.pack _) (_+_) = _
    have l := linear_pack (ESU.I₀ p)
    rw [l.map_add, l.map_smul, l.map_smul]
    dsimp only [Function.uncurry, x, y]
    rw [pack_eq h c, pack_eq k d]
  rw [← e]
  refine ⟨phase_good ?_ _, rfl⟩
  rw [add_sub_cancel_left]
  funext i
  change TAlg.act (t • u.a i + (1-t) • v.a i) _ = 0
  have l : IsLinearMap ℝ (fun a => TAlg.act a (ESU.I₀ p)) := by poly_fam
  rw [l.map_add, l.map_smul, l.map_smul, h.fixes, k.fixes]
  simp

variable [GeoExterior] [ReflectionAPI] [CovarianceAPI] [PairingAPI]

lemma dimmer_solder (f p) : (dimmer f p).solder = frame f p := by
  rw [PairingAPI.solder_eq]
  exact add_sub_cancel ..

lemma dimmer_cm {f p} (h : RegSpin ∞ f p) : CmAt ESU ∞ (dimmer f) p :=
  ((h.frame_cd.sub cmAt_const).prodMk h.scale_cd).postcomp
    (LinearMap.toContinuousLinearMap shade_lin.mk').contDiff.contDiffAt

structure Single (f : ESU → MM) : Prop where
  cm : Cm ESU ∞ f
  close (p) : Close f p
  symm (p) : (f p).IsSymm
  test (p) : Test1 f p
  inversion (p) : f p = SmoothBranching.pull (f (inversion.map p)) (rot4 p.2)

namespace Single

variable {f : ESU → MM} (h : Single f)
include h

lemma spin (p) : RegSpin ∞ f p :=
  regSpin le_rfl (h.close p) (h.cm p) (.of_forall h.test)

lemma dimmer_cm (p) : CmAt ESU ∞ (dimmer f) p := Booth.dimmer_cm (h.spin p)

lemma dimmer_inv (p) : pullPhase .inversion (dimmer f) p = dimmer f p := by
  have := nhds_off_neBot p
  refine tendsto_nhds_unique_of_eventuallyEq (l := 𝓝[{q | ESU.z q ≠ 0}] p)
    (pull_smooth le_rfl (h.dimmer_cm _)).continuousAt.continuousWithinAt
    (h.dimmer_cm p).continuousAt.continuousWithinAt ?_
  filter_upwards [self_mem_nhdsWithin] with q z
  have g y := dimmer_good (h.test y)
  have k := (CovarianceAPI.good_inversion q _).mpr (g _)
  refine good_ext k (g q) (a_unique z k (g q) ?_ (fun i => ?_))
    ((ReflectionAPI.turnOne_turns ReflectionAPI.turnLor_unit.toTurns).lin _ |>.map_zero)
    ((ReflectionAPI.turnTwo_turns ReflectionAPI.turnLor_unit.toTurns).lin _ |>.map_zero)
  · change (viaPhase _ _ _).solder = _
    rw [CovarianceAPI.solder_inversion, dimmer_solder, dimmer_solder]
    exact (frame_invert (h.close _) (h.inversion _)).symm
  · rw [congrFun (pull_a _) q]
    refine (congr_fun (map_pull₁ (b := TAlg.γ) (by poly_fam) _ _) i).trans ?_
    exact congr_fun ((ReflectionAPI.turnOne_turns ReflectionAPI.turnLor_unit.toTurns).lin _
      |>.map_zero) i

end Single

/-! ### Wall agreement at opposite points -/

structure Double (f g : ESU → MM) : Prop extends Single f where
  north (p) : 0 ≤ ESU.z p → g p = f p
  cm2 : Cm ESU 2 g
  pair (p) : g (ESU.opposite p) = g p

variable {p : ESU}

lemma north_extend {E : Type} [TopologicalSpace E] [T2Space E] {u v : ESU → E}
    (hz : 0 ≤ ESU.z p) (hu : ContinuousAt u p) (hv : ContinuousAt v p)
    (he : ∀ᶠ q in 𝓝 p, 0 < ESU.z q → u q = v q) : u p = v p := by
  have : (𝓝[ESU.phys] p).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.mp (by rw [SlabLaw.closure_phys]; exact hz)
  exact tendsto_nhds_unique_of_eventuallyEq (l := 𝓝[ESU.phys] p)
    hu.continuousWithinAt hv.continuousWithinAt (eventually_nhdsWithin_iff.mpr he)

lemma opp_n (p) : normal (ESU.opposite p) = -normal p := by
  funext i
  cases i using Fin.cases
  · change (0:ℝ) = -0; simp
  · rename_i i; fin_cases i <;> rfl

abbrev op := ESU.opposite

lemma coc : Continuous op := continuous_iff_continuousAt.mpr fun p =>
  (ESU.cd_opposite (k := 0) p).continuousAt

lemma opp_z (p) : ESU.z (op p) = -ESU.z p := rfl

lemma opp_Ed (e : ESU → Frm (V 4)) :
    Ed₁ (e ∘ op) p = Ed₁ e (op p) := by
  unfold Ed₁
  apply congrArg
  funext i j
  unfold ED₁
  simp only [Function.comp_def, op, Ederiv_opposite]

namespace Double

variable {f g : ESU → MM} (h : Double f g)
include h

lemma frame_pair (p) : frame g (op p) = frame g p := by
  rw [frame, frame, h.pair, coframeAt, coframeAt, opp_n]
  simp [Recipe.taper]

lemma germs (z : 0 < ESU.z p) : g =ᶠ[𝓝 p] f := by
  filter_upwards [(ESU.cm_z (k := 0) p).continuousAt.eventually (lt_mem_nhds z)] with q z
  exact h.north q (le_of_lt z)

lemma close2 (p) : Close g p := by
  rcases le_total 0 (ESU.z p) with z|z
  · rw [Close, h.north p z]; exact h.close p
  · rw [Close, ← h.pair, h.north (op p) (by rwa [opp_z, neg_nonneg])]
    exact h.close _

lemma spin2 (p) : RegSpin 1 g p := by
  refine regSpin (by decide) (h.close2 _) (h.cm2 p) (.of_forall fun q z => ?_)
  rw [frame, h.north q z.ge]
  exact h.test q z

lemma scale_north (z : 0 ≤ ESU.z p) : scale g p = scale f p :=
  north_extend z (h.spin2 p).scale_cd.continuousAt (h.toSingle.spin p).scale_cd.continuousAt
    (.of_forall fun _ a => scale_congr (h.germs a))

lemma gamma_north (z : 0 ≤ ESU.z p) : gamma g p = gamma f p :=
  north_extend z (h.spin2 p).gamma_cd.continuousAt (h.toSingle.spin p).gamma_cd.continuousAt
    (.of_forall fun _ a => gamma_congr (h.germs a))

lemma scale_pair (p) : scale g (op p) = scale g p := by
  have := nhds_off_neBot p
  have c : Continuous (scale g) :=
    continuous_iff_continuousAt.mpr fun q => (h.spin2 q).scale_cd.continuousAt
  refine tendsto_nhds_unique_of_eventuallyEq (l := 𝓝[{q | ESU.z q ≠ 0}] p)
    (c.comp coc).continuousWithinAt c.continuousWithinAt ?_
  filter_upwards [self_mem_nhdsWithin] with q z
  rw [Function.comp_apply, scale, divide, divide, opp_z, ite_eq_right (neg_ne_zero.mpr z),
    ite_eq_right z, h.frame_pair, opp_n, inv_neg, neg_smul, ← smul_neg]
  congr 1
  funext i
  change -mdot _ (-_) = mdot _ _
  vring

lemma gamma_pair (p) : gamma g (op p) = gamma g p := by
  let e q := (frame g q).col
  have a : e ∘ op = e := funext fun q => congrArg Matrix.col (h.frame_pair q)
  rw [gamma, h.frame_pair, ← opp_Ed e, a, h.scale_pair]
  rfl

lemma dimmer_pair (z : ESU.z p = 0) : dimmer f (op p) = dimmer f p := by
  have y : 0 ≤ ESU.z (op p) := by rw [opp_z, z, neg_zero]
  have e : frame f (op p) = frame f p := by
    simpa only [frame, h.north p z.ge, h.north (op p) y] using h.frame_pair p
  rw [dimmer, dimmer, e, ← h.scale_north y, h.scale_pair, h.scale_north z.ge]

lemma conn2 (t : ∀ᶠ q in 𝓝 p, Test2 f q) : RegConn 0 g p := by
  refine RegSpin.conn (by decide) (h.spin2 p) (t.mono fun q a z => ?_)
  rw [h.gamma_north z.ge]
  exact a z

lemma conn_north (z : 0 ≤ ESU.z p) (t : ∀ᶠ q in 𝓝 p, Test2 f q) :
    conn g p = conn f p :=
  north_extend z (h.conn2 t).conn_cd.continuousAt
    ((h.toSingle.spin p).conn (k := ∞) le_rfl t).conn_cd.continuousAt
    (.of_forall fun _ a => conn_congr (h.germs a))

lemma conn_pair (z : ESU.z p = 0) (t : ∀ᶠ q in 𝓝 p, Test2 f q)
    (t' : ∀ᶠ q in 𝓝 (op p), Test2 f q) : conn f (op p) = conn f p := by
  rw [← h.conn_north z.ge t, ← h.conn_north (by rw [opp_z, z, neg_zero]) t']
  refine north_extend (u := conn g ∘ op) z.ge
    ((h.conn2 t').conn_cd.continuousAt.comp coc.continuousAt)
    (h.conn2 t).conn_cd.continuousAt ?_
  filter_upwards with q w
  rw [Function.comp_apply, conn, conn, h.frame_pair, h.scale_pair, h.gamma_pair]
  congr 1
  rw [divide, divide, opp_z, ite_eq_right (neg_ne_zero.mpr w.ne'), ite_eq_right w.ne',
    opp_n, h.gamma_pair, inv_neg, neg_smul, ← smul_neg]
  congr 1
  funext i
  change -LorAlg.act _ (-_) = LorAlg.act _ _
  vring

end Double

lemma op_eq (p) : inversion.map (wall.map p) = op p := by
  rw [ReflectionAPI.map_comm]
  exact Prod.ext rfl (congrArg Neg.neg (inv_inv p.2))

lemma otherConn_eq {v : ESU → Phase} (i : pullPhase .inversion v = v) (p) :
    otherConn v p = (v (op p)).a := by
  conv_lhs => rw [← i]
  rw [otherConn, pull_a, ← op_eq]
  exact (ReflectionAPI.turnOne_turns ReflectionAPI.turnAlg_unit.toTurns).inv .wall _ _

lemma otherSolder_eq {v : ESU → Phase} (i : pullPhase .inversion v = v) :
    otherSolder v = fun p => (v (op p)).solder := by
  funext p
  rw [otherSolder, otherConn_eq i]
  rfl

structure Pair {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (u v : ESU → E) : Prop where
  cm : Cm ESU ∞ u
  cm2 : Cm ESU 2 v
  north (p : ESU) : 0 ≤ ESU.z p → v p = u p
  opp (p : ESU) : v (op p) = v p

namespace Pair
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {u v : ESU → E}
variable (h : Pair u v) {w : List (Fin 4)} (k : w.length ≤ 2)
include h k

lemma top (z : 0 ≤ ESU.z p) : Ederivs w v p = Ederivs w u p := by
  have t : (0:ℕ∞ω) + w.length ≤ 2 := by rw [zero_add]; exact_mod_cast k
  refine north_extend z ((h.cm2 p).frDs ESU.isDFrame _ t).continuousAt
    ((h.cm p).Ederivs w).continuousAt (.of_forall fun q z => frDs_congr _ _ ?_)
  filter_upwards [(ESU.cm_z (k := 0) q).continuousAt.eventually (lt_mem_nhds z)] with _ a
  exact h.north _ (le_of_lt a)

lemma bottom (z : ESU.z p ≤ 0) : Ederivs w v p = Ederivs w (fun q => u (op q)) p := by
  rw [Ederivs_opposite, ← h.top k (by rwa [opp_z, neg_nonneg]), ← Ederivs_opposite,
    funext h.opp]

lemma wall (z : ESU.z p = 0) : Ederivs w u p = Ederivs w (fun q => u (op q)) p :=
  (h.top k z.ge).symm.trans (h.bottom k z.le)

end Pair

section Time

def peak (x : ℝ) := Real.smoothTransition (5-x^2)

lemma peak_cd : ContDiff ℝ ∞ peak :=
  Real.smoothTransition.contDiff.comp (by fun_prop)

variable [Request] [Design] [Moment]

def fader (t) := peak (t / margin)

lemma margin_pos : 0 < margin := Real.rpow_pos_of_pos M_pos _

lemma fader_zero (t : ℝ) (ht : 3*margin ≤ |t|) : fader t = 0 := by
  have h : 3 ≤ |t / margin| := by
    rwa [abs_div, abs_of_pos margin_pos, le_div_iff₀ margin_pos]
  exact Real.smoothTransition.zero_of_nonpos (by nlinarith [sq_abs (t / margin)])

lemma fader_one (t : ℝ) (ht : |t| ≤ 2*margin) : fader t = 1 := by
  have h : |t / margin| ≤ 2 := by
    rwa [abs_div, abs_of_pos margin_pos, div_le_iff₀ margin_pos]
  exact Real.smoothTransition.one_of_one_le (by nlinarith [sq_abs (t / margin), abs_nonneg (t / margin)])

def key (p : ESU) := fader (foldTime p.1)

def wrap (p : ESU) : ESU := (foldTime p.1, p.2)

lemma period_copy {E : Type} {f : ESU → E} (h : RM.Per f) (p) :
    ∃ t, ESU.shift t p = wrap p ∧ f ∘ ESU.shift t = f := by
  let n := toIcoDiv Yperiod_pos (-(Yperiod / 2)) p.1
  refine ⟨(-n) • Yperiod, Prod.ext (by rw [neg_smul]; rfl) rfl, ?_⟩
  funext q
  have e : Function.Periodic (fun x => f (x, q.2)) Yperiod := fun x => h (x, q.2)
  exact e.zsmul _ _

lemma per_wrap {E : Type} {f : ESU → E} (h : RM.Per f) (p) : f (wrap p) = f p := by
  obtain ⟨t, a, b⟩ := period_copy h p
  rw [← a]; exact congrFun b p

lemma deriv_wrap {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ESU → E} (h : RM.Per f) (p) (w) : Ederivs w f (wrap p) = Ederivs w f p := by
  obtain ⟨t, a, b⟩ := period_copy h p
  rw [← a, ← Ederivs_shift]
  exact congrArg (fun f => Ederivs w f p) b

def mixer (f : ESU → MM) (p) := blend (key p) (lift f p) (dimmer f p)

lemma mixer_solder (f p) : (mixer f p).solder = frame f p := by
  have e := lift_solder f p
  have d := dimmer_solder f p
  rw [PairingAPI.solder_eq, add_comm, ← eq_sub_iff_add_eq] at e d ⊢
  let l := PairingAPI.legPart_lin
  change legPart (_ • (lift f p).a + _ • (dimmer f p).a) = _
  rw [l.map_add, l.map_smul, l.map_smul, e, d, ← add_smul, add_sub_cancel, one_smul]

lemma mixer_per {f : ESU → MM} (h : RM.Per f) : RM.Per (mixer f) := by
  have e : f ∘ ESU.shift RM.Period.len = f := funext h
  intro p
  have k : key (ESU.shift RM.Period.len p) = key p :=
    congrArg fader (foldTime_periodic _)
  rw [mixer, k, ← lift_shift, dimmer,
    ← Function.comp_apply (f := frame f), ← frame_shift,
    ← Function.comp_apply (f := scale f), ← scale_shift, e]; rfl

def Center (p : ESU) := |p.1| < 3*Yperiod / 4
def Mid (p : ESU) := |p.1| < 4*margin

lemma center_wrap (p) : Center (wrap p) :=
  (foldTime_bound p.1).trans_lt (by linarith [Yperiod_pos])

lemma mid_near (hp : Mid p) : ∀ᶠ q in 𝓝 p, Mid q :=
  continuous_fst.abs.continuousAt.eventually (gt_mem_nhds hp)

structure Mixer (f g : ESU → MM) : Prop extends Double f g where
  room : 16*margin < Yperiod
  per : RM.Per f
  reg (q) : Mid q → Regular ∞ f q
  six (q) : Mid q → Regular 6 f q
  t2 (q) : Mid q → Test2 f q
  good (q) : Mid q → (lift f q).Good q

namespace Mixer

variable {f g : ESU → MM} (h : Mixer f g)
include h

lemma key_eq (hp : Center p) : key p = fader p.1 := by
  apply fold_support _ _ _ hp
  intro t ht
  apply fader_zero
  rcases ht with a|a <;> linarith [h.room, neg_le_abs t, le_abs_self t, margin_pos]

lemma key_near (hp : Center p) : ∀ᶠ q in 𝓝 p, key q = fader q.1 := by
  have e : ∀ᶠ q in 𝓝 p, Center q :=
    continuous_fst.abs.continuousAt.eventually (gt_mem_nhds hp)
  exact e.mono fun _ a => h.key_eq a

lemma key_zero (hp : Center p) (b : ¬ Mid p) : ∀ᶠ q in 𝓝 p, key q = 0 := by
  have a : 3*margin < |p.1| := by unfold Mid at b; linarith [margin_pos]
  filter_upwards [h.key_near hp, continuous_fst.abs.continuousAt.eventually (lt_mem_nhds a)]
    with q e w
  rw [e, fader_zero _ (le_of_lt w)]

omit h in
lemma off (e : key p = 0) : mixer f p = dimmer f p := by
  simp [mixer, blend, e]

lemma exact_core (m : |p.1| ≤ 2*margin) : mixer f p = lift f p := by
  have c : Center p := m.trans_lt (by linarith [h.room, margin_pos])
  simp [mixer, blend, h.key_eq c, fader_one _ m]

lemma smooth_center (hp : Center p) : CmAt ESU ∞ (mixer f) p := by
  have d := h.toSingle.dimmer_cm p
  by_cases m : Mid p
  · have t : CmAt ESU ∞ key p := by
      have j : ContDiff ℝ ∞ fader := peak_cd.comp (contDiff_id.div_const _)
      exact ((ESU.cm_fst p).postcomp j.contDiffAt).congr_of_eventuallyEq (h.key_near hp)
    exact (t.smul (h.reg _ m).lift_cd).add ((cmAt_const.sub t).smul d)
  · exact d.congr_of_eventuallyEq ((h.key_zero hp m).mono fun _ => off)

lemma smooth (p) : CmAt ESU ∞ (mixer f) p := by
  obtain ⟨t, a, b⟩ := period_copy (mixer_per h.per) p
  have c : Center (ESU.shift t p) := a.symm ▸ center_wrap p
  rw [← b]
  exact (h.smooth_center c).comp p (ESU.cd_shift _ _)

lemma valid_center (hp : Center p) :
    (mixer f p).Good p ∧ (mixer f p).c = 0 := by
  have k := dimmer_good (h.test p)
  by_cases m : Mid p
  · exact blend_good (h.good p m) k rfl rfl _
  rw [off (h.key_zero hp m).self_of_nhds]
  exact ⟨k, rfl⟩

lemma valid (p) : (mixer f p).Good p ∧ (mixer f p).c = 0 := by
  rw [← per_wrap (mixer_per h.per)]
  obtain ⟨g, c⟩ := h.valid_center (center_wrap p)
  exact ⟨⟨g.fixes, g.dual⟩, c⟩

lemma inv_center (hp : Center p) :
    viaPhase .inversion p.2 (mixer f (Reflection.inversion.map p)) = mixer f p := by
  have e := h.toSingle.dimmer_inv p
  by_cases m : Mid p
  swap
  · have a := (h.key_zero hp m).self_of_nhds
    rw [off a, off (p := inversion.map p) a]
    exact e
  have i := invert
    ((mid_near m).mono fun _ b => ⟨h.close _, h.six _ b⟩)
    ((mid_near m).mono fun _ b => ⟨h.close _, h.six _ b⟩) (.of_forall h.inversion)
  have l := (ReflectionAPI.viaPhase_unit .inversion).lin p.2
  rw [mixer, mixer, blend, l.map_add, l.map_smul, l.map_smul, blend, i]
  exact congrArg (fun d => _ + (1-key p) • d) e

lemma inv : pullPhase .inversion (mixer f) = mixer f := by
  funext p
  change viaPhase _ _ (mixer f _) = mixer f p
  rw [← per_wrap (mixer_per h.per), ← per_wrap (mixer_per h.per) p]
  rw [show wrap (inversion.map p) = inversion.map (wrap p) from rfl,
    show p.2 = (wrap p).2 from rfl]
  exact h.inv_center (center_wrap p)

lemma conn_center (hp : Center p) (z : ESU.z p = 0) :
    (mixer f (op p)).a = (mixer f p).a := by
  have d := h.toDouble.dimmer_pair z
  by_cases m : Mid p
  · have a := h.toDouble.conn_pair z
      ((mid_near m).mono fun _ => h.t2 _)
      ((mid_near (p := op p) m).mono fun _ => h.t2 _)
    rw [mixer, d]
    change _ • (lift f _).a + _ = _ • (lift f _).a + _
    rw [lift_a, lift_a, a]
    rfl
  · have e := (h.key_zero hp m).self_of_nhds
    rw [off e, off (p := op p) e, d]

lemma solder_pair :
    Pair (fun q => (mixer f q).solder) (frame g) := by
  simp only [mixer_solder]
  exact ⟨fun q => (h.toSingle.spin q).frame_cd,
    fun q => (h.toDouble.spin2 q).frame_cd,
    fun q z => by rw [frame, h.north q z]; rfl, h.toDouble.frame_pair⟩

lemma background : Background (mixer f) where
  per := mixer_per h.per
  smooth := h.smooth
  good p := (h.valid p).1
  c_zero p := (h.valid p).2
  inversion := h.inv
  conn_eq q z := by
    rw [otherConn_eq h.inv, ← per_wrap (mixer_per h.per) q, ← per_wrap (mixer_per h.per) (op q),
      show wrap (op q) = op (wrap q) from rfl]
    exact (h.conn_center (center_wrap q) z).symm
  solder_eq w k q z := by
    rw [otherSolder_eq h.inv]
    exact h.solder_pair.wall k z

lemma both : bothSolder (mixer f) = frame g := by
  funext q
  rw [bothSolder, otherSolder_eq h.inv]
  split
  · exact (h.solder_pair.north q ‹_›).symm
  · dsimp only; rw [← h.solder_pair.north (op q) (by rw [opp_z]; exact neg_nonneg.mpr (le_of_not_ge ‹_›)),
      h.solder_pair.opp]

end Mixer
end Time

/-! ### Yard geometry -/
abbrev disc := Skin.disk

lemma disc_dom (x) : x ∈ disc.dom := trivial

lemma framed_eq (g) (hz : ESU.z p ≠ -1) : framed g p = disc.framed g p := ite_eq_right hz

lemma framed_per [RM.Period] {g} (h : ∀ x, g (x + tx RM.Period.len 0) = g x) :
    RM.Per (framed g) := by
  intro p
  by_cases z : ESU.z p = -1
  · rw [framed, framed, ite_eq_left z, ite_eq_left (show ESU.z (ESU.shift _ p) = _ from z)]
  have hp := disc.back_mem z
  have e := (disc.framed_shift (g := g) hp RM.Period.len).self_of_nhds
  rw [disc.showP_back z, funext h] at e
  rw [framed_eq, framed_eq _ z]; exact e
  exact z

structure Mild (g : Rep) : Prop where
  nice : Yard.Nice g
  close (q : ESU) : Close (framed g) q

namespace Mild
variable {g : Rep} (h : Mild g)
include h

lemma near (x) : disc.Near x (g x) := by
  have c := h.close (disc.showP x)
  rwa [Close, framed_eq _ (disc.showP_off (disc_dom x)),
    disc.framed_showP _ (disc_dom x)] at c

lemma single (a : Yard.Aligned g) : Single (framed g) where
  cm := h.nice.smooth_frame
  close := h.close
  symm q := (h.nice.sliced_frame q).isSymm
  inversion q := (a.inversion q).symm
  test q z := by
    have e : ESU.z q ≠ -1 := by simp [z]
    let x := disc.back q
    have y : disc.showP x = q := disc.showP_back e
    apply scaleNum_wall (readyAt (h.close q)) (a.sliced_frame q).isSymm z
    rw [framed_eq _ e, ← y, disc.framed_showP _ (disc_dom _)]
    have hd := disc.det_toCoord (disc.showP_off (disc_dom x))
    rw [inv_pull, show ∀ b c : MM, b*c*bᵀ = SmoothBranching.pull c bᵀ from fun _ _ => by simp [SmoothBranching.pull],
      bil_pull, ← disc.dz_toCoord (disc_dom x), Matrix.transpose_nonsing_inv,
      inv_mulVec_mulVec₀ (by rwa [Matrix.det_transpose])]
    exact a.wall x (by change disc.z x = _; rw [disc.z_showP x |>.symm, y, z])

lemma double (a : Yard.Aligned g) : Double (framed g) (doubled g) where
  toSingle := h.single a
  north _ z := ite_eq_left z
  cm2 := a.cd_double
  pair := a.opposite

end Mild

variable [Request] [Design] [Scene] [Yard]

/-- Stage data. -/
@[instance_reducible] def stage : Stage where
  pt := ⟨mixer (framed Yard.circle)⟩

attribute [local instance] stage

variable [UIdx] [Atlas]

structure Run : Prop extends Yard.Setup where
  mild : Mild Yard.g
  mc : Mild Yard.circle
  ms : Mild Yard.shadow
  room : 16*margin < Yperiod
  range : 4*margin < Yard.span
  reached : Yard.span < Yard.reach

abbrev Early (x : V 4) := |x 0| < 4*margin

lemma early_near {x} (hx : Early x) : ∀ᶠ y in 𝓝 x, Early y :=
  (continuous_apply 0).abs.continuousAt.eventually (gt_mem_nhds hx)

namespace Run
variable (h : Run) {x : V 4}
include h

lemma ok (hx : Early x) : |x 0| ≤ Yard.reach := (hx.trans (h.range.trans h.reached)).le

lemma fits (hx : Early x) (z : 0 ≤ defZ x) : disc.Fits Yard.g Yard.resid x where
  mem := disc_dom _
  smooth := h.long.smooth.contDiffAt
  resid := h.smooth_resid x (h.ok hx) z
  near := h.mild.near _
  symm := .of_forall fun y _ => (h.long.sliced y).isSymm
  euler := (early_near hx).mono fun y hy w => h.solves y (h.ok hy) w

lemma fits_any (hx : Early x) : ∃ r, disc.Fits Yard.g r x := by
  rcases le_or_gt 0 (disc.z x) with z|z
  · exact ⟨_, h.fits hx z⟩
  have a := (disc.cd_z.continuous.continuousAt.eventually (gt_mem_nhds z))
  exact ⟨fun _ => 0, disc_dom _, h.long.smooth.contDiffAt, contDiffAt_const, h.mild.near _,
    .of_forall fun y _ => (h.long.sliced y).isSymm,
    a.mono fun _ z w => ((lt_asymm w z).elim)⟩

lemma fit_shadow (hx : Early x) : disc.Fits Yard.shadow 0 x where
  mem := disc_dom _
  smooth := h.shadow_nice.smooth.contDiffAt
  resid := contDiffAt_const
  near := h.ms.near _
  symm := .of_forall fun y _ => (h.shadow_nice.sliced y).isSymm
  euler := (early_near hx).mono fun y hy w => h.shadow_solves y (h.ok hy) w

lemma frame_eq (hx : Early x) :
    framed Yard.circle =ᶠ[𝓝 (disc.showP x)] disc.framed Yard.g := by
  rw [EventuallyEq, disc.eventually_showP (disc_dom x)]
  filter_upwards [early_near hx] with y hy
  rw [framed_eq _ (disc.showP_off _), disc.framed_showP _ (disc_dom y),
    disc.framed_showP _ (disc_dom y), h.agrees y (hy.trans h.range).le]
  exact disc_dom y

variable [ConformalAPI] [Adapter.RawAPI] [InitialAPI]

lemma center_info (m : Mid p) :
    Test2 (framed Yard.circle) p ∧ Test3 (framed Yard.circle) p ∧
      (lift (framed Yard.circle) p).Good p := by
  by_cases z : ESU.z p = 0
  swap
  · exact ⟨fun e => (z e).elim, fun e => (z e).elim,
      phase_good (fixes_off _ z) _⟩
  let y := disc.back p
  have c := disc.at_back (show ESU.z p ≠ -1 by simp [z])
  have e : disc.showP y = p := c.showP
  have a : Early y := by unfold Early y; rw [c.time]; exact m
  obtain ⟨_, f⟩ := h.fits_any a
  have k := h.frame_eq a
  rw [← e, lift_congr k]
  exact ⟨fun w => by rw [gamma_congr k]; exact f.seat.test2 w,
    fun w => by
      rw [spinCurv_congr (k.eventuallyEq_nhds.mono fun _ => conn_congr)]
      exact f.seat.test3 w,
    phase_good f.seat.fixes _⟩

lemma reg {n : ℕ∞ω} (m : Mid p) (hn : n ≤ ∞) (hn' : n+1+1+1+1 ≤ ∞) :
    Regular n (framed Yard.circle) p :=
  regular hn (h.mc.close _) ((h.circ.smooth_frame _).of_le hn')
    (.of_forall (h.mc.single h.circ).test)
    ((mid_near m).mono fun _ b => (h.center_info b).1)
    ((mid_near m).mono fun _ b => (h.center_info b).2.1)

lemma device : Mixer (framed Yard.circle) Yard.dome where
  toDouble := h.mc.double h.circ
  per := framed_per h.periodic
  room := h.room
  reg _ m := h.reg m le_rfl le_rfl
  six _ m := h.reg m (by decide) (by decide)
  t2 _ m := (h.center_info m).1
  good _ m := (h.center_info m).2.2

lemma background : Background pump := h.device.background

lemma mixer_germ (a : |x 0| < 2*margin) :
    pump =ᶠ[𝓝 (disc.showP x)] disc.rep Yard.g := by
  have k : |(disc.showP x).1| < 2*margin := a
  filter_upwards [continuous_fst.abs.continuousAt.eventually (gt_mem_nhds k),
    (h.frame_eq (x := x) (by unfold Early; linarith [margin_pos])).eventuallyEq_nhds]
    with q b f
  exact (h.device.exact_core (le_of_lt b)).trans (lift_congr f)

lemma solder_pair : Pair (fun p => (pump p).solder) (bothSolder pump) := by
  rw [show bothSolder pump = _ from h.device.both]
  exact h.device.solder_pair

lemma metric (p) : (pump p).metric = framed Yard.circle p := by
  change SmoothBranching.pull ESU.eta (mixer _ _).solder = _
  rw [mixer_solder]
  exact (readyAt (h.mc.close p)).pull_eta (by simp [Recipe.taper, Matrix.IsSymm])
    (h.device.symm p)

lemma both (p) : SmoothBranching.pull ESU.eta (bothSolder pump p) = Yard.dome p := by
  have n q (z : 0 ≤ ESU.z q) : SmoothBranching.pull ESU.eta (bothSolder pump q) = Yard.dome q := by
    rw [h.solder_pair.north q z, h.device.north q z]
    exact h.metric q
  rcases le_total 0 (ESU.z p) with a|a
  · exact n _ a
  rw [← h.solder_pair.opp, ← h.device.pair]
  exact n _ (by rwa [opp_z, neg_nonneg])

variable [Theory]

lemma shadow_zero_pos (a : Early x) (z : 0 < disc.z x) :
    (disc.rep Yard.shadow (disc.showP x)).F = 0 := by
  let v := disc.rep Yard.shadow (disc.showP x)
  let e := v.solder * disc.jac x
  have o := (h.fit_shadow a).output
  have t := o.weyl z.le
  rw [h.shadow_weyl x (h.ok a) z.le] at t
  have t' : lowerR e (pull₂ (disc.jac x) v.F) = 0 := by
    have r : disc.z x • lowerR e (pull₂ (disc.jac x) v.F) = 0 := t.trans (by
      simp [Skin.correction, Cartan.metricTrace, show kulkarni (Yard.shadow x) 0 = 0 by ext; simp [kulkarni]])
    exact (smul_eq_zero.mp r).resolve_left z.ne'
  have d : e.det ≠ 0 := by
    rw [show e = _*_ from rfl, Matrix.det_mul]
    exact mul_ne_zero o.det (disc.det_jac (disc_dom x))
  have l : Function.Injective (lowerR e) :=
    Function.LeftInverse.injective (raiseD_lowerR d)
  have t'' : pull₂ (disc.jac x) v.F = 0 := by
    have lin : IsLinearMap ℝ (lowerR e) := by unfold lowerR SmoothBranching.pull; poly_fam
    exact l (t'.trans lin.map_zero.symm)
  rw [← pull₂_one v.F, ← disc.jac_mul_toCoord (disc_dom x), pull₂_mul, t'', pull₂_zero]

lemma shadow_zero (a : Early x) (z : 0 ≤ disc.z x) :
    (disc.rep Yard.shadow (disc.showP x)).F = 0 := by
  have c := (h.fit_shadow a).output.cd.snd.snd.snd.continuousAt
  refine north_extend (by rwa [disc.z_showP]) c continuousAt_const ?_
  rw [disc.eventually_showP (disc_dom x)]
  filter_upwards [early_near a] with y b w
  exact h.shadow_zero_pos b (by rwa [disc.z_showP] at w)

omit h in
lemma residual_congr {u v : ESU → Phase} (e : u =ᶠ[𝓝 p] v) :
    residual u p = residual v p ∧ curvature u p = curvature v p := by
  have s : toSplit u =ᶠ[𝓝 p] toSplit v := by
    filter_upwards [e] with _ a
    rw [toSplit, toSplit, a]
  have k := Ed₁_congr (s.fun_comp Split.U)
  have j := Ed_congr (s.fun_comp Split.I)
  have a := Ed₁_congr (s.fun_comp Split.a)
  have b := Ed₂_congr (s.fun_comp Split.b)
  simp only [Function.comp_def] at j k a b
  simp only [Action.residual, splitDeriv, curvature, s.self_of_nhds, j, k, a, b, and_self]

lemma residual (a : |x 0| < 2*margin) (z : 0 ≤ disc.z x) :
    Action.residual pump (disc.showP x) = disc.sourceAt x (Yard.g x) (Yard.resid x) :=
  (residual_congr (h.mixer_germ a)).1.trans
    ((h.fits (a.trans (by linarith [margin_pos])) z).output.residual_eq z)

lemma wall (a : |x 0| < 2*margin) (z : disc.z x = 0) :
    BackgroundWall pump (disc.showP x) := by
  have b : Early x := a.trans (by linarith [margin_pos])
  have k := h.fit_shadow b
  obtain ⟨e, eq⟩ := (h.fits b z.ge).seat.wall k.seat z
    ((early_near b).mono fun y c w v₁ v₂ _ _ => by rw [h.shadow_wall y (h.ok c) w])
  constructor
  · have f := e.f
    change traceTwo _ ((disc.rep Yard.g _).F - (disc.rep Yard.shadow (disc.showP x)).F) at f
    rwa [h.shadow_zero b z.ge, sub_zero, ← (h.mixer_germ a).self_of_nhds] at f
  · rw [(residual_congr (h.mixer_germ a)).2, eq, k.output.curvature_eq z.ge, h.shadow_zero b z.ge]
    have l (I) : IsLinearMap ℝ (map₂ (insertJ I)) := by poly_fam
    rw [(l _).map_zero, pull₂_zero]
  · rw [h.residual a z.ge, Skin.sourceAt_eq]
    change hTarget (ESU.z (disc.showP x)) _ = 0
    rw [disc.z_showP, z]
    funext i
    exact Prod.ext rfl (zero_smul _ _)

end Run
end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Soft.Geo.Booth.stage

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Soft.Geo.Booth
