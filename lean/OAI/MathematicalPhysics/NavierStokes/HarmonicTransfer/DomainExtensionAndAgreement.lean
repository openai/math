module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Edge
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.GratingSpectrumStatement
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ElasticDrive.Wake
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ReadoutAndReference
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.VerticalOperators
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.OpVert
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Tactic


open OAI.Analysis.AsymptoticField.AnalyticDisc
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace HarmonicTransfer
open Analysis.AsymptoticField Set
open scoped FastPack Pointwise

variable [Scale]

/-! ### Boxes on moments -/

section
namespace ElasticDrive

lemma maskGain_le (μ z) : maskGain μ z ≤ 1 := by
  unfold maskGain
  split
  · exact le_rfl
  · exact zGain_le _

lemma zGain_le_maskGain (μ z) : zGain z ≤ maskGain μ z := by
  unfold maskGain
  split
  · exact zGain_le _
  · exact le_rfl

lemma maskGain_pos (μ z) : 0 < maskGain μ z :=
  (zGain_pos _).trans_le (zGain_le_maskGain ..)

lemma maskGain_true (μ z) : maskGain μ z ≤ maskGain true z := by
  cases μ
  · have he : maskGain false z = zGain z := ite_eq_right fun h => Bool.false_ne_true h.1
    exact he.le.trans (zGain_le_maskGain ..)
  · exact le_rfl

lemma njCost_nonneg : 0 ≤ njCost := by refine ⟨?_, ?_, ?_⟩ <;> tfast

lemma njCost_le : njCost ≤ .const (Real.exp (-0.4)) := by refine ⟨?_, ?_, ?_⟩ <;> tfast

lemma gCost_nonneg (μ z) : 0 ≤ gCost μ z :=
  Cost.const_nonneg (mul_nonneg (by tfast) (maskGain_pos _ _).le)

lemma gCost_true (μ z) : gCost μ z ≤ gCost true z :=
  Cost.const_le_const (mul_le_mul_of_nonneg_left (maskGain_true ..) (by tfast))

lemma gCost_le (μ z) : gCost μ z ≤ .const (Real.exp (-0.4)) :=
  Cost.const_le_const ((mul_le_mul_of_nonneg_left (maskGain_le ..) (by tfast)).trans (by tfast))

end ElasticDrive

open ElasticDrive Packet

namespace Mom

lemma isTest_good (w) : IsTest (Good w) := by
  have h := IsTest.good (b := ySlab) w
  exact (h.prod (h.prod h)).iff fun _ =>
    ⟨fun g => ⟨g.n, g.j, g.g⟩, fun ⟨n, j, g⟩ => ⟨n, j, g⟩⟩

lemma isTest_up (z) : IsTest (Up z) := by
  let test {c} (hc : 0 ≤ c) :=
    IsTest.wOver (b := ySlab) (Cost.const_nonneg hc) tWeight (ZPatch z)
  have h := (Real.exp_pos (-5)).le
  have init := test h
  have one := test (mul_nonneg h (zGain_pos z).le)
  have two := test (mul_nonneg h (sq_nonneg (zGain z)))
  have both := one.and (two.cmap dt)
  have n := init.and (both.cmap dt)
  have j := both.cmap mean
  exact (n.prod (j.prod two)).iff fun _ => by
    exact ⟨fun a => ⟨⟨a.n, a.nt, a.ntt⟩, ⟨a.j, a.jt⟩, a.g⟩,
      fun a => ⟨a.1.1, a.1.2.1, a.1.2.2, a.2.1.1, a.2.1.2, a.2.2⟩⟩

lemma isTest_box (μ w) : IsTest (Box μ w) := by
  have a := IsTest.wOver (b := ySlab) njCost_nonneg tWeight univ
  have b := IsTest.all fun z =>
    IsTest.wOver (b := ySlab) (gCost_nonneg μ z) tWeight (ZPatch z)
  have c := IsTest.all fun z => IsTest.all fun (_ : ZLeft ‖B‖ z) => isTest_up z
  exact ((isTest_good w).and ((a.prod (a.prod b)).and c)).iff fun _ =>
    ⟨fun ⟨g, n, j, s, u⟩ => ⟨g, ⟨n, j, s⟩, u⟩,
      fun ⟨g, ⟨n, j, s⟩, u⟩ => ⟨g, n, j, s, u⟩⟩

variable {m : Mom} {μ : Bool} {w : Width}

lemma Good.widen (h : m.Good .narrow) : m.Good w :=
  ⟨h.n.widen, h.j.widen, h.g.widen⟩

lemma Box.widen (h : m.Box μ .narrow) : m.Box μ w :=
  { h with good := h.good.widen }

lemma Box.masked (h : m.Box μ w) : m.Box true w :=
  { h with g := fun z => (h.g z).mono (gCost_true μ z) }

lemma Box.g_small (h : m.Box μ w) :
    WOver m.g tWeight univ (.const (Real.exp (-0.4))) :=
  fun x hx _ => ((h.g _).mono (gCost_le μ _)) x hx (mem_zPatch_self _)

lemma Box.norm (h : m.Box μ w) : ‖m‖ ≤ Real.exp (-0.4) :=
  max_le ((h.n.mono njCost_le).norm_const)
    (max_le (h.j.mono njCost_le).norm_const h.g_small.norm_const)

lemma isBox_box (μ w) : IsBox {m : Mom | m.Box μ w} :=
  (isTest_box μ w).box _ (fun _ => Box.norm)

end Mom

namespace ElasticDrive.Rows

variable {r : Rows} {μ : Bool} {w : Width}

lemma isTest_box (μ w) : IsTest (Box μ w) :=
  .all fun b => (Mom.isTest_box μ w).apply b

lemma Box.widen (h : r.Box μ .narrow) : r.Box μ w :=
  fun b => (h b).widen

lemma Box.masked (h : r.Box μ w) : r.Box true w :=
  fun b => (h b).masked

lemma Box.norm (h : r.Box μ w) : ‖r‖ ≤ Real.exp (-0.4) :=
  (pi_norm_le_iff_of_nonneg (Real.exp_pos _).le).mpr fun b => (h b).norm

lemma isBox_box (μ w) : IsBox {r : Rows | r.Box μ w} :=
  (isTest_box μ w).box _ (fun _ => Box.norm)

end ElasticDrive.Rows

end

/-! ### General tools -/

/-- Schwarz estimate about a chosen center. We know `f` regular on a
box at scale `g` about the center `x`; estimate a change at a smaller
scale `d`. -/
theorem ElasticDrive.centered_schwarz {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace 𝓡 X]
    [NormedAddCommGroup Y] [NormedSpace 𝓡 Y] [IsUltrametricDist Y] [CompleteSpace Y]
    {s a : Set X} {x r : X} {f : X → Y} {b}
    (hf : RigOn f a) (hs : IsBox s) (hb : IsBox b) (hm : MapsTo f a b)
    {g : 𝓡} (hg : g ≠ 0) (ha : ∀ {r}, r - x ∈ g • s → r ∈ a)
    {d θ : 𝓡} (hd : ‖d / g‖ < 1) (hθ : ‖d / g‖ < ‖θ‖)
    (hr : r - x ∈ d • s) :
    f r - f x ∈ θ • b := by
  obtain ⟨v, hv, e : d • _ = _⟩ := hr
  refine hf.schwarz_of_domain (v := g • v) hb.toIsDisk hb.isClosed hm hd hθ ?_ ?_
  · intro z hz
    apply ha
    rw [add_sub_cancel_left, smul_comm z]
    exact smul_mem_smul_set (hs.smul hz.le hv)
  · rwa [smul_smul, div_mul_cancel₀ _ hg]

/-!
## Agreement of engine fields

Essential for our use of a masked solution (through the core) en route
to constructing the full wake. We can keep moment data and hence
pressure mismatch, readings, etc. on the front column identical,
despite not solving the full equations at first. There is a related
use in comparing solutions on the precore region.
-/

section

/-- Propagation of agreement through the inner vacuum. -/
class ExteriorPotential.Join [Vacuum] : Prop where
  pair {Z} (h : ZStable Z) {y y' f f' : Skt}
      (hy : ExteriorPotential.Valid y) (hy' : ExteriorPotential.Valid y')
      (ha : Packet.Agree (Column Z) y y') (hb : Packet.Agree (Column Z) f f') :
    Packet.Agree (Column Z) (ExteriorPotential.cvt .inner y f) (ExteriorPotential.cvt .inner y' f') ∧
    Packet.Agree (Column Z) (ExteriorPotential.pressure .inner y f)
      (ExteriorPotential.pressure .inner y' f')

namespace ElasticDrive

/-- Exact pressure closure of the reference engine (even at packet level). -/
class ExactLaw [Vacuum] [Reference] : Prop where
  exact : origin.mismatch = 0

end ElasticDrive

variable {Z : Set 𝓡}

namespace Packet

variable {X : Type} {X₀ : ℕ → Type}
  [Model X X₀] [NormedAddCommGroup X] [NormedSpace 𝓡 X] [Frame X]
variable {a : Tile X}

theorem agree_vert {Y : Type} {Y₀ : ℕ → Type}
    [Model Y Y₀] [NormedAddCommGroup Y] [NormedSpace 𝓡 Y] [Frame Y]
    {b : Tile Y} {f g : Packet a} {L : Packet a →L[𝓒] Packet b}
    (hL : Vert L) (hf : Agree (Column Z) f g) :
    Agree (Column Z) (L f) (L g) := by
  intro i y hy hZ
  have h : ‖L (f - g) i y‖ ≤ 0 := by
    refine hL.point _ hy fun x hx _ hz => ?_
    have hxZ : Frame.z x ∈ Z := hz.symm ▸ hZ
    rw [Pack.sub_apply, TrigonometricField.sub_apply, hf i x hx hxZ, sub_self, norm_zero]
  rwa [map_sub, Pack.sub_apply, TrigonometricField.sub_apply, norm_le_zero_iff, sub_eq_zero] at h

namespace Agree

theorem liftY {f g : Packet a} (h : Agree (Column Z) f g) :
    Agree (Column Z) (liftY f) (liftY g) :=
  agree_vert vert_liftY h

variable {f g : a.Ypk}

theorem intY (h : Agree (Column Z) f g) (b) :
    Agree (Column Z) (intY b f) (intY b g) :=
  agree_vert (vert_intY b) h

theorem priY (h : Agree (Column Z) f g) :
    Agree (Column Z) (priY f) (priY g) :=
  agree_vert vert_priY h

theorem uppY (h : Agree (Column Z) f g) (b) :
    Agree (Column Z) (uppY b f) (uppY b g) :=
  agree_vert (vert_uppY b) h

end Agree
end Packet

namespace ElasticDrive.State.Match

open Packet
variable {s s' : State}

theorem N (h : s.Match Z s') : Agree (Column Z) s.N s'.N :=
  ((h.rows _).n.intY _).add ((h.rows _).n.intY _)

theorem flux (h : s.Match Z s') : Agree (Column Z) s.flux s'.flux :=
  ((h.rows _).j.intY _).add ((h.rows _).j.intY _)

theorem diY (h : s.Match Z s') : Agree (Column Z) s.diY s'.diY := by
  rw [State.diY, State.diY, h.feed]
  exact .sub (.refl _ _) h.N

theorem iY (h : s.Match Z s') : Agree (Column Z) s.iY s'.iY :=
  .add (.refl _ _) h.diY

theorem iF (h : s.Match Z s') (hz : ZStable Z) : Agree (Column Z) s.iF s'.iF := by
  rw [State.iF, State.iF, h.feed]
  exact .sub (.add (.refl _ _) ((h.flux.sub (h.N.smul _)).mean.gz hz.column))
    ((h.N.dt hz.column).add ((h.N.dz hz.column).smul _)).pane

theorem dY (h : s.Match Z s') (b) : Agree (Column Z) (s.dY b) (s'.dY b) := by
  rw [dY.eq_def, dY.eq_def, h.feed]
  refine .sub (.refl _ _) ?_
  cases b with
  | core => exact ((h.rows _).n.intY _).liftY.add ((h.rows _).n.uppY _)
  | spin => exact (h.rows _).n.uppY _

variable [Vacuum] [ExteriorPotential.Join]

variable (h : s.Match Z s') (hz : ZStable Z)
  (hs : ExteriorPotential.Valid s.iY) (hs' : ExteriorPotential.Valid s'.iY)
include h hz hs hs'

theorem cvt : Agree (Column Z) (ExteriorPotential.cvt .inner s.iY s.iF)
    (ExteriorPotential.cvt .inner s'.iY s'.iF) :=
  (ExteriorPotential.Join.pair hz hs hs' h.iY (h.iF hz)).1

theorem dip : Agree (Column Z) s.dip s'.dip := by
  rw [State.dip, State.dip, h.feed]
  exact (ExteriorPotential.Join.pair hz hs hs' h.iY (h.iF hz)).2.add (.refl _ _)

theorem bore : Agree (Column Z) s.bore s'.bore := by
  have a := h.dip hz hs hs'
  exact (a.sub a.kp).add (h.Pk.red hz.column)

theorem mismatch : Agree (Column Z) s.mismatch s'.mismatch :=
  (h.bore hz hs hs').sub (h.dip hz hs hs')

theorem p (b) : Agree (Column Z) (s.p b) (s'.p b) := by
  rw [p.eq_def, p.eq_def, h.feed]
  refine .add (.add (.refl _ _) (h.bore hz hs hs').liftY) ?_
  cases b with
  | core => exact (h.rows _).g.priY
  | spin => exact (((h.rows _).g.intY _).liftY.add (h.rows _).g.priY).add h.elastic

end ElasticDrive.State.Match
end

/-! ## Engine input boxes -/

section
open Filter
open scoped Topology

theorem grating_closed (w : Width) : IsClosed {f | Grating w f} := by
  apply isSeqClosed_iff_isClosed.mp
  intro u f hu h
  change ∀ n, Grating w (u n) at hu
  let c (i : Label) := (Pack.continuous_apply i).continuousAt.tendsto.comp h
  let v (i) (x) := (TrigonometricField.continuous_apply x).continuousAt.tendsto.comp (c i)
  refine {
    «macro» := Packet.isClosed_macro.mem_of_tendsto h (.of_forall fun n => (hu n).macro)
    silent := Packet.isClosed_silent.mem_of_tendsto h (.of_forall fun n => (hu n).silent)
    modes := fun i hi => ?_
    timeD := fun i hi => (TrigonometricField.isClosed_tSlow _ _).mem_of_tendsto (c i)
      (.of_forall fun n => (hu n).timeD i hi)
    rateD := fun i hi => ?_
    widthD := fun i hi x hx hx' => ?_
    window := fun i x hx hx' => ?_
    axis := fun i hi => ?_
    size := Packet.WOver.limit h (.of_forall fun n => (hu n).size) }
  · obtain ⟨n, hn⟩ := ((c i).eventually_ne hi).exists
    exact (hu n).modes i hn
  · exact (TrigonometricField.isClosed_rate (Panel.rate_z (by cost_le))).mem_of_tendsto
      ((TrigonometricField.zenv _ i).continuous.continuousAt.tendsto.comp (c i))
      (.of_forall fun n => (hu n).rateD i hi)
  · obtain ⟨n, hn⟩ := ((v i x).eventually_ne hx').exists
    exact (hu n).widthD i hi x hx hn
  · obtain ⟨n, hn⟩ := ((v i x).eventually_ne hx').exists
    exact (hu n).window i x hx hn
  · obtain ⟨n, hn⟩ := ((c i).eventually_ne hi).exists
    exact (hu n).axis i hn

theorem isTest_grating (w : Width) : IsTest (Grating w) where
  closed := grating_closed w
  disk :=
    { zero := Grating.zero
      add := fun _ _ => Grating.add
      smul := by
        intro c x hc hx
        rw [← IsScalarTower.algebraMap_smul (R := 𝓡) (A := 𝓒)]
        exact Grating.smul hx (by simpa using hc) }

theorem Grating.over_one {w : Width} {g : Skt} (h : Grating w g) :
    Packet.WOver g tWeight univ (.const 1) :=
  h.size.mono (by cost_le)

namespace ElasticDrive

variable {w : Width}

/-! ### Feed -/

private theorem test_feed {G : Feed → Prop} {P : Ypk → Prop} {Q : Skt → Prop}
    (hp : IsTest P) (hq : IsTest Q)
    (h : ∀ d : Feed, G d ↔
      (∀ b, P (d.dY b)) ∧ (∀ b, P (d.dp b)) ∧ Q d.iY ∧ Q d.iF ∧ Q d.ip) :
    IsTest G := by
  have hy : IsTest (fun d : Feed => ∀ b, P (d.dY b)) :=
    .all fun b => (hp.fst.apply b).fst
  have hd : IsTest (fun d : Feed => ∀ b, P (d.dp b)) :=
    .all fun b => (hp.snd.apply b).fst
  exact (hy.and (hd.and (hq.prod (hq.prod hq)).snd)).iff h

theorem Feed.test_good (w) : IsTest (Good w) :=
  test_feed (.good w) (.good w) fun _ =>
    ⟨fun h => ⟨h.dY, h.dp, h.iY, h.iF, h.ip⟩, fun ⟨a, b, c, d, e⟩ => ⟨a, b, c, d, e⟩⟩

variable {d : Feed} {r : ℝ}

theorem Feed.test_bounds (hr : 0 ≤ r) : IsTest (Bounds r) :=
  test_feed (.wOver (Cost.const_nonneg hr) _ _) (.wOver (Cost.const_nonneg hr) _ _) fun _ =>
    ⟨fun h => ⟨h.dY, h.dp, h.iY, h.iF, h.ip⟩, fun ⟨a, b, c, d, e⟩ => ⟨a, b, c, d, e⟩⟩

theorem Feed.test_ok (w) (hr : 0 ≤ r) : IsTest (OK w r) :=
  ((test_good w).and (test_bounds hr)).iff fun _ =>
    ⟨fun h => ⟨h.good, h.bounds⟩, fun h => ⟨h.1, h.2⟩⟩

theorem Feed.Bounds.norm (h : d.Bounds r) : ‖d‖ ≤ r := by
  have hr := (norm_nonneg _).trans h.ip.norm_const
  exact max_le
    ((pi_norm_le_iff_of_nonneg hr).mpr fun b =>
      max_le (h.dY b).norm_const (h.dp b).norm_const)
    (max_le h.iY.norm_const (max_le h.iF.norm_const h.ip.norm_const))

theorem Feed.box (w) (hr : 0 ≤ r) : IsBox {d | OK w r d} :=
  (test_ok w hr).box r fun _ h => h.bounds.norm

theorem Feed.Good.widen (h : d.Good .narrow) : d.Good w :=
  ⟨fun b => (h.dY b).widen, fun b => (h.dp b).widen,
    h.iY.widen, h.iF.widen, h.ip.widen⟩

theorem Feed.OK.widen (h : d.OK .narrow r) : d.OK w r :=
  ⟨h.good.widen, h.bounds⟩

theorem Feed.Good.smul (h : d.Good w) (c : 𝓡) : Good w (c • d) :=
  ⟨fun b => (h.dY b).smul c, fun b => (h.dp b).smul c,
    h.iY.smul c, h.iF.smul c, h.ip.smul c⟩

theorem Feed.Bounds.smul (h : d.Bounds r) (c : 𝓡) : Bounds (‖c‖ * r) (c • d) :=
  ⟨fun b => (h.dY b).smul c, fun b => (h.dp b).smul c,
    h.iY.smul c, h.iF.smul c, h.ip.smul c⟩

theorem Feed.Bounds.mono {r'} (h : d.Bounds r) (hr : r ≤ r') : d.Bounds r' := by
  have le : Cost.const r ≤ Cost.const r' := ⟨hr, hr, hr⟩
  exact ⟨fun b => (h.dY b).mono le, fun b => (h.dp b).mono le,
    h.iY.mono le, h.iF.mono le, h.ip.mono le⟩

theorem Feed.OK.smul (h : d.OK w r) (c : 𝓡) : OK w (‖c‖ * r) (c • d) :=
  ⟨h.good.smul c, h.bounds.smul c⟩

theorem Feed.OK.mono {r'} (h : d.OK w r) (hr : r ≤ r') : d.OK w r' :=
  ⟨h.good, h.bounds.mono hr⟩

theorem Feed.OK.zero (hr : 0 ≤ r) : OK w r 0 := (box w hr).zero

/-! ### Pressure/grating inputs -/

theorem Input.test_ok (w) : IsTest (OK w) := by
  have hk : IsTest (fun f : Skt => Packet.kp f = f) :=
    .eq (Packet.kp.restrictScalars 𝓡) (.id _ _)
  have hp : IsTest
      (fun f : Skt => Packet.WOver f tWeight univ (.const (‖D‖ * ‖A‖))) :=
    .wOver (by cost_le) _ _
  exact ((Feed.test_ok w (show 0 ≤ tol from (Real.exp_pos _).le)).prod
    (((IsTest.good w).and (hk.and hp)).prod ((isTest_grating w).and .star))).iff fun _ =>
      ⟨fun h => ⟨h.feed, ⟨h.Pk, h.kp, h.pk_le⟩, h.gr, h.gr_real⟩,
        fun ⟨a, ⟨b, c, d⟩, e, f⟩ => ⟨a, b, c, d, e, f⟩⟩

variable {i : Input}

theorem Input.OK.norm (hi : i.OK w) : ‖i‖ ≤ 1 :=
  max_le (hi.feed.bounds.norm.trans (by cost_le))
    (max_le (hi.pk_le.norm_const.trans (by cost_le)) hi.gr.over_one.norm_const)

theorem Input.box (w) : IsBox {i | OK w i} :=
  (test_ok w).box 1 fun _ h => h.norm

theorem Input.OK.widen (hi : i.OK .narrow) : i.OK w :=
  ⟨hi.feed.widen, hi.Pk.widen, hi.kp, hi.pk_le, hi.gr.widen w, hi.gr_real⟩

end ElasticDrive
end

/-!
## Dispatch of an engine request

Preparing the moment problem: feed and jet goal converted (by the
masked solution control map) to solver inputs; these are very close to
the ones used for the reference. Estimate the change at both scales —
both the distance from the reference and the distance between worlds.
-/

namespace ElasticDrive
variable [Challenge]
open Cap

theorem box_input : IsBox inputBox := isBox_duoSet Input.box

theorem nearby_seed_input [Reference] : seedInput ∈ nearbyInput := by
  change seedInput - seedInput ∈ reach • inputBox
  rw [sub_self]
  exact (box_input.scale _).zero

variable [Capacity]

section Seed

variable [Elastic] [DirectMap] [Rectification.Solver] [Demand] [Reference] [ReferenceLaw]

theorem seed_input : seedInput ∈ inputBox :=
  ⟨fun _ => ReferenceLaw.core.trial.input.widen,
    by
      change Input.OK _ (duoDiff (fun _ => origin.input))
      rw [duoDiff_const]
      exact (Input.box _).zero⟩

theorem nearbyInput.subset : nearbyInput ⊆ inputBox := by
  intro i hi
  have h : i - seedInput ∈ inputBox := box_input.smul_subset (by cost_le) hi
  simpa using box_input.add h seed_input

end Seed

theorem box_request : IsBox requestBox :=
  isBox_duoSet fun w => (Feed.box w (norm_nonneg _)).prod ((goal_box w).scale _)

omit [Challenge] in
private theorem box_rect (w) : IsBox (Rectification.box w) :=
  (Feed.box w (Real.exp_pos _).le).prod (goal_box w)

private theorem request_sub :
    requestBox ⊆ cpowN (-95e6) • duoSet Rectification.box := by
  rw [smul_duoSet (cpowN_pos _).ne']
  apply duoSet_mono
  rintro w x ⟨hf, hg⟩
  rw [mem_smul_set_iff_inv_smul_mem₀ (cpowN_pos _).ne']
  constructor
  · exact (Feed.OK.smul hf (cpowN (-95e6))⁻¹).mono (by cost_le)
  · change (cpowN _)⁻¹ • x.2 ∈ _
    rw [← mem_smul_set_iff_inv_smul_mem₀ (cpowN_pos _).ne']
    exact (goal_box w).smul_mono (by cost_le) hg

variable [Demand]

omit [Challenge] in
theorem nominal_mem_box (w) : ((0, Demand.target) : Feed × Goal) ∈ Rectification.box w :=
  ⟨Feed.OK.zero (Real.exp_pos _).le, goalBox_narrow w Demand.good⟩

private theorem sub_nominal (q : Request) (w) : q.arg w - (0, Demand.target) = q w :=
  Prod.ext (sub_zero _) (add_sub_cancel_left ..)

theorem Request.OK.arg {q : Request} (h : q.OK) (w) : q.arg w ∈ Rectification.box w.width := by
  have hs : q.arg w - (0, Demand.target) ∈ Rectification.box w.width := by
    rw [sub_nominal]
    exact (box_rect _).smul_subset (by cost_le) (duo_delta (request_sub h) w)
  simpa using (box_rect _).add hs (nominal_mem_box _)

variable [Rectification.Solver]

/-- Inputs determined by an engine request, via pressure/jet rectification. -/
def dispatch (q : Request) : Duo Input :=
  fun w => Rectification.aim (q.arg w)

theorem rig_dispatch [Rectification.AimLaw] : RigOn dispatch requestBox :=
  .pi fun w => (Rectification.AimLaw.rig w.width).comp
    ((rigOn_apply w).fst.prodMk ((RigOn.const Demand.target).add (rigOn_apply w).snd))
    fun _ h => Request.OK.arg h w

/-- Admitted inputs in the wake problem are this close to the reference. -/
abbrev radius : 𝓡 := cpowN (-9e7)

variable [Elastic] [DirectMap] [Reference] [ReferenceLaw]

theorem dispatch_bound [Rectification.AimLaw] {q : Request} (h : q.OK) :
    dispatch q - seedInput ∈ radius • inputBox := by
  change (fun w => Rectification.aim (q.arg w) - origin.input) ∈ radius • inputBox
  rw [ReferenceLaw.input]
  refine duo_schwarz (δ := cpowN (-95e6)) (fun _ => box_rect _)
    (fun _ => Input.box _) (fun _ => Rectification.AimLaw.rig _)
    (fun _ _ hx => Rectification.AimLaw.input hx)
    (by cost_le) (by cost_le) (fun _ => nominal_mem_box _) ?_
  rw [funext (sub_nominal q)]
  exact request_sub h

end ElasticDrive

/-!
## The waking subspace

Moments vanishing through the front have a useful property: the
rather involved box bounds follow just from coarse smallness. This
also explains why it's enough to prove a derivative gain in ordinary
packet norm in the wake step.
-/

section
open Packet

namespace Packet

variable {X : Type} {X₀ : ℕ → Type} [Model X X₀] [NormedAddCommGroup X]
  [NormedSpace 𝓡 X] {a : Tile X}
variable {f g : Packet a}

/-- Transfer estimates along agreement. -/
theorem Agree.wOver {s} (h : Agree s f g) {u A}
    (hg : WOver g u s A) : WOver f u s A := by
  intro x hx hs l
  rw [h l x hx hs]
  exact hg x hx hs l

theorem agree_zero_test (s : Set X) :
    IsTest (fun f : Packet a => Agree s f 0) where
  disk := {
    zero := Agree.refl _ _
    add := fun _ _ hf hg => (Agree.add hf hg).trans (.of_eq (add_zero _))
    smul := fun c _ _ hf => (Agree.smul hf c).trans (.of_eq (smul_zero c)) }
  closed := (isClosed_agree s).preimage (continuous_id.prodMk continuous_const)

variable [Frame X]

/-- No high temporal labels out in the wake. -/
theorem wake_tl {w} (hf : Macro w f) (ha : Agree (Column front) f 0)
    {i} (hi : ¬Label.low i) : f i = 0 := by
  apply TrigonometricField.ext
  intro x hx
  by_cases h : x ∈ Column front
  · exact ha i x hx h
  · have hw : Wake (Frame.z x) := by_contra h
    apply hf.core.eq_zero hx
    rw [w.norm_κ_eq hi]
    have hn : i ≠ 0 := fun hz => hi (hz ▸ Label.low_zero)
    have hle : ‖B‖ ≤ ‖Bs‖ := by cost_le
    exact (hle.trans_lt hw.1).trans_le
      (le_mul_of_one_le_right (norm_nonneg _) (Label.one_le_norm_k hn))

theorem wake_kp {w} (hf : Macro w f) (ha : Agree (Column front) f 0) : kp f = 0 := by
  refine Pack.ext fun i => ?_
  rw [kp_apply]
  split
  · exact wake_tl hf ha (Label.isK.not_low ‹_›)
  · rfl

/-- The startup weight is redundant on wake packets, since all charges vanish. -/
theorem wake_wOver {w} (hf : Macro w f) (ha : Agree (Column front) f 0)
    {r} (hr : ‖f‖ ≤ r) : WOver f tWeight univ (.const r) :=
  fun _ _ _ => .of_no_K hr
    (fun i hi => by rw [wake_tl hf ha hi.not_low, TrigonometricField.zero_apply])

end Packet

/-! ### Agreement -/

variable {Z : Set 𝓡}

namespace Mom.Match
variable {x y z a b : Mom}

theorem refl (Z) (x) : Match Z x x := ⟨.refl _ _, .refl _ _, .refl _ _⟩

theorem symm (h : Match Z x y) : Match Z y x := ⟨h.n.symm, h.j.symm, h.g.symm⟩

theorem trans (h : Match Z x y) (g : Match Z y z) : Match Z x z :=
  ⟨h.n.trans g.n, h.j.trans g.j, h.g.trans g.g⟩

theorem add (h : Match Z x y) (g : Match Z a b) : Match Z (x + a) (y + b) :=
  ⟨h.n.add g.n, h.j.add g.j, h.g.add g.g⟩

theorem sub (h : Match Z x y) (g : Match Z a b) : Match Z (x - a) (y - b) :=
  ⟨h.n.sub g.n, h.j.sub g.j, h.g.sub g.g⟩

theorem smul (h : Match Z x y) (c : 𝓡) : Match Z (c • x) (c • y) :=
  ⟨h.n.smul c, h.j.smul c, h.g.smul c⟩

theorem test_zero (Z) : IsTest (fun x => Match Z x 0) := by
  have h := agree_zero_test (a := ySlab) (Column Z)
  exact (h.prod (h.prod h)).iff fun _ =>
    ⟨fun g => ⟨g.n, g.j, g.g⟩, fun g => ⟨g.1, g.2.1, g.2.2⟩⟩

end Mom.Match

namespace ElasticDrive.Rows.Match

variable {x y z a b : Rows}

theorem refl (Z) (x) : Match Z x x := fun _ => .refl _ _

theorem of_eq (h : x = y) : Match Z x y := h ▸ refl _ _

theorem symm (h : Match Z x y) : Match Z y x := fun i => (h i).symm

theorem trans (h : Match Z x y) (g : Match Z y z) : Match Z x z :=
  fun i => (h i).trans (g i)

theorem add (h : Match Z x y) (g : Match Z a b) : Match Z (x + a) (y + b) :=
  fun i => (h i).add (g i)

theorem sub (h : Match Z x y) (g : Match Z a b) : Match Z (x - a) (y - b) :=
  fun i => (h i).sub (g i)

theorem smul (h : Match Z x y) (c : 𝓡) : Match Z (c • x) (c • y) :=
  fun i => (h i).smul c

theorem smul_zero (h : Match Z x 0) (c : 𝓡) : Match Z (c • x) 0 := by
  simpa only [_root_.smul_zero] using h.smul c

theorem test_zero (Z) : IsTest (fun x => Match Z x 0) :=
  .all fun i => (Mom.Match.test_zero Z).apply i

end ElasticDrive.Rows.Match

/-! ### Box of a waking moment -/

namespace Mom
open ElasticDrive

private theorem up_front {z} (hz : ZLeft ‖B‖ z) {f g : Mom}
    (h : Match front f g) (hg : g.Up z) : f.Up z := by
  have o := stable_front.column (X := (𝓡 × 𝓡) × 𝓡)
  have s : ZPatch z ⊆ (Column front : Set ((𝓡 × 𝓡) × 𝓡)) := by
    intro x hx
    have neg := (hz.near Width.narrow.inv_zMax_lt.le hx).2
    exact fun hw => not_lt_of_ge neg.le hw.2
  exact ⟨(h.n.mono s).wOver hg.n, ((h.n.dt o).mono s).wOver hg.nt,
    (((h.n.dt o).dt o).mono s).wOver hg.ntt, (h.j.mean.mono s).wOver hg.j,
    ((h.j.mean.dt o).mono s).wOver hg.jt, (h.g.mono s).wOver hg.g⟩

theorem box_of_wake {w} {f : Mom} (hg : f.Good w) (ha : Match front f 0)
    (h : ‖f‖ ≤ Real.exp (-6)) (μ : Bool) : f.Box μ w := by
  change max ‖f.n‖ (max ‖f.j‖ ‖f.g‖) ≤ _ at h
  rw [max_le_iff, max_le_iff] at h
  have a : Cost.const (Real.exp (-6)) ≤ njCost := by cost_le
  refine {
    good := hg
    n := (wake_wOver hg.n.macro ha.n h.1).mono a
    j := (wake_wOver hg.j.macro ha.j h.2.1).mono a
    g := fun z => ?_
    up := fun z hz => up_front hz ha (isTest_up z).disk.zero }
  refine ((wake_wOver hg.g.macro ha.g h.2.2).mono ?_).restrict (subset_univ _)
  cost_le (atoms := [maskGain μ z]) [(zGain_lower z).trans (zGain_le_maskGain μ z)]

end Mom

namespace ElasticDrive.Rows

theorem test_good (w : Width) : IsTest (fun f : Rows => ∀ i, (f i).Good w) :=
  .all fun i => (Mom.isTest_good w).apply i

/-- Moment rows vanishing through the front. -/
def waking (w : Width) : Submodule 𝓡 Rows where
  carrier := {f | (∀ i, (f i).Good w) ∧ Match front f 0}
  zero_mem' := ⟨(test_good w).disk.zero, Match.refl _ _⟩
  add_mem' := fun h g => ((test_good w).and (Match.test_zero front)).disk.add h g
  smul_mem' := fun c _ h =>
    ⟨fun i => ⟨(h.1 i).n.smul c, (h.1 i).j.smul c, (h.1 i).g.smul c⟩,
      Match.smul_zero h.2 c⟩

theorem waking_widen (w) : waking .narrow ≤ waking w :=
  fun _ h => ⟨fun i => (h.1 i).widen, h.2⟩

theorem box_of_waking {w} {f : Rows} (hf : f ∈ waking w)
    (h : ‖f‖ ≤ Real.exp (-6)) : f.Box true w := by
  rw [pi_norm_le_iff_of_nonneg (Real.exp_pos _).le] at h
  exact fun i => Mom.box_of_wake (hf.1 i) (hf.2 i) (h i) _

end ElasticDrive.Rows

namespace ElasticDrive

variable [Challenge]

theorem box_row : IsBox rowBox :=
  isBox_duoSet (Rows.isBox_box true)

theorem box_wake : IsBox wakeBox := by
  have h : IsTest (fun f : Duo Rows => ∀ w, (f w).Match front 0) :=
    .all fun w => (Rows.Match.test_zero front).apply w
  exact box_row.inter_closed h.disk h.closed

theorem rowSize_box {f : Duo Rows} (h : f ∈ rowBox) :
    rowSize f ≤ Real.exp (-0.4) :=
  max_le (Rows.Box.norm (h.1 .dry)) (Rows.Box.norm h.2)

theorem rowSize_smul (c : 𝓡) (f : Duo Rows) :
    rowSize (c • f) = ‖c‖ * rowSize f := by
  unfold rowSize
  rw [duoDiff_smul, Pi.smul_apply, norm_smul, norm_smul, mul_max_of_nonneg _ _ (norm_nonneg _)]

theorem rowSize_sub (x y : Duo Rows) : rowSize (x - y) ≤ max (rowSize x) (rowSize y) := by
  unfold rowSize
  rw [duoDiff_sub]
  exact max_le (um_sub' (le_max_left ..) (le_max_left ..))
    (um_sub' (le_max_right ..) (le_max_right ..))

/-- Paired version (this also implies the condition on the normalized difference). -/
def Waking (f : Duo Rows) : Prop := ∀ w, f w ∈ Rows.waking w.width

theorem Waking.diff {f} (h : Waking f) : duoDiff f ∈ Rows.waking Challenge.goal :=
  Submodule.smul_mem _ _ (Submodule.sub_mem _ (h .wet) (Rows.waking_widen _ (h .dry)))

theorem Waking.smul {f} (h : Waking f) (c : 𝓡) : Waking (c • f) :=
  fun w => Submodule.smul_mem _ _ (h w)

theorem Waking.of_box {f} (h : f ∈ wakeBox) : Waking f :=
  fun w => ⟨fun i => (h.1.1 w i).good, h.2 w⟩

/-- In this subspace we can enter the box just by testing coarse packet norms. -/
theorem Waking.mem_box {f} (h : Waking f) (hf : rowSize f ≤ Real.exp (-6)) : f ∈ wakeBox := by
  rw [rowSize, max_le_iff] at hf
  refine ⟨⟨fun w => Rows.box_of_waking (h w) ?_, Rows.box_of_waking h.diff hf.2⟩,
    fun w => (h w).2⟩
  rcases w.dry_or_wet with rfl|rfl
  · exact hf.1
  rw [wet_eq f]
  exact um_add hf.1 (um_smul_left norm_duoGap_le hf.2)

variable [Reference]

theorem nearby_seed_rows : seedRows ∈ nearbyRows := by
  change seedRows - seedRows ∈ reach • rowBox
  rw [sub_self]
  exact (box_row.scale _).zero

theorem nearbyRows.sub_elasticDomain : nearbyRows ⊆ elasticDomain :=
  fun _ h => (box_row.smul_mono (by cost_le)) h

variable [Capacity] [Elastic] [DirectMap] [Rectification.Solver] [Demand] [ReferenceLaw]

theorem seed_rows : seedRows ∈ rowBox :=
  ⟨fun _ => ReferenceLaw.core.trial.rows.masked.widen,
    by
      change Rows.Box _ _ (duoDiff (fun _ => origin.rows))
      rw [duoDiff_const]
      exact (Rows.isBox_box _ _).zero⟩

theorem elasticDomain.subset : elasticDomain ⊆ rowBox := by
  intro x hx
  have h : x - seedRows ∈ rowBox := box_row.smul_subset (by cost_le) hx
  simpa using box_row.add h seed_rows

theorem nearbyRows.subset : nearbyRows ⊆ rowBox :=
  nearbyRows.sub_elasticDomain.trans elasticDomain.subset

end ElasticDrive
end

/-!
## Moving between masked and full

Given engine input in domain, the direct solution solves the masked
equations. We work in the class of extensions of its front data,
starting from a full solution at reference data. Here we give some
consequences of this setup, and propagate bounds on the distance
from reference data to bounds on the induced change to the direct
solution.
-/

namespace ElasticDrive

theorem State.Match.trans {Z} {x y z : State} (h : x.Match Z y) (g : y.Match Z z) :
    x.Match Z z :=
  ⟨h.feed.trans g.feed, h.Pk.trans g.Pk, h.rows.trans g.rows, h.elastic.trans g.elastic⟩

theorem State.Match.symm {Z} {x y : State} (h : x.Match Z y) : y.Match Z x :=
  ⟨h.feed.symm, h.Pk.symm, h.rows.symm, h.elastic.symm⟩

variable [Challenge] [Reference] [DirectMap]

section

variable [ElasticOp] [FullOp] {s : Duo State}

theorem Solved.form (hs : Solved s) :
    ElasticDrive.form (fun w => (s w).input) (fun w => (s w).rows) = s := by
  funext w
  dsimp only [ElasticDrive.form]
  rw [← hs.elastic]

theorem Solved.near_input (hs : Solved s) : (fun w => (s w).input) ∈ nearbyInput :=
  box_input.smul_mono (by cost_le) hs.input

theorem Solved.near_rows (hs : Solved s) : (fun w => (s w).rows) ∈ nearbyRows :=
  box_row.smul_mono (by cost_le) hs.rows

end

section
variable [ElasticOp] [ElasticOpLaw]

theorem form_seed (w) : form seedInput seedRows w = origin :=
  Prod.ext rfl (Prod.ext rfl (ElasticOpLaw.seed w))

theorem rig_form : RigOn (Function.uncurry form) (nearbyInput ×ˢ nearbyRows) := by
  have k := RigOn.id (s := nearbyInput ×ˢ nearbyRows)
  have l := ElasticOpLaw.rig.comp k.snd (fun _ h => nearbyRows.sub_elasticDomain h.2)
  exact .pi fun w => (k.fst.apply w).prodMk ((k.snd.apply w).prodMk (l.apply w))

end

variable [Capacity] [Elastic] [Rectification.Solver] [Demand] [ReferenceLaw] [CoreLaw]

/-- Moment solution for direct problems (notably the masked one in each world). -/
def directRows (μ : Bool) (i : Duo Input) : Duo Rows :=
  fun w => (directSolve μ (i w)).rows

omit [Reference] [Capacity] [Rectification.Solver] [Demand] [ReferenceLaw] in
theorem rig_directRows {μ} (h : ∀ w : World, Direct μ w.width) :
    RigOn (directRows μ) inputBox :=
  .pi fun w => ((CoreLaw.rig (h w)).comp (rigOn_apply w) fun _ hx => hx.1 w).snd.fst

theorem directRows_bound {μ} (h : ∀ w : World, Direct μ w.width)
    {d θ : 𝓡} (hd : ‖d‖ < 1) (ht : ‖d‖ < ‖θ‖)
    {i} (hi : i - seedInput ∈ d • inputBox) :
    directRows μ i - directRows μ seedInput ∈ θ • rowBox :=
  duo_schwarz (x := i) (y := origin.input) (a := fun w => {j : Input | j.OK w})
    (b := fun w => {r : Rows | r.Box true w}) (f := fun j => (directSolve μ j).rows)
    (fun _ => Input.box _) (fun _ => Rows.isBox_box true _)
    (fun w => (CoreLaw.rig (h w)).snd.fst)
    (fun w _ hx => (CoreLaw.solve (h w) hx).2.trial.rows.masked) hd ht
    seed_input.1 hi

variable {i : Duo Input} {r : Duo Rows}

theorem seed_match [CoreLocality] (w) :
    origin.Match front (directSolve true (seedInput w)) := by
  obtain ⟨he, hc⟩ := CoreLaw.solve (direct_mask _) (seed_input.1 w)
  exact CoreLocality.front ReferenceLaw.core hc he.symm

variable [ElasticOp] [ElasticOpLaw]

theorem form_match (hi : i ∈ nearbyInput) (hr : r ∈ nearbyRows) (hm : Matched i r) (w) :
    (form i r w).Match front (directSolve true (i w)) := by
  have he : (form i r w).input = (directSolve true (i w)).input :=
    (CoreLaw.solve (direct_mask _) ((nearbyInput.subset hi).1 w)).1.symm
  exact ⟨congrArg Input.feed he, .of_eq (congrArg Input.Pk he), hm w,
    ElasticOpLaw.front hi hr hm w⟩

theorem match_origin [CoreLocality] (hr : r ∈ nearbyRows)
    (hm : ∀ w, (r w).Match front (seedRows w)) (w) :
    (form seedInput r w).Match front origin := by
  apply State.Match.trans _ (seed_match w).symm
  refine form_match nearby_seed_input hr (fun w => ?_) w
  exact (hm w).trans (seed_match w).rows

end ElasticDrive
end HarmonicTransfer

end

end OAI.MathematicalPhysics.NavierStokes
