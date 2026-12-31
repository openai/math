module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TwoRegionControl.ConnectingTrajectories
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TwoRegionControl.Active
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Layout
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Slot.SpatialPortEstimates

open OAI.Analysis.AsymptoticField.AnalyticDisc OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.Analysis.Harmonic.SolidHarmonic
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section
namespace HarmonicTransfer.TwoRegionControl.Assembly

open Program Set Metric Analysis.AsymptoticField
open VJet (ccut cscale ceval)
open scoped FastCol FastVJet

@[expose] public section

/-! ## Evaluation -/

section

variable [Scale] [p : Params] [Capacity]

/-- Promote a low coefficient to the command normalization. -/
abbrev raise := enlarge 2 degree

theorem norm_raise [HarmColShift] [FarApart] : ‖raise‖ ≤ e 179 :=
  (norm_enlarge 2 degree).trans (by trop [])

end

/-! ### A basic rule

At the bare matching interface (no motion tasks), any requested main
wave is easy: use it exactly and never adapt, zero actuator.
-/

theorem availability [HarmColShift] : Availability where
  get := by
    intro _ p _ _ cap l m _ hm
    have recodes : Recodes (fun _ => 0) l := by
      constructor
      · intro _ _
        exact (isBox_anchor.scale anchorGain).zero
      · intro _ _ _
        exact .const _
      · intro _ _ _ _ _ h
        have h0 : 0 ∈ coveBall := mem_closedBall_self (Real.exp_pos _).le
        rw [sub_self, norm_zero]
        exact mul_nonneg (Real.exp_pos _).le ((norm_nonneg _).trans (h 0 h0))
    refine ⟨⟨fun _ => 0, fun _ _ t => raise (m t)⟩, ⟨recodes, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
    · intro _ _ _ _
      exact (hm.clm raise (by trop []) (by trop [norm_raise])).widen
        (by norm_num [tEnter, tTurn]) watch.reset_back.le
    · intro _ _ _ _ _ _ _ _ _ _ hd _
      change ‖raise _ - raise _‖ ≤ _
      rw [sub_self]
      trop [hd]
    · intro _ _ _ _ _ _ _
      exact .const _
    · intros; exact fun _ _ => rfl
    · intros; exact fun _ _ => rfl
    · intro _ _ _ _ t _ x _
      change ‖VJet.ceval (raise (m t)) _ - _‖ ≤ _
      rw [eval_enlarge ((show 2 ≤ p.K 1040 from Nat.le_add_left ..).trans cap), sub_self, norm_zero]
      exact (Real.exp_pos _).le

/-! ### Recovering the main field from coefficient bounds -/

section

variable [Scale] [p : Params] [Capacity]

theorem eval_main [HarmCol] [HarmColShift] (cap : 2 ≤ degree)
    (u : Coef degree) (m : Coef 2) {A : ℝ}
    (h : ‖VJet.cscale (mainRadius / Rc) u - VJet.ccut degree (VJet.cscale mainRadius m)‖ ≤ A)
    (x : AsymptoticVector3) (hx : ‖x‖ ≤ ‖mainRadius‖) :
    JetBound {v | ‖v‖ ≤ ‖mainRadius‖} ((fun y => VJet.ceval u (Rc⁻¹ • y)) - VJet.ceval m) x A := by
  let j := VJet.cscale (mainRadius / Rc) u - VJet.ccut degree (VJet.cscale mainRadius m)
  rw [show (fun y => VJet.ceval u (Rc⁻¹ • y)) - VJet.ceval m =
    Slot.spreadField mainRadius j from
    funext (VJet.ceval_compare _ _ _ (cpowN_pos _).ne' cap)]
  exact Slot.jet_spread ((JetBound.const j).mono h) (JetBound.id hx fun _ hy => hy)

end

/-! ## Responsive low pulses

We build the minus wave and the side wave separately (afterwards the
side wave will be raised with the main contribution). Each wave
responds to guesses, with bounds and disc properties. For assembling
from windows, use local contracts (`Can`).
-/

variable [Scale] [p : Params]

structure Guess where
  b : Wind
  a : Anchor

def Guess.Good (g : Guess) : Prop := Breeze g.b ∧ g.a ∈ anchorBox

structure Close (g h : Guess) (δ : ℝ) : Prop where
  left : g.Good
  right : h.Good
  breeze : BreezeDist g.b h.b δ
  anchor : ‖g.a - h.a‖ ≤ δ

theorem Close.nonneg {g h : Guess} {δ} (hgh : Close g h δ) : 0 ≤ δ :=
  (norm_nonneg _).trans hgh.anchor

structure Family (g : 𝓡 → Guess) : Prop where
  good (z) (hz : ‖z‖ < 1) : (g z).Good
  breeze : BreezeDisc (fun z => (g z).b)
  anchor : Disc (fun z => (g z).a)

abbrev Low := Guess → Wave 2

structure Responds (a z : 𝓡) (m : Low) : Prop where
  le : a ≤ z
  active {g} (hg : g.Good) : Active a z (m g) (e 145)
  cheap {g} (hg : g.Good) (t) (ht : t ∉ Ioo tGap tLoad) : ‖m g t‖ ≤ e 172
  lip {g h δ} (hc : Close g h δ) (t) : ‖m g t - m h t‖ ≤ e 145 * δ
  disc {g} (hg : Family g) (t) : Disc (fun w => m (g w) t)
  /-- Both fixedness conditions at once. -/
  fixed {g h} (hg : g.Good) (hh : h.Good) (t)
    (ht : t ≤ tReset) (hfix : g.a = h.a ∨ tUnpack ≤ t) : m g t = m h t

namespace Responds

variable {a b z : 𝓡}

theorem add {m n : Low} (hm : Responds a b m) (hn : Responds b z n) :
    Responds a z (m + n) where
  le := hm.le.trans hn.le
  active hg := (hm.active hg).join (hn.active hg) hm.le hn.le
  cheap hg t ht := by
    simp only [Pi.add_apply]
    exact (IsUltrametricDist.norm_add_le_max ..).trans
      (max_le (hm.cheap hg t ht) (hn.cheap hg t ht))
  lip hc t := by
    simp only [Pi.add_apply]
    rw [add_sub_add_comm]
    exact (IsUltrametricDist.norm_add_le_max ..).trans (max_le (hm.lip hc t) (hn.lip hc t))
  disc hg t := (hm.disc hg t).add (hn.disc hg t)
  fixed hg hh t ht hf := by
    simp only [Pi.add_apply, hm.fixed hg hh t ht hf, hn.fixed hg hh t ht hf]

theorem const (haz : a ≤ z) {m : Wave 2} (hm : Active a z m (e 145))
    (hc : ∀ t, t ∉ Ioo tGap tLoad → ‖m t‖ ≤ e 172) :
    Responds a z (fun _ => m) where
  le := haz
  active _ := hm
  cheap _ := hc
  lip h _ := by rw [sub_self]; trop [h.nonneg]
  disc _ _ := .const _
  fixed _ _ _ _ _ := rfl

theorem mk' [FarApart] {L : ℝ} {m : Low} (haz : a ≤ z) (h : L ≤ e 172)
    (ha : ∀ g, g.Good → Active a z (m g) L)
    (hl : ∀ g h δ, Close g h δ → ∀ t, ‖m g t - m h t‖ ≤ L * δ)
    (hd : ∀ g, Family g → ∀ t, Disc (fun w => m (g w) t))
    (hf : ∀ g h, g.Good → h.Good → ∀ t ≤ tReset,
      g.a = h.a ∨ tUnpack ≤ t → m g t = m h t) :
    Responds a z m := by
  have h' : L ≤ e 145 := h.trans (by trop [])
  exact {
    le := haz
    active hg := (ha _ hg).weaken h'
    cheap hg _ _ := ((ha _ hg).norm_le _).trans h
    lip hc t := (hl _ _ _ hc t).trans (mul_le_mul_of_nonneg_right h' hc.nonneg)
    disc hg := hd _ hg
    fixed hg hh := hf _ _ hg hh
  }

end Responds

variable [Capacity]

abbrev Task := Guess → Wave degree → Prop

/-- A local contract. We supply a low pulse here; commit to an effect
`P` provided the issuing of the high command on this window is as
specified by `emit`. -/
def Can (a z : 𝓡) (emit : 𝓡 → Coef 2 → Coef degree) (P : Task) : Prop :=
  ∃ m, Responds a z m ∧
    ∀ (g : Guess), g.Good → ∀ u, (∀ t ∈ Icc a z, u t = emit t (m g t)) → P g u

theorem Can.join {a b z emit P Q} (hp : Can a b emit P) (hq : Can b z emit Q) :
    Can a z emit (fun g u => P g u ∧ Q g u) := by
  obtain ⟨m, hm, hp⟩ := hp
  obtain ⟨n, hn, hq⟩ := hq
  refine ⟨_, hm.add hn, fun g hg u hu => ⟨hp _ hg _ fun t ht => ?_, hq _ hg _ fun t ht => ?_⟩⟩
  · rw [hu t ⟨ht.1, ht.2.trans hn.le⟩, Pi.add_apply, Pi.add_apply,
      (hn.active hg).before ht.2, add_zero]
  · rw [hu t ⟨hm.le.trans ht.1, ht.2⟩, Pi.add_apply, Pi.add_apply,
      (hm.active hg).after ht.1, zero_add]

abbrev CanMinus (a z : 𝓡) := Can a z (fun _ => raise)

abbrev CanPlus (a z : 𝓡) (i : Interp) (d : Base) :=
  Can a z (fun t v => i.blend (d.main t, v))

end

/-! ## Programming the windows -/

open Kick

variable [Scale]

theorem usePost {v w w' P : Wind} {U V : Set AsymptoticVector3} {R}
    (h : Post v w P U R) (hv : V ⊆ U) (he : EqOn w' w I) :
    Post v w' P V R where
  ni := h.ni.mono (prod_mono Subset.rfl hv)
  reg t ht := (h.reg t ht).mono hv
  jet t ht _ hx := h.jet t ht _ (hv hx)
  det t ht _ hx := h.det t ht _ (hv hx)
  tracks hJ hc x hx ht :=
    (h.tracks hJ hc x (hx.mono_right hv) ht).congr_field fun _ ha => congrFun (he (hJ ha)) _
  start := h.start.mono hv
  finish := h.finish.mono hv
  lip t ht _ _ hx hy := h.lip t ht (hv hx) (hv hy)
  co t ht _ _ hx hy := h.co t ht (hv hx) (hv hy)

variable [p : Params]

public structure Control (v : Anchor → Wind) (L : ℝ) : Prop where
  motor {a} : a ∈ anchorBox → Motor (v a) L L
  lip (a a' t x) : ‖v a t x - v a' t x‖ ≤ ‖a - a'‖
  disc {a : 𝓡 → Anchor} (ha : Disc a) (t x) : Disc (fun w => v (a w) t x)

public theorem Control.const {v L} (hv : Motor v L L) : Control (fun _ => v) L where
  motor _ := hv
  lip _ _ _ _ := by rw [sub_self, norm_zero]; exact norm_nonneg _
  disc _ _ _ := .const _

theorem Control.actuate {v} (hv : Motor v (e 183) (e 183))
    (P : Anchor →L[𝓡] Handle) (hp : ∀ a, ‖P a‖ ≤ ‖a‖)
    (hm : MapsTo P anchorBox (handleBox mist)) :
    Control (fun a => v + Handle.wind (P a)) (e 183) where
  motor ha := hv.add (Motor.mono (hm ha) (Real.exp_le_exp.mpr
    ((neg_nonpos.mpr (by norm_num)).trans (p.S_pos _).le)))
  lip a a' t x := by
    change ‖v t x + P a (t, x) - (v t x + P a' (t, x))‖ ≤ _
    rw [add_sub_add_left_eq_sub, ← BoundedContinuousFunction.sub_apply, ← map_sub]
    exact (BoundedContinuousFunction.norm_coe_le_norm ..).trans (hp _)
  disc ha t x :=
    (Disc.const _).add ((ha.map P).map (BoundedContinuousFunction.evalCLM 𝓡 (t, x)))

/-- Actuated motor pair. -/
@[expose] public def entry (m : Align.Machine) (a : Anchor) :=
  m.enter + Handle.wind a.1

@[expose] public def placing (m : Align.Machine) (a : Anchor) :=
  m.place + Handle.wind a.2

public theorem control_entry {s m dest} (hm : Align.Ready s m dest) :
    Control (entry m) (e 183) :=
  Control.actuate hm.enter (.fst ..) (fun _ => le_max_left ..) fun _ ha => ha.1

public theorem control_placing {s m dest} (hm : Align.Ready s m dest) :
    Control (placing m) (e 183) :=
  Control.actuate hm.place (.snd ..) (fun _ => le_max_right ..) fun _ ha => ha.2

/-! ### Motor slots -/

public structure Slot (a z : 𝓡) : Prop extends Short a z where
  length : (e 184)⁻¹ ≤ ‖z - a‖

variable [FarApart]

public theorem Slot.one {a z} (h : a < z) (hn : ‖z - a‖ = 1) : Slot a z :=
  ⟨⟨h, hn.le⟩, by trop [hn]⟩

public theorem Slot.ap {a z} (h : z - a = apTime) : Slot a z := by
  have hn := (congrArg norm h).trans norm_apTime
  exact ⟨⟨sub_pos.mp (h.symm ▸ apTime_pos), by trop [hn]⟩, by trop [hn]⟩

omit [Scale] in
theorem price {L R} (h : Rates L R) : R ∈ Icc 1 (e 181) := by
  rcases h with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> constructor <;> trop []

theorem makeBoth {a z v w w₀ R P} (ha : Short a z) (hR : R ∈ Icc 1 (e 181))
    (hp : Post v w₀ P minusBall R) (hs : MinusSize P)
    (he : EqOn (unitTime a z w) w₀ I) :
    Nonempty (Core a z v w R) ∧ Nonempty (Outer a z v w R) := by
  have sub : plusBall ⊆ minusBall := closedBall_subset_closedBall (by trop [])
  have rimSub : Dwell.mainBall ⊆ minusBall :=
    fun _ hx => mem_closedBall_zero_iff.mpr (rim_main hx).le
  constructor
  · refine ⟨⟨ha, P, usePost hp sub he, hR, fun t ht x hx => ?_⟩⟩
    change ‖P t x‖ ≤ _
    trop [hs.upper t ht x (sub hx), mem_closedBall_zero_iff.mp hx]
  · refine ⟨⟨ha, P, usePost hp rimSub he, hR, fun t ht x hx => ?_⟩⟩
    change ‖P t x‖ = 1
    trop [hs.upper t ht x (rimSub hx), hs.lower t ht x (rimSub hx), rim_main hx]

variable [Capacity] [HarmColShift] (cap : 2 ≤ degree)

include cap in
public theorem minus [Kick.API] {a z p₀ v L R}
    (ha : Slot a z) (hn : ‖p₀‖ ≤ ‖rSide‖) (hr : Rates L R) (hv : Control v L)
    (hf : z ≤ tUnpack ∨ ∀ x y, v x = v y) :
    CanMinus a z (fun g u =>
      Nonempty (Core a z (v g.a) (localWind p₀ u) R) ∧
      Nonempty (Outer a z (v g.a) (localWind p₀ u) R)) := by
  obtain ⟨k⟩ := API.minus hr ha.lt ha.length (by trop []) (by trop []) hn
  refine ⟨fun g => k.control (v g.a), ?_, fun g hg u hu => ?_⟩
  · refine Responds.mk' ha.lt.le (show e 175 ≤ e 172 by trop [])
      (fun _ h => k.active (hv.motor h.2))
      (fun _ _ _ h => k.lip (hv.motor h.left.2) (hv.motor h.right.2)
        fun _ _ => (hv.lip ..).trans h.anchor)
      (fun g h => k.disc _ (fun _ hz => hv.motor (h.good _ hz).2) (hv.disc h.anchor)) ?_
    intro x y hx hy t _ he
    rcases he with h | h
    · rw [h]
    rcases hf with he | hc
    · rw [(k.active (hv.motor hx.2)).after (he.trans h),
        (k.active (hv.motor hy.2)).after (he.trans h)]
    · rw [hc x.a y.a]
  · obtain ⟨P, hp, hs⟩ := k.post (hv.motor hg.2)
    refine makeBoth ha.toShort (price hr) hp hs fun t ht => ?_
    ext x : 1
    rw [unitTime, localWind, command, hu _ (tick_mem ha.lt.le ht), eval_enlarge cap]
    rfl

omit [FarApart] [HarmColShift] in
public theorem plus_vel {i : Interp} {u m s t} (b : Wind)
    (hu : u t = i.blend (m t, s t)) :
    (stream u + b) t = i.velocity m s b t := by
  funext x
  change sideVel (u t) x + b t x = _
  rw [hu]
  rfl

omit [HarmColShift] in
public theorem plus [Kick.API] {m : Wave 2} (hm : ∀ t, tReset ≤ t → m t = 0)
    (i : Interp) {a z v L R}
    (ha : Slot a z) (hf : tReset ≤ a) (hz : z ≤ tBack)
    (hr : Rates L R) (hv : Control v L) :
    Can a z (fun t k => i.blend (m t, k))
      (fun g u => Nonempty (Core a z (v g.a) (stream u + g.b) R)) := by
  obtain ⟨k⟩ := API.plus i hr ha.lt ha.length
    (Icc_subset_Icc (turn_lt_reset.le.trans hf) hz)
  refine ⟨fun g => k.control g.b (v g.a), ?_, fun g hg u hu => ?_⟩
  · have act g (h : Guess.Good g) := k.active h.1 (hv.motor h.2)
    refine Responds.mk' ha.lt.le (show e 175 ≤ e 172 by trop []) act
      (fun _ _ _ h => k.lip h.left.1 (hv.motor h.left.2) h.right.1 (hv.motor h.right.2)
        h.breeze fun _ _ => (hv.lip ..).trans h.anchor)
      (fun g h => k.disc _ _ (fun _ hz => (h.good _ hz).1) h.breeze
        (fun _ hz => hv.motor (h.good _ hz).2) (hv.disc h.anchor)) ?_
    intro x y hx hy t ht _
    rw [(act x hx).before (ht.trans hf), (act y hy).before (ht.trans hf)]
  · obtain ⟨P, hp, hs⟩ := k.post hg.1 (hv.motor hg.2)
    refine ⟨⟨ha.toShort, P, usePost hp Subset.rfl ?_, price hr,
      fun _ ht _ hx => (hs _ ht _ hx).trans (by trop [])⟩⟩
    intro t ht
    have hτ := tick_mem ha.lt.le ht
    funext x
    rw [unitTime, plusVel]
    congr 1
    exact congrFun (plus_vel _ (by
      simp only [hu _ hτ, hm _ (hf.trans hτ.1), Pi.zero_apply])) x

end HarmonicTransfer.TwoRegionControl.Assembly

end

end OAI.MathematicalPhysics.NavierStokes
