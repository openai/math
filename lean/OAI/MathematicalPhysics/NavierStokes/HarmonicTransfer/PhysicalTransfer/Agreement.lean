module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.PhysicalTransfer.Preluding.SmoothRepresentatives
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.PhysicalTransfer.Trims.AlignmentTrimming
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.PhysicalTransfer.Listen
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TwoRegionControl.Active
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Slot.Warp


open OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.Analysis.AsymptoticField.SmoothRepresentative OAI.Analysis.Harmonic.SolidHarmonic
open OAI.Analysis.NormEstimates OAI.Analysis.VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

namespace HarmonicTransfer.PhysicalTransfer

open Analysis.AsymptoticField Metric Set
open scoped ContDiff FastCol FastVJet FastNormed FastVector Topology

open TwoRegionControl Program Transfer

/-! ## Nominal data and adjusting the reserved trims -/

namespace Preluding

section
variable [Scale] {D A : ℝ}

theorem cap_active {a b : 𝓡} {d : ℕ} {f : Wave d}
    (h : Active a b f D) (hd : 0 < D) : Cap f D D := ⟨hd, h.reg, h.jet⟩

/-- Smallness in value transfers to all derivatives by interpolation. -/
theorem Cap.diff_tight {d : ℕ} {f g : Wave d} {ε : ℝ}
    (hf : Cap f D A) (hg : Cap g D A) (hs : ∀ t, ‖f t - g t‖ ≤ ε) :
    Cap (f - g) D ε :=
  let h := hf.reg.sub hg.reg
  ⟨hf.pos, h, fun t => h.interp isOpen_univ (subset_refl _)
    (JetStep.of_isUpperSet isUpperSet_univ)
    (fun t _ => (hf.jet t).sub (hg.jet t)) (fun t _ => hs t) t trivial⟩

/-! ### Windows -/

theorem reset : Represents (fun _ => 0.30) tReset := Represents.ofScientific ..

variable [p : Params]

public abbrev starts := fun i => (tempos i).tPlace
public abbrev backs := fun i => (tempos i).tBack
public abbrev rests : RepresentativeSequence ℝ := fun _ => 0.75

theorem place_window : Window starts backs tPlace tBack :=
  ⟨represents_tPlace, represents_tBack, place_lt_back⟩

theorem tail_window : Window backs rests tBack 0.75 :=
  ⟨represents_tBack, Represents.ofScientific .., watch.back_lt.trans (by norm_num)⟩

theorem tip_window :
    Window (fun _ => 0.37) (fun i => (tempos i).tipEnd) 0.37 Slot.flip := by
  have entry : Represents (fun _ => 2 / 5) ChargingGeometry.entry :=
    (Represents.ofNat 2).div (Represents.ofNat 5) (by norm_num)
  have inv : (power 190)⁻¹ = Slot.foldDuration := (cpowN_neg _).symm
  exact ⟨Represents.ofScientific .., entry.sub
    (inv ▸ (represents_e 190).inv (cpowN_pos _).ne'), Slot.flip_gap.1⟩

def pad' i := ((tempos i).e 212)⁻¹

theorem represents_pad : Represents pad' upbeatPad := (represents_e 212).inv (cpowN_pos _).ne'

/-! ### Shared prelude: launch and fading -/

variable [Capacity] [Nominal]

/-- Launch representative. -/
def start := reprSeq Nominal.launch

omit p in
theorem represents_start : Represents start Nominal.launch := represents_reprSeq _

def dawn' i := start i + pad' i
def dusk' i := 0.30 - pad' i

theorem window [Proper] : Window dawn' dusk' upbeatStart (tReset - upbeatPad) :=
  ⟨represents_start.add represents_pad, reset.sub represents_pad, Proper.rest⟩

/-- Main: lift the normalized low-degree jet, then pad with zeros.
This makes the degree bound exact for the real program. -/
theorem main [Proper] [HarmColShift] :
    ∃ g, Lift dawn' dusk' g raised ∧
      (∀ i t (j : Fin (degree + 1)), 2 < j.val → g i t j = 0) := by
  let L := VJet.cscale (d := 2) Rc
  have c : Cap (fun t => L (Nominal.main t)) (e 210) (‖L‖ * e 210) :=
    ⟨Real.exp_pos _, Proper.main.reg.clm _, fun t => (Proper.main.jet t).clm L⟩
  obtain ⟨g, h⟩ := window.lift c (fun _ hn => Proper.main.supp fun h => hn (by
    rw [h, map_zero]))
  refine ⟨fun i t => VJet.cut degree (g i t), ⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
  · exact fun _ _ hz hx => (h.rep.tameOn hz hx).map (PolyGrowth.const _)
  · exact fun _ _ hz hx => VJet.represents_ccut _ (h.rep.repOn hz hx)
  · exact h.ends.mono fun i e => ⟨(VJet.cut degree).contDiff.comp e.smooth,
      fun t ht => by rw [e.left t ht, map_zero], fun t ht => by rw [e.right t ht, map_zero],
      fun _ => trivial⟩
  · intro i t j hj
    dsimp only
    rw [VJet.cut_apply, dite_eq_right (by omega)]

theorem day [Proper] [FarApart] [Spec] :
    ∃ g : ℕ → ℝ → ℝ, SMRep g Nominal.fade ∧
      (Ev i, Fader Spec.k (start i) (dawn' i) 1 ((tempos i).e 207) (g i)) :=
  let w : Window start dawn' Nominal.launch upbeatStart :=
    ⟨represents_start, window.left, lt_add_of_pos_right _ upbeatPad_pos⟩
  w.fader ⟨Real.exp_pos _, Proper.fade_regular, Proper.fade⟩ ⟨zero_le_one, le_rfl⟩
    (fun _ => Proper.fade_early)
    (fun _ h => (Proper.morning h).trans fixed_one.symm)
    Proper.fade_range ⟨upbeatStart, ⟨w.lt.le, le_rfl⟩, Proper.morning le_rfl⟩
    (margin_pow (p.S 210) (p.S 207) (by separate)) Spec.k

theorem night [Percent] [DipLaw] [FarApart] [Spec] :
    ∃ g : ℕ → ℝ → ℝ, SMRep g Nominal.dip ∧ (Ev i, Excursion (tempos i) (g i)) := by
  have w : Window (fun _ => 0.30) (fun _ => 0.37) tReset 0.37 :=
    ⟨reset, Represents.ofScientific .., by norm_num [tReset]⟩
  have supp t (ht : Nominal.dip t ≠ 0) : t ∈ Ioo tReset 0.37 := by
    have pos : 0 < (power 210)⁻¹ := inv_pos.mpr (cpowN_pos _)
    exact Ioo_subset_Ioo (le_add_of_nonneg_right pos.le) (sub_le_self _ pos.le) (DipLaw.supp ht)
  obtain ⟨t, ht⟩ := DipLaw.peak
  have d : (0 : ℝ) ∈ Icc 0 1 := ⟨le_rfl, zero_le_one⟩
  obtain ⟨g, hg, h⟩ := w.fader ⟨Real.exp_pos _, DipLaw.reg, DipLaw.jet⟩ d
    (fun x hx => of_not_not fun h => hx.not_gt (supp x h).1)
    (fun x hx => by rw [fixed_zero]; exact of_not_not fun h => hx.not_gt (supp x h).2)
    DipLaw.range ⟨t, Ioo_subset_Icc_self (supp t (by simp [ht])), ht⟩
    (margin_pow (p.S 211) (p.S 207) (by separate)) Spec.k
  exact ⟨g, hg, h.mono fun _ f => ⟨f.smooth, f.supp _, f.range, f.peak, f.rate⟩⟩

/-! ### Booking both reserved programs -/

variable {b : Wind} {a : Anchor} {c : Tip.Ctrl}

theorem tail_cap [Proper] (hc : c.Good) :
    Cap (Nominal.afterRun c) (Real.exp 0.1) (Real.exp 0.1) :=
  cap_active ((Proper.after_active hc).weaken
    (Real.exp_le_exp.mpr (by norm_num [Ex.g]))) (Real.exp_pos _)

variable [Trims.TrimOperators]

/-- Having a lift of the reserved portion for a particular set
of controls, with smoothness and supports. -/
public structure Book (p q : ℕ → Waveform) (b : Wind) (a : Anchor) (c : Tip.Ctrl) : Prop where
  place : Lift starts backs p (Trims.TrimOperators.place b a)
  tail : Lift backs rests q (Nominal.afterRun c)

/-- Invariant: the chosen prelude has the zero-trim version. -/
public class Booked [PreludeSeq] : Prop where
  kept : Book (fun i => (plans i).place) (fun i => (plans i).tail) 0 0 0

theorem place_cap [Trims.Law] (hb : Breeze b) (ha : a ∈ anchorBox) :
    Cap (Trims.TrimOperators.place b a) (e 140) (e 140) :=
  cap_active (Trims.Law.place.active hb ha) (Real.exp_pos _)

theorem book [Trims.Law] [Proper] (hb : Breeze b) (ha : a ∈ anchorBox) (hc : c.Good) :
    ∃ f g, Book f g b a c := by
  obtain ⟨f, hf⟩ := place_window.lift (place_cap hb ha)
    (fun _ => (Trims.Law.place.active hb ha).supp)
  obtain ⟨g, hg⟩ := tail_window.lift (tail_cap hc) (fun _ => (Proper.after_active hc).supp)
  exact ⟨f, g, hf, hg⟩

variable [Trims.Law] [Proper] [Spec] [FarApart]

theorem Book.ev [HarmCol] (hb : Breeze b) (ha : a ∈ anchorBox) (hc : c.Good)
    {f g} (h : Book f g b a c) :
    Ev i, After (tempos i) (f i) (g i) := by
  have m := margin_pow (p.S 140) (p.S 138) (by separate)
  have h1 := h.place.pulse place_window (place_cap hb ha) m Spec.k
  have h2 := h.tail.pulse tail_window (tail_cap hc) (margin_T 0.1 (by norm_num)) Spec.k
  have h3 := h.place.eval place_window (place_cap hb ha).reg
    (fun x hx t => Trims.Law.suppress hb ha t x hx)
    (margin_acc (-p.B 1030) (by separate)) m
  filter_upwards [h1, h2, h3] with i hp hq hr using ⟨hp, hq, hr⟩

/-! ### Prepare the nominal choices -/

theorem prepare [Tip.CtrlAPI] [HarmCol] [HarmColShift]
    [Percent] [DipLaw] [Fractions] [FracRep] :
    ∃ _ : PreludeSeq, Booked ∧ Tuning ∧ InBounds ∧ PreludeRep := by
  obtain ⟨f, hf, deg⟩ := main
  obtain ⟨g, hg, day⟩ := day
  obtain ⟨u, hu, night⟩ := night
  obtain ⟨p', q', book⟩ := book breeze_zero isBox_anchor.zero Tip.CtrlAPI.box.zero
  -- Provide enough derivatives for overspill on the rule side, but
  -- cap the grade by i to get uniformity in the scale.
  have pulse := hf.pulse window (cap_active Proper.pulse (Real.exp_pos _))
    (margin_pow (p.S 208) (p.S 207) (by separate))
  obtain ⟨K, big, pulses⟩ := overspill (NClosed.ev (fun i k =>
    k ≤ i ∧ Pulse k (dawn' i) (dusk' i) (f i) ((tempos i).e 207)))
    (fun k => holds_and.mpr ⟨Nat.hyperfilter_le_atTop (Filter.eventually_ge_atTop _), pulse k⟩)
  let seq : PreludeSeq :=
    ⟨fun i => ⟨f i, p' i, q' i, start i, g i, K i, Fractions.frac i, u i⟩, big⟩
  refine ⟨seq, ⟨book⟩, ⟨?_⟩, ⟨?_⟩, ⟨represents_start, hg, hf.rep, day.mono (fun _ h => h.smooth),
    hf.ends.mono (fun _ h => h.smooth), day.mono (fun _ h => h.left), ?_, hu, ?_⟩⟩
  · have low : Ev i, 0.29 < start i :=
      (Represents.ofScientific ..).lt represents_start Proper.launch_bounds.1
    have high := represents_start.lt reset Proper.launch_bounds.2
    have rest := window.left.lt window.right window.lt
    have af := book.ev breeze_zero isBox_anchor.zero Tip.CtrlAPI.box.zero
    filter_upwards [day, night, low, high, rest, af, pulses, big Spec.k] with i h n l r s b p k
    exact ⟨⟨l, r⟩, p.2, deg i, b, h.smooth, h.left, h.right, h.range, h.rate, k, n, s⟩
  · exact pulses.mono fun _ h => ⟨rfl, h.1.trans (le_max_right ..)⟩
  · filter_upwards [hf.ends, window.right.lt reset (sub_lt_self _ upbeatPad_pos)] with i e r t ht
    exact e.right t (r.le.trans ht)
  · exact (SMRepOn.one.sub (hu.mul (.const FracRep.rep))).congr fun t _ => DipLaw.gamma t

/-! ### For replay with adjustments -/

omit p [Nominal] [Trims.TrimOperators] [Trims.Law] [Proper] [FarApart] in
theorem adjust {lo hi : RepresentativeSequence ℝ} {l r : 𝓡} {d : ℝ} {f : Wave degree}
    (w : Window lo hi l r)
    (h : Cap f (Real.exp d) Program.tolerance) (hd : d < 1)
    (hs : ∀ t, f t ≠ 0 → t ∈ Ioo l r) :
    ∃ g, Lift lo hi g f ∧
      (Ev i, Trim (tempos i) (lo i) (hi i) (g i)) := by
  obtain ⟨g, hg⟩ := w.lift h hs
  have m := margin_pow (-1e36) (-1e35) (by norm_num)
  exact ⟨g, hg, (hg.ends.mono fun _ e => e.supp).and (hg.rate w h m (margin_T d hd) Spec.k)⟩

variable [PreludeSeq] [Booked] [Tip.CtrlAPI]

/-- Replace the zero choices in the prelude by actual trims.
The small changes are lifted separately. -/
theorem adjust_trims (hb : Breeze b) (ha : a ∈ anchorBox) (hc : c.Good) :
    ∃ f g : ℕ → Waveform, Book f g b a c ∧
      (Ev i, Trim (tempos i) (tempos i).tPlace (tempos i).tBack (f i - (plans i).place)) ∧
      (Ev i, Trim (tempos i) 0.37 (tempos i).tipEnd (g i - (plans i).tail)) := by
  have cp := (place_cap hb ha).diff_tight (place_cap breeze_zero isBox_anchor.zero)
    (ε := Program.tolerance) (fun t =>
      (Trims.Law.near hb ha t).trans (Real.exp_le_exp.mpr (by norm_num)))
  have supp (t) (h : Trims.TrimOperators.place b a t - Trims.TrimOperators.place 0 0 t ≠ 0) :
      t ∈ Ioo tPlace tBack := by
    by_contra hn
    exact h (sub_eq_zero.mpr (((Trims.Law.place.active hb ha).eq_zero hn).trans
      ((Trims.Law.place.active breeze_zero isBox_anchor.zero).eq_zero hn).symm))
  obtain ⟨p', hp, t1⟩ := adjust place_window cp (by separate) supp
  have cq := (tail_cap hc).diff_tight (tail_cap Tip.CtrlAPI.box.zero) (Proper.after_near hc)
  obtain ⟨q', hq, t2⟩ := adjust tip_window cq (by norm_num) (fun t h =>
    Proper.trim hc t (sub_ne_zero.mp h))
  have bx := tail_window.left.lt tip_window.left (watch.back_lt.trans (by norm_num))
  have yb := tip_window.right.lt tail_window.right
    ((sub_lt_self ChargingGeometry.entry (cpowN_pos _)).trans (by norm_num [ChargingGeometry.entry]))
  have hp' := hp.add Booked.kept.place
  have hq' := (hq.widen bx yb).add Booked.kept.tail
  rw [sub_add_cancel] at hp' hq'
  refine ⟨_, _, ⟨hp', hq'⟩, ?_, ?_⟩
  · simpa only [Pi.add_apply, add_sub_cancel_right] using t1
  · simpa only [Pi.add_apply, add_sub_cancel_right] using t2

end

public theorem prepareStep [Tip.CtrlAPI] [HarmCol] [HarmColShift] :
    WStep (FarApart Spec Proper Trims.Law DipLaw FracRep)
      (PreludeSeq Booked Tuning InBounds : PreludeRep) := by
  filter_upwards with p
  intros
  obtain ⟨m, h, g, i, r⟩ := prepare
  exact ⟨m, h, g, i, r⟩

end Preluding

/-! ## Pairing: commissioning a sum-program in Col -/

open Trims (TrimOperators Filled)
open Preluding (Cap cap_active see radius)
open Real (exp)

section
theorem unpack [Scale] : tUnpack ≤ 0.022 := by norm_num [tUnpack]

theorem place_le [Scale] [Params] : 0.022 ≤ tPlace :=
  le_trans (by norm_num [tReset]) watch.reset_place.le

variable [Scale] [p : Params] [Capacity] [Nominal]

theorem launch_le [Proper] : 0.022 ≤ Nominal.launch :=
  le_trans (by norm_num) Proper.launch_bounds.1.le

variable [TrimOperators] [UserResponse] {b : Wind} {a : Anchor}

/-- The two addenda subject to suppression on the workspace. -/
@[expose] public def both (b : Wind) (a : Anchor) :=
  addition b + TrimOperators.place b a

@[expose] public def leading (b : Wind) (a : Anchor) :=
  raised + both b a

/-- The commission includes registration and placement trims as well as the
user response (approximates their command as explained in Rule). -/
public class Paired [Commission] : Prop where
  response (b : Wind) (a : Anchor) :
    Commission.rule.respond b a = TrimOperators.enter b a + leading b a

theorem Paired.late [Commission] [Paired] [Trims.Law]
    (hb : Breeze b) (ha : a ∈ anchorBox) {t} (ht : tUnpack ≤ t) :
    Commission.rule.respond b a t = leading b a t := by
  rw [Paired.response, Pi.add_apply, (Trims.Law.enter.active hb ha).after ht, zero_add]

variable [UserLaw] [Trims.Law]

theorem both_active (hb : Breeze b) (ha : a ∈ anchorBox) :
    Active 0.022 tBack (both b a) (e 140) :=
  (UserLaw.active b).join (Trims.Law.place.active hb ha) place_le place_lt_back.le

/-- Workspace suppression transferred to all derivatives from launch on. -/
theorem quiet [HarmCol] (hb : Breeze b) (ha : a ∈ anchorBox)
    (x : AsymptoticVector3) (hx : ‖x‖ ≤ radius) (z) (hz : Nominal.launch ≤ z) :
    JetBound (closedBall 0 (e 140)⁻¹) (fun s => see x (both b a s)) z (exp (-p.B 1030)) := by
  have h := both_active hb ha
  apply (h.reg.clm (see x)).interp isOpen_univ (subset_univ _)
    (JetStep.of_isUpperSet (isUpperSet_Ici (a := Nominal.launch)))
    (fun s _ => (h.jet s).clm (see x)) _ z hz
  intro t ht
  simp only [both, Pi.add_apply, map_add]
  exact um_add (UserLaw.suppress b t ht x hx) (Trims.Law.suppress hb ha t x hx).norm

theorem leading_active [Proper] [FarApart] (hb : Breeze b) (ha : a ∈ anchorBox) :
    Active 0.022 tBack (leading b a) (e 140) :=
  (Proper.upbeat.mono launch_le watch.reset_back.le
    (Real.exp_le_exp.mpr (by separate))).add (both_active hb ha)

variable [Proper] [FarApart] [Commission] [Paired]

theorem pairReady [Capacity.PortLaw] [HarmCol] [HarmColShift]
    (recodes : Commission.rule.recode = TrimOperators.recode) :
    Ready where
  adm := {
    recodes := recodes ▸ Trims.Law.recodes
    active hb ha := by
      rw [Paired.response]
      exact (Trims.Law.enter.active hb ha).join ((leading_active hb ha).widen unpack le_rfl)
        enter_lt_unpack.le (unpack.trans (place_le.trans place_lt_back.le))
    lip {b b' a a' δ} hb hb' ha ha' hw hd t := by
      have hp : e 140 * δ ≤ pe 5 * δ :=
        mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by separate))
          ((norm_nonneg _).trans hd)
      simp only [Paired.response, leading, both, Pi.add_apply]
      rw [add_sub_add_comm, add_sub_add_left_eq_sub, add_sub_add_comm (addition b t)]
      refine um_add ((Trims.Law.enter.lip hb hb' ha ha' hw.breezeDist hd t).trans hp) ?_
      exact um_add (UserLaw.lip hw t)
        ((Trims.Law.place.lip hb hb' ha ha' hw.breezeDist hd t).trans hp)
  }
  suppress := by
    intro b a hb ha t ht x hx
    rw [Paired.late hb ha (unpack.trans (launch_le.trans ht.1)), leading, Pi.add_apply,
      VJet.ceval_add, raised, VJet.ceval_ccut _ two_le_degree,
      VJet.ceval_cscale, smul_inv_smul₀ (cpowN_pos _).ne', add_sub_cancel_left]
    exact (quiet hb ha x hx t ht.1).norm

theorem fills (recodes : Commission.rule.recode = TrimOperators.recode) : Filled where
  recode := recodes
  place hb ha _ ht := by
    rw [Paired.late hb ha (unpack.trans (place_le.trans ht.1)),
      leading, both, Pi.add_apply, Pi.add_apply,
      Proper.upbeat.after (watch.reset_place.le.trans ht.1),
      (UserLaw.active _).after ht.1, zero_add, zero_add]
  enter hb ha _ ht := by
    rw [Paired.response, Pi.add_apply,
      (leading_active hb ha).before (ht.2.trans (by norm_num)), add_zero]

end

public theorem pair [HarmCol] [HarmColShift] :
    WStep (FarApart Capacity.PortLaw Proper Trims.Law UserLaw)
      (Commission Paired Ready : Filled) := by
  filter_upwards with p
  intros
  let c : Commission := ⟨TrimOperators.recode, fun b a => TrimOperators.enter b a + leading b a⟩
  have this : Paired := ⟨fun _ _ => rfl⟩
  exact ⟨c, this, pairReady rfl, fills rfl⟩

namespace Preluding
open Slot

/-! ## After solving, on slot through onset -/

section
variable [Scale] [p : Params]

abbrev front := Icc (0.013 : 𝓡) onset

theorem front_sub : front ⊆ slotSpan := Icc_subset_Icc_right onset_lt_last.le

variable [Capacity] [Nominal]

abbrev early := Icc Nominal.launch tBack

theorem early_sub [FarApart] [Proper] : early ⊆ front :=
  Icc_subset_Icc slot_lt_launch.le back_lt_onset.le

section
wvariable TrimOperators UserResponse Event UserPlay

-- At the Col solution. The contribution to be skipped on the workspace is
-- both user and placement.
abbrev place := TrimOperators.place Event.wind Event.anchor
abbrev skip := both Event.wind Event.anchor
abbrev tail := Nominal.afterRun Event.trim
abbrev user := addition Event.wind

-- Here switch from extension (user) to the signal from actual diagnostics
-- (played), so we are representing exactly the desired real program. The
-- discrepancy from Port is thus miss; on front through onset registration is off.
abbrev plan : Wave degree := raised + played + place + tail
abbrev miss : Wave degree := user - played

end

section
wvariable UserLaw UserPlayLaw

theorem miss_cap : Cap miss (e 140) (exp (-p.B 1015)) :=
  (cap_active (UserLaw.active _) (Real.exp_pos _)).diff_tight
    (cap_active UserPlayLaw.active (Real.exp_pos _))
    (fun z => (norm_sub_rev ..).trans_le (UserPlayLaw.near z))

end

wvariable Foundation

theorem tail_rest [Proper] {t} (ht : t ≤ tBack) : tail t = 0 :=
  (Proper.after_active Foundation.trim_ok).before ht

wvariable Paired Trims.Law Echo

omit [Echo] in
theorem lead_eq (agree : ∀ s, s ≤ onset → Event.H s = request s)
    {z} (l : tUnpack ≤ z) (r : z ≤ onset) :
    Event.H z = leading Event.wind Event.anchor z + tail z := by
  rw [agree z r, request, Transfer.score, Pi.add_apply]
  exact congrArg (· + _) (Paired.late Foundation.breeze Foundation.actuated l)

theorem skip_eq [Proper] [FarApart] {z} (hz : z ∈ early) :
    skip z = Event.H z - raised z := by
  have h := tail_rest hz.2
  have hz := early_sub hz
  rw [lead_eq Echo.agree (le_trans (by norm_num [tUnpack]) hz.1) hz.2, h, add_zero, leading,
    Pi.add_apply, add_sub_cancel_left]

omit [Echo] in
/-- Exact rests for regular port. -/
public theorem eventually_regularPort_eq_zero [Proper] [FarApart] [UserLaw]
    (agree : ∀ s, s ≤ onset → Event.H s = request s)
    {t} (ht : tUnpack < t) (rt : t ≤ tBack)
    (edge : t ≤ 0.022 ∨ tBack ≤ t) :
    ∀ᶠ z in 𝓝 t, Event.H z = 0 := by
  have h := leading_active Foundation.breeze Foundation.actuated
  have c := cap_active h (Real.exp_pos _)
  have ct := tail_cap Foundation.trim_ok
  have hl : ∀ᶠ z in 𝓝 t, leading Event.wind Event.anchor z = 0 :=
    edge.elim (fun e => c.before fun _ hz => h.before (hz.trans e))
      (fun e => c.after fun _ hz => h.after (e.trans hz))
  have hu := ct.before (a := t) fun _ hz => tail_rest (hz.trans rt)
  filter_upwards [Icc_mem_nhds ht (rt.trans_lt back_lt_onset), hl, hu] with z hz l r
  rw [lead_eq agree hz.1 hz.2, l, zero_add]
  exact r

theorem miss_eq [UserPlay] {z} (hz : z ∈ front) :
    miss z = Event.H z - plan z := by
  rw [lead_eq Echo.agree (le_trans (by norm_num [tUnpack]) hz.1) hz.2]
  simp only [miss, plan, leading, both, user, place, Pi.add_apply, Pi.sub_apply]
  abel

wvariable FarApart HarmCol NearField UserPlayLaw UserLaw

/-- Plate compared to commanded velocity in the side observation. -/
theorem close (z) (hz : z ∈ front) (x : AsymptoticVector3) (hx : ‖x‖ ≤ 1) :
    ‖rSide⁻¹ • (Transfer.plate z (ofSide x) - see (ofSide x) (plan z))‖ ≤ exp (-p.B 1015) := by
  have hx' := Assembly.norm_of hx
  have small : ‖ofSide x‖ ≤ ‖Rc‖ := hx'.trans (by
    rw [norm_cpowN, norm_cpowN, Real.exp_le_exp]
    separate)
  have hz' : z ∈ Icc 0 last := ⟨le_trans (by norm_num) hz.1, (front_sub hz).2⟩
  have h1 : ‖Transfer.plate z (ofSide x) - see (ofSide x) (Event.H z)‖ ≤ exp (-p.B 1030) :=
    (NearField.sound.jet z hz' _ (mem_closedBall_zero_iff.mpr hx')).norm
  have h2 := (see_norm small (miss z)).trans (miss_cap.jet z).norm
  have h := um_add (h1.trans (Real.exp_le_exp.mpr (by separate))) h2
  rw [miss_eq hz, map_sub, sub_add_sub_cancel] at h
  rw [norm_smul, norm_inv]
  refine (mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ ?_)).trans h
  rw [norm_cpowN, Real.one_le_exp_iff]
  separate


wvariable Proper PreludeRep PortsRep SceneRep

/-! Now replay these estimates on the reals. -/

theorem agreement {prog : ℕ → Waveform} (h : SMRep prog plan) :
    Ev i, Agreement (tempos i) (plans i) (prog i) (taus i) (ports i) (vels i) := by
  have m := margin_acc (-p.B 1015) (by separate)
  have s := margin_acc (-p.B 1030) (by separate)
  have d := margin_pow (p.S 140) (p.S 138) (by separate)
  have one : Ev i, ∀ j ≤ Spec.k, ∀ t ∈ Icc aStar (tempos i).onset,
      ‖iteratedDeriv j ((ports i).H - prog i) t‖ ≤
        (tempos i).acc * (tempos i).e 138 ^ j := by
    refine test_range fun j _ => ?_
    have hw : Window (fun _ => aStar) (fun i => (tempos i).onset) 0.013 onset :=
      ⟨represents_aStar, represents_onset, lt_trans (by norm_num) onset_lower⟩
    have hg : SMRepOn (fun i => (ports i).H - prog i) miss front :=
      ((PortsRep.H.mono front_sub).sub (h.mono (subset_univ _))).congr
        fun _ hz => miss_eq hz
    exact hw.read hg miss_cap (m.mul_pow d j)
  have two : Ev i, ∀ j ≤ Spec.k, ∀ t ∈ Icc (plans i).launch (tempos i).tBack,
      ∀ x, ‖x‖ ≤ (tempos i).workRad →
      ‖(tempos i).eval (iteratedDeriv j ((ports i).H - (plans i).main) t) x‖ ≤
        (tempos i).acc * (tempos i).e 138 ^ j := by
    refine test_range fun j _ => ?_
    have hw : Window (fun i => (plans i).launch) backs Nominal.launch tBack :=
      ⟨PreludeRep.launch, represents_tBack, Proper.launch_bounds.2.trans watch.reset_back⟩
    have hg : SMRepOn (fun i => (ports i).H - (plans i).main) skip early :=
      ((PortsRep.H.mono (early_sub.trans front_sub)).sub
        (PreludeRep.main.mono (subset_univ _))).congr fun _ hz => skip_eq hz
    exact hw.eval hg (both_active Foundation.breeze Foundation.actuated).reg
      (fun x hx z hz => quiet Foundation.breeze Foundation.actuated x hx z hz.1)
      d.pos (s.mul_pow d j)
  have three : Ev i, ∀ t ∈ Icc 0.1 (tempos i).tPlace, ∀ x, ‖x‖ ≤ 2 →
      ‖(tempos i).rSide⁻¹ •
        ((tempos i).plate (taus i) (ports i) (vels i) t ((tempos i).ofSide x)
          - (tempos i).eval (prog i t) ((tempos i).ofSide x))‖ ≤ (tempos i).acc := by
    refine test_Icc (Represents.ofScientific ..) represents_tPlace fun t z ht hz _ =>
      test_norm (CEu 3) (Represents.ofNat 2) fun y x hy hx _ => ?_
    have hz' : z ∈ front := ⟨le_trans (by norm_num) hz.1,
      hz.2.trans (place_lt_back.trans back_lt_onset).le⟩
    have hs := sm_ofSide.repOn trivial hy
    have hp := SceneRep.plate.repOn ⟨front_sub hz', trivial⟩ (ht.prod hs)
    have he := see_represents hs (h.repOn trivial ht)
    obtain ⟨_, hr, hp0, _, hm⟩ := m
    rw [norm_ofNat_col] at hx
    exact ((represents_rSide.inv (cpowN_pos _).ne').smul (hp.sub he)).ev_bound hr hp0.le
      ((close z hz' x.toVc hx).trans_lt hm)
  filter_upwards [one, two, three] with i a b c using ⟨a, b, c⟩

theorem program [Tip.CtrlAPI] [Booked] : ProgramLaw := by
  obtain ⟨f, g, book, tr1, tr2⟩ :=
    adjust_trims Foundation.breeze Foundation.actuated Foundation.trim_ok
  have h : SMRep (fun i => PhysicalTransfer.score (plans i) (cmd i) (f i) (g i)) plan :=
    ((PreludeRep.main.add UserPlayLaw.rep).add book.place.rep).add book.tail.rep
  have e := book.ev Foundation.breeze Foundation.actuated Foundation.trim_ok
  constructor
  filter_upwards [e, tr1, tr2, agreement h] with i he t1 t2 hc using ⟨_, _, he, t1, t2, hc⟩

end

public theorem agreementStep [HarmCol] [Tip.CtrlAPI] :
    WStep (FarApart Proper Trims.Law UserLaw Paired Foundation Echo
      NearField PreludeRep PortsRep SceneRep UserPlayLaw Booked) (: ProgramLaw) := by
  filter_upwards with p
  intros
  exact program

end Preluding

end HarmonicTransfer.PhysicalTransfer

end

end OAI.MathematicalPhysics.NavierStokes
