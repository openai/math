module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TwoRegionControl.OneHarmonicField
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TwoRegionControl.Kick.Statement
public import OAI.Analysis.Harmonic.SolidHarmonic.Theory
public import OAI.Analysis.Harmonic.SolidHarmonic.NearlyInternalCalculus
public import OAI.MathematicalPhysics.NavierStokes.Singularities.Assembly.Notation
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TwoRegionControl.Align.Theorem
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TwoRegionControl.Shear.Proof
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TwoRegionControl.TwoSiteInterpolation
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TwoRegionControl.Assembly.Playback
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TwoRegionControl.Strip
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TwoRegionControl.Assembly.Carrying
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TwoRegionControl.Layout.Aperture
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TwoRegionControl.RegionGeometry
import OAI.Analysis.AsymptoticField.MatrixCD
import OAI.Analysis.AsymptoticField.Flow.Peano

/-!
# Command for two regions: putting together the proof

First, if responsive low pulses can achieve our tasks via
local contracts (including gap, dwell, drive), we get an
admissible rule with desired performance and payload (`produce`).
Then **make** those contracts. Assembling, we get the reels
for each window's motion (`program`).
Put these together with motion proofs.
-/

open OAI.Analysis.AsymptoticField.AnalyticDisc OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.Analysis.Harmonic.SolidHarmonic
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

namespace HarmonicTransfer.TwoRegionControl

open Analysis.AsymptoticField Set Assembly
open scoped FastCol

namespace Assembly

open Program Metric
open VJet (ccut cscale ceval)
open scoped FastVJet

/-! ## Mixing the two halves -/

section

variable [Scale] [p : Params] [Capacity]

structure Mix (d : Base) (i : Interp) where
  m : Low
  s : Low
  left : Responds tEnter tTurn m
  right : Responds tTurn tBack s
  good : d.Good

namespace Mix

variable {d : Base} {i : Interp} (k : Mix d i) {g h : Guess}

def pulse (g : Guess) : Wave degree :=
  fun t => raise (k.m g t) + i.blend (d.main t, k.s g t)

theorem minus (hg : g.Good) {t} (ht : t ≤ tTurn) :
    k.pulse g t = raise (k.m g t) := by
  rw [pulse, (k.right.active hg).before ht, k.good.main.before ht,
    Prod.mk_zero_zero, map_zero, add_zero]

theorem plus (hg : g.Good) {t} (ht : tTurn ≤ t) :
    k.pulse g t = i.blend (d.main t, k.s g t) := by
  rw [pulse, (k.left.active hg).after ht, map_zero, zero_add]

theorem fixed (hg : g.Good) (hh : h.Good) (t) (ht : t ≤ tReset)
    (hf : g.a = h.a ∨ tUnpack ≤ t) :
    k.pulse g t = k.pulse h t := by
  rw [pulse, pulse, k.left.fixed hg hh t ht hf, k.right.fixed hg hh t ht hf]

theorem disc {g} (hg : Family g) (t) : Disc (fun w => k.pulse (g w) t) :=
  ((k.left.disc hg t).map raise).add
    (((Disc.const (d.main t)).prodMk (k.right.disc hg t)).map i.blend)

variable [FarApart] [HarmColShift]

theorem active (hg : g.Good) :
    Active tEnter tBack (k.pulse g) (e 140) := by
  have L : e 145 ≤ e 140 := by trop []
  have hm := k.good.main.mono le_rfl watch.reset_back.le
    (show e 210 ≤ e 145 by trop [])
  have hs := k.right.active hg
  have hp : Active tTurn tBack (fun t => i.blend (d.main t, k.s g t)) (e 140) := {
    reg := (hm.reg.prod hs.reg).clm _
    jet t := (((hm.weaker_jet L t).prod (hs.weaker_jet L t)).clm _).mono (by trop [i.cost])
    supp := by
      intro t h
      by_contra ht
      exact h (by rw [hm.eq_zero ht, hs.eq_zero ht, Prod.mk_zero_zero, map_zero])
  }
  exact ((k.left.active hg).clm raise L (by trop [norm_raise])).join hp k.left.le k.right.le

theorem cheap (hg : g.Good) (t) (ht : t ∉ Ioo tGap tLoad) :
    ‖k.pulse g t‖ ≤ e 170 := by
  unfold pulse
  refine (IsUltrametricDist.norm_add_le_max ..).trans (max_le ?_ ?_)
  · trop [k.left.cheap hg t ht, norm_raise]
  · trop [k.good.main.norm_le t, k.right.cheap hg t ht, i.cost]

theorem lip {δ} (hc : Close g h δ) (t) :
    ‖k.pulse g t - k.pulse h t‖ ≤ e 140 * δ := by
  rw [pulse, pulse, add_sub_add_comm, ← map_sub, ← map_sub, Prod.mk_sub_mk, sub_self]
  refine (IsUltrametricDist.norm_add_le_max ..).trans (max_le ?_ ?_)
  · trop [norm_raise, k.left.lip hc t, hc.nonneg]
  · trop [i.cost, k.right.lip hc t, hc.nonneg]

omit [HarmColShift] in
theorem main (hg : g.Good) (t) (ht : t ∈ swTime) :
    ‖VJet.cscale (mainRadius / Rc) (k.pulse g t) -
      VJet.ccut degree (VJet.cscale mainRadius (d.main t))‖ ≤
      Real.exp (-(p.B 1030)) := by
  rw [k.plus hg ht.1]
  refine (i.main _).trans ?_
  trop [k.good.main.norm_le t, (k.right.active hg).norm_le t]

omit [HarmColShift] in
theorem main_lip {δ} (hc : Close g h δ) (t) (ht : t ∈ swTime) :
    ‖VJet.cscale (mainRadius / Rc) (k.pulse g t - k.pulse h t)‖ ≤ Real.exp (-(p.B 1030)) * δ := by
  rw [k.plus hc.left ht.1, k.plus hc.right ht.1, ← map_sub, Prod.mk_sub_mk, sub_self]
  have h := i.main (0, k.s g t - k.s h t)
  simp only [map_zero, sub_zero] at h
  exact h.trans (by trop [k.right.lip hc t, hc.nonneg])

end Mix

abbrev GapTask (d : Base) : Task :=
  fun _ u => ∀ t ∈ Icc tGap tLoad, u t = raise (d.gap t)

abbrev DwellTask (d : Base) : Task :=
  fun _ u => ∀ t ∈ Dwell.window, u t = raise (d.dwell.pulse t)

/-- From low pulse contracts to a rule, with payload. -/
theorem produce [FarApart] [HarmCol] [HarmColShift]
    (cap : 2 ≤ degree) {l : Shore} {d : Base} (hd : d.Good) {f} (hf : Recodes f l)
    {i : Interp} {P Q T : Task}
    (hp : CanMinus tEnter tTurn P)
    (hq : CanPlus tTurn tBack i d Q)
    (done : ∀ g u, P g u → Q g u → GapTask d g u ∧ DwellTask d g u ∧ Drives u d ∧ T g u) :
    ∃ r, Admissible r l ∧ Performs r d ∧ r.recode = f ∧
      ∀ g, g.Good → T g (r.respond g.b g.a) := by
  obtain ⟨m, hm, hp⟩ := hp
  obtain ⟨s, hs, hq⟩ := hq
  let k : Mix d i := ⟨m, s, hm, hs, hd⟩
  have tasks g (hg : Guess.Good g) :=
    done g (k.pulse g) (hp g hg _ fun _ ht => k.minus hg ht.2)
      (hq g hg _ fun _ ht => k.plus hg ht.1)
  refine ⟨⟨f, fun b a => k.pulse ⟨b, a⟩⟩, ?_, ?_, rfl, fun g hg => (tasks g hg).2.2.2⟩
  · exact {
      recodes := hf
      active hb ha := k.active ⟨hb, ha⟩
      lip hb hb' ha ha' h₁ h₂ := k.lip ⟨⟨hb, ha⟩, ⟨hb', ha'⟩, h₁, h₂⟩
      disc {b a} hb ha hb' ha' :=
        k.disc (g := fun z => ⟨b z, a z⟩) ⟨fun _ hz => ⟨hb _ hz, ha _ hz⟩, hb', ha'⟩
      fixed hb hb' ha ha' _ ht := k.fixed ⟨hb, ha⟩ ⟨hb', ha'⟩ _ ht.2 (.inr ht.1)
      early hb hb' ha _ ht := k.fixed ⟨hb, ha⟩ ⟨hb', ha⟩ _ ht (.inl rfl)
    }
  · exact {
      issues {b a} hb ha :=
        have hg : Guess.Good ⟨b, a⟩ := ⟨hb, ha⟩
        have t := tasks _ hg
        ⟨t.1, t.2.1, k.cheap hg, k.main hg, t.2.2.1⟩
      suppresses := fun _ _ hb ha _ ht x hx =>
        (eval_main cap _ _ (k.main ⟨hb, ha⟩ _ ht) x (by trop [hx])).norm
      main_lip hb hb' ha ha' h₁ h₂ := k.main_lip ⟨⟨hb, ha⟩, ⟨hb', ha'⟩, h₁, h₂⟩
    }

end

section

open Kick

variable [Scale] [p : Params] [Capacity] [FarApart] [HarmColShift]

/-! ## Tasks besides kicks -/

omit [FarApart] [HarmColShift] in
theorem gap {d : Base} (hd : d.Good) :
    CanMinus tGap tLoad (GapTask d) := by
  refine ⟨_, Responds.const gap_lt_load.le hd.gap (fun t ht => ?_), fun _ _ _ h => h⟩
  rw [hd.gap.eq_zero ht, norm_zero]
  exact (Real.exp_pos _).le

theorem dwell (cap : 2 ≤ degree) {d : Base} (hd : d.Good) :
    CanMinus tDwell tTurn (fun g u => DwellTask d g u ∧
      EqOn (stream u) d.dwell.velocity Dwell.window) := by
  have h := hd.dwell.active
  refine ⟨_, Responds.const dwell_lt_turn.le (h.weaken (by trop []))
    (fun t _ => h.norm_le t), fun _ _ _ hu => ⟨hu, fun t ht => ?_⟩⟩
  funext x
  rw [stream, command, hu _ ht, eval_enlarge cap, Dwell.velocity]

theorem shear [HarmCol] {d : Base} (hd : d.Good) (i : Interp) :
    CanPlus tTurn tDepart i d (fun g u => Drives u d ∧ Nonempty (Scene d (stream u + g.b))) := by
  obtain ⟨k⟩ := Shear.play i hd.main hd.pilot
  refine ⟨fun g => k.control g.b, ?_, fun g hg u hu => ?_⟩
  · exact Responds.mk' (turn_lt_reset.trans reset_lt_depart).le (show e 182 ≤ e 172 by trop [])
      (fun _ h => (k.plays h.1).active)
      (fun _ _ _ h => k.lip h.left.1 h.right.1 h.breeze)
      (fun _ h => k.disc (fun _ hz => (h.good _ hz).1) h.breeze)
      (fun _ _ h h' _ ht _ => k.fixed h.1 h'.1 _ ht)
  · have h := k.plays hg.1
    constructor
    · obtain ⟨L, hL, hh⟩ := h.form
      refine ⟨i, L, hL, fun t ht => ?_⟩
      rw [← (hh t ht).1]
      exact ⟨hu t (Shear.scan_sub ht), (hh t ht).2⟩
    · obtain ⟨F, hs, ht⟩ := h.motion
      exact ⟨⟨F, hs, fun x hx => (ht x hx).congr_field fun _ ht =>
        congrFun (plus_vel _ (hu _ ht)) _⟩⟩

/-! ## Program -/

theorem program [Kick.API] [HarmCol] [HarmTheory]
    (cap : p.K 1040 ≤ degree)
    {s : Shore} {d : Base} {l m}
    (hd : d.Good) (hl : Layout.Correct d.q l) (hm : Align.Ready s m) :
    ∃ r, Admissible r s ∧ Performs r d ∧ r.recode = m.recode ∧
      ∀ b a, Breeze b → a ∈ anchorBox →
        Nonempty (Reel d l (entry m a) (placing m a) b (r.respond b a)) := by
  obtain ⟨i⟩ := interpolate cap
  have two : 2 ≤ degree := (show 2 ≤ p.K 1040 from Nat.le_add_left ..).trans cap
  have fast : Rates (e 183) (e 181) := .inr ⟨rfl, rfl⟩
  have cheap : Rates (e 211) (e 205) := .inl ⟨rfl, rfl⟩
  have hn : ‖(0 : AsymptoticVector3)‖ ≤ ‖rSide‖ := by trop []
  have hs : ‖pSide‖ ≤ ‖rSide‖ := norm_pSide.le
  have enter := minus two (.one enter_lt_unpack norm_unpack_sub_enter)
    hn fast (control_entry hm) (.inl le_rfl)
  have unpack := minus two (.one unpack_lt_gap norm_gap_sub_unpack)
    hn fast (.const hl.unpack.motor) (.inr fun _ _ => rfl)
  have load := minus two (.one load_lt_approach norm_approach_sub_load)
    hs fast (.const hl.load.motor) (.inr fun _ _ => rfl)
  have approach := minus two (.ap dwell_sub_approach)
    hs cheap (.const hl.approach.motor) (.inr fun _ _ => rfl)
  have pause : ∀ t, tReset ≤ t → d.main t = 0 := fun _ => hd.main.after
  have depart := plus pause i (.ap pack_sub_depart) reset_lt_depart.le
    watch.pack_back.le cheap (.const hl.depart.motor)
  have pack := plus pause i (.ap place_sub_pack) watch.reset_pack.le
    place_lt_back.le fast (.const hl.pack.motor)
  have place := plus pause i (.ap back_sub_place) watch.reset_place.le
    le_rfl fast (control_placing hm)
  have pre := enter.join (unpack.join ((gap hd).join
    (load.join (approach.join (dwell two hd)))))
  have sw := (shear hd i).join (depart.join (pack.join place))
  let task : Task := fun g u => Nonempty (Reel d l (entry m g.a) (placing m g.a) g.b u)
  obtain ⟨r, adm, perf, recode, reel⟩ := produce two hd hm.recodes (T := task) pre sw (by
    rintro g u ⟨⟨⟨en⟩, -⟩, ⟨⟨un⟩, -⟩, gapped, ⟨⟨ld⟩, ⟨ld'⟩⟩, ⟨⟨ap⟩, ⟨ap'⟩⟩, dw, ve⟩
      ⟨⟨drive, ⟨scene⟩⟩, ⟨dep⟩, ⟨pk⟩, ⟨pl⟩⟩
    exact ⟨gapped, dw, drive, ⟨⟨en, un, ld, ap, ve, scene, dep, pk, pl, ld', ap'⟩⟩⟩)
  exact ⟨r, adm, perf, recode, fun b a hb ha => reel ⟨b, a⟩ ⟨hb, ha⟩⟩

end

end Assembly

/-! ## A successful commission -/

public theorem theoremCW [HarmTheory] [HarmCol] [HarmColShift] :
    WStep (FarApart Kick.API) (: CanPlay) := by
  apply Filter.Eventually.of_forall
  intro p _ _ _
  constructor
  intro _ cap s d hs hd
  obtain ⟨m, hm⟩ := Align.machine hs
  obtain ⟨l, hl⟩ := Layout.plan hd.q
  obtain ⟨r, adm, perf, recode, reel⟩ := program cap hd hl hm
  -- Thus we have per-window playback data at any guesses.
  let stage {b a} (hb : Breeze b) (ha : a ∈ anchorBox) : Show :=
    { d := d
      layout := l
      b := b
      entry := entry m a
      placing := placing m a
      u := r.respond b a
      good := hd
      correct := hl
      entryMotor := (control_entry hm).motor ha
      placingMotor := (control_placing hm).motor ha
      breeze := hb
      active := adm.active hb ha
      reel := (reel b a hb ha).some }
  -- At valid diagnoses and recoded anchor we have successful
  -- alignment for the actuated motors, so can protect & carry.
  have both {b B} (hb : Breeze b) (hB : Cove s B) :
      Protect (r.respond b (r.recode B)) s b ∧
      ∃ c, Carries (r.respond b (r.recode B)) d (ramps l) b B c := by
    rw [recode]
    have ha := hm.recodes.mem hB
    let j := stage hb ha
    have h : Align.Success s B j.placing j.entry := hm.success hB
    exact ⟨j.protect hs h, j.carry h⟩
  -- Use dummy guesses to pick the fixed transit chart.
  have b₀ : Breeze 0 := breeze_zero
  have a₀ : 0 ∈ anchorBox := isBox_anchor.zero
  obtain ⟨F, hF⟩ := (stage b₀ a₀).transit
  refine ⟨r, ramps l, F, ?_⟩
  exact {
    adm := adm
    performs := perf
    protects _ _ hb hB := (both hb hB).1
    sweep hb ha := (stage hb ha).sweep
    carry hb hB := (both hb hB).2
    transit hb ha := transit_switch hF ((adm.fixed hb b₀ ha a₀).mono
      (Icc_subset_Icc (unpack_lt_gap.trans gap_lt_load).le turn_lt_reset.le))
    ramps := ramps_good hl
  }

/-! ### Sample compatible request and diagnostics

To illustrate non-vacuity. `FarApart` holds for sufficiently separated
parameters. `HarmCol` comes from the library (here needed just to evaluate
a zero polynomial in a silent dwell). A capacity is of course available,
e.g. `{ degree := p.K 1040 }`.
The return diagnostic is just a diagonal contraction,
flat shore; silent dwell and zero breeze.
-/

open Set Metric
open scoped FastCol FastVJet Matrix Matrix.Norms.Elementwise

variable [Scale] [p : Params]

namespace Sample

def shore : Shore := ⟨fun _ => 0, Rc⁻¹⟩

def pace : AsymptoticVector3 := ![Rc⁻¹, Rc⁻¹, Rc ^ 2 / Nscl ^ 3]

/-- Linear return. -/
def back : AsymptoticVector3 →L[𝓡] AsymptoticVector3 :=
  (Matrix.toLin' (Matrix.diagonal pace)).toContinuousLinearMap

theorem shore_good : shore.Good where
  pos_s := inv_pos.mpr (cpowN_pos _)
  norm_s := norm_inv _
  reg := .const _
  plane_eq _ := rfl
  jet _ := (JetBound.const 0).mono (by trop [])
  lip _ _ := by rw [show shore.g = fun _ => 0 from rfl, sub_self]; trop []
  zero := rfl

theorem back_apply (x i) : back x i = pace i * x i :=
  Matrix.mulVec_diagonal pace x i

theorem back_tan (x) : plane (back x) = Rc⁻¹ • plane x := by
  ext i
  fin_cases i <;> simp [plane, back_apply, pace]

theorem back_det (x) : (jacobianWithin univ back x).det = (Nscl ^ 3)⁻¹ := by
  change (jacobianWithin univ (fun x => Matrix.diagonal pace *ᵥ x) x).det = _
  rw [jacobianWithin_mulVec_id, Matrix.det_diagonal, Fin.prod_univ_three]
  change Rc⁻¹ * Rc⁻¹ * (Rc ^ 2 / _) = _
  have : Rc ≠ 0 := (cpowN_pos _).ne'
  field_simp

theorem back_norm [FarApart] : ‖back‖ ≤ ‖Rc‖⁻¹ := by
  refine back.opNorm_le_bound (by trop []) fun x => ?_
  rw [pi_norm_le_iff_of_nonempty]
  intro i
  have hi : ‖pace i‖ ≤ ‖Rc‖⁻¹ := by
    fin_cases i <;> simp [pace]
    trop []
  rw [back_apply]
  trop [hi, norm_le_pi_norm x i]

theorem cove [FarApart] : Cove shore back where
  reg := RegularOn.id.clm back
  jet x hx := by
    have hi : JetBound (closedBall 0 (Real.exp (-(p.B 271)))) (fun x => x) x 1 :=
      .id (by trop [mem_closedBall_zero_iff.mp hx])
        (fun _ hv => by trop [mem_closedBall_zero_iff.mp hv])
    exact (hi.clm back).mono (by trop [back_norm])
  det x _ := back_det x
  lip _ _ := by
    rw [← map_sub, shore_good.norm_s]
    trop [back_norm]
  tangent _ _ := by
    rw [← map_sub, back_tan, show shore.s = Rc⁻¹ from rfl, sub_self]
    trop []
  center := by rw [map_zero, plane_zero]; trop []
  thin {x} hx := by
    change ‖back x 2 - 0‖ ≤ _
    rw [sub_zero, back_apply]
    change ‖Rc ^ 2 / Nscl ^ 3 * x 2‖ ≤ _
    trop [norm_le_pi_norm x 2, mem_closedBall_zero_iff.mp hx]

/-- Request with no main program or gap, a silent dwell
and zero detuning. -/
def base : Base :=
  ⟨0, ⟨0, fun _ => id⟩, 0, fun _ => 0, cpowN (p.B 400)⟩

variable [FarApart]
variable [HarmCol]

theorem flows {U} (hu : ∀ x ∈ U, ‖x‖ ≤ 1) : base.dwell.Flows U where
  ni := NearlyInternalOn.id.snd
  reg _ _ := RegularOn.id
  traj x _ := by
    refine ⟨.const _, fun t _ => ?_⟩
    have h : base.dwell.velocity t (base.dwell.chart t x) = 0 := by
      rw [Dwell.velocity, show base.dwell.pulse t = 0 from rfl, VJet.ceval_zero, smul_zero]
    rw [h]
    exact (hasDerivAt_const t x).hasDerivWithinAt
  jet _ _ x hx := .id (hu x hx) (fun _ hv => by trop [mem_closedBall_zero_iff.mp hv])
  bilip _ _ {x y} _ _ := by
    have h : ‖x - y‖ ≤ e 201 * ‖x - y‖ := by trop []
    exact ⟨h, h⟩
  det _ _ x _ := by
    change (jacobianWithin univ id x).det = _
    rw [jacobianWithin_id, Matrix.det_one]
  start := fun _ _ => rfl
  finish := fun _ _ => rfl

theorem base_good : base.Good where
  gap := .zero (Real.exp_pos _).le
  dwell := {
    active := .zero (Real.exp_pos _).le
    side := flows fun _ hx => by trop [mem_closedBall_zero_iff.mp hx]
    main := flows fun _ hx => (Assembly.rim_main hx).le
    side_norm _ _ x hx := by
      change ‖x‖ ≤ _
      trop [mem_closedBall_zero_iff.mp hx]
    main_norm _ _ _ hx := Assembly.rim_main hx
  }
  main := .zero (Real.exp_pos _).le
  pilot := ⟨.const _, fun _ => (JetBound.const 0).mono (by trop [])⟩
  q := by
    refine ⟨cpowN_pos _, ?_⟩
    change Real.exp (p.B 400) ≤ ‖cpowN (p.B 400) ^ 4‖
    trop []

end Sample

/-- Examples are available. -/
public theorem compatible [HarmCol] [FarApart] :
    ∃ (l : Shore) (d : Base) (B : ReturnData) (b : Wind),
      l.Good ∧ d.Good ∧ Cove l B ∧ Breeze b :=
  ⟨_, _, _, _, Sample.shore_good, Sample.base_good, Sample.cove, breeze_zero⟩

end HarmonicTransfer.TwoRegionControl

end

end OAI.MathematicalPhysics.NavierStokes
