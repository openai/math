module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Incident.Modulate
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthIncidentBurstKit
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthIncidentToneKit
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthIncidentRecenter
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthSendBrushKit
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthIncidentPrintKit
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthBeamReach
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthBeamSafeOps
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthBeamPositive
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthBeamSupport
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthPlotPd
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.FifthPlotPolar
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.SendAlbum
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Sat.CalcMetaSym
import all OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthIncidentFace
import all OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthIncidentBurstKit

/-!
# Ink bursts as dirty solutions

We compute singleton coefficients of the burst and identify them
with the signal. In particular both the modulation path and the
singleton improved cap conditions for the burst follow.

Also the recording estimates for Canon: both the incident calculations
and those in early variation.

Supplies
`Setup.valid`, `path` and ingredients to finish the calibration/minimal
constraint and full variation results.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Incident

set_option autoImplicit false
set_option synthInstance.maxSize 512

noncomputable section

open scoped EvRW Price

open Fifth Fifth.Canon ER
open Filter Topology
open scoped ContDiff Accelerate FastAdditive

/-- Setup for the ink burst, before imposing constraint accuracy. -/
class Facilities [Epoch] : Prop where
  optics : Optics
  geometry : PrintKit
  recentering : Recenter
  brush : BrushKit
  tones : ToneKit

attribute [scoped instance] Facilities.optics Facilities.geometry Facilities.recentering
  Facilities.brush Facilities.tones

-- Uniform kit hypotheses throughout the burst lemmas (in particular
-- explicit Ladder for price); pure identities generally factored out.

set_option linter.unusedSectionVars false
variable [Epoch] [Facilities] [Ladder]
variable {c : Tint} {P : ℋ Pixel} {x : ℋ (X 4)}

omit [Facilities] [Ladder] in
lemma ink_site [Cur] (n : ℤ) (P : Pixel) (v : Low) :
    inkBurst n c P v = siteBurst c n P.spot P.sign v := by
  unfold inkBurst inkWave; rfl

omit [Facilities] [Ladder] in
lemma sign_brush [Cur] (P : Pixel) (i : Slot) :
    brushPos P.sign i = sign P i := by
  rcases i with ⟨_ | _, s⟩ <;> simp [brushPos, sign, Polar.pos, Pixel.polar, Pixel.positive]

def error [Cur] (c : Tint) (P : Pixel) (i : Slot) (x : X 4) :=
  if i.2 then P.offset c i.1 x else 0

omit [Facilities] [Ladder] in
lemma phase_compare [Cur] (c : Tint) (P : Pixel) (S : Finset Slot) (x : X 4) :
    P.polar.phase S x =
      (∑ i ∈ S, error c P i x) + brushPhase c P.spot P.atom P.sign S x := by
  rw [Polar.phase, brushPhase, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  rintro ⟨j, s⟩ _
  simp only [sign_brush, error, Polar.carrier, sign, Pixel.offset]
  cases s
  · simp only [Bool.false_eq_true, ↓reduceIte, add_zero, zero_add]
    cases P.polar.pos (j, false) <;> simp [Pixel.polar, Pixel.spot, sight]
  · have e : P.polar.pos (j, true) = P.positive j := by simp [Polar.pos, Pixel.polar]
    rw [e]
    cases P.positive j <;> simp [Pixel.polar, Pixel.spot, sight] <;> ring

lemma error_sym (h : Pixel.Valid P c) (hx : World x) (S : Finset Slot) :
    K.Sym (c.x - 0.5*l) 0 (fun y => ex (∑ i ∈ S, error c P i y)) x := by
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact Gauge.Sym.kfixed _
  | @insert i S hi ih =>
    simp only [Finset.sum_insert hi, ex_add]
    refine Gauge.Sym.kmul₀ ?_ ih
    rcases i with ⟨j, _ | _⟩
    · exact Gauge.Sym.kfixed (ex 0)
    · exact h.coarse j x hx

variable {n : ℋ ℤ} {v : ℋ Low}

lemma thread_sender (h : Pixel.Valid P c) (i : Slot) :
    Ev ((thread P i).sender = c.sender) := by
  simp only [thread, Loom.sender_beam]
  exact h.ready.sender

/-! ## Launch normalization -/

abbrev boost [Cur] : ℝ := K.val ^ (2100 : ℝ)

def freq (s : Bool) : ℤ := if s then 1 else -1

lemma boost_mag : K.Mag 2100 boost := K.pow_mag _

lemma unit_bd : K.Bd (-2101) brushUnit :=
  (boost_mag.inv.bd.mul K.val_mag.inv.bd).mono (by price)

namespace Lamp

abbrev tap [Cur] (u : Lamp) (s : Bool) (J : Glyph) :=
  turn s (brushUnit • u.trace J)

abbrev receive [Cur] (u : Lamp) (s : Bool) (J : Glyph) :=
  u.last.response u.v.lf u.f.gate (freq s) (u.tap s J)

/-- Singleton entry in the brush field, before boost. -/
def launch [Cur] (u : Lamp) (s : Bool) (J : Glyph) : CT :=
  K.pcoeff .arc (fun t =>
    let z := u.last.solve u.v.lf (t • pingFeed u.f.gate (freq s) (u.tap s J)) 0
    (z .bound).low + (z .act).wave) 1

variable {u : ℋ Lamp} {d r B : ℝ} (g : OK u d r B)

variable {J : ℋ Glyph} (ht : K.Rapid (0.051 - a) 80 (u.tap true J))

include g ht

lemma OK.turnaround (hx : World x) (hj : Glyph.Good d 0 J) (s : Bool) :
    K.Negl (u.receive s J (u.φ x) - brushUnit • turn s (u.emit J (u.φ x))) := by
  have hm : K.Modt (Complex.ofReal brushUnit) :=
    ⟨_, .of_dom (unit_bd.dom.clm Complex.ofRealCLM)⟩
  have hp := g.null_val (wide hx) (g.response.smul g.beam (g.coarse hj) hm)
  simp only [Complex.coe_smul, Pi.sub_apply, Pi.smul_apply] at hp
  change K.Negl (u.receive true J (u.φ x) - brushUnit • u.emit J (u.φ x)) at hp
  cases s
  · have h := g.null_val (wide hx) (g.response.flip g.beam ht)
    intro k
    refine ((h k).add (turn_bd false (hp k))).congr ?_
    evt []
    change u.receive false J _ - star (u.receive true J _) + star (_ - _) =
      u.receive false J _ - _ • star _
    rw [star_sub, star_smul, star_trivial brushUnit, sub_add_sub_cancel]
  · exact hp

/-- Launch vs ideal wave, still in Eulerian coordinates. -/
lemma OK.audit (hx : World x) (hj : Glyph.Good d 0 J) (s : Bool) :
    K.Negl (boost • u.launch s J (u.φ x) -
      K.val⁻¹ • turn s
        (ex (K.val * printY u.f x 2) • u.emit J (u.φ x))) := by
  have tone : Tone (freq s) := by
    cases s
    · exact Tone.one.neg
    · exact Tone.one
  have hi : K.Rapid (0.051-a) (20 + Cell.duration u.last) (u.tap s J) := by
    rw [Cell.duration_none (.all rfl)]
    refine Scale.Rapid.mono (c := 80) ?_ le_rfl (by price)
    cases s
    · exact ht.star
    · exact ht
  have h := g.null_val (wide hx)
    (Cell.response_pcoeff g.leaf.patch.ok g.beam g.leaf.patch.input tone hi)
  let z : ℋ ℂ := ex (dir s * (K.val * printY u.f x 2))
  have hz : K.Bd 0 z := ex_bd _
  intro k
  have errors := (h (k-2100)).add
    ((hz.smul (g.turnaround ht hx hj s (k-2100))).mono (by price))
  refine ((boost_mag.bd.smul errors).mono (by price)).congr ?_
  evt [g.leaf.patch.port, g.leaf.patch.phase x hx _ tone] with hp he
  rw [Pi.sub_apply, hp, Carrier.wave, he]
  rw [show (freq s : ℝ) = dir s by cases s <;> simp [freq, dir]]
  change boost • (u.launch s J _ - z • u.receive s J _ + z • (u.receive s J _ - _)) = _
  have eb : boost * brushUnit = K.val⁻¹ := by
    rw [brushUnit, boost, ← mul_assoc,
      mul_inv_cancel₀ (Real.rpow_pos_of_pos K.pos _).ne', one_mul]
  rw [smul_sub z, sub_add_sub_cancel, smul_sub, smul_comm z brushUnit, smul_smul, eb,
    turn_smul, turn_ex]

end Lamp

/-! ## Slot identification -/

section
variable [Cur] (P : Pixel) (i : Slot) (n : ℤ) (v : Low)

omit [Epoch] [Facilities] [Ladder] in
lemma signed_turn (s : Bool) (f : Profile) :
    signedPulse s f = Fifth.pulse (freq s) (turn s f) := by
  cases s
  · funext j
    simp [signedPulse, HTrace.flip, Fifth.pulse, freq, turn, neg_eq_iff_eq_neg]
    split <;> simp
  · rfl

omit [Facilities] [Ladder] in
lemma ink_launch :
    brushWave v P.spot n P.sign {i} =
      boost • (pulse n v P i).launch (sign P i) (stamp P i) := by
  let u := pulse n v P i
  let s := sign P i
  have eb : brushFeed v P.spot n P.sign i =
      pingFeed u.f.gate (freq s) (u.tap s (stamp P i)) := by
    rw [brushFeed, sign_brush, signed_turn]
    funext a
    rw [Pi.single_apply, pingFeed]
    exact if_congr eq_comm rfl rfl
  have ec : brushCell P.spot n = u.last := by
    simp [brushCell, u, thread, Lamp.last]; rfl
  have ei (t : ℝ) : brushInput v P.spot n P.sign (Pi.single i t) =
      t • pingFeed u.f.gate (freq s) (u.tap s (stamp P i)) := by
    simp [brushInput, Pi.single_apply, eb]
  rw [brushWave]
  simp only [brushPage, Finset.card_singleton, pow_one, Scale.mix_singleton, ei, ec,
    Pi.smul_apply, Entry.low_rsmul, Entry.wave_rsmul,
    Scale.pcoeff_apply, Entry.low_pcoeff, Entry.wave_pcoeff, ← smul_add, ← Scale.pcoeff_add]
  rfl

end

omit [Epoch] [Facilities] [Ladder] in
lemma turn_pull (s : Bool) (T : Ten ℂ) (A : Mat 4) :
    pullSymℂ A (turn s T) = turn s (pullSymℂ A T) := by
  cases s
  · funext i
    apply Complex.ext
    · simp [turn, pullSymℂ_re]
    · simp only [turn, Bool.false_eq_true, ↓reduceIte, pullSymℂ_im, Pi.star_apply,
        RCLike.star_def, Complex.conj_im]
      exact congrFun (map_neg _ _) _
  · rfl

/-! ## Cost profiles -/

/-- Choice of lamp budgets in an ink burst. -/
structure Setup (c : Tint) (P : ℋ Pixel) (n : ℋ ℤ) (v : ℋ Low) (r B : ℝ) : Prop where
  ok : Pixel.Valid P c
  low : Low.Good v
  lamp (i : Slot) : Lamp.OK (pulse n v P i) c.h r B

namespace Setup

variable {r B : ℝ} (g : Setup c P n v r B)
include g

lemma brush : BrushLaw c P.spot P.atom v n P.sign :=
  BrushKit.law g.ok.ready (.all (fun _ => rfl)) g.low n _

lemma coarse (S : Finset Slot) (hx : World x) :
    K.Sym (c.x - 0.5*l) 8500 ((inkBurst n c P v).stripped P.polar S) x := by
  have gap : z ≤ c.x - 0.5*l := by price only [g.ok.ok.gap, g.ok.ok.slow]
  refine (((error_sym g.ok hx S).clm Complex.conjCLE.toContinuousLinearMap).ksmul₀
    ((((Wider.map c.sender n x).kcost gap).keval
      ((g.brush.coarse S x hx).kcost (by price))).kmono (by price))).congr ?_
  evt []
  rw [ink_site]
  refine Eventually.of_forall fun y => ?_
  rw [Burst.stripped, phase_compare c, neg_add, ex_add, ex_star, mul_smul]
  simp only [siteBurst, centerCT_eq, centerMap, brushAmp, pullSymℂ_smul]
  rfl

-- Pull through the centering map.

lemma ink_error (i : Slot) (hx : World x) :
    K.Negl ((inkBurst n c P v).wave {i} x - pulseWave n v P i x) := by
  obtain ⟨s, hs⟩ := Ev.exists_const (sign P i)
  have z := (g.lamp i).broad.audit (g.brush.rapid i) hx (stamp_top g.ok i) s
  intro k
  refine (Wider.map_bd c.sender n x (z k)).congr ?_
  evt [hs, thread_sender g.ok i] with hs he
  have he : (pulse n v P i).f.sender = c.sender := he
  rw [← hs, ink_site]
  simp only [siteBurst, centerCT_eq]
  rw [← he, ink_launch, Pi.smul_apply, pulseWave, map_sub]
  simp only [centerMap, Lamp.out, pullTenℂ_eq, map_smul, turn_pull, pullSymℂ_smul]
  rfl

lemma link : Link c P n v (inkBurst n c P v) r B where
  ok := g.ok
  lamp := g.lamp
  coarse i _ hx := (g.coarse _ hx).kcost (by price only [fast c])
  error i _ := g.ink_error i

lemma valid {t : ℝ} (ht : B + flashTop ≤ t) :
    Valid c.x c.h (nom c.sender) P.polar (inkBurst n c P v) t where
  polar := g.ok.ok
  regular := PrintKit.regular _ _ g.low.lf
  close _ hx := (PrintKit.close c.sender n g.low.lf hx).mono (by price)
  shape := {
    single := fun i _ hx => (g.link.single i hx).kmono (by price)
    coarse := ⟨_, _, by price, fun S _ _ => g.coarse S⟩
    force := ⟨_, _, fun _ hx => (ToneKit.law g.ok.ready n P.sign).sym g.low hx⟩
  }
  shell x hx := by
    simp only [ink_site]
    exact Recenter.shell g.ok.ready (.all (fun _ => rfl)) g.low n P.sign g.brush hx

end Setup

lemma cap (c : Tint) : c.h ≤ flashTop := by
  unfold flashTop; price only [fast c, gap c]

omit [Facilities] [Ladder] in
lemma sender_false (hc : c ≠ .act) : c.sender = false := by cases c <;> first | rfl | contradiction

lemma used (h : Pixel.Valid P c) (i : Slot) (hu : Ev (flashUses (thread P i) i.2 = true)) :
    c = .act := by
  have : c.sender = true := by
    apply Ev.const_iff.mp
    evt [thread_valid h i, thread_sender h i, hu] with hf he hu
    rw [← he]; exact (spout hf hu).1
  cases c <;> simp [Tint.sender] at this ⊢

lemma setup (n : ℋ ℤ) (h : Pixel.Valid P c) (hv : Low.Good v)
    {r : ℝ} (hd : c = .act → LowDrive.Good r v.drive) :
    Setup c P n v r (5.001 - min r 0) := by
  refine ⟨h, hv, fun i =>
    ⟨thread_valid h i, slow c, cap c, hv.lf, ?_, .inl le_rfl⟩⟩
  apply drive_ok
  intro hu
  have e : Ev ((thread P i).spout ∈ drives) := by
    evt [thread_valid h i, hu] with hf hu
    exact (spout hf hu).2
  have hc := used h i hu
  have hw : 6*q ≤ c.h := by rw [hc]; simp only [Tint.h, Tint.r]; price
  refine ((hd hc _ e n).mono (by price) le_rfl).congr ?_
  exact hu.mono fun hu => (ite_eq_left hu).symm

lemma path (n : ℋ ℤ) {k : PlotKind} {P : ℋ (ℝ → Pixel)}
    (h : ∀ t : ℋ ℝ, K.PlotDom k t → Pixel.Valid (P t) c)
    (hp : Pixel.Path k P) (hv : Low.Good v) :
    Burst.Path k (fun t => (P t).polar) (fun t => inkBurst n c (P t) v) where
  fixed _ _ := .all rfl
  single i _ := Link.path (fun t ht => (setup n (h t ht) hv (fun _ => hv.drive)).link) hp i

/-! ## Calibration of the lamp -/

lemma scene (a : ℋ Bool) :
    Low.Good (calScene a) ∧ LowDrive.Good (-1) (calScene a).drive := by
  have d : LowDrive.Good (-1) (calScene a).drive := by
    intro j _ k
    obtain ⟨s, hs⟩ := Ev.exists_const a
    cases s
    · exact Scale.Rapid.zero.congr (hs.mono fun e => by simp only [e]; rfl)
    · exact ((BusCode.tpl (.inr j)).mono (by price) le_rfl).congr
        (hs.mono fun e => by simp only [e]; rfl)
  exact ⟨⟨View.Band.zero, fun j hj k => (d j hj k).mono le_rfl (by price)⟩, d⟩

lemma pulse_cal (n : ℋ ℤ) (h : Pixel.Valid P c) (i : Slot) :
    Ev (cal n (thread P i) i.2 = pulse n (calScene c.sender) P i) := by
  evt [thread_sender h i] with he
  rw [cal, he]; rfl

lemma calibrated (n : ℋ ℤ) (h : Pixel.Valid P c) :
    Setup c P n (calScene c.sender) (-1) 0.003 where
  ok := h
  low := (scene _).1
  lamp i := by
    have g := (cal_ok n (thread_valid h i) i.2).widen (slow c) (cap c)
    evrw [pulse_cal n h i] at g
    exact g

lemma low {e : ℋ LF} (he : LFGood z 1.008 e) : Low.Good (e, 0) :=
  ⟨he, fun _ _ _ => Scale.Rapid.zero⟩

lemma early_setup (n : ℋ ℤ) (h : Pixel.Valid P c) (hc : c ≠ .act)
    {e : ℋ LF} (he : LFGood z 1.008 e) :
    Setup c P n (e, 0) (-1) 0.003 where
  ok := h
  low := low he
  lamp i :=
    (off_ok (u := pulse n (e, 0) P i) (thread_valid h i) he
      (fun hu => hc (used h i hu))).widen (slow c) (cap c)

lemma thread_early (h : Pixel.Valid P c) (hc : c ≠ .act) (i : Slot) :
    Ev ((thread P i).sender = false) :=
  (thread_sender h i).mono fun e => e.trans (sender_false hc)

lemma cal_read (n : ℋ ℤ) (h : Pixel.Valid P c) (i : Slot) :
    Reads P.polar (printFace (thread P i) i.2).coef (inkBurst n c P (calScene c.sender)) P.payload i := by
  intro x hx
  have ha := ((calibrated n h).link.read i hx) (-8)
  have hs := cal_sync n (thread_valid h i) i.2 (wide hx)
    ⟨_, stamp_top h i⟩ (-8)
  have hd := (cal_ok 0 (thread_valid h i) i.2).truncate d0 (wide hx) (stamp_good h i)
  refine ((ha.sub hs).add (hd.mono (by unfold flashTop; price))).congr ?_
  evt [pulse_cal n h i] with he
  rw [he, sub_sub_sub_cancel_right, sub_add_sub_cancel, printFace, ← Pixel.illuminate]; rfl

/-! ## Early variation of the link -/

section
variable [Cur] {f : Fibre} (hf : f.sender = false)

include hf

lemma unchanged (s : Bool) (n : ℤ) (v : Low) :
    (Lamp.mk f s n v).out = (Lamp.mk f true n v).out := by
  have e := (early hf).2
  cases s
  · unfold Lamp.out Lamp.emit Lamp.trace
    simp only [flash_unswitched _ e]
  · rfl

lemma unchanged_face (s : Bool) :
    printFace f s = printFace f true := by
  unfold printFace cal Lamp.coef Lamp.observe
  rw [unchanged hf]

end

omit [Facilities] [Ladder] in
lemma frames (k : ℋ Loom) :
    Ev (∀ a, (printFace (k.beam a) true).frame = (printFace (k.beam a) false).frame) :=
  .all (fun _ => rfl)

lemma probe_out (n : ℋ ℤ) (h : Pixel.Valid P c) (hc : c ≠ .act)
    (e : ℋ LF) (i : Slot) :
    Ev ((pulse n (e, 0) P i).out = (probe n (thread P i) e).out) :=
  (thread_early h hc i).mono fun hf => unchanged hf _ _ _

/-- The arc used for varying the early burst. -/
abbrev pathLine [Cur] (n : ℤ) (c : Tint) (P : Pixel) (v : LF) (t : ℝ) :=
  inkBurst n c P (lineScene v t)

section
variable (n : ℋ ℤ) (h : Pixel.Valid P c) (hc : c ≠ .act) {f : ℋ LF} (hf : PrintDir f)

include h hc hf

lemma pathLine_setup {t : ℋ ℝ} (ht : K.Bd 0 t) :
    Setup c P n (lineScene f t) (-1) 0.003 :=
  early_setup n h hc (PrintKit.line hf ht)

lemma pathLine_plot (i : Slot) (hx : World x) :
    K.Plot .arc (fun t => (pathLine n c P f t).wave {i} x) := by
  have hp : K.Plot .arc (fun t =>
      (pulse n (lineScene f t) P i).out (stamp P i) x) := by
    refine ((probe_plot n (thread_early h hc i) ⟨_, stamp_top h i⟩
      (fun t ht => PrintKit.line hf ht) (PrintKit.line_plot hf) (wide hx)).eval none).congr ?_
    intro t ht
    evt [probe_out n h hc (printLine f t) i] with e
    rw [lineScene, e]
    rfl
  obtain ⟨b, hb⟩ := Ev.exists_const (sign P i)
  refine (Scale.Plot.smul (.const_bd K.val_mag.inv.bd)
    (((Scale.Plot.const_bd (show K.Bd 0 (hum P i x) from ex_bd _)).smul hp).map
      (turnL b))).congr_negl ?_
  intro t ht k
  refine ((pathLine_setup n h hc hf ht).link.error i x hx k).neg.congr ?_
  evt [hb]
  rw [neg_sub, pulseWave, turnL_apply, hb]

lemma live_mute (hx : World x) {i : Slot} (ha : Blank P i x) :
    Burst.Mute P.polar (liveBurst n c P f) i x := by
  refine mute h (fun _ hy =>
    (Gauge.Sym.kconst PrintKit.gain.bd).ksmul
      (Scale.sym_pcoeff (m := .arc) (fun t ht => (pathLine_setup n h hc hf ht).link.wave i hy) _))
    ?_ hx ha
  intro y hy ha k
  simp only [liveBurst, Burst.tangent, Pi.smul_apply, Scale.pcoeff_apply]
  exact (PrintKit.gain.bd.smul (Scale.pcoeff_bd (K := K) (m := .arc)
    (f := fun t => (pathLine n c P f t).wave {i} y)
    (fun _ ht => (pathLine_setup n h hc hf ht).link.blank hy ha (k-10)) _)).mono (by price)

end

section
variable [Cur] (δ : Base) (g : ℝ) (u : ℝ → Burst) (p : Polar)

omit [Facilities] [Ladder] in
lemma tangent_strip (S : Finset Slot) (x : X 4) :
    (Burst.tangent δ g u).stripped p S x =
      g • K.pcoeff .arc (fun t => (u t).stripped p S x) 1 := by
  simp only [Burst.stripped, Burst.tangent, Pi.smul_apply, Scale.pcoeff_apply, Scale.pcoeff_smul]
  rw [smul_comm]

omit [Facilities] [Ladder] in
lemma tangent_face (i : Slot) :
    (Burst.tangent δ g u).face p i =
      g • K.pcoeff .arc (fun t => (u t).face p i) 1 := by
  funext x
  simp only [Burst.face, Burst.tangent, Pi.smul_apply, Scale.pcoeff_apply, Scale.pcoeff_smul]
  rw [smul_comm]

end

lemma tangent_path (δ : ℋ Base) {k : PlotKind}
    {p : ℋ (ℝ → Polar)} {u : ℋ (ℝ → ℝ → Burst)}
    (h : ∀ s : ℋ ℝ, K.Bd 0 s → Burst.Path k p (fun t => u t s)) :
    Burst.Path k p (fun t => Burst.tangent δ printGain (u t)) where
  fixed _ _ := .all rfl
  single i x hx := by
    simp only [tangent_strip]
    exact .smul (.const_bd PrintKit.gain.bd)
      (.pcoeff_right (m' := .arc) (fun s hs => (h s hs).single i x hx) _)

/-! ## Varying the recordings -/

abbrev recording [Cur] (p : Polar) (i : Slot) (u : Burst) (x : X 4) :=
  turn (p.pos i) (faceJet (u.face p i) x)

omit [Epoch] [Facilities] [Ladder] in
lemma recording_val (s : Bool) (f : FaceJet) (j : Option (Fin 4)) :
    turn s f j = turnL s (f j) := by cases s <;> rfl

omit [Facilities] [Ladder] in
lemma tangent_recording (δ : ℋ Base) (g : ℋ ℝ) (p : ℋ Polar) (i : Slot)
    (u : ℋ (ℝ → Burst))
    (h : ∀ t : ℋ ℝ, K.PlotDom .arc t → UCAt 1 ((u t).face p i) x) :
    Ev (recording p i (Burst.tangent δ g u) x =
        g • K.pcoeff .arc (fun t => recording p i (u t) x) 1) := by
  let f : ℋ (ℝ → CT) := fun t => (u t).face p i
  have hc : Ev (∀ j, pd j (K.pcoeff .arc f 1) x =
      K.pcoeff .arc (fun t => pd j (f t) x) 1) :=
    eventually_all.mpr (fun j => Scale.pd_pcoeff (f := f) h _ j)
  evt [hc, (Scale.ucAt_pcoeff (f := f) h 1).diff le_rfl] with hc hd
  rw [recording, tangent_face]
  funext j
  simp only [Pi.smul_apply, Scale.pcoeff_apply, recording, recording_val, Scale.pcoeff_map]
  rw [← map_smul]
  congr 1
  cases j with
  | none => simp [faceJet, Scale.pcoeff_apply]
  | some j =>
    exact (pd_clm j (g • ContinuousLinearMap.id ℝ _) hd).trans
      (congrArg (g • ·) (hc j))

omit [Facilities] [Ladder] in
lemma dFace_eval [Cur] (n : ℤ) (v : LF) (f : Fibre) (N : ℕ) (x : X 4) (J : Glyph) :
    trunc N (dFace n v f) (printY f) J x =
      printGain • K.pcoeff .arc (fun t =>
        trunc N (probe n f (printLine v t)).coef (printY f) J x) 1 := by
  simp only [trunc, dFace, printVar, Scale.pcoeff_sum, Scale.pcoeff_smul, Finset.smul_sum]
  congr 1; funext n
  congr 1; funext α
  rw [smul_comm]

lemma probe_read (n : ℋ ℤ) (h : Pixel.Valid P c) (hc : c ≠ .act)
    {e : ℋ LF} (he : LFGood z 1.008 e) (i : Slot) (hx : World x) (N : ℕ) :
    K.Bd (0.003+flashTop-0.1*m*(N+1)) (recording P.polar i (inkBurst n c P (e, 0)) x -
        trunc N (probe n (thread P i) e).coef (mesh P i) (stamp P i) x) := by
  have s := (early_setup n h hc he).link.read i hx
  have b := (probe_ok n (thread_early h hc i) he).truncate N (wide hx) (stamp_good h i)
  refine ((s _).add b).congr ?_
  evt [probe_out n h hc e i] with he
  simp only [Lamp.observe, he, sub_add_sub_cancel]
  rfl

lemma live_read (n : ℋ ℤ) (h : Pixel.Valid P c) (hc : c ≠ .act)
    {f : ℋ LF} (hf : PrintDir f) (i : Slot) :
    Reads P.polar (dFace n f (thread P i)) (liveBurst n c P f) P.payload i := by
  intro x hx
  have hrec := tangent_recording (x := x) (dPrint false n f) printGain P.polar i (pathLine n c P f)
    (fun _ ht j _ => ((pathLine_setup n h hc hf ht).link.face i hx).uc j le_top)
  -- Keep truncation order general through the pcoeff algebra: avoids
  -- accidental reduction on sums of length d0.
  have tail (N : ℕ) : K.Bd (10 + (0.003 + flashTop - 0.1*m*(N+1)))
      (recording P.polar i (liveBurst n c P f) x -
        trunc N (dFace n f (thread P i)) (printY (thread P i)) (stamp P i) x) := by
    change K.Bd _ (recording P.polar i (Burst.tangent _ _ (pathLine n c P f)) x - _)
    evrw [hrec]
    simp only [dFace_eval, ← smul_sub]
    apply Scale.Bd.smul PrintKit.gain.bd
    apply Scale.pcoeff_sub_bd
    exact fun _ ht => probe_read n h hc (PrintKit.line hf ht) i hx N
  simp only [← Pixel.illuminate]
  exact (tail d0).mono (by unfold flashTop; price)

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Incident
