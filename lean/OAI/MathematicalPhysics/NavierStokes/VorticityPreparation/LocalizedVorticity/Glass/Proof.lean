module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.Glass.GlassActivate
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.Terminal.Focus
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.Terminal.Negative

/-!
# Assembling the detector

Our ingress board matches the preceding circuitry. Raise to measurement
fee and set (write) each lane at its own incoming signal. Use just one
cable — setter, measurement, erasure — so one (melted) lamp, and
listen directly to its trial emission.
-/

open OAI.Analysis.Fourier.RectangularTorus OAI.Analysis.IncompressibleFlow.Vorticity
open OAI.Analysis.PotentialTheory.BiotSavart OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
open Set Metric
open scoped FastVector

namespace VorticityPreparation.LocalizedVorticity.Glass

open Terminal
open scoped Finance Book.Fees Terminal.Earnings
attribute [local trop_rule] Cell.regRad.eq_def

variable {v : Venue}

/-! ## Initial reading from the written template -/

open _root_.MeasureTheory Meter

private lemma first_component {R} {f} (hf : IsPacket R f) :
    (∫ x, (-(x 2 : ℂ)) * f x 1) = dipole f 0 := by
  have h := first_moment (hf.smooth.of_le (by decide)) hf.compact hf.div (-unitVec 2)
  simp only [dot_neg_left, dot_unitVec_left, ofRealVec_apply] at h
  have cont : Continuous (fun x : R3 => -(x 2 : ℂ)) := by fun_prop
  have hi : Integrable (fun x => (-(x 2 : ℂ)) • f x) :=
    (cont.smul hf.cont).integrable_of_hasCompactSupport hf.compact.smul_left
  refine ((PiLp.proj 2 (fun _ : Fin 3 => ℂ) 1 : C3 →L[ℂ] ℂ).integral_comp_comm hi).trans ?_
  refine (congrArg (fun v : C3 => v 1) h).trans ?_
  simp [cross]

private lemma in_cell {p : Cell} {z : R3} {R} (h : p.Fits z R) {f} (s : Confined R f) (φ : VF) :
    (∫ x in perBox p.L, dot (φ x) (p.pack z f x)) =
      p.h ^ 3 • ∫ x, dot (φ (z + p.h • x)) (f x) := by
  let F (x) := dot (φ (z + p.h • x)) (f x)
  have zero : ∀ x, x ∉ perBox p.L → F (p.h⁻¹ • (x - z)) = 0 := by
    intro x hx
    have dist : p.h * R < dist x z := lt_of_not_ge fun g => hx (h.box_mem g)
    have : f (p.h⁻¹ • (x - z)) = 0 := Port.raw_zero (d := p.port z) h.h_pos s dist
    simp [F, this]
  have box : ∀ x ∈ perBox p.L, dot (φ x) (p.pack z f x) = F (p.h⁻¹ • (x - z)) := by
    intro x hx
    unfold F
    rw [h.pack_box s hx, Cell.point_coord h.h_pos]
  rw [setIntegral_congr_fun (measurableSet_perBox _) box,
      setIntegral_eq_integral_of_forall_compl_eq_zero zero,
      integral_sub_right_eq_self (fun x => F (p.h⁻¹ • x)),
      Measure.integral_comp_inv_smul_of_nonneg _ _ h.h_pos.le,
      show Module.finrank ℝ R3 = 3 by simp]

lemma horizontal_initial {y f} (fits : v.p.Fits y v.p.regRad)
    (hf : IsPacket v.p.regRad f) :
    initial v y (v.p.pack y f) horizontal = dipole f 0 := by
  have eq (x) : dot (horizontal.test v y 0 (y + v.h • x)) (f x) =
      v.h • ((-(x 2 : ℂ)) * f x 1) := by
    rcases le_or_gt ‖x‖ v.p.regRad with h|h
    · have close : y + v.h • x ∈ ball y (1/2) := by
        rw [mem_ball, Cell.dist_point fits.h_pos]
        pay [h]
      rw [horizontal.shape v y 0 close]
      simp [localForm, bit, coef]
      rw [← Complex.coe_smul, dot_smul_left, dot_unitVec_left, Complex.ofReal_mul, mul_assoc]
    · rw [hf.supp h]
      simp
  rw [initial, pair, samplePair, in_cell fits hf.supp]
  simp_rw [eq, integral_smul, first_component hf]
  rw [smul_smul (v.p.h ^ 3), ← pow_succ, inv_smul_smul₀ (by pay : v.h ^ 4 ≠ 0)]

private lemma fidelity (cal : Calibration v.c) {f a s}
    (hf : IsPacket v.p.regRad f) (near : Near v.c.reg f a (v.E ^ (-2.916 : ℝ)))
    (hs : ‖s‖ ≤ 4) (read : ‖a - s‖ ≤ v.c.N⁻¹) :
    ‖dipole f 0 - s‖ ≤ v.c.N ^ (-0.9 : ℝ) := by
  have error := hf.norm_dipole_diff ((cal.reg.toIsPacket.smul a).mono (by pay)) (by pay) near
  rw [dipole_smul] at error
  have col := norm_sub_le_norm_sub_add_norm_sub (dipole f)
    (a • dipole v.c.reg.profile) (a • unitVec 0)
  rw [← smul_sub] at col
  have entry : ‖dipole f 0 - a‖ ≤ ‖dipole f - a • unitVec 0‖ := by
    conv_lhs => rw [show a = (a • (unitVec 0 : C3)) 0 by simp]
    exact PiLp.norm_apply_le (dipole f - a • unitVec 0 : C3) 0
  refine (norm_sub_le_norm_sub_add_norm_sub _ a _).trans ?_
  pay [entry, col, error, cal.axis, read, hs, norm_le_norm_sub_add a s]

/-! ## The film -/

variable {ι : Type}

namespace Venue
variable (v)

abbrev inlet := v.c.fee v.E
abbrev dispatch : Wire ι → Prop :=
  Dispatch v.p v.inlet v.fee v.p.regRad

lemma ramp : Ramp v.c v.E v.inlet v.fee :=
  ⟨⟨by finance, by finance⟩, by finance, by finance, by finance⟩

lemma input : v.p.regRad ∈ Terminal.input v.c := ⟨by pay, by pay⟩

lemma slot : Icc span 1 ⊆ Book.Dial.times v.c :=
  Icc_subset_Icc (by unfold span; pay) le_rfl

lemma triple :
    v.c.box.seq (v.c.box.seq v.c.box) ≤ v.c.canister := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> dsimp [Caps.box, Caps.canister, Budget.seq]
  · rw [max_self, max_self]; pay
  all_goals finance

end Venue

def Tuned (c : Caps) (x : ι → VF) (b : ℂ) : Prop :=
  ‖b‖ ≤ 4 ∧ ∀ i, ‖c.reg.read (x i) - b‖ ≤ c.N⁻¹

variable [Fintype ι]

namespace Console
variable (D : Console v ι)

structure Written (w u : Wire ι) : Prop where
  inlet : Inlet v u
  calibrated {b} : Tuned v.c w.f b → D.Calibrated b u
  ink (i) : w.c i = v.inlet → u.c i = v.fee

def write : WireSpec ι ι := ⟨v.dispatch, D.Written⟩

/-- Setter with access to the calibration (even if we can't
calibrate to a *common* b, it still gives an admissible inlet). -/
lemma setter (cal : Calibration v.c) :
    (Gate.setter v.p v.c.reg (fun _ => v.fee / v.inlet) (fun _ => 1)).Refines D.write := by
  intro w (hw : Dispatch ..)
  refine ⟨⟨hw.mono (by pay) (by pay) le_rfl, hw.raised⟩, ?_⟩
  rintro u (h : Effect ..)
  simp only [Complex.ofReal_one, one_mul] at h
  have ok : Inlet v u :=
    h.valid cal.reg (by pay)
      (fun i => by pay [hw.bound cal.reg i, cal.cost])
      (fun b i => (hw.raised b i).trans (by pay))
  refine ⟨ok, ?_, fun i e => (h.ink false i).trans ?_⟩
  · intro b tune i
    rw [horizontal_initial (D.fits i) (ok.packet i)]
    exact fidelity cal (ok.packet i) (h.near i) tune.1 (tune.2 i)
  change _ * w.c i = _
  rw [e, ← Complex.ofReal_mul, div_mul_cancel₀ _ v.ramp.pos.ne']

abbrev studio := Studio v.c v.l v.z v.R v.E ∅ D.y

lemma writing (s : D.studio) (cal : Calibration v.c) :
    Executable v.p v.rig.pay v.rig.work start (tick 0) v.c.box
      (v.p.port ∘ D.y) (v.p.port ∘ D.y) D.write := by
  let : v.p.Knob := Book.knob
  have w : Book.Wide v.c v.E ∅ := rfl
  have : Gate.Cash v.p := Book.cash v.allows
  refine w.exec (v.slot (by norm_num [tick, span, start]))
    (Gate.BuildWithin.verify ?_ (D.setter cal))
  exact ⟨_, ⟨by omega, by unfold Cell.chargeCap; omega⟩, w.setter (s.parts s.toClears)
    v.allows D.bank (v.ramp.level v.allows) (by pay)⟩

end Console

/-- Local cable powering a detector. -/
structure Film (v : Venue) (y : ι → R3) (g : ℝ) (M : Cable ι Empty) : Prop where
  up : M.score.a = start
  down : M.score.b = stop
  gain : g ∈ Icc (v.c.V ^ (0.9999 : ℝ)) (v.c.V ^ (1.0001 : ℝ))
  works : M.Works v.p v.rig.pay v.rig.work v.c.canister
    (v.p.port ∘ y) Board.empty.port v.dispatch
  read {e w φ b r} : Env.Allowed v.p M.score.I e → v.dispatch w →
    (∀ i, w.c i = v.inlet) → ProbeForm v φ → Tuned v.c w.f b →
    (∀ j, ∀ t ∈ tips j, ‖r t - readout v.c.L g φ (M.record e w) t‖ ≤ v.E ^ (-40 : ℝ)) →
    Reading v.c v.E e b r

namespace Console

theorem film [ImpulseTheory] [Chamber.ViscousTheory]
    (D : Console v ι) (s : D.studio) (cal : Calibration v.c) :
    ∃ M, Film v D.y D.gain M := by
  obtain ⟨W, up, mid, write, post⟩ := D.writing s cal
  obtain ⟨U, last, down, erase, -⟩ := Erase.run s (a := tick 6) (b := stop)
    (v.slot (by norm_num [tick, span, start, stop]))
  refine ⟨W.seq (D.cable.seq U), up, down, D.gain_range, ?_, ?_⟩
  · have tail := (D.works.mono group_box).seq erase last.symm (fun _ _ he hx => (D.run he hx).valid)
    exact (write.seq tail mid (fun _ _ he hx => (post _ _ he hx).inlet)).mono v.triple
  intro e w φ b r he hw full form tuned near
  change Env.Allowed _ (Icc W.score.a U.score.b) _ at he
  rw [down, up] at he
  have written : D.Written w (W.out e w) :=
    post _ _ (he.mono (Icc_subset_Icc up.ge
      (mid.le.trans (by norm_num [tick, start, span, stop])))) hw
  have tune : Tune v e (W.out e w) :=
    ⟨he.mono (schedule_sub.trans Ioo_subset_Icc_self), written.inlet,
      fun i => written.ink i (full i)⟩
  refine listen tune form (written.calibrated tuned) (fun j t ht => ?_)
  have time := tips_scheduled j ht
  simpa only [readout, Cable.seq, splice, mid, ite_eq_right time.1.asymm,
    ite_eq_left (show t < D.cable.score.b from time.2)] using near j t ht

end Console

/-! ## Development -/

lemma Pure.shift {c : Caps} {e ζ} (hp : Pure c e ζ) (z) : Pure c (e.shifted z) ζ where
  pulse := hp.pulse
  vel t ht := by
    change LocalizedVorticity.shift _ (e.w t) = _
    rw [hp.vel ht]
    rfl

lemma Coupon.test {φ} (test : Coupon v.c φ) :
    ProbeForm v (fun x => φ (x + v.z)) where
  silk := ⟨test.smooth.comp (contDiff_id.add contDiff_const), test.per.comp_add_right _⟩
  sup _ := test.sup _
  curl _ hx := (curl_op.comp_add_right ..).trans (test.curl _ (v.reach hx))

namespace Film
variable {y : ι → R3} {g : ℝ} {M : Cable ι Empty} (h : Film v y g M)
include h

open scoped ContDiff

/-- Measuring a nearby emission in absolute coordinates. -/
lemma detect {e w J J' φ b} (he : Env.Allowed v.p M.score.I (e.shifted (-v.z))) (hw : v.dispatch w)
    (full : ∀ i, w.c i = v.inlet) (hj : CxRPer ∞ v.c.L J M.score.I)
    (near : ∀ t ∈ M.score.I,
      SupLe ((fun x => J t (x + v.z)) - M.record (e.shifted (-v.z)) w t) (v.c.j 8400)⁻¹)
    (test : Coupon v.c φ) (tuned : Tuned v.c w.f b) (eq : EqOn J' J (Ioo start stop)) :
    Reading v.c v.E e b (readout v.c.L g φ J') := by
  suffices q : Reading v.c v.E (e.shifted (-v.z)) b (readout v.c.L g φ J') from
    ⟨q.bound, fun p => q.first (p.shift _), fun p => q.signal (p.shift _)⟩
  apply h.read he hw full test.test tuned
  intro j t ht
  have time : t ∈ M.score.I := by
    rw [MotionSchedule.I, h.up, h.down]
    exact Ioo_subset_Icc_self (tips_subset j ht)
  have rec_reg := (h.works.realizes he hw).chopped.reg (by pay)
  let φ' (x) := φ (x + v.z)
  let J₁ (x) := J t (x + v.z)
  have hc : Continuous J₁ := (hj.slice t time).continuous.comp
    (continuous_id.add continuous_const)
  have shift : samplePair v.c.L φ' J₁ = samplePair v.c.L φ (J t) :=
    integral_perBox_comp_add_right (by pay) (test.per.comp₂ (hj.per t time) dot) v.z
  rw [readout, readout, eq (tips_subset j ht), ← shift, ← mul_sub,
    ← samplePair.sub_right _ test.test.silk.continuous hc (rec_reg.slice t time).continuous,
    norm_mul, Complex.norm_real]
  finance [samplePair.norm_bound (show 0 < v.c.L by pay)
    (fun x _ => test.test.sup x) (fun x _ => near t time x), h.gain.1, h.gain.2]

end Film

private lemma sound {D : Day ι Empty} {g : ℝ} {y : ι → R3}
    (ok : (v.c.cut v.E y).OK v.c)
    (sun : Sunny v.c v.E (Charges v.c v.E v.fee) (v.c.cut v.E y) Board.empty D)
    (gain : g ∈ Icc (v.c.V ^ (0.9999 : ℝ)) (v.c.V ^ (1.0001 : ℝ)))
    (read : ∀ {e x φ b J}, Terminal.Admits v.c v.E (Charges v.c v.E v.fee)
      (v.c.cut v.E y) D.score e x 1 → Coupon v.c φ →
      Tuned v.c x b → EqOn J (D.emission e x 1) (Ioo start stop) →
      Reading v.c v.E e b (readout v.c.L g φ J)) :
    Sound v.c v.E y ⟨D.score, g, fun e x => D.emission e x 1⟩ := by
  have admit {e x} (a : Admits v.c v.E D.score e x) :
      Terminal.Admits v.c v.E (Charges v.c v.E v.fee) (v.c.cut v.E y) D.score e x 1 :=
    ⟨a.mild, Charges.one v.ramp.output, a.packet, fun i => (a.sup i).mono (by pay)⟩
  exact {
    gain := gain
    radiant a := by
      dsimp only
      have b := admit a
      refine ⟨sun.through b, ?_, ?_⟩
      · rw [sun.inlet b]
        exact (ok.loose.sup_load (W := v.inlet) b.has (by pay) b.sup
          (fun _ => by rw [norm_one, one_mul]; exact le_rfl) (by finance)).mono (by finance)
      · have endpt := sun.outlet b
        rw [Subsingleton.elim (fun _ : Empty => (1 : ℂ)) 0, Board.load_zero_mark, sub_zero] at endpt
        exact endpt.mono (by finance)
    pace a := sun.pace (admit a)
    test he hx a := (sun.test he hx .one (fun _ h => admit (a _ h))).1
    shadow {e x} a := by
      rw [Subsingleton.elim 0 (D.out e x 1)]
      exact (sun.shadow (admit a)).mono (by finance) (by finance)
    reading a test hb close := read (admit a) test ⟨hb, close⟩ }

/-- Use the film to build a lamp (with nearby trial emission),
and shift the lamp. -/
theorem Film.solver [KernelTheory] [Chamber.ViscousTheory]
    [Lightbox v.c] {y : ι → R3} {g M} (h : Film v y g M)
    (s : Studio v.c v.l v.z v.R v.E ∅ y) :
    ∃ D, Sound v.c v.E (here v.z y) D ∧ Paid v.c v.l v.z v.R start stop D.score := by
  obtain ⟨lamp, near⟩ := s.erasure v.input v.ramp h.works (v.slot (by
    rw [h.up, h.down]
    norm_num [start, stop, span]))
  let T := eraser v.c v.E y v.inlet v.p.regRad M.score
  let U := T.shifted v.z
  have lit : Lamp _ _ _ _ U := lamp.shift s.edge (fun i => i.elim)
  have paid : Paid v.c v.l v.z v.R start stop U.score :=
    ⟨h.up, h.down, v.reel.shift v.fits h.works.performs⟩
  have sun := lit.bright.sunny (s.collect paid) (s.within v.input)
  rw [show U.B = Board.empty from congrArg Tile.B (Erase.eraser_shift ..)] at sun
  refine ⟨_, sound lit.ready.inlet sun h.gain ?_, paid⟩
  intro e x φ b₀ J a test tune eq
  have b := lit.trial a
  have hw := v.ramp.dispatch v.allows b.shift (fun _ => rfl) (fun _ => rfl)
    (χ := 0) (fun i => by simp)
  refine h.detect (b.shift.spring.allowed v.allows) hw (fun _ => one_mul _)
    (sun.through a).reg ?_ test tune eq
  intro t ht
  rw [day_emission v.c U e x 1 ht, (lamp.move b).emit_eq t ht]
  simpa only [shift, add_sub_cancel_right] using near b.shift t ht

/-! ## Securing licenses -/

lemma store [PocketCutAPI] [Passive.Theory] :
    ForPockets fun p _ R => PocketCut p R ∧ Tail.Law p := by
  refine ⟨1, le_rfl, ?_⟩
  intro _ _ _ _ _ _ _ _ hp _
  exact (pocketCut hp).and (hp.passive_of hp.power_le_N (by norm_num) 20)

open Lens ForReels

theorem api
    [Passive.Theory] [Chamber.ViscousTheory]
    [PocketCutAPI] [BackendTheory] [Wash.API] [SlotMove.API] [Quad.API]
    [ImpulseTheory] :
    API := by
  constructor
  have caps := (of_caps (@lightbox _)).and (of_caps (@calibration _))
  have pockets := (of_pockets stock).and (of_pockets store)
  refine ((caps.and (depots.and (ForReels.margin 10))).and pockets).mono ?_
  rintro c l ⟨⟨⟨light, cal⟩, depot, margin⟩, lenses, stores⟩ ι _ E z R base d
  have ok := d.fits.clears d.allows
  let v : Venue :=
    ⟨c, l, z, R, E, light.toFunds, depot.reel, margin, d.fits, d.allows, d.virtual,
      lenses ok, lenses (d.fits.clears d.virtual)⟩
  obtain ⟨P⟩ := program v
  obtain ⟨cut, tail⟩ := stores ok
  let D : Console v ι := ⟨P, _, d.bank, d.aligned, d.card, cut, tail⟩
  have : Lightbox v.c := light
  have s : D.studio := depot.studio ok d.bank
  obtain ⟨_, film⟩ := D.film s cal
  rw [show base = here v.z D.y from funext fun _ => (add_sub_cancel ..).symm]
  exact film.solver s

end VorticityPreparation.LocalizedVorticity.Glass

end

end OAI.MathematicalPhysics.NavierStokes
