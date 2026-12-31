module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LayerGeneration.Purify.Weave.Playback
import OAI.Analysis.NormEstimates.Triangle


open OAI.Analysis.Calculus.JetBounds OAI.Analysis.NormEstimates OAI.Analysis.VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace VorticityPreparation.LayerGeneration.Purify.Weave

open Set Metric VortexLayer
open scoped FastNormed FastVector ContDiff ComplexConjugate

variable {p : TierBudgets}

/-!
## Frequency filters on played waves; zero sorter and high receiver
-/

open Beat

/-- Two-directional wave. -/
def chord (k l : ℝ) (x : R3) := cis (k * x 0 + l * x 1)

def tune (k l : ℝ) (F : Field) : Field := fun x => chord k l x • F x

lemma chord_freq (k l k' l' x) :
    chord k l x * chord k' l' x = chord (k + k') (l + l') x := by
  unfold chord
  rw [← cis_add, add_mul, add_mul, add_add_add_comm]

lemma chord_add (k l x y) : chord k l (x + y) = chord k l x * chord k l y := by
  unfold chord
  change cis (k * (x 0 + y 0) + l * (x 1 + y 1)) = _
  rw [← cis_add, mul_add, mul_add, add_add_add_comm]

lemma chord_zero (k x) : chord k 0 x = wave k x := by simp [chord, wave_as]

lemma chord_slant (k b x) : chord k (k * face b) x = slant k b x := by
  rw [chord, slant, mul_add, mul_assoc]

@[simp] lemma chord_norm (k l x) : ‖chord k l x‖ = 1 := norm_cis _

lemma tune_cont (k l) {F} (h : Continuous F) : Continuous (tune k l F) := by
  unfold tune chord; fun_prop

lemma pin_add [LPBase p] (k) {F G} (h : Continuous F) (g : Continuous G) :
    Amp.pin p k (F + G) = Amp.pin p k F + Amp.pin p k G := by
  have e : p.px k (F + G) = p.px k F + p.px k G := funext (p.band_add _ _ h g)
  unfold Amp.pin
  rw [e]
  exact funext (p.band_add _ _ (p.continuous_band _ _ h) (p.continuous_band _ _ g))

abbrev Clear (p : TierBudgets) (F : Field) := Cloth (envelopeRad p) F (p.tierBudget 299999)

section
variable {F} (h : Clear p F)
include h

lemma plot (k l i d) (hd : ∀ t, chord k l (t • unitVec i) = LP.wave d t) (x j) :
    JetBoundOn j 2 (p.κ ^ (-0.986 : ℝ))
      (fun t => LP.wave (-d) t • tune k l F (x + t • unitVec i))
      (Icc (-1) 1) (p.tierBudget 299999) := by
  let L : ℝ →L[ℝ] R3 := ContinuousLinearMap.toSpanSingleton ℝ (unitVec i)
  have he t : LP.wave (-d) t • tune k l F (x + t • unitVec i) =
      chord k l x • F (x + L t) := by
    rw [tune, ← mul_smul, chord_add, hd, mul_comm (chord ..), ← mul_assoc,
      LP.wave_neg_mul, one_mul]; rfl
  rw [funext he]; intro t _
  have hl : ‖L‖ ≤ 1 := by simp [L]
  exact (((h.pull x L (by payfund [hl])) j t).const_smul _).weaken
    (by rw [chord_norm, one_mul])

variable [LPGood p]

lemma tune_px (k l x) :
    ‖p.px k (tune k l F) x - tune k l F x‖ ≤ p.V ^ (-10 : ℝ) := by
  apply (p.test_band 0 k k (plot h k l 0 k ?_ x)).1
  · rw [sub_self, abs_zero]; payfund []
  intro t; simp [chord]; rfl

lemma tune_both (k l x) :
    ‖Amp.pin p k (tune k l F) x - p.py (tune k l F) x‖ ≤ p.hard * p.V ^ (-10 : ℝ) :=
  have hc := tune_cont k l h.cont
  p.norm_band_sub_le 1 0 (p.continuous_band 0 k hc) hc (fun y _ => tune_px h k l y)

lemma tune_pin (k x) :
    ‖Amp.pin p k (tune k 0 F) x - tune k 0 F x‖ ≤ p.V ^ (-9 : ℝ) := by
  have hd t : chord k 0 (t • unitVec 1) = LP.wave 0 t := by simp [chord]
  exact err_chain (tune_both h k 0 x)
    ((p.test_band 1 0 0 (plot h k 0 1 0 hd x)).1 (by payfund [])) (by payfund [])

lemma tune_kill (k) {l} (hl : p.κ ^ (0.991 : ℝ) ≤ |l|) (x) :
    ‖Amp.pin p k (tune k l F) x‖ ≤ p.V ^ (-9 : ℝ) := by
  have hd t : chord k l (t • unitVec 1) = LP.wave l t := by simp [chord]; rfl
  exact norm_chain (tune_both h k l x)
    ((p.test_band 1 0 l (plot h k l 1 l hd x)).2 (by rwa [sub_zero])) (by payfund [])

end

namespace Job
variable (w : Job p)

lemma script_narrow [LPGood p] {f} (hf : w.Request f) {k} (hk : k ∈ w.Λ)
    {b : Beat} (hb : b.OK p) {l'} (eq : l' = carrier p b.j k) :
    Amp.Narrow p l' (w.script f k b) := by
  subst l'
  let l := carrier p b.j k
  let F := fun x => coeff l • w.raw b.j (w.part f k b) x
  have hc : Clear p F :=
    ((Cloth.const _).smul ((w.fits hf hk hb).raw_cloth _)).relax
      (by payfund [coeff_bound ((w.scaleKey hk).snapped hb.le)])
  have eq : w.script f k b = tune l 0 F := by
    funext x; unfold F
    rw [script, play_raw, tune, chord_zero, ← mul_smul, mul_comm (wave ..)]
  rw [eq]
  exact fun x => (tune_px hc l 0 x).trans (by payfund [])

lemma play_low_tilt (j) {G : Duo} (ht : ∀ c, Transverse (G c)) :
    w.a.relabel (.tilt (oddFlag j)) false (w.play j 0 1 G) = w.play (j + 1) 0 1 G := by
  rw [play, relabel_add, play, frame_step, frame_step]
  exact congrArg₂ _ (tilt_low w.a (frame j false) (ht false))
    (tilt_low w.a (frame j true) (ht true))

lemma sort_zero {f} (hf : w.Request f) {j} (hj : j < p.rounds) :
    Amp.zeroLead w.a (oddFlag j) (w.script f 0 (atBeat j p.modules)) =
      w.script f 0 (atBeat (j + 1) 0) := by
  have hb : (atBeat j p.modules).OK p := ⟨hj.le, le_rfl⟩
  have h := w.fits hf w.list.zero hb
  have h₁ := h.washed j 0 (by norm_num)
  have h₂ := h₁.heated j (by norm_num)
  have ht := fun c => h.finish_transverse j 0 c (w.part_transverse hf hb c)
  simp only [Amp.zeroLead, script, Beat.j, carrier_zero, coeff_zero]
  rw [h.play_wash, h₁.play_mask, h₁.play_heat,
    w.play_low_tilt j ht, h₂.play_heat]
  congr 1
  exact funext (w.sort_low f j)

/-- Receiver envelope in actual coordinates. -/
def listener (f : Target) (k : ℝ) (j : ℕ) (c : Bool) :=
  w.heard f k j c ∘ unwind w.a (oddFlag (j + 1))

def report (f : Target) (k : ℝ) (j : ℕ) (c : Bool) (x : R3) :=
  slant (carrier p j k) (frame j c).sign x • w.listener f k j c x

def duoReport (f : Target) (k : ℝ) (j : ℕ) :=
  w.report f k j false + w.report f k j true

lemma hear_duo (G : Duo) (j l c x) :
    (hear p (frame j c) l).run (G c) x =
      bend (frame j c) (duoHeat p j (duoCurl j l (duoWash p j l G)) c x) := by
  have comp (U T : Gear) (F) : (U.comp T).run F = U.run (T.run F) := rfl
  rw [hear, comp, comp, comp, duoHeat, duoCurl, duoWash]
  rfl

variable {f} (hf : w.Request f) {k} (hk : k ∈ w.Λ) {j} (hj : j < p.rounds)
include hf hk hj

lemma receiver_exact :
    Amp.recv w.a (oddFlag j) (w.script f k (atBeat j p.modules)) =
      w.duoReport f k j := by
  let G := duoHeat p j (duoCurl j (carrier p j k)
    (duoWash p j (carrier p j k) (w.part f k (atBeat j p.modules))))
  have hb : (atBeat j p.modules).OK p := ⟨hj.le, le_rfl⟩
  have hl := (w.scaleKey hk).snapped hj.le
  have h := w.fits hf hk hb
  have h₁ := h.washed j (carrier p j k) (by norm_num)
  have h₂ := h₁.curled j hl (by norm_num)
  have h₃ := h₂.heated j (by norm_num)
  have ht c :
      w.a.relabel (.tilt (oddFlag j)) true (note w.a (frame j c) (carrier p j k) 1 (G c)) =
        w.report f k j c := by
    funext x
    rw [report, listener, odd_step, Function.comp_apply, heard, hear_duo]
    exact tilt_high w.a (frame j c) (h₃.seat c) hl x
  rw [Amp.recv, script, Beat.j, h.play_wash,
    h₁.play_curl, h₂.play_mask, h₂.play_heat, play, relabel_add]
  exact congrArg₂ _ (ht false) (ht true)

variable (hne : k ≠ 0)
include hne

lemma activated_fits :
    w.Fits k 3 (w.activated f k j) 1e20 :=
  ⟨by norm_num, by norm_num, w.activated_info hk hne hj hf⟩

/-- Physical doubled impulse before final heat. -/
def call (f : Target) (k : ℝ) (j : ℕ) :=
  w.play (j + 1) (carrier p (j + 1) k) (coeff (carrier p (j + 1) k)) (w.activated f k j)

lemma call_cont : Continuous (w.call f k j) :=
  have g := (w.scaleKey hk).snapped hj
  ((w.activated_fits hf hk hj hne).play_cloth _ g (coeff_bound g)).cont

lemma call_after (x) :
    ‖p.heatY (w.call f k j) x - w.script f k (atBeat (j + 1) 0) x‖ ≤
      2 * p.V ^ (-0.10 : ℝ) := by
  rw [script, Beat.j, call, (w.activated_fits hf hk hj hne).play_heat]
  exact w.play_close _ _ (coeff_bound ((w.scaleKey hk).snapped hj))
    (w.sort_high hk hne hj hf) x

end Job

/-!
## Diagonal communication and doubling
-/

/-- The orientation of seat c. Involutive, so also the seat of orientation c. -/
abbrev facing (j : ℕ) (c : Bool) := (frame j c).sign

lemma facing_twice (j c) : facing j (facing j c) = c := by
  simp [facing, frame, Frame.sign]

lemma facing_not (j c) : facing j (!c) = !(facing j c) := by
  simp [facing, frame, Frame.sign]

lemma plus_other {M : Type*} [AddCommMonoid M] (F : Bool → M) (c) :
    F c + F (!c) = F false + F true := by
  cases c
  · rfl
  exact add_comm ..

lemma slant_mul (l o b x) :
    slant l o x * slant l b x = chord (2 * l) (l * face o + l * face b) x := by
  rw [← chord_slant, ← chord_slant, chord_freq, two_mul]

open Real

lemma q_diag (j c) :
    (√2 : ℝ) • ofRealVec ℂ (qaxis (facing j c)) = diagonal (frame j (!c)) := by
  rw [← map_smul, qaxis, smul_smul, mul_inv_cancel₀ (by positivity), one_smul, diagonal]
  rw [← facing, facing_not, face_not]
  ext i; fin_cases i <;> simp

namespace Job
variable (w : Job p)

/-- The slowly varying part sent from one seat (in reference coordinates,
it is `sent` times the window). -/
def pilotSignal (k : ℝ) (j : ℕ) (c : Bool) (x : R3) :=
  w.window j (unwind w.a (oddFlag (j + 1)) x) • sent w.a k j c

/-- Its pressure normalization, indexed by *orientation*. -/
def emitter (k : ℝ) (j : ℕ) (o : Bool) (x : R3) :=
  (√2 : ℝ) • (coeff (carrier p (j + 1) k) * w.pilotSignal k j (facing j o) x)

def broadcast (k : ℝ) (j : ℕ) (c : Bool) :=
  Amp.broadcast (carrier p j k) (facing j c) (w.emitter k j (facing j c))

lemma broadcast_eq (k j c x) :
    w.broadcast k j c x =
      (√2 : ℝ) • (coeff (carrier p (j + 1) k) *
        slant (carrier p j k) (facing j c) x * w.pilotSignal k j c x) := by
  rw [broadcast, Amp.broadcast, emitter, facing_twice, mul_smul_comm, ← mul_assoc,
    mul_comm (Complex.exp ..)]
  rfl

lemma broadcast_vec (k j c x) :
    w.broadcast k j c x • ofRealVec ℂ (qaxis (facing j c)) =
      (coeff (carrier p (j + 1) k) * slant (carrier p j k) (facing j c) x *
        w.pilotSignal k j c x) • diagonal (frame j (!c)) := by
  rw [broadcast_eq, ← q_diag, smul_assoc, smul_comm (√2 : ℝ)]

/-- Collision of sender c with receiver i: reference envelope.
When i is opposite c this is the desired activated envelope. When i=c
the phase is a stop-frequency. -/
def mix (f : Target) (k : ℝ) (j : ℕ) (c i : Bool) (x : R3) :=
  w.window j x • w.respond k j (!c) (w.heard f k j i x)

def modulator (f : Target) (k : ℝ) (j : ℕ) (c i : Bool) (x : R3) :=
  coeff (carrier p (j + 1) k) • w.mix f k j c i (unwind w.a (oddFlag (j + 1)) x)

def collision (f : Target) (k : ℝ) (j : ℕ) (c i : Bool) (x : R3) :=
  cross (w.broadcast k j c x • ofRealVec ℂ (qaxis (facing j c))) (w.report f k j i x)

lemma collision_tune (f k j c i) :
    w.collision f k j c i =
      tune (carrier p (j + 1) k)
        (carrier p j k * face (facing j c) + carrier p j k * face (facing j i))
        (w.modulator f k j c i) := by
  funext x
  rw [collision, broadcast_vec, report, cross_smul_left, cross_smul_right,
    tune, modulator, mix, respond, kick_apply, Bool.not_not, pilotSignal,
    carrier_step, ← slant_mul]
  rw [mul_right_comm (coeff _), ← mul_smul, mul_assoc _ (slant ..),
    mul_comm _ (slant .. * _), mul_smul, mul_smul (coeff ..), smul_assoc]
  rfl

lemma collision_cross (f k j c) :
    w.collision f k j c (!c) =
      tune (carrier p (j + 1) k) 0 (w.modulator f k j c (!c)) := by
  rw [collision_tune, facing_not, face_not, mul_neg, add_neg_cancel]

lemma collision_note (f k j c) :
    w.collision f k j c (!c) =
      note w.a (frame (j + 1) (!c)) (carrier p (j + 1) k) (coeff (carrier p (j + 1) k))
        (w.activated f k j (!c)) := by
  funext x
  rw [collision_cross, tune, chord_zero, modulator, note, ← mul_smul, mul_comm]
  rfl

lemma collision_call (f k j) :
    w.collision f k j false (!false) + w.collision f k j true (!true) = w.call f k j := by
  simp only [collision_note]
  simp only [Bool.not_false, Bool.not_true, call, play]
  exact add_comm ..

def catcher (f : Target) (k : ℝ) (j : ℕ) (o : Bool) :=
  Amp.received p (carrier p j k) o (w.emitter k j o) (w.duoReport f k j)

variable {f} (hf : w.Request f) {k} (hk : k ∈ w.Λ) {j} (hj : j < p.rounds) (hne : k ≠ 0)
include hf hk hj hne

lemma mix_fits (c) : w.Fits k 3 (w.mix f k j c) 1e20 :=
  ⟨by norm_num, by norm_num, fun i =>
    (((w.heard_info hk hne hj hf i).post (w.respond k j (!c))).factor
      (w.window_rad hj (by payfund []) (by payfund []))).relax
        (by pay [w.response_bound hk hj (!c)])⟩

lemma mod_clear (c i) : Clear p (w.modulator f k j c i) :=
  ((Cloth.const (coeff (carrier p (j + 1) k))).smul
    ((w.mix_fits hf hk hj hne c).unwound (j + 1) i)).relax
    (by
      have h : Snapped p (carrier p (j + 1) k) := (w.scaleKey hk).snapped hj
      payfund [coeff_bound h])

lemma collision_cont (c i) : Continuous (w.collision f k j c i) := by
  rw [collision_tune]
  exact tune_cont _ _ (w.mod_clear hf hk hj hne c i).cont

variable [LPGood p]

lemma collision_diagonal (c x) :
    ‖Amp.pin p (carrier p (j + 1) k) (w.collision f k j c c) x‖ ≤ p.V ^ (-9 : ℝ) := by
  rw [collision_tune, ← two_mul]
  apply tune_kill (w.mod_clear hf hk hj hne _ _)
  rw [abs_mul, abs_mul, face_abs]
  have g := w.scaleKey hk
  payfund [(g.snapped hj.le).lo (mt g.zero.mp hne)]

lemma collision_aligned (c x) :
    ‖Amp.pin p (carrier p (j + 1) k) (w.collision f k j c (!c)) x -
      w.collision f k j c (!c) x‖ ≤ p.V ^ (-9 : ℝ) := by
  rw [collision_cross]
  exact tune_pin (w.mod_clear hf hk hj hne c (!c)) _ _

lemma catcher_facing (c) :
    w.catcher f k j (facing j c) =
      Amp.pin p (carrier p (j + 1) k) (w.collision f k j c c) +
      Amp.pin p (carrier p (j + 1) k) (w.collision f k j c (!c)) := by
  have hc := w.collision_cont hf hk hj hne c
  rw [← pin_add _ (hc c) (hc (!c)), carrier_step, catcher, Amp.received,
    duoReport, ← plus_other _ c]
  congr 1
  funext x
  rw [Pi.add_apply, Pi.add_apply, cross_add_right]
  rfl

lemma catcher_cont (o) : Continuous (w.catcher f k j o) := by
  have hc := w.collision_cont hf hk hj hne
  rw [← facing_twice j o, w.catcher_facing hf hk hj hne]
  apply Continuous.add <;>
    exact p.continuous_band _ _ (p.continuous_band _ _ (hc _ _))

lemma catcher_close (c x) :
    ‖w.catcher f k j (facing j c) x - w.collision f k j c (!c) x‖ ≤
      p.V ^ (-8 : ℝ) := by
  rw [w.catcher_facing hf hk hj hne, Pi.add_apply, add_sub_assoc]
  refine (norm_add_le ..).trans ((add_le_add
    (w.collision_diagonal hf hk hj hne c x)
    (w.collision_aligned hf hk hj hne c x)).trans ?_)
  payfund []

omit hf hk hj hne [LPGood p] in
lemma facing_pair (x) :
    w.catcher f k j false x + w.catcher f k j true x =
    w.catcher f k j (facing j false) x + w.catcher f k j (facing j true) x := by
  have e := facing_not j false
  rw [Bool.not_false] at e
  rw [e]
  exact (plus_other (fun o => w.catcher f k j o x) _).symm

lemma caught (x) :
    ‖(w.catcher f k j false + w.catcher f k j true) x -
      w.call f k j x‖ ≤ p.V ^ (-7 : ℝ) := by
  rw [Pi.add_apply, facing_pair, ← collision_call, Pi.add_apply, add_sub_add_comm]
  refine (norm_add_le ..).trans ((add_le_add (w.catcher_close hf hk hj hne false x)
    (w.catcher_close hf hk hj hne true x)).trans ?_)
  payfund []

lemma transfer (x) :
    ‖p.heatY (w.catcher f k j false + w.catcher f k j true) x -
      w.script f k (atBeat (j + 1) 0) x‖ ≤ p.D ^ 4 := by
  have hc := w.catcher_cont hf hk hj hne
  have h := fog_close p true ((hc false).add (hc true)) (w.call_cont hf hk hj hne)
    (w.caught hf hk hj hne) x
  rw [← heat_fog] at h
  exact err_chain h (w.call_after hf hk hj hne x) (by payfund [])

end Job

/-!
## Transmitting along a diagonal

We construct the primitive in the `Sender` test for high carriers.
Own row: marker minus one is differentiated exactly. Other row:
use phase division instead.
-/

structure First (F : Line) (A B : ℝ) : Prop where
  diff : Differentiable ℝ F
  val x : ‖F x‖ ≤ A
  der x : ‖fderiv ℝ F x‖ ≤ B

abbrev dir (o : Bool) (F : Line) (x) := fderiv ℝ F x (qaxis o)

namespace First
variable {F G : Line} {A B C D : ℝ}

lemma of_cloth {r} (h : Cloth r F A) (hr : 0 < r) :
    First F A (4 * A / r) :=
  ⟨h.diff, h.value, (h.fderiv_small hr).value⟩

lemma const (z : ℂ) : First (fun _ => z) ‖z‖ 0 :=
  ⟨differentiable_const _, fun _ => le_rfl, fun _ => by rw [fderiv_const_apply, norm_zero]⟩

lemma relax (h : First F A B) (ha : A ≤ C) (hb : B ≤ D) : First F C D :=
  ⟨h.diff, fun x => (h.val x).trans ha, fun x => (h.der x).trans hb⟩

lemma mul (h : First F A B) (g : First G C D) :
    First (F * G) (A * C) (A * D + C * B) where
  diff := h.diff.mul g.diff
  val x := by rw [Pi.mul_apply]; pay [h.val x, g.val x]
  der x := by
    rw [fderiv_mul (h.diff x) (g.diff x)]
    refine (norm_add_le ..).trans (add_le_add ?_ ?_) <;> rw [norm_smul]
    · pay [h.val x, g.der x]
    · pay [g.val x, h.der x]

end First

/-- Small modulo directional derivatives with controlled primitive.
Together the faint terms are the remainder in the sender test. -/
def Faint (p : TierBudgets) (o : Bool) (S : Line) : Prop :=
  ∃ H : Line, Differentiable ℝ H ∧ (∀ x, ‖H x‖ ≤ p.V ^ (0.2518 : ℝ)) ∧
    ∀ x, ‖S x - dir o H x‖ ≤ p.D ^ (0.96 : ℝ)

/-- Integrate by parts once along the sending direction.
`G` is slow; `P` will be the exact primitive of the fast factor. -/
lemma mode {G P S : Line} {A B C : ℝ} {o}
    (g : First G A B) (d : Differentiable ℝ P) (size : ∀ x, ‖P x‖ ≤ C)
    (close : ∀ x, ‖S x - G x * dir o P x‖ ≤ p.D ^ (0.97 : ℝ))
    (cheap : A * C ≤ p.V ^ (0.2518 : ℝ))
    (slow : C * B ≤ p.D ^ (0.97 : ℝ)) : Faint p o S := by
  refine ⟨G * P, g.diff.mul d, fun x => ?_, fun x => ?_⟩
  · rw [Pi.mul_apply]; exact le_trans (by pay [g.val x, size x]) cheap
  rw [dir, fderiv_mul (g.diff x) (d x)]
  change ‖S x - (G x * dir o P x + P x * dir o G x)‖ ≤ _
  rw [← sub_sub]
  refine (norm_sub_le ..).trans ((add_le_add (close x) (le_trans ?_ slow)).trans (by payfund []))
  unfold dir
  have h : ‖qaxis o‖ = 1 := by rw [← aim_talk_zero]; simp [aim]
  pay [size x, g.der x, h]

lemma real_cloth {F : R3 → ℝ} {r A} (h : Cloth r F A) :
    Cloth r (fun x => (F x : ℂ)) A :=
  (h.map Complex.ofRealCLM).relax (by rw [Complex.ofRealCLM_norm, one_mul])

/-! ### Phase -/

def angleForm (l : ℝ) (b : Bool) : R3 →L[ℝ] ℂ :=
  Complex.I • Complex.ofRealCLM.comp (l • (compR 0 + face b • compR 1))

lemma slant_has (l b x) :
    HasFDerivAt (slant l b) (slant l b x • angleForm l b) x :=
  (angleForm l b).hasFDerivAt.cexp

lemma slant_dir (l b o x) :
    dir o (slant l b) x = slant l b x *
      (Complex.I * (l * ((√2)⁻¹ * (-face o + face b)) : ℝ)) := by
  rw [dir, (slant_has ..).fderiv]
  have h : qaxis o 0 + face b * qaxis o 1 = (√2)⁻¹ * (-face o + face b) := by
    simp [qaxis, mul_add, mul_comm]
  rw [← h]; rfl

lemma slant_diff (l b) : Differentiable ℝ (slant l b) :=
  fun _ => (slant_has ..).differentiableAt

lemma anti_slant {l} (hl : Snapped p l) (hne : l ≠ 0) (o) :
    ∃ P : Line, Differentiable ℝ P ∧ (∀ x, ‖P x‖ ≤ 1) ∧
      ∀ x, dir o P x = slant l (!o) x := by
  let z : ℂ := Complex.I * (l * ((√2)⁻¹ * (-face o + face (!o))) : ℝ)
  have hz : 1 ≤ ‖z‖ := by
    have he : |-face o + face (!o)| = 2 := by cases o <;> norm_num [face]
    unfold z
    rw [norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs,
      abs_mul, abs_mul, he]
    payfund [hl.lo hne]
  refine ⟨_, (slant_diff l (!o)).const_mul z⁻¹, fun x => by pay [hz, norm_slant l (!o) x], ?_⟩
  intro x
  rw [dir, fderiv_const_mul (slant_diff ..)]
  change z⁻¹ * dir o (slant l (!o)) x = _
  rw [slant_dir]
  change z⁻¹ * (slant l (!o) x * z) = _
  rw [mul_comm _ z, inv_mul_cancel_left₀ (norm_pos_iff.mp (zero_lt_one.trans_le hz))]

def rod (p : TierBudgets) (c : Bool) (x : R3) : ℂ :=
  ((√2 * p.stripe * saw (-pilotRow c + rowL p x) : ℝ) : ℂ)

lemma rod_cloth (c) : Cloth 1 (rod p c) (p.V ^ (0.251 : ℝ)) := by
  have hs := saw_cloth.pull (-pilotRow c) (rowL p) (s := 1) (by
    rw [rowL, norm_smul]; payfund [compR_norm 1])
  exact (real_cloth ((Cloth.const (√2 * p.stripe)).smul hs)).relax (by payfund [])

lemma rod_dir (c o x) : dir o (rod p c) x = rowMark p c x - 1 := by
  let y := -pilotRow c + rowL p x
  have h := ((rowL p).hasFDerivAt (x := x)).const_add (-pilotRow c)
  have hd := Complex.ofRealCLM.hasFDerivAt.comp x
    ((((saw_cloth.diff y).hasDerivAt.hasFDerivAt).comp x h).const_smul (√2 * p.stripe))
  have hq : √2 * p.stripe * rowL p (qaxis o) = 1 := by
    rw [rowL_apply, show qaxis o 1 = (√2)⁻¹ by simp [qaxis]]
    have hs : 0 < p.stripe := by payfund []
    field_simp
  change HasFDerivAt (rod p c) _ _ at hd
  rw [dir, hd.fderiv]
  change ((√2 * p.stripe * (rowL p (qaxis o) * deriv saw y) : ℝ) : ℂ) =
    ((deriv saw y + 1 : ℝ) : ℂ) - 1
  rw [← mul_assoc, hq, one_mul, Complex.ofReal_add, Complex.ofReal_one, add_sub_cancel_right]

/-! ### Sender test -/

namespace Job
variable (w : Job p)

def guide (k : ℝ) (j : ℕ) (c : Bool) := -w.pilotSignal k j c

lemma guide_eq (k j c x) :
    w.guide k j c x =
      w.window j (unwind w.a (oddFlag (j + 1)) x) • -sent w.a k j c := by
  rw [smul_neg]; rfl

variable {k : ℝ} (hk : k ∈ w.Λ) {j} (hj : j < p.rounds)
include hk hj

lemma guide_first (c) : First (w.guide k j c) 16 (p.V ^ (-0.45 : ℝ)) := by
  let F := fun y => w.window j y • -sent w.a k j c
  let U := unwind w.a (oddFlag (j + 1))
  rw [funext (w.guide_eq k j c)]
  have h : Cloth (p.V ^ (0.50 : ℝ)) F 16 :=
    ((w.window_cloth hj.le).smul (Cloth.const _)).relax
      (mul_le_mul_of_nonneg_left
        ((norm_neg _).trans_le (sent_bound w.a (w.scaleKey hk) hj.le c)) (by norm_num)
        |>.trans (by norm_num))
  refine ⟨h.diff.comp (unwind_diff _ _), fun x => h.value _, fun x => ?_⟩
  change ‖fderiv ℝ (F ∘ U) x‖ ≤ _
  rw [fderiv_comp x (h.diff _) (unwind_diff ..)]
  refine (ContinuousLinearMap.opNorm_comp_le ..).trans ?_
  payfund [unwind_bound w.a (oddFlag (j + 1)) x, (h.fderiv_small (by payfund [])).value (U x)]

variable (hne : k ≠ 0)
include hne

lemma emitter_first (o) :
    First (w.emitter k j o) (p.hard / |carrier p j k|) (p.V ^ (-0.41 : ℝ)) := by
  let z : ℂ := -((√2 : ℝ) : ℂ) * coeff (carrier p (j + 1) k)
  have hz : ‖z‖ ≤ 2 / |carrier p j k| := by
    have g := w.scaleKey hk
    unfold z
    rw [norm_mul, coeff_norm (mt g.zero.mp hne), carrier_step, abs_mul]
    payfund [(g.snapped hj.le).lo (mt g.zero.mp hne)]
  have eq : w.emitter k j o = (fun _ => z) * w.guide k j (facing j o) := by
    funext x; unfold z
    rw [emitter, guide, Pi.mul_apply, Pi.neg_apply, neg_mul, neg_mul_neg, mul_assoc]
    rfl
  have g := w.scaleKey hk
  have hl := (g.snapped hj.le).lo (mt g.zero.mp hne)
  rw [eq]
  exact ((First.const z).mul (w.guide_first hk hj _)).relax
    (by payfund [hz, hl]) (by payfund [hz, hl])

omit hj in
lemma send_pressure (c x) :
    Complex.I * (√2 * carrier p j k : ℝ) * w.broadcast k j c x =
      w.guide k j c x * slant (carrier p j k) (facing j c) x := by
  have eq :
      Complex.I * (√2 * carrier p j k : ℝ) * (√2 : ℝ) =
      Complex.I * (carrier p (j + 1) k) := by
    rw [mul_assoc, ← Complex.ofReal_mul, carrier_step, mul_right_comm,
      Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  rw [broadcast_eq, Complex.real_smul, ← mul_assoc, eq, ← mul_assoc, ← mul_assoc,
    mul_comm _ (coeff _), coeff_phase (mt (w.scaleKey hk).zero.mp hne),
    neg_one_mul, guide, Pi.neg_apply, neg_mul, neg_mul, mul_comm]

variable {f} (hf : w.Request f)
include hf

lemma report_z (c x) :
    ‖w.report f k j c x 2 -
      w.guide k j c x * ((rowMark p c x : ℂ) * slant (carrier p j k) (facing j c) x)‖ ≤
      p.D ^ (0.97 : ℝ) := by
  let y := unwind w.a (oddFlag (j + 1)) x
  have hr : rowMark p c y = rowMark p c x := by
    unfold y rowMark
    rw [rowL_apply, rowL_apply, unwind_y]
  have ez : w.static k j c y 2 = w.guide k j c x * rowMark p c x := by
    rw [w.static_z hne, hr, guide_eq, Complex.real_smul, Complex.real_smul,
      Complex.real_smul, mul_comm _ (- sent ..), ← mul_assoc]
  rw [← mul_assoc, ← ez, mul_comm]
  change ‖slant (carrier p j k) (facing j c) x * w.heard f k j c y 2 - _‖ ≤ _
  rw [← mul_sub, norm_mul, norm_slant, one_mul]
  exact (PiLp.norm_apply_le (w.heard f k j c y - w.static k j c y) 2).trans
    (w.static_near hk hne hj hf c y)

lemma self_mode (c) :
    Faint p (facing j c) (fun x => w.report f k j c x 2 -
      w.guide k j c x * slant (carrier p j k) (facing j c) x) := by
  have s := slant_diff (carrier p j k) (facing j c)
  have r := rod_cloth (p := p) c
  refine mode (C := p.V ^ (0.251 : ℝ)) (w.guide_first hk hj c) (s.mul r.diff)
    (fun x => ?_) (fun x => ?_) (by payfund []) (by payfund [])
  · rw [Pi.mul_apply, norm_mul, norm_slant, one_mul]; exact r.value _
  rw [dir, fderiv_mul (s x) (r.diff x), add_apply, smul_apply, smul_apply,
    smul_eq_mul, smul_eq_mul, ← dir, ← dir, rod_dir, slant_dir]
  simp only [neg_add_cancel, mul_zero, Complex.ofReal_zero, add_zero]
  rw [mul_sub, mul_one, mul_sub, sub_sub_sub_cancel_right, mul_comm (slant ..)]
  exact w.report_z hk hj hne hf c x

lemma other_mode (c) : Faint p (facing j c) (fun x => w.report f k j (!c) x 2) := by
  obtain ⟨P, d, size, eq⟩ := anti_slant ((w.scaleKey hk).snapped hj.le)
    (mt (w.scaleKey hk).zero.mp hne) (facing j c)
  have g := First.of_cloth (real_cloth (row_cloth (p := p) (!c))) (by payfund [])
  refine mode ((w.guide_first hk hj (!c)).mul g) d size
    (fun x => ?_) (by payfund []) (by payfund [])
  rw [Pi.mul_apply, eq, ← facing_not, mul_assoc]
  exact w.report_z hk hj hne hf (!c) x

lemma sender_seat (c) :
    Amp.Sender p (carrier p j k) (w.duoReport f k j) (facing j c)
      (w.emitter k j (facing j c)) := by
  have h := w.emitter_first hk hj hne (facing j c)
  refine ⟨h.val, fun _ _ =>
    convex_univ.norm_image_sub_le_of_norm_fderiv_le (fun x _ => h.diff x)
      (fun x _ => h.der x) trivial trivial, ?_⟩
  obtain ⟨P, dP, hP, hp⟩ := w.self_mode hk hj hne hf c
  obtain ⟨Q, dQ, hQ, hq⟩ := w.other_mode hk hj hne hf c
  refine ⟨P + Q, dP.add dQ, fun x =>
    (norm_add_le ..).trans ((add_le_add (hP x) (hQ x)).trans (by payfund [])), fun x => ?_⟩
  rw [duoReport, ← plus_other _ c, fderiv_add (dP x) (dQ x),
    add_apply]
  change ‖(w.report f k j c x 2 + w.report f k j (!c) x 2 -
      _ * w.broadcast k j c x) - _‖ ≤ _
  rw [w.send_pressure hk hne, add_sub_right_comm, add_sub_add_comm]
  exact (norm_add_le ..).trans ((add_le_add (hp x) (hq x)).trans (by payfund []))

lemma sender (o) :
    Amp.Sender p (carrier p j k) (w.duoReport f k j) o (w.emitter k j o) := by
  rw [← facing_twice j o]
  exact w.sender_seat hk hj hne hf _

lemma report_bound (c x) :
    ‖w.report f k j c x‖ ≤ 1e18 * Amp.budget p x / p.D ^ (0.96 : ℝ) := by
  rw [report, listener, norm_smul, norm_slant, one_mul, Function.comp_apply]
  let y := unwind w.a (oddFlag (j + 1)) x
  by_cases h : InRow p (pilotRow c) 0.01 y
  · obtain ⟨m, hm⟩ := h
    unfold y at hm; rw [unwind_y] at hm
    rw [Amp.pilot p (b := c) ⟨m, hm.trans (by norm_num)⟩]
    exact ((w.heard_info hk hne hj hf c).cloth.value _).trans (by payfund [])
  have hc := w.static_near hk hne hj hf c y
  rw [w.static_silent _ _ h, sub_zero] at hc
  exact hc.trans (by payfund [(Amp.budget_mem p x).1])

lemma coupling [LPGood p] :
    Amp.Coupling p (carrier p j k) (w.duoReport f k j)
      (w.script f k (atBeat (j + 1) 0)) where
  receiver x := by
    rw [duoReport, Pi.add_apply]
    refine (norm_add_le ..).trans
      ((add_le_add (w.report_bound hk hj hne hf false x)
        (w.report_bound hk hj hne hf true x)).trans ?_)
    payfund [(Amp.budget_mem p x).1]
  transfer := ⟨w.emitter k j, w.sender hk hj hne hf, w.transfer hf hk hj hne⟩

end Job

end VorticityPreparation.LayerGeneration.Purify.Weave

end

end OAI.MathematicalPhysics.NavierStokes
