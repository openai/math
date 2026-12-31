module

import OAI.Analysis.NormEstimates.ProductBound.FiniteProduct
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Ribbon
import OAI.Analysis.AsymptoticField.ISum
import OAI.Analysis.AsymptoticField.Param
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Orr.Schedule
import OAI.Analysis.AsymptoticField.Ultrametric
import OAI.Analysis.AsymptoticField.JetScale

/-!
# Signals on an aperture

Factoring the masks out of the voices leaves one carrier per tag.
Along a tick line, all the slots have the same basic operation:
at fixed slow parameters, play a mean-zero waveform on the active
angle. This lets us supply the tick derivative off all apertures too.

Clocks and clearance are strong carriers: also expressed in gain
units, using the corresponding pulse. Probes are tones and just
require a bound.

Even outside the jet ranges of the small masks, the *strengths*
of all the strong slots drift slowly: they never need the probe
ribbons or pieces. This file gives comparison and adjacency results,
and closes out the ward (exposure facts) at a single point.
This and the billing rule complete the script-reading rules.
-/

open OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

namespace PressureFeedback.ApertureScript

open NonlinearStack Analysis.AsymptoticField Set Matrix
open scoped FastCol Matrix.Norms.Elementwise

@[expose] public section
variable [Scale] {n J : ℕ} {I : Type}

open Banner

namespace Script

/-! ## The carriers -/

/-- Normalization boost when a window is squared and averaged. -/
def boost (l : 𝓡) := bulb l 0 0

variable (c : Script n) (a : Angles I n) (w : Reset I)

/-- Combined boost from the two clearance-angle masks. -/
def trim := if c.rinse then boost (R/16) * boost (pocket R 2) else 1

/-- Probe carrier amplitude before masking, including all boosts. -/
def level (i : Fin n) (j : 𝓡) :=
  c.mist j * c.trim * boost (c.probeRad i)

/-- Gain before masks, as a function of the active angle. -/
def power (t : Tag n) (z : Z I) (r : 𝓡) :=
  match t with
  | .one => w.1 z * pulse R r
  | .two => w.2 z * pulse R r
  | .clock i => c.bite i z.1 r
  | .probe .. => 0

/-- Unmasked carrier as a function of the active angle. -/
def signal (t : Tag n) (z : Z I) (r : 𝓡) :=
  match t with
  | .one => c.factor * (w.1 z * swell R r)
  | .two => c.factor * (w.2 z * swell R r)
  | .clock i => c.factor * c.teeth i z.1 r
  | .probe i _ j => c.level i j * tone r

/-- Derivative of the signal in its active angle. -/
def slope (t : Tag n) (z : Z I) (r : 𝓡) :=
  match t with
  | .probe i _ j => c.level i j * dirDerivWithin univ 1 tone r
  | _ => c.factor * c.power w t z r

section
variable [Fintype I] [DecidableEq I]

/-- For the voice launch; before masking. -/
def carrier (t : Tag n) (z : Z I) :=
  c.signal w t z (a.mode t ⬝ᵥ z.2)

/-- Likewise for gain. -/
def raw (t : Tag n) (z : Z I) :=
  c.power w t z (a.mode t ⬝ᵥ z.2)

/-- Likewise for tick derivative. -/
def tangent (t : Tag n) (z : Z I) :=
  c.slope w t z (a.mode t ⬝ᵥ z.2)

end

/-- Carrier price, also covers voice and tick derivative. -/
def charge (p : ℝ) (q : Cue) :=
  if q = .probe then c.probePrice else ‖c.factor‖ * p

/-! ## Normalizing the probe -/

variable {c a w} {i : Fin n} {j : 𝓡}

private lemma bulb_factor {l : 𝓡} (hl : 0 < l) (x) :
    bulb l 0 x = blink l 0 x * boost l := by
  have e : blink l 0 0 = 1 := blink_one hl _ (by simp; positivity)
  rw [boost, bulb, bulb, e, ← mul_div_assoc, mul_one]

private lemma boost_cost {l : 𝓡} (hl : l ∈ Ioc 0 (1/8)) :
    ‖boost l‖ ≤ ‖l‖⁻¹ :=
  ((bulb_pattern hl (by decide)).jet _).norm

private lemma trim_factor (i θ) :
    c.latchHat a 0 θ * c.binHat a i 0 θ =
      c.latch a 0 θ * c.bin a i 0 θ * c.trim := by
  unfold trim latchHat binHat latch bin
  split
  · rw [bulb_factor latch_mem.1, bulb_factor bin_mem.1, mul_mul_mul_comm]
  · simp

private lemma trim_cost : ‖c.trim‖ ≤ 1 := by
  unfold trim
  split
  · have t := boost_cost latch_mem
    have b := boost_cost bin_mem
    rw [latch_norm, inv_one] at t
    rw [bin_norm, inv_one] at b
    rw [norm_mul]
    exact ProductBound.le_one t (norm_nonneg _) b
  · simp

namespace Legal
variable (h : c.Legal)
include h

/-- For probe tags the product (atom × carrier) reproduces
exactly the `fog`/`mist`/`wave` product used in angular billing. -/
lemma factor [Fintype I] [DecidableEq I] (w : Reset I) (i b j) (z) :
    c.mist j * c.fog i b j z.1 * c.wave a i b j z.2 =
      c.atom a (.probe i b j) 0 z * c.carrier a w (.probe i b j) z := by
  rw [wave, trim_factor, readHat, bulb_factor (h.read_mem i).1, probe_atom,
    carrier, signal, level, Angles.mode]
  dsimp only
  rw [read, dew, fog]
  ring

private lemma denom (hj : j ∈ c.mesh.keys) :
    ‖1 - c.α * c.mesh.slope j‖ = 1 :=
  (um_sub_eq_left ((h.tilt j hj).trans_eq norm_one.symm)).trans norm_one

lemma level_cost (i) (hj : j ∈ c.mesh.keys) :
    ‖c.level i j‖ ≤ c.probePrice := by
  have read := boost_cost (h.read_mem i)
  rw [h.read_norm, inv_inv] at read
  rw [level, norm_mul, norm_mul, mist, norm_div, h.denom hj, div_one]
  exact mul_le_mul (mul_le_of_le_one_right (norm_nonneg _) trim_cost)
    read (norm_nonneg _) (norm_nonneg _)

lemma level_ni (i) : NearlyInternalOn (c.level i) c.mesh.keys :=
  (((NearlyInternalOn.const _).div
    ((NearlyInternalOn.const _).sub ((NearlyInternalOn.const _).mul c.mesh.ni_slope))
    (fun _ hj => norm_ne_zero_iff.mp ((h.denom hj) ▸ one_ne_zero))).mul
    (.const _)).mul (.const _)

lemma short (i) : ‖isize 0 (c.lane i).top‖ ≤ 1 := by
  obtain ⟨hp, hi, hb⟩ := h.top i
  have e := isize_zero (cInt.add_mem hi cInt.one_mem) (add_nonneg hp zero_le_one)
  rw [add_sub_cancel_right] at e
  exact e ▸ um_add hb norm_one.le

end Legal

/-! ## Reading the launch -/

section

variable [Fintype I] [DecidableEq I]

lemma Legal.voices (h : c.Legal) (w q) : c.voice a w q = c.mix a q 0 (c.carrier a w) := by
  funext z
  cases q
  · simp [voice, mix, bill, atom, carrier, Angles.mode, signal, Script.first]; ring
  · simp [voice, mix, bill, atom, carrier, Angles.mode, signal, second]; ring
  · simp only [voice, mix, bill, atom, carrier, Angles.mode, signal, train,
      Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i _ => mul_left_comm ..)
  · simp only [voice, song, mix, bill]
    congr 1
    exact funext fun _ => funext fun _ => funext fun _ => h.factor w _ _ _ z

lemma gains (w q) : c.gain a w q = c.mix a q 0 (c.raw a w) := by
  funext z
  cases q
  · simp [gain, mix, bill, atom, raw, Angles.mode, power, dFirst]; ring
  · simp [gain, mix, bill, atom, raw, Angles.mode, power, dSecond]; ring
  · rfl
  · refine (bill_zero (q := .probe) trivial ?_).symm
    intro t _ e
    cases t <;> cases e
    simp [raw, power]

end

/-! ## Carrier cost -/

variable {B : Banner I J} {p : ℝ}

lemma beatCtr_ni : NearlyInternal (c.beatCtr i) := by
  unfold beatCtr ApertureScript.mark
  unfold NearlyInternal
  fun_prop

namespace Budget
variable [Fintype I] [DecidableEq I]
variable (h : c.Budget a B w p)
include h

lemma nn : 0 ≤ p := zero_le_one.trans h.price

lemma teeth_foil (i) :
    B.Foil (B.slot a.clkTick).succ (fun z => c.teeth i z.1 (a.clock i ⬝ᵥ z.2)) p := by
  have hf := swell_pattern (h.legal.beat_mem i)
  rw [h.legal.beat_norm] at hf
  refine (Foil.isum h.thick (p := p * 1) ?_ ?_).mono ?_
  · refine ((h.rate_ni i).comp (NearlyInternalOn.id.snd.fst.prod NearlyInternalOn.id.fst)
      (fun _ hy => ⟨hy.2.1, hy.1⟩)).mul (hf.reg.ni.after ?_)
    exact NearlyInternalOn.sub
      (by unfold dotProduct; fun_prop) (beatCtr_ni.after NearlyInternalOn.id.fst)
  · exact fun b hb => (h.rate i b hb).spatial.mul
      (((h.clock i).mono h.legal.J_norm).subtract zero_lt_one (by simpa using hf)
        Fin.castSucc_lt_succ _)
  · rw [mul_one]
    exact mul_le_of_le_one_left h.nn (h.legal.short i)

private lemma brush {k : I} {f : Knurl I} (r : B.Ratchet (B.slot k) f)
    (hp : ∀ z ∈ B.S, ‖f z‖ ≤ p)
    {g} (hg : Pattern 1 g 1) :
    B.Foil (B.slot k).succ (fun z => f z * g (Pi.single k 1 ⬝ᵥ z.2)) p :=
  have ff : B.Foil (B.slot k).castSucc f p :=
    ⟨r.reg, h.thick.jet r.toNice hp, r.loops, r.early⟩
  ((ff.post Fin.castSucc_lt_succ.le).mul
    ((h.single k).phase hg Fin.castSucc_lt_succ)).mono (mul_one p).le

lemma carrier_foil {t} (ht : c.OKTag t) :
    B.Foil (B.slot (a.tick t.cue)).succ (c.carrier a w t) (c.charge p t.cue) := by
  have clear := swell_pattern R_mem
  rw [R_norm] at clear
  have factor := Foil.const (b := B) (n := (B.slot (a.tick t.cue)).succ) c.factor
  cases t with
  | one =>
    have bt := h.buttons ht
    exact factor.mul (h.brush bt.one (fun z hz => (bt.bound z hz).1) clear)
  | two =>
    have bt := h.buttons ht
    exact factor.mul (h.brush bt.two (fun z hz => (bt.bound z hz).2) clear)
  | clock i => exact factor.mul (h.teeth_foil i)
  | probe i b j =>
    exact ((Foil.const _).mul ((h.probe i j ht.2).phase tone_pattern
      Fin.castSucc_lt_succ)).mono ((mul_one _).le.trans (h.legal.level_cost i ht.2))

lemma carrier_joint :
    c.table.Joint B.S (fun e => c.carrier a w (tab e)) := by
  intro i
  simp only [carrier, tab, signal, Angles.mode]
  refine ((h.legal.level_ni i).comp NearlyInternalOn.id.fst.snd (fun _ hy => hy.1.2)).mul
    (tone_pattern.reg.ni.after ?_)
  exact NearlyInternalOn.sum fun k _ =>
    (((h.probe_ni i).comp NearlyInternalOn.id.fst.snd (fun _ hy => hy.1.2)).apply k).mul
      (NearlyInternalOn.id.snd.snd.apply k)

lemma probe_bound (i b j z) (hj : j ∈ c.mesh.keys) :
    ‖c.tangent a w (.probe i b j) z‖ ≤ c.probePrice := by
  rw [tangent, slope, norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _) ((tone_pattern.jet _).cd norm_one.le).norm).trans
    (h.legal.level_cost i hj)

lemma carrier_turn (t) (ht : c.OKTag t)
    {k x θ θ'} (r : B.Turn k x θ θ') (m : c.atom a t 0 (x, θ) ≠ 0) :
    c.carrier a w t (x, θ) = c.carrier a w t (x, θ') := by
  simp only [carrier, h.dot r ht m]
  cases t
  · rw [signal, signal, r.gated (h.buttons ht).one.gated]
  · rw [signal, signal, r.gated (h.buttons ht).two.gated]
  · rfl
  · rfl

end Budget

/-! ## Tick-line sound -/

private lemma sound_isum {m n : 𝓡} {f g : 𝓡 → 𝓡 → 𝓡}
    (hf : NearlyInternalOn (fun y => f y.1 y.2) (univ ×ˢ irange m n))
    (hg : NearlyInternalOn (fun y => g y.1 y.2) (univ ×ˢ irange m n))
    (hd : ∀ k ∈ irange m n, ∀ t, HasDerivAt (f · k) (g t k) t)
    (mean : ∀ k ∈ irange m n, intervalIntegral 0 1 (f · k) = 0) :
    Sound (fun t => isum m n (f t)) (isum m n (g 0)) := by
  refine ⟨hf.isum, ?_, ?_⟩
  · obtain ⟨A, d, e⟩ := (isNIFunctional_isum m n).hasFDerivWithinAt
      (StarLocal.of_isOpen isOpen_univ) hf
      (D := fun t k => ContinuousLinearMap.smulRight 1 (g t k))
      (fun t _ k hk => (hd k hk t).hasFDerivAt.hasFDerivWithinAt)
      (fun v => (NearlyInternalOn.const v).mul hg)
      (mem_univ 0)
    simpa only [e, ContinuousLinearMap.smulRight_apply, one_apply_eq_self, one_smul]
      using (hasFDerivWithinAt_univ.mp d).hasDerivAt
  · exact (intervalIntegral_isum (hf.mono (prod_mono (subset_univ _) subset_rfl))).trans
      (Table.isum_eq_zero mean)

namespace Budget

variable [Fintype I] [DecidableEq I] (h : c.Budget a B w p)
include h

lemma rate_slice {x} (hx : x ∈ B.W) (i) :
    NearlyInternalOn (fun b => (c.lane i).rate b x) (c.lane i).keys :=
  (h.rate_ni i).comp ((NearlyInternalOn.const x).prod NearlyInternalOn.id) (fun _ hb => ⟨hx, hb⟩)

lemma teeth_sound {x} (hx : x ∈ B.W) (i r) :
    Sound (fun t => c.teeth i x (r+t)) (c.bite i x r) := by
  let line (f : 𝓡 → 𝓡) (t b) := (c.lane i).rate b x * f (r - c.beatCtr i b + t)
  have ni (f) (hf : NearlyInternal f) :
      NearlyInternalOn (fun y => line f y.1 y.2) (univ ×ˢ (c.lane i).keys) :=
    ((h.rate_slice hx i).comp NearlyInternalOn.id.snd (fun _ hy => hy.2)).mul
      (hf.after (((NearlyInternalOn.const r).sub
        (beatCtr_ni.after NearlyInternalOn.id.snd)).add NearlyInternalOn.id.fst))
  have l := h.legal.beat_mem i
  have s := sound_isum (ni _ (swell_pattern l).reg.ni) (ni _ (pulse_pattern l).reg.ni)
    (fun b _ t => ((deriv_swell l _).comp_const_add _ _).const_mul _)
    (fun b _ => ((swell_sound l _).scale _).mean)
  simp only [line, add_zero] at s
  simp only [teeth, bite, add_sub_right_comm]
  exact s

variable {z : Z I} {t : Tag n} {q : Cue}

private lemma signal_sound (hz : z ∈ B.S) (t r) :
    Sound (fun s => c.signal w t z (r+s)) (c.slope w t z r) := by
  cases t with
  | one | two => exact ((swell_sound R_mem r).scale _).scale _
  | clock i => exact (h.teeth_sound hz.1 i r).scale _
  | probe =>
    exact (Pattern.sound tone_pattern tone_zero_mean
      (hasDerivAt_dirDerivWithin (tone_pattern.jet r).reg.diff)).scale _

private lemma carrier_sound (hz : z ∈ B.S) (ht : c.OKTag t) :
    Sound (fun s => c.carrier a w t (z + s • e (a.tick t.cue)))
      (c.tangent a w t z) := by
  refine (h.signal_sound hz _ _).congr fun s => ?_
  rw [carrier, Prod.snd_add, Prod.smul_snd, dotProduct_add, dotProduct_smul]
  have et : a.mode t ⬝ᵥ (e (a.tick t.cue)).2 = 1 := by
    rw [e, dotProduct_single, mul_one, (h.mark ht).one]
  rw [et, smul_eq_mul, mul_one]
  cases t with
  | one => rw [signal, signal, Tag.cue, Angles.tick, (h.buttons ht).one.early.tick hz rfl]
  | two => rw [signal, signal, Tag.cue, Angles.tick, (h.buttons ht).two.early.tick hz rfl]
  | clock => simp [signal, e]
  | probe => rfl

/-- Whole tick line. The branch (hit tag or blank)
stays fixed along this line since masks are early. Hence
the tick signal is a constant multiple of one carrier, or zero.
This identifies the derivative even when the launch vanishes. -/
lemma sound (hq : c.Use q) (hz : z ∈ B.S) :
    Sound (fun s => c.voice a w q (z + s • e (a.tick q)))
      (c.mix a q 0 (c.tangent a w) z) := by
  have d := h.seat z
  have select {t} (ht : c.OKTag t) {n} (le : n ≤ 15) :=
    Early.tick (h.atom_foil ht le).early hz rfl
  rcases d.branches hq with ⟨t, u, rfl⟩ | v
  · rw [u.mix 0]
    refine ((h.carrier_sound hz u.ok).scale _).congr fun s => ?_
    have d' := h.seat (z + s • e (a.tick t.cue))
    have u' : d'.Hit t := ⟨u.ok, by rw [select u.ok le_rfl]; exact u.outer⟩
    rw [h.legal.voices, u'.mix 0, select u.ok (by decide)]
  · rw [v.mix 0]
    refine Sound.zero.congr fun s => ?_
    have d' := h.seat (z + s • e (a.tick q))
    have v' : d'.Blank q := ⟨hq, by
      intro t eq u
      subst q
      exact v.none rfl ⟨u.ok, by simpa only [select u.ok le_rfl] using u.outer⟩⟩
    rw [h.legal.voices, v'.mix 0]

/-! ## Launch -/

lemma voices (hq : c.Use q) : B.Voice (B.slot (a.tick q)) (c.voice a w q) := by
  obtain ⟨_, fv⟩ := h.mix_foil hq (by decide : 0 ≤ 15)
    Fin.castSucc_lt_succ.le h.carrier_joint
    (p := c.charge p q) (fun _ ht e => e ▸ h.carrier_foil ht)
  rw [← h.legal.voices] at fv
  refine ⟨fv.nice, ?_, ?_, fv.early,
    avg_zero_of_tick fv.reg.ni rfl (fun _ hz => (h.sound hq hz).mean)⟩
  · intro z hz no
    rw [h.legal.voices]
    refine bill_zero hq fun t ht _ => mul_eq_zero_of_left (not_ne_iff.mp fun m => ?_) _
    rcases ((h.seat z).hit ht m).place with ⟨hr, e⟩ | ⟨i, e⟩
    · exact no (h.core hr _ hz.1 (ne_zero_of_eq_one e))
    · exact no (h.lane_core i _ hz.1 (ne_zero_of_eq_one e))
  · intro z hz k v g
    rw [h.legal.voices]
    exact h.mix_gate hq (by decide) (fun t ht _ => h.carrier_turn t ht) z hz k v g

lemma derivative (hq : c.Use q) (hz : z ∈ B.S) :
    c.dv a w q z = c.mix a q 0 (c.tangent a w) z :=
  (h.sound hq hz).deriv (h.voices hq).toNice hz

lemma silent (hq : c.Use q) (hz : z ∈ B.S) (n : ¬(c.wick a q).lit z) :
    c.gain a w q z = 0 ∧ c.dv a w q z = 0 := by
  have d := h.seat z
  have off (f) : c.mix a q 0 f z = 0 :=
    bill_zero hq (fun t ht e => mul_eq_zero_of_left
      (not_ne_iff.mp fun m => n (e ▸ d.lit ht m)) _)
  rw [gains, h.derivative hq hz]
  exact ⟨off _, off _⟩

lemma strength (hq : c.Use q) (hz : z ∈ B.S) (n : q ≠ .probe) :
    c.dv a w q z = c.factor * c.gain a w q z := by
  have d := h.seat z
  rw [h.derivative hq hz, gains]
  rcases d.branches hq with ⟨t, u, rfl⟩ | v
  · rw [u.mix 0, u.mix 0, mul_left_comm c.factor]
    cases t
    · rfl
    · rfl
    · rfl
    · exact (n rfl).elim
  · rw [v.mix 0, v.mix 0, mul_zero]

lemma weak (hz : z ∈ B.S) : ‖c.dv a w .probe z‖ ≤ c.probePrice := by
  have u : c.Use .probe := trivial
  rw [h.derivative u hz]
  refine (h.seat z).mix_price u (by decide) (by unfold probePrice; positivity) ?_
  intro t ht e
  cases t <;> cases e
  exact h.probe_bound _ _ _ _ ht.2

lemma cost (hq : c.Use q) (hz : z ∈ B.S) : ‖c.voice a w q z‖ ≤ c.charge p q := by
  have d := h.seat z
  rw [h.legal.voices]
  refine d.mix_price hq (by decide) ?_
    (fun _ ht e => e ▸ ((h.carrier_foil ht).jet z hz).norm)
  have := h.nn
  unfold charge probePrice; split <;> positivity

end Budget
end Script
end

namespace Script

/-! ## Gain comparison estimates -/

section
variable [Scale] {n J : ℕ} {I : Type}

/-- Size and difference estimate. -/
structure Close (δ p : ℝ) (x y : 𝓡) : Prop where
  left : ‖x‖ ≤ p
  right : ‖y‖ ≤ p
  dist : ‖x - y‖ ≤ p * δ

variable {δ p : ℝ}

namespace Close

variable {x y u v : 𝓡}

lemma mul (h : Close δ 1 x y) (g : Close δ p u v) :
    Close δ p (x*u) (y*v) := by
  constructor
  · rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) h.left).trans g.left
  · rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) h.right).trans g.right
  rw [show x*u - y*v = x*(u-v) + v*(x-y) by ring]
  refine um_add ?_ ?_
  · rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) h.left).trans g.dist
  · rw [norm_mul]
    exact mul_le_mul g.right (by simpa using h.dist) (norm_nonneg _) ((norm_nonneg _).trans g.left)

lemma mul' (h : Close δ p x y) (g : Close δ 1 u v) :
    Close δ p (x*u) (y*v) := by
  rw [mul_comm x, mul_comm y]; exact g.mul h

lemma zero (hp : 0 ≤ p) (nn : 0 ≤ δ) : Close δ p 0 0 :=
  ⟨(norm_zero).le.trans hp, (norm_zero).le.trans hp, by simpa using mul_nonneg hp nn⟩

lemma one (nn : 0 ≤ δ) : Close δ 1 1 1 :=
  ⟨norm_one.le, norm_one.le, by simpa⟩

lemma unit (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) (d : ‖x-y‖ ≤ δ) : Close δ 1 x y :=
  ⟨hx, hy, by simpa⟩

lemma sum (hp : 0 ≤ p) (nn : 0 ≤ δ) {f g : Fin n → 𝓡}
    (h : ∀ i, Close δ p (f i) (g i)) :
    Close δ p (∑ i, f i) (∑ i, g i) where
  left := IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hp fun i _ => (h i).left
  right := IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hp fun i _ => (h i).right
  dist := by
    rw [← Finset.sum_sub_distrib]
    exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg
      (mul_nonneg hp nn) fun i _ => (h i).dist

lemma isum (hp : 0 ≤ p) (nn : 0 ≤ δ) {a b} (short : ‖isize a b‖ ≤ 1)
    {f g : 𝓡 → 𝓡} (hf : NearlyInternalOn f (irange a b)) (hg : NearlyInternalOn g (irange a b))
    (h : ∀ i ∈ irange a b, Close δ p (f i) (g i)) :
    Close δ p (isum a b f) (isum a b g) where
  left := (norm_isum_bound hf fun i hi => (h i hi).left).trans (mul_le_of_le_one_left hp short)
  right := (norm_isum_bound hg fun i hi => (h i hi).right).trans (mul_le_of_le_one_left hp short)
  dist := by
    rw [← isum_sub hf hg]
    exact (norm_isum_bound (hf.sub hg) fun i hi => (h i hi).dist).trans
      (mul_le_of_le_one_left (mul_nonneg hp nn) short)

lemma pattern {f} (hf : Pattern 1 f 1) (d : ‖x-y‖ ≤ δ) :
    Close δ 1 (f x) (f y) := by
  refine unit (hf.jet _).norm (hf.jet _).norm (le_trans ?_ d)
  simpa using hf.reg.lip_of_cjet (A := 1) (y := x) (x := y) isOpen_univ
    (fun _ _ => trivial) zero_lt_one (fun z _ => (hf.jet z).mono_set
      (fun _ hv => mem_closedBall_zero_iff.mp hv))

end Close

/-! ## Masks -/

variable [Fintype I]
variable {c : Script n} {a : Angles I n} {z z' : Banner.Z I}
variable {i : Fin n} {t : Tag n} {s : ℕ}

namespace Drift

variable (d : c.Drift a z z' δ)
include d

private lemma latch (hr : c.rinse) (hs : s ≤ 64) :
    Close δ 1 (c.latch a s z.2) (c.latch a s z'.2) := by
  rw [Script.latch, Script.latch, ite_eq_left hr, ite_eq_left hr]
  have pat := blink_pattern latch_mem hs
  rw [latch_norm] at pat
  exact Close.pattern pat (d.clearance hr).1

lemma selectors (i) (hs : s ≤ 64) :
    Close δ 1
      (c.latch a s z.2 * c.bin a i s z.2)
      (c.latch a s z'.2 * c.bin a i s z'.2) := by
  cases hr : c.rinse
  · simpa [Script.latch, bin, hr] using Close.one ((norm_nonneg _).trans (d.clock i))
  · refine (d.latch hr hs).mul ?_
    rw [bin, bin, ite_eq_left hr, ite_eq_left hr]
    have pat := blink_pattern bin_mem hs
    rw [bin_norm] at pat
    exact Close.pattern pat (by simpa using (d.clearance hr).2)

lemma strong (u : c.Seat a z) (v : c.Seat a z')
    (ht : c.OKTag t) (n : t.cue ≠ .probe) :
    Close δ 1 (c.atom a t 0 z) (c.atom a t 0 z') := by
  have env (hr : c.rinse) {k} (hk : k ≤ 64) :=
    Close.unit (u.envelope.norm hk) (v.envelope.norm hk) (d.room hr k hk)
  cases t with
  | one => exact env ht (by decide)
  | two => exact (env ht (by decide)).mul (d.latch ht (by decide))
  | clock i =>
    have l : 16+0 ≤ 64 := by decide
    exact (Close.unit ((u.lane i).norm l) ((v.lane i).norm l)
      (d.lane i _ l)).mul (d.selectors i l)
  | probe => exact (n rfl).elim

end Drift

variable [DecidableEq I] {B : Banner I J}

/-- Neighbor stability, via a middle mask level. -/
lemma Cellar.adjacent (h : c.Cellar a B) (hz' : z' ∈ B.S)
    (d : ‖B.cap (z-z')‖ < 1) : c.Adjacent a z z' := by
  intro t ht s hs m
  have le : s+1 ≤ 15 := by omega
  refine ((h.seat z').fold t).higher (by omega : s+1 < s+2) (by omega) ?_
  intro no
  have f := h.atom_foil ht le
  have e := h.thick.tiny f.nice (fun x hx => (f.jet x hx).norm) hz' d
  rw [add_sub_cancel, ((h.seat z).fold t).higher (by omega) le m, no, sub_zero, norm_one] at e
  exact lt_irrefl _ e

/-! ## Strengths -/

variable {w : Reset I} {q : Cue}

namespace Budget

variable (h : c.Budget a B w p) (hz : z ∈ B.S)
include h hz

/-- Control strong-slot gains using just rate, button and angle drift,
plus changes in the room masks (also in `Drift`). Multiply by pulse,
sum with short table length, and mix at the masks.
No dew (slope window) estimates enter here. -/
lemma control (hz' : z' ∈ B.S) (nn : 0 ≤ δ) (d : c.Drift a z z' δ)
    (rates : ∀ i, ∀ b ∈ (c.lane i).keys, ‖(c.lane i).rate b z.1 - (c.lane i).rate b z'.1‖ ≤ p * δ)
    (buttons : c.rinse → ‖w.1 z - w.1 z'‖ ≤ p * δ ∧ ‖w.2 z - w.2 z'‖ ≤ p * δ)
    (hq : c.Use q) :
    Close δ p (c.gain a w q z) (c.gain a w q z') := by
  have pat := pulse_pattern R_mem
  rw [R_norm] at pat
  have u := h.seat z
  have v := h.seat z'
  have raw (t) (ht : c.OKTag t) :
      Close δ p (c.raw a w t z) (c.raw a w t z') := by
    cases t <;> simp only [Script.raw, power, Angles.mode, single_dotProduct, one_mul]
    · have g := h.buttons ht
      exact Close.mul' ⟨(g.bound _ hz).1, (g.bound _ hz').1, (buttons ht).1⟩
        (Close.pattern pat (d.clearance ht).1)
    · have g := h.buttons ht
      exact Close.mul' ⟨(g.bound _ hz).2, (g.bound _ hz').2, (buttons ht).2⟩
        (Close.pattern pat (d.clearance ht).2)
    · rename_i i
      have pat := pulse_pattern (h.legal.beat_mem i)
      rw [h.legal.beat_norm] at pat
      have ni {x} (hx : x ∈ B.W) (r : 𝓡) :=
        (h.rate_slice hx i).mul (pat.reg.ni.after ((NearlyInternalOn.const r).sub
          ((beatCtr_ni (c := c) (i := i)).mono (subset_univ _))))
      refine Close.isum h.nn nn (h.legal.short i) (ni hz.1 _) (ni hz'.1 _) ?_
      intro b hb
      have f := h.rate i b hb
      exact Close.mul' ⟨(f.jet _ hz.1).norm, (f.jet _ hz'.1).norm, rates i b hb⟩
        (Close.pattern pat (by rw [sub_sub_sub_cancel_right, ← dotProduct_sub]; exact d.clock i))
    · exact .zero h.nn nn
  have piece (t) (ht : c.OKTag t) (n : t.cue ≠ .probe) :=
    (d.strong u v ht n).mul (raw t ht)
  by_cases qprobe : q = .probe
  · subst q; exact Close.zero h.nn nn
  rw [gains]
  cases q
  · exact piece _ hq qprobe
  · exact piece _ hq qprobe
  · exact Close.sum h.nn nn (fun _ => piece _ trivial qprobe)
  · contradiction

public lemma pair (hz' : z' ∈ B.S) : c.Pair a B w p z z' where
  narrow := h.adjacent hz'
  strength nn d n g _ hq := (h.control hz hz' nn d n g hq).dist

lemma gain_bound (hq : c.Use q) : ‖c.gain a w q z‖ ≤ p := by
  have d : c.Drift a z z 0 := by constructor <;> simp
  exact (h.control hz hz le_rfl d (by simp) (by simp) hq).left

lemma track (hq : c.Use q) : c.Track a w p z q where
  fold := (h.seat z).folds hq
  bound hs := ((h.seat z).folds hq).norm hs
  occupant _ := Seat.occupant hq
  strong ne := ⟨h.strength hq hz ne, h.gain_bound hz hq, by simpa [charge, ne] using h.cost hq hz⟩
  silent := h.silent hq hz

public lemma ward : c.Ward a w p z :=
  have d := h.seat z
  { track := h.track hz
    fold := fun _ => d.fold _
    unique := fun ht ht' e m m' => (d.hit ht m).unique (d.hit ht' m') e
    select := fun ht m s hs => (d.hit ht m).select s hs
    mode := fun ht m => d.mode ht m
    one := fun hr m => (d.hit (t := .one) hr m).room
    two := fun hr m =>
      have ⟨e, f⟩ := (d.hit (t := .two) hr m).one
      d.first w hr e f
    clock := fun {i} m => (d.hit (t := .clock i) trivial m).clockTag w
    probe := d.probeTag w
    envelope := fun _ => d.clearance w
    weak := ⟨h.weak hz, h.cost (q := .probe) trivial hz⟩
    open_plateau := d.plateau w }

end Budget

/-! ## Probe weight and billing

Each angular factor of a probe has square mass one when integrated
on its dedicated tick; multiplying these, in the slot order, leaves
a waveform of unit square mass on the torus.
-/

/-- Wave with square mass one, constant in later angles. -/
structure UnitWave (B : Banner I J) (n : Node J) (f : (I → 𝓡) → 𝓡) : Prop where
  weight : Isle.Weight (fun θ => f θ ^ 2) 1
  later : ∀ k, n ≤ (B.slot k).castSucc → ∀ θ t, f (θ + Pi.single k t) = f θ

namespace UnitWave

lemma seed (B : Banner I J) (n) : UnitWave B n (fun _ => 1) :=
  ⟨by simp only [one_pow]; exact Isle.Weight.const _, fun _ _ _ _ => rfl⟩

variable {k : I} {m : I → 𝓡} {D : ℝ} {N : Node J} {f : (I → 𝓡) → 𝓡}
  (h : UnitWave B (B.slot k).castSucc f)
include h

/-- Multiply by the next slot's factor: average its square to 1
on its distinguished tick (earlier factors constant there). -/
lemma add (hm : B.TickMark k m D) (lt : (B.slot k).castSucc < N)
    {g d C} (pat : Pattern d g C) (mass : intervalIntegral 0 1 (fun t => g t ^ 2) = 1)
    (x : 𝓡) :
    UnitWave B N (fun θ => f θ * g (m ⬝ᵥ θ - x)) := by
  constructor
  · simpa only [mass, one_mul] using pat.weight_mul h.weight k (h.later k le_rfl) hm.one x
  · intro l le θ t
    have lt' := lt.trans_le le
    rw [h.later l lt'.le, dotProduct_add, dotProduct_single,
      hm.here l (Fin.castSucc_lt_castSucc_iff.mp lt').ne', zero_mul, add_zero]

lemma bulb (hm : B.TickMark k m D) (lt : (B.slot k).castSucc < N)
    {l} (hl : l ∈ Ioc 0 (1/8)) (x : 𝓡) :
    UnitWave B N (fun θ => f θ * bulb l 0 (m ⬝ᵥ θ - x)) :=
  h.add hm lt (bulb_pattern hl (by decide)) (bulb_mass hl (by decide)) x

end UnitWave

namespace Cellar

variable (h : c.Cellar a B)
include h

private lemma start (i) :
    UnitWave B (B.slot a.clkTick).castSucc (fun θ => c.latchHat a 0 θ * c.binHat a i 0 θ) := by
  unfold latchHat binHat
  split
  next hr =>
    obtain ⟨l, r⟩ := h.clearance hr
    simpa using
      (((UnitWave.seed B _).bulb (h.single a.one)
        (Fin.castSucc_lt_castSucc_iff.mpr l) latch_mem 0).bulb
        (h.single a.two) (Fin.castSucc_lt_castSucc_iff.mpr r)
        bin_mem (offset R 2 (c.lane i).bin.val))
  next => simp only [one_mul]; exact UnitWave.seed B _

lemma unit (i b j) (hj : j ∈ c.mesh.keys) :
    UnitWave B (B.slot a.probeTick).succ (c.wave a i b j) := by
  unfold wave readHat
  simpa only [sub_zero] using
    (((h.start i).bulb (h.clock i) (Fin.castSucc_lt_castSucc_iff.mpr h.later)
      (h.legal.read_mem i) (c.probeCtr i b j)).add (h.probe i j hj) Fin.castSucc_lt_succ
      tone_pattern tone_mass 0)

/-- Squared amplitude for one probe tag: by the factorization and
unit square mass of `wave`, once averaged we retain just
the slope mesh factor (`mist`) and the spatial cutoffs (`fog`) squared. -/
lemma weight (w : Reset I) (x i b j v) (hj : j ∈ c.mesh.keys) :
    Isle.Weight
      (fun θ => v * (c.atom a (.probe i b j) 0 (x, θ) *
        c.carrier a w (.probe i b j) (x, θ)) ^ 2)
      (v * (c.mist j * c.fog i b j x)^2) := by
  simp only [← h.legal.factor]
  have aux (k : 𝓡) :
      Isle.Weight (fun θ => v * (k * c.wave a i b j θ)^2) (v * k^2) := by
    simpa only [mul_pow, ← mul_assoc, mul_one] using
      (h.unit i b j hj).weight.scale (v * k^2)
  exact aux _

variable {W : World I} {u : Isle W J} {slot : Slot J} {x : AsymptoticVector3}

/-- Meet the table billing premises:

* Coverage, partition, and agreement of masked pieces with the
  actual launch at each angle — `Seat.branches`, `unique`, `mix`.
* Chain multiplier and stress value — `Checks` by hypothesis.
* Expected weight of each piece — preceding lemma.

Level 1 masks partition at launch angles and can be used in the bill
(they are regular and jointly near-internal). Level 0 masks were used
for the signal launch itself. -/
public lemma billing (hx : x ∈ B.W) (bk : u.Book slot x B) {q v S}
    (g : c.Checks a u slot x q v S) : u.Bill slot x q (c.payout x v S) := by
  let w : Reset I := 0
  have dom (θ : I → 𝓡) : (x, θ) ∈ B.S := ⟨hx, trivial⟩
  have d (θ) := h.seat (x, θ)
  have amp (θ) := (g.song θ).trans (congrFun (h.legal.voices (a := a) w .probe) (x, θ))
  have higher (θ t) : c.atom a t 0 (x, θ) ≠ 0 → c.atom a t 1 (x, θ) = 1 :=
    ((d θ).fold t).higher (by decide) (by decide)
  refine c.table.bill bk
    (mask := fun e θ => c.atom a (tab e) 1 (x, θ))
    (piece := fun e θ => c.atom a (tab e) 0 (x, θ) * c.carrier a w (tab e) (x, θ))
    (v := fun e => v e.1 e.2.1 e.2.2)
    (S := fun e => S e.1 e.2.1 e.2.2)
    (weight := fun e => v e.1 e.2.1 e.2.2 * (c.mist e.2.2 * c.fog e.1 e.2.1 e.2.2 x)^2)
    g.multiplier
    ((h.atom_joint (by decide : 1 ≤ 15)).comp
      ((NearlyInternalOn.const x).prod NearlyInternalOn.id) (fun _ _ => dom _))
    ?_ ?_ ?_ (fun e he => h.weight w x _ _ _ _ he.2)
  · intro θ ne
    rcases (d θ).branches (q := .probe) trivial with ⟨t, r, p⟩ | n
    · cases t <;> cases p
      rename_i i b j
      have l := (amp θ).trans (r.mix 0 _)
      rw [l] at ne
      refine ⟨(i, b, j), ⟨r.ok, ne_zero_of_eq_one (higher _ _ (left_ne_zero_of_mul ne))⟩, ?_⟩
      rintro e ⟨he, m⟩
      have et := ((d θ).hit (t := tab e) he m).unique r rfl
      obtain ⟨_, _, _⟩ := e
      simpa [tab] using et
    · exact (ne ((amp θ).trans (n.mix 0 _))).elim
  · intro e he θ ne m
    have r := (d θ).hit (t := tab e) he m
    have l := (amp θ).trans (r.mix 0 _)
    have m0 : c.atom a (tab e) 0 (x, θ) ≠ 0 := by rw [l] at ne; exact left_ne_zero_of_mul ne
    exact ⟨higher _ _ m0, l, g.tag he ne m0⟩
  · intro e he θ ne
    have m := left_ne_zero_of_mul ne
    have r := (d θ).hit (t := tab e) he m
    exact ⟨ne_zero_of_eq_one (higher _ _ m), by rw [(amp θ).trans (r.mix 0 _)]; exact ne⟩

end Cellar
end

end Script
end PressureFeedback.ApertureScript

end

end OAI.MathematicalPhysics.NavierStokes
