module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Fill.Dressing.Launch

import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinCoeffAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinInputCalc
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.WaveCoeffAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdFillClockAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.AccSlot
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.VDom
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ladder.EpochRatePrice
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Gain for exterior constraint repair

Complete the localized repair of X.Spool / X.Launch. For the emitter
metric the repair equation is now automatic up to negligible errors:
if active, use the wave-metric equation from local repair (metrics
differ negligibly); otherwise both the repair and the wave are
negligible. Take care with normalization (`mixed` to unmix).
Apply the inlet shutter to these chart outputs (ineffective here),
and launch on the torus. Also transfer to finished host.

Main results `Cor.gain`, `Parcel.post`, for `corX_gain`.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Fill.Dressing

set_option autoImplicit false
open scoped Accelerate FastAdditive

open scoped Dominance Price
open ER Cyl Ribbon Wave

variable [Epoch] {s : Side} {y : ℋ (X 4)} {u : ℋ VecF} {a c : ℝ}

/-! ## Constraint acceleration -/

lemma to_two (h : H.Sym 5 c u y) {w : List (Fin 4)} (hw : w.length ≤ 2) :
    H.Bd (c+10) (pds w u y) := by
  have e : (w.length : ℝ) ≤ 2 := by exact_mod_cast hw
  exact (h.kword w).mono (by price only [e])

lemma to_acc (h : H.Sym 5 c u y) {k : ℋ (Coeff (Fin 4))} (g : H.Bd a k) :
    H.Bd (a+(c+10)) (k.acc u y) := by
  simp only [Coeff.acc_slots]
  exact .sum _ fun s _ => .of_dom <|
    (g.dom.bilinear (to_two h s.length_part).dom s.form).trans (by dominance only)

namespace Seated
variable [Bed] {g g' : ℋ TenF} (h : Seated y s 5 g)
include h

lemma current : Ev (Temporal (unpack (g y))) := by
  obtain ⟨_, t, v⟩ := h.temp
  exact v.ev (temporal_eventually t)

variable [Postage]

lemma cw : H.Bd (due 5) ((stationX s).cWave g y) :=
  Gauge.Sym.kval (h.send Postage.coeff)

lemma acc (k : H.Sym 5 c u y) :
    H.Bd (due 5 + (c + 10)) ((stationX s).cF g u y) := by
  have t : 0 ≤ due 5 := by
    have := Epoch.big_pos 0
    unfold due
    positivity
  have d := (to_two k (w := [0, 0]) le_rfl).mono (le_add_of_nonneg_left t)
  apply (d.sub (to_acc k h.cw)).congr
  evt [h.current, k.uc 2 le_top] with ht ku
  exact ((stationX s).cF_eq_acc ht ku).symm

lemma acc_zero (k : ∀ d, H.Sym 5 d u y) :
    H.Negl ((stationX s).cF g u y) :=
  fun d => (h.acc (k (d - due 5 - 10))).mono (by apply le_of_eq; ring)

lemma mixed_zero (k : ∀ d, H.Sym 5 d u y) :
    H.Negl (mixed s g u y) := by
  unfold mixed
  dominance only [h.acc_zero k, h.ratio_blot.kval]

variable (h' : Seated y s 5 g') (d : ∀ a, H.Sym 5 a (g' - g) y)
include h' d

lemma cw_diff : H.Negl ((stationX s).cWave g' y - (stationX s).cWave g y) :=
  h.change_output h' d Postage.coeff

lemma acc_diff (k : H.Sym 5 c u y) :
    H.Negl ((stationX s).cF g' u y - (stationX s).cF g u y) := by
  intro a
  apply (((to_acc k (h.cw_diff h' d (a - (c+10)))).mono (sub_add_cancel ..).le).neg).congr
  evt [h.current, h'.current, k.uc 2 le_top] with ht ht' ku
  rw [(stationX s).cF_eq_acc ht ku, (stationX s).cF_eq_acc ht' ku, Coeff.sub_acc]
  abel

lemma mixed_diff (k : H.Sym 5 c u y) :
    H.Negl (mixed s g' u y - mixed s g u y) :=
  h.change_mixed h' d (h.acc k) (h.acc_diff h' d k)

end Seated

/-! ## Dispatching repaired fields -/

variable [Underway] [Ladder] {b : ℝ}

def unmix [Cur] (s : Side) : ScalF := (ratio s (pilot.g s))⁻¹

lemma unmix_glint (p : Range b) (s : Side) : Glint s b 0 (unmix s) where
  per := by
    evt [pilot_ok.cocycle] with k
    intro z
    simp only [unmix, ratio, byWall, byMix, Pi.inv_apply, k.periodic s z, mix_periodic s Δ z]
  blot hy := ((pilot_ok.raw_seat s (hy.mono fun h => quay_tube _ h)).inv_blot).kcost p.rise

namespace Repair
open scoped VDom
open Latch

variable {f r : ℋ VecF}
variable (h : Repair s a b c f r u) (hy : OnDeck y s)
include h hy

lemma recovered {d : ℝ} (k : H.Sym 5 d f y) :
    H.Negl (mixed s (pilot.g s) r y -
      (mixed s (pilot.g s) f y - mixed s (emit pilot s) f y) - u y) := by
  have t := pilot_ok.emit_seat s hy.cyl
  by_cases m : Active Δ pilot s y
  · obtain ⟨_, _, v⟩ := m
    have g := v.wave_seat.mixed_diff t (v.peeled_emit hy) k
    vdom [h.error v hy, g]
  · have g := pilot_ok.raw_five s hy.cyl
    have q := h.tail hy (.inr m)
    have w : H.Negl (u y) := fun c => (q c).2.kval
    vdom [g.mixed_diff t (pilot_ok.off_emit hy.dock m) k,
      g.mixed_zero (fun c => (q c).1.kcost (by norm_num)), w]

/-- Return to acceleration normalization for the raw host; mixed
normalization of the corrected acceleration explains the factor. -/
lemma unmixed {d : ℝ} (k : H.Sym 5 d f y) :
    H.Negl ((stationX s).cF (pilot.g s) r y -
      ((stationX s).cF (pilot.g s) f y -
       factor pilot s y • (stationX s).cF (emit pilot s) f y +
       unmix s y • u y)) := by
  have t := pilot_ok.raw_seat s hy.cyl
  intro e
  have b : H.Bd 0 (ratio s (pilot.g s) y)⁻¹ := t.inv_blot.kval
  apply ((b.smul (h.recovered hy k e)).mono (zero_add _).le).congr
  evt [t.ratio_ne] with ne
  rw [smul_sub, smul_sub, smul_sub, mixed, mixed, mixed,
    inv_smul_smul₀ ne, inv_smul_smul₀ ne, smul_smul, sub_sub]
  rfl

variable {a' : ℝ} (e : a' < a)
include e

/-- Closing the shutters early produces negligible change by the
envelope property. -/
lemma close :
    H.Negl ((stationX s).cF (pilot.g s) (launch (shut s a' a • r)) y -
      (stationX s).cF (pilot.g s) r y) ∧
    H.Negl (launch (shut s a' a • (unmix s • u)) y - unmix s y • u y) := by
  by_cases t : Ev (a ≤ startX s y)
  · have q (f : ℋ VecF) : Ev (Filter.EventuallyEq (nhds y) (launch (shut s a' a • f)) f) := by
      evt [launch_here hy (shut s a' a • f), shut_on e t] with g j
      filter_upwards [g, j] with z gz jz
      rw [gz, Pi.smul_apply', jz, Pi.one_apply, one_smul]
    constructor
    · exact Scale.Negl.zero.congr ((q r).mono fun g => (sub_eq_zero.mpr (cF_congr _ _ g)).symm)
    · exact Scale.Negl.zero.congr ((q _).mono fun g => (sub_eq_zero.mpr g.self_of_nhds).symm)
  have g := h.tail hy (.inl ((Ev.not_iff.mpr t).mono fun t => (lt_of_not_ge t).le))
  have f := (shut_glint s a' a).blot hy.quay
  have j := pilot_ok.raw_five s hy.cyl
  constructor
  · have k d := (g d).1.kcost (show (2 : ℝ) ≤ 5 by norm_num)
    refine (j.acc_zero (fun d => ?_)).sub (j.acc_zero k)
    exact ((f.kcost (by norm_num)).ksmul₀ (k d)).congr (launch_here hy _)
  · have b : H.Bd 0 (unmix s y) := j.inv_blot.kval
    have w : H.Negl (u y) := fun d => (g d).2.kval
    have q : Ev (launch (shut s a' a • (unmix s • u)) y =
        shut s a' a y • unmix s y • u y) :=
      (launch_here hy _).mono fun g => g.self_of_nhds
    dominance only [b, f.kval, w, q]

lemma closed {d : ℝ} (k : H.Sym 5 d f y) :
    H.Negl ((stationX s).cF (pilot.g s) (launch (shut s a' a • r)) y -
      ((stationX s).cF (pilot.g s) f y -
       factor pilot s y • (stationX s).cF (emit pilot s) f y +
       launch (shut s a' a • (unmix s • u)) y)) := by
  obtain ⟨k₁, k₂⟩ := h.close hy e
  vdom [k₁, k₂, h.unmixed hy k]

end Repair

/-- Torus outputs of repair. -/
structure Parcel (s : Side) (a b c : ℝ) (f r u : ℋ VecF) : Prop where
  cor : Cor s a b (c-0.1) r
  ready : Ev (PerX Δ u ∧ StartsX s a u)
  band : (View.all H _).Band 0 b (c-0.1) u
  exactness {y : ℋ (X 4)} : OnDeck y s →
    H.Negl ((stationX s).cF (pilot.g s) r y -
      ((stationX s).cF (pilot.g s) f y -
       factor pilot s y • (stationX s).cF (emit pilot s) f y + u y))

variable {a' : ℝ} {f r : ℋ VecF}

omit [Underway] [Ladder] in
lemma Cor.blot (h : Cor s a b c f) (y : ℋ (X 4)) :
    H.Sym 5 (c+10) f y :=
  h.band.all_sym (by norm_num) y

open Latch in
theorem Cor.gain (h : Cor s a b c f) (p : Range b) (e : 1 ≤ a') (g : a' < a) (top : a ≤ 1.4) :
    ∃ r u : ℋ VecF, Parcel s a' b c f r u := by
  obtain ⟨z, g', g⟩ := exists_between g
  obtain ⟨r, u, k⟩ := repair p h (e.trans g'.le) g top
  have w := (shut_glint s a' z).mono p.nn le_rfl
  have w' := w.mono (show b ≤ 2 by price only [p.small]) le_rfl
  have t := shut_start s g'
  have flight := (w.scale ((unmix_glint p s).scale k.slow)).flight (t.scale _) e p.nn
  have le : c-0.72 ≤ c-0.1 := by price only
  refine ⟨_, _, ?_, flight.1, flight.2.mono le_rfl le_rfl le, fun hy => k.closed hy g' (h.blot _)⟩
  exact cor_launch ((w'.scale k.repair).mono le_rfl le) (t.scale _)
    ((k.code.scale p w).mono le_rfl le) e

omit [Ladder] in
lemma OnDeck.see (hy : OnDeck y s) (c : Climate) :
    Ev (Mirror s y) :=
  (zone_mirror c _ hy (by norm_num) small_pad).mono fun g => g.self_of_nhds

theorem Parcel.post (k : Parcel s a' b c f r u) (h : Cor s a b c f) (n : Climate)
    (hy : OnDeck y s) :
    H.Negl (s.region.frozen.cF s.region.host r y -
      (s.region.frozen.cF s.region.host f y -
       factor pilot s y • s.region.frozen.cF (gX s) f y + u y)) := by
  have b := hy.cyl
  have d {c : ℝ} {u : ℋ VecF} (q : H.Sym 5 c u y) := (pilot_ok.raw_five s b).acc_diff
    ((pilot_ok.finish_seat s b).widen (by price only [pilot_ok.slope_cap]))
    (mellow_blot s b 5) q
  apply (((k.exactness hy).add (d (k.cor.blot y))).sub (d (h.blot y))).congr
  evt [hy.see n] with m
  rw [emission, host_link, m.cF, m.cF, m.cF]
  abel

lemma factor_band (s : Side) :
    (View.of H (zoneX s 0.8 macroX)).Band 0 5 5 (factor pilot s) := by
  apply View.Band.of_sym
  intro y hy
  simp only [View.of, one_mul]
  exact (pilot_ok.factor_blot (onDeck_of_zone hy)).kmono (by norm_num)

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Fill.Dressing
