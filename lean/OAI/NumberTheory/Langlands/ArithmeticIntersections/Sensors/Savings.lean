module

import OAI.NumberTheory.Langlands.EntropyTensorBasic
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sensors.Forecast
import OAI.NumberTheory.Langlands.EN.Clear
import OAI.NumberTheory.Langlands.EN.Solar.SolarJ
import OAI.NumberTheory.Langlands.EN.EShift
import OAI.NumberTheory.Langlands.Fr.Twin
import OAI.NumberTheory.Langlands.Merge

/-!
# Savings at a split place
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Sensors
open EN Lab SensorSample _root_.NumberField Real
open LatticeModifications ArithmeticShtukas.Pulse Fr Fold Meters
open _root_.Filter
variable {F : GField} {A C : Letter} {w : FinPlace F} {I J : Band}
  {y : A → 𝓞 F} {b : ℕ}
variable {W : WorldF F} {d : Seed W} {t : ℝ}

lemma saving [Standard W] {x x' z : State W.gen A} (e : z = coneAdd x x')
    {a a' : ℝ} (hx : W.height x ≤ ↑a) (hx' : W.height x' ≤ ↑a')
    (s : Finset (FinPlace F)) (c : FinPlace F → ℝ)
    (h : ∀ w ∈ s, ∃ u : State (W.loc w) A, c w ≤ W.wt w *
      ((W.sun w).J x u + (W.sun w).J x' u - (W.sun w).J z u)) :
    W.height z ≤ ↑(a + a' - ∑ w ∈ s, c w) := by
  choose! u hu using h
  let g (v : State W.gen A) := ∑ w ∈ s, W.wt w * (W.sun w).J v (u w)
  have gp : GoodCost (fun v => W.height v - ↑(g v)) := by
    apply (WorldLaw.goodCost W A).sub_of_convex g
    · unfold g; fun_prop
    · simp [g]
    · intro v r hr
      unfold g
      simp only [Solar.J_dilate _ _ _ hr.le, Finset.mul_sum, mul_left_comm r]
    · exact WorldLaw.convex A s u
  have lower : ∑ w ∈ s, c w ≤ g x + g x' - g z := by
    unfold g
    simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← mul_add, ← mul_sub]
    exact Finset.sum_le_sum hu
  have q := gp.coneAdd_le x x'
  rw [← e, sub_coe_sub_coe, sub_coe_le_sub_coe] at q
  refine (q.trans (add_le_add_left (add_le_add hx hx') _)).trans ?_
  rw [← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff]
  linarith

def fee (w : FinPlace F) : ℝ := log w.q / w.q

lemma clock_pos (w : FinPlace F) : 0 < log w.q :=
  log_pos (by exact_mod_cast w.one_lt_q)

variable [Standard W] [Seed.Good d] [EchoKit] {Q : Query W}

namespace Installed

variable (k : Installed d Q)
include k

lemma charge_low (h : Witness w y I b) (g : Witness w y J b) (ht : 0 ≤ t) :
    twin 1 (frame w.p.val I) (frame w.p.val J) t ≤
      (W.sun w).J (Q.q y I) (d.ray h.split y J t) := by
  simpa only [one_mul] using! (d.laws h.split y).J_le
    (d.receive h) (d.receive g) ((k h.lit).dir h) ht

lemma charge_eq (h : Witness w y I b) (g : Witness w y J b)
    (e : J ≤ I) (ht : 0 ≤ t) :
    (W.sun w).J (Q.q y I) (d.ray h.split y J t) = t * J.len := by
  have L := d.laws h.split y
  have a := L.J_eq (d.receive h) (d.receive g)
    ((d.receive h).common (Fold.sub _ e)) ((k h.lit).dir h) ht
  rw [one_mul, L.twin_sub (Fold.inside _ I) (Fold.inside _ J) ht (Fold.sub _ e _)] at a
  rw [← Fold.rate w.p.val g.len]
  exact a

lemma charge_small {K : Band} (e : Stitch I J K) (h : Witness w y K b)
    (hj : J.len ≤ log w.q) (low : log w.q ≤ I.len) :
    ∃ u : State (W.loc w) A, fee w * J.volume ≤
      (W.sun w).J (Q.q y I) u + (W.sun w).J (Q.q y J) u - (W.sun w).J (Q.q y K) u := by
  have hi := h.shorten e.hi (Band.len_mono e.le_left)
  have gj := h.shorten e.hj (Band.len_mono e.le_right)
  rw [fee, h.split.q_eq_p]
  rw [h.split.q_eq_p, Band.len] at hj low
  let t := log w.p.val * exp (J.hi - log w.p.val)
  have ht : 0 ≤ t := mul_nonneg (by rw [← h.split.q_eq_p]; exact (clock_pos w).le) (exp_pos _).le
  refine ⟨d.ray h.split y I t, ?_⟩
  rw [k.charge_eq hi hi le_rfl ht, k.charge_eq h hi e.le_left ht, add_sub_cancel_left]
  refine le_trans ?_ (k.charge_low gj hi ht)
  rw [twin_comm]
  exact Fold.rebate _ e.hj hj (by linarith [e.mid]) (by linarith [e.mid]) ht le_rfl

lemma charge_large [PredictionResults] (y : A → 𝓞 F) {z : C → 𝓞 F} (h : Witness w z I 1) :
    ∃ v : State (W.loc w) C, log w.q * I.volume ≤ (W.sun w).J
      (Q.q (pad (fun i => w.q * y i) z) I) (0 ⊗ₑ v) := by
  rw [h.split.q_eq_p]
  let r := (w.p.val : ℝ)
  let J : Band := ⟨I.lo + log r, I.hi + log r⟩
  have rr : 1 < r := by unfold r; exact_mod_cast w.p.property.one_lt
  have eq : J.len = I.len := add_sub_add_right_eq_sub ..
  have hl : I.len ≤ log r := by simpa [h.split.q_eq_p] using h.cover
  have gj := h.shorten (eq.symm ▸ h.len) eq.le
  let yp := fun i => w.p.val * y i
  have gj' := gj.prepend yp
  let t := log r * exp J.lo
  have ht : 0 ≤ t := mul_nonneg (log_pos rr).le (exp_pos _).le
  refine ⟨d.ray h.split z J t, ?_⟩
  have e : d.ray h.split (pad yp z) J t = 0 ⊗ₑ d.ray h.split z J t := by
    apply d.detect gj' ht (Seed.pilot gj) ((lowAll_zero _ _).tens (d.low_ray gj ht))
    · rw [dist_tens_zero_sq, d.size_ray gj ht]; simp
    · have me : textMap h.split 1 (pad yp z) = (textMap h.split 1 z).comp (.snd ..) := by
        ext i
        change listenAt h.split 1 (w.p.val * y i.1 + z i.2) = _
        rw [map_add, listen_prime, zero_add]; rfl
      rw [me, emit_snd_iff]
      exact d.emits gj ht (Seed.pilot gj)
  rw [← e]
  refine le_trans ?_ (k.charge_low (h.prepend yp) gj' ht)
  have eV : log r / r * J.volume = log r * I.volume := by
    have rp : 0 < r := by linarith
    simp only [J, Band.volume, exp_add, exp_log rp]
    field_simp
  rw [← eV]
  apply Fold.rebate _ gj.len (eq.le.trans hl)
  · exact (add_sub_cancel_right ..).ge
  · exact (add_sub_cancel_right ..).le
  · exact ht
  · refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (log_pos rr).le
    exact sub_le_comm.mp (eq.le.trans hl)

end Installed

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Sensors
