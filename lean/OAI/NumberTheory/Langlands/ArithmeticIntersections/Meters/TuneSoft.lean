module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Beam.BeamSoft
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.ReadingGlowProof

/-!
# Tuning the drawer
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

variable {rawFog : UFrame ℕ} [RawFree rawFog]

open Measurements Story Epoch Drawer Filter Real
open scoped Topology

def drift (σ : Rise) (a b : ℝ) (n : ℕ) := latchIntegral σ a b (·^n)

lemma drift_top {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    {r : ℕ → Rise} (hr : Tendsto (fun n => (r n).val) atTop atTop) (k : ℕ) :
    Tendsto (fun n => drift (r n) a b k) atTop (𝓝 (log (b/a))) := by
  have t := latch_mean k (fun _ => 0) continuous_const (fun _ => ⟨le_rfl,zero_le_one⟩)
    ha (ha.trans_le hab) hr
  simp only [sub_zero,one_pow,MeasureTheory.setIntegral_const,
    Real.volume_real_Ioc_of_le (neg_le_neg (log_le_log ha hab)),smul_eq_mul,
    mul_one,neg_sub_neg] at t
  rw [log_div (ha.trans_le hab).ne' ha.ne']
  exact t

variable [VerticalSystem]

def mellow (l : Listener) (x : Cube) (σ : Rise) (m t : ℝ) : l.r.Clip (fun _ => x.lab) :=
  fun s => putRead (l.r.c s) l.r.ap (x.radio ((l.e s).ang _)) σ x.a x.b 0 m t

def softTone (l : Listener) (x : Cube) (σ : Rise) (m t : ℝ)
    {J} (d : Drawer J) : l.r.Clip (fun _ => x.lab) :=
  mellow l (x.dil (width d)) σ (reds m d) (reds t d)

variable [TestAPI] [Pricing] {E : Finset Nat.Primes} (l : Listener)
  (x : Cube) (h : x.Valid E) (hp : l.p ∈ E) (σ : Rise)

include h hp

theorem mellow_glow :
    l.r.Glow (fun _ => 1) (mellow l x σ) (x.q * drift σ x.a x.b 2)
      (x.q * drift σ x.a x.b 1) (vol x.lab) :=
  ((x.beam (fun s => (l.e s).ang _) h hp).soften σ).glow l.r

theorem soft_drawn (J) :
    l.r.Drawn J x.lab (fun d m t => softTone l x σ m t d)
      (x.q * drift σ x.a x.b 2) (x.q * drift σ x.a x.b 1) where
  zero d m := by
    rw [softTone, show reds 0 d = 0 by simp [reds]]
    exact ((Cube.beam _ (fun s => (l.e s).ang _) (h.dil (positive d)) hp).soften σ).zero ..
  glow d := by
    have g := mellow_glow l _ (h.dil (positive d)) hp σ
    let y := x.dil (width d)
    have e (n) : drift σ y.a y.b n = drift σ x.a x.b n :=
      latchIntegral_dilate _ σ h.a_pos h.lt.le (positive d)
    rw [e,e] at g
    exact g.scaled (red_pos d).le

variable {m t : ℝ} (hm : 0 ≤ m) (ht : 0 ≤ t)
include hm ht

lemma mellow_curve : l.r.Curve (fun _ => 1) (l.r.cube l.e x m t) (mellow l x σ m t)
    (x.q * (t^2 * deficit σ x.a x.b)) := by
  have g := (x.beam (fun s => (l.e s).ang _) h hp).soft_error l.r σ rfl (Beam.ok_mode hm ht)
  rw [← Beam.sound_eq, ← Beam.sound_eq] at g
  exact g

lemma soft_curve {J} (d : Drawer J) : l.r.Curve (fun _ => 1)
    (l.r.tone l.e x m t d) (softTone l x σ m t d) (red d ^ 2 * (t^2 * (x.q * deficit σ x.a x.b))) := by
  let y := x.dil (width d)
  have e : deficit σ y.a y.b = deficit σ x.a x.b :=
    latchIntegral_dilate (fun z => (1-z)^2) σ h.a_pos h.lt.le (positive d)
  rw [show _ * (t^2 * _) = y.q * ((reds t d)^2 * deficit σ y.a y.b) by
    rw [e,show y.q = x.q from rfl, reds]; ring]
  exact mellow_curve l _ (h.dil (positive d)) hp σ
    (mul_nonneg hm (red_pos d).le) (mul_nonneg ht (red_pos d).le)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
