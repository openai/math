module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sensors.Family
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sensors.Bridge
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sensors.Tape
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.GLift.CueAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sensors.Sign

/-!
# Sensor templates by sign thresholds
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Sensors
open EN Arith Real _root_.Filter _root_.Topology

variable {B : Base} {F : GField} {γ : Additive (PicZero F)}

/-- Sensor properties to pass through a trimmed ultrapower and return. -/
structure Approx (f : ℕ → Family B F) (γ : Additive (PicZero F)) (C : ℝ) : Prop where
  rank n : (f n).register.rank = 1
  neutral n : (f n).register.Neutral
  le (z) {l} : 0 ≤ l → ∀ n, (f n).cut z l ≤ (f n).base z
  near (z) {l} : 0 ≤ l → ∀ᶠ n in atTop, dist ((f n).cut z l) ((f n).base z) ≤ C * l
  cheap (z l) : ∀ᶠ n in atTop, -((f n).register.d ((f n).cut z l)) ≤ ↑(C * exp z.1)
  sep : ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop, δ ≤ dist ((f n).base 0) ((f n).base (0,γ))
  cont (ε : ℝ) : 0 < ε → ∀ᶠ t in 𝓝 (0 : Z F), ∀ z, ∀ᶠ n in atTop,
    dist ((f n).base z) ((f n).base (z+t)) ≤ ε
  power (z) {l j : ℝ} (s : Finset (FinPlace F)) (a : FinPlace F → ℕ) :
    C ≤ j → 0 < l → (∀ w ∈ s, Octave j w) →
    ∀ᶠ n in atTop, (∑ w ∈ s, ((f n).gap z l w (a w)) ^ 16) ≤ C

namespace Station

variable {S : Station F γ} {K : ℝ}

lemma Balanced.radii {W : WorldF F} {T : ℕ → Tape W} (h : S.Balanced K T) (z) :
    ∀ᶠ n in atTop, (T n).norm z ∈ Set.Icc (1/16) (S.amplitude ^ 2 + 1) := by
  filter_upwards [h.norm z, h.away z, h.similar z] with n m d e
  refine ⟨?_, m.trans (by linarith)⟩
  rw [abs_le] at e
  unfold Tape.norm at e ⊢
  unfold Tape.gap at d
  have f := dist_triangle ((T n).x z) 0 ((T n).x (z+S.shift))
  rw [dist_comm 0] at f
  nlinarith [pow_le_pow_left₀ dist_nonneg f 2,
    sq_nonneg (dist ((T n).x z) 0 - dist ((T n).x (z+S.shift)) 0)]

variable [HaveSun] [Full B.R] {N : Sky finiteKit B.R} (G : GLift N)

def sensor (T : Tape (sectorWorld F B N)) : Family B F where
  register := (G.row 1 T.lab).bdl
  cut z l := (G.flag 1 (T.x z)).ge l

variable [G.Good]

private lemma directed [GLift.CueAPI] (T : Tape (sectorWorld F B N))
    {t l : ℝ} (ht : 0 < t) (hl : 0 < l) (w : FinPlace F) (x y : Z F) :
    (sensor G T).dir w (l*t) ((sensor G T).cut x l) ((sensor G T).base y)
      ∈ Set.Icc 0 (dist (flow w t (T.x x)) (flow w t (T.x y))) := by
  let v := B.place F.toLField (.finite w)
  let h := v.canSpec.sp 0 (l*t) (G.row 1 T.lab).bdl
  have e := GLift.CueAPI.cuesAt G v 1 (T.x x) (T.x y) 0 l t 0 (l*t) hl ht (sub_zero _)
  simp only [zero_add, show (1 : PosReal).val = 1 from rfl, sqrt_one, one_mul] at e
  simp only [Family.dir, Arith.Place.len, ← sub_div]
  change gap (h ((G.flag 1 (T.x x)).ge l)) (h ((G.flag 1 (T.x y)).ge 0)) / v.weight ∈ _
  exact ⟨div_nonneg (gap_nonneg ..) v.weight_pos.le, e⟩

lemma sensor_power [GLift.CueAPI] (T : Tape (sectorWorld F B N)) (z : Z F)
    {l : ℝ} (hl : 0 < l) (w : FinPlace F) (a : ℕ) :
    ((sensor G T).gap z l w a)^16 ≤ (2:ℝ)^16 * (T.step z w a)^8 := by
  have ht := time_pos z w
  have p := directed G T ht hl w z (z + a • Δ w)
  have q := directed G T ht hl w (z + a • Δ w) z
  rw [dist_comm] at q
  rw [Tape.step, ← pow_mul, show 2 * 8 = 16 from rfl, ← mul_pow]
  simp only [Family.gap, ← mul_div_assoc, two_mul]
  exact pow_le_pow_left₀ (div_nonneg (add_nonneg p.1 q.1) ht.le)
    (div_le_div_of_nonneg_right (add_le_add p.2 q.2) ht.le) _

private lemma sensor_degree (T : Tape (sectorWorld F B N)) (z : Z F)
    (hx : 1/16 ≤ T.norm z) (l : ℝ) {C : ℝ} (hc : 0 ≤ C) (h : T.price z ≤ C) :
    -((sensor G T).register.d ((sensor G T).cut z l)) ≤ ↑(Sign.cold * C) := by
  have p : T.x z ≠ 0 := fun e => by norm_num [Tape.norm, e] at hx
  refine (G.level 1 (T.x z) p l).le.trans ?_
  rw [show (1 : PosReal).val = 1 from rfl, EReal.coe_one, one_mul, one_mul, EReal.coe_mul]
  exact mul_le_mul_of_nonneg_left h
    (EReal.coe_nonneg.mpr (ProbabilityTheory.gaussianPDFReal_nonneg ..)) |>.trans
    (mul_le_mul_of_nonneg_right (EReal.coe_le_coe_iff.mpr (Sign.pdf hx l))
      (EReal.coe_nonneg.mpr hc))

open Sign

private theorem Balanced.approx [GLift.CueAPI] {C : ℝ} (hc : cold ≤ C)
    (hc' : cold * S.feeScale K ≤ C)
    (hj : ∀ j, C ≤ j → S.ShiftOK j)
    (hp : (2:ℝ)^16 * stepsBound (S.cap K) ≤ C)
    {T : ℕ → Tape (sectorWorld F B N)} (h : S.Balanced K T) :
    Approx (fun n => sensor G (T n)) (S.sys.k • γ) C where
  rank n := G.dim ..
  neutral n := G.neutral ..
  le _ _ hl n := (G.flag ..).ge_antitone hl
  near z _ hl := (h.radii z).mono fun _ r =>
    (level G _ r.1 hl).trans (mul_le_mul_of_nonneg_right hc hl)
  cheap z l := ((h.radii z).and (h.price z)).mono fun n e =>
    (sensor_degree G (T n) z e.1.1 l (mul_nonneg (exp_pos _).le (S.scale_pos K).le) e.2).trans
      (EReal.coe_le_coe_iff.mpr (by
        rw [mul_comm (exp _), ← mul_assoc]
        exact mul_le_mul_of_nonneg_right hc' (exp_pos _).le))
  sep := by
    refine ⟨peak (S.amplitude ^ 2 + 1) ^ 2, pow_pos (peak_pos (by positivity)) _, ?_⟩
    filter_upwards [h.radii 0, h.radii S.shift, h.away 0, h.similar 0] with n x y d e
    rw [zero_add] at d e
    have p : (0:ℝ) < 1/16 := by norm_num
    exact separated G _ _ ⟨p.trans_le x.1, x.2⟩ ⟨p.trans_le y.1, y.2⟩ d e
  cont ε he := by
    let δ := ε / (2 * (cold+1))
    have pos : 0 < 2 * (cold+1) := by linarith [cold_pos]
    have dp : 0 < δ := div_pos he pos
    filter_upwards [h.near (pow_pos dp 2)] with t ht z
    filter_upwards [h.radii z, h.radii (z+t), ht z] with n x y d
    exact (close G _ _ x.1 y.1 dp ((sq_le_sq₀ dist_nonneg (sq_nonneg δ)).mp d)).trans
      (le_of_eq (mul_div_cancel₀ _ pos.ne'))
  power z _ j s a jc hl hs := by
    filter_upwards [h.power z (hj j jc) hs a] with n hn
    refine (le_trans ?_ (mul_le_mul_of_nonneg_left hn (by positivity))).trans hp
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun _ _ => sensor_power G _ z hl _ _

/-- Uniform eventual threshold chosen before the arithmetic. -/
theorem approximate [GLift.CueAPI] (S : Station F γ) (K : ℝ) :
    ∀ᶠ C in atTop, ∀ {B : Base} [Full B.R] {N : Sky finiteKit B.R}
      (G : GLift N) [G.Good] {T : ℕ → Tape (sectorWorld F B N)}, S.Balanced K T →
        Approx (fun n => sensor G (T n)) (S.sys.k • γ) C := by
  obtain ⟨J, hJ⟩ := eventually_atTop.mp S.shiftOK
  filter_upwards [eventually_ge_atTop cold, eventually_ge_atTop (cold * S.feeScale K),
    eventually_ge_atTop J,
    eventually_ge_atTop ((2:ℝ)^16 * stepsBound (S.cap K))]
    with C c c' j p B _ N G _ T h
  exact h.approx G c c' (fun _ l => hJ _ (j.trans l)) p

end Station
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Sensors
