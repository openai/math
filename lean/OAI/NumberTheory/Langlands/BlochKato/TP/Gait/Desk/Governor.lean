module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.AxleGear
public import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Echo.Dial
public import OAI.NumberTheory.Langlands.BlochKato.TP.Amp.Tuning
import OAI.NumberTheory.Langlands.BlochKato.TP.Scale.Ball

/-!
# Tolerance governors

Comparisons in the two drive regimes, including slack for any
constant-factor change of tolerance.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Desk

open scoped Echo.High

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

open Amp Scale Filter Studio

abbrev freq (k : ℕ → ℕ) (n : ℕ) := dy (k n)
abbrev charge (k : ℕ → ℕ) (w : HZ) := (Echo.Factor (freq k) * w).intReal

private lemma wheel (p : ℕ) : (1 : ℝ) ≤ Echo.factor p := by
  change (1 : ℝ) ≤ ((2 ^ _ : ℕ) : ℝ)
  exact_mod_cast one_le_pow₀ (one_le_two : (1 : ℕ) ≤ 2)

private lemma one_le_drawbar (p : ℕ) : 1 ≤ drawbar p :=
  one_le_mul_of_one_le_of_one_le (wheel p) (fuzz_one_le p)

private lemma one_le_factor (p : ℕ → ℕ) : 1 ≤ (Echo.Factor p).intReal := by
  unfold Echo.Factor
  ultra with n
  simpa using wheel (p n)

lemma cast_gain (p : ℕ → ℕ) :
    (uf.cls fun n => (Gait.gain (p n) : ℤ)) = uf.cls fun n => Amp.gain (p n) := by
  ultra with n
  simp [Gait.gain, Amp.gain]

variable {K : Type} [Group K] [TopologicalSpace K] (l : ℕ → Label K) (k : ℕ → ℕ)

abbrev roomAt (n : ℕ) := play (freq k n) * (l n).knob (freq k n)
abbrev billAt (n : ℕ) := drawbar (freq k n) * (l n).knob (freq k n)

private lemma knob (a : Label K) (p : ℕ) :
    1 ≤ a.knob p ∧ a.knob p ≤ Real.exp ((p : ℝ) / 100) := by
  have h : 1 ≤ max (1:ℝ) a.h := le_max_left _ _
  exact ⟨Real.one_le_exp (by positivity),
    Real.exp_le_exp.mpr (div_le_self (by positivity) h)⟩

private lemma bill_factor :
    uf.cls (billAt l k) = (Echo.Factor (freq k)).intReal * uf.cls (roomAt l k) := by
  unfold Echo.Factor
  ultra with n
  rw [Int.cast_natCast, ← mul_assoc]
  rfl

lemma billed (n : ℕ) : 1 ≤ billAt l k n :=
  one_le_mul_of_one_le_of_one_le (one_le_drawbar _) (knob _ _).1

lemma room_nn (n : ℕ) : 0 ≤ roomAt l k n :=
  mul_nonneg (fuzz_pos _).le (zero_le_one.trans (knob _ _).1)

private lemma room_lower : fuzziness k ≤ uf.cls (roomAt l k) := by
  unfold fuzziness
  ultra with n
  exact le_mul_of_one_le_right (fuzz_pos _).le (knob _ _).1

private lemma room_upper :
    uf.cls (roomAt l k) ≤ fuzziness k * (oct k / 100).exp := by
  unfold fuzziness oct
  ultra with n
  refine mul_le_mul_of_nonneg_left ((knob _ _).2.trans_eq ?_) (fuzz_pos _).le
  simp [freq, dy]

variable {k} {z : HZ}

private lemma banked (hi : High k) :
    (oct k / 50).exp * fuzziness k ≤ (overdrive k).intReal := by
  growth +allPairs unfold [fuzz, overdrive, beat] [hi, huge_N]

private lemma slack (hi : High k) (hz : Den z) (C : ℝ) (hc : 1 ≤ C) :
    uf.std C * uf.cls (roomAt l k) ≤ (overdrive k * z).intReal := by
  refine (mul_le_mul_of_nonneg_left (room_upper l k) (by growth [hc])).trans ?_
  rw [intReal_mul]
  refine le_trans ?_ (le_mul_of_one_le_right (by growth [overdrive_pos k]) hz.one_le)
  refine le_trans ?_ (banked hi)
  rw [mul_comm (fuzziness k), ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (fuzziness_pos k).le
  growth +allPairs [hi, hc, huge_N]

lemma room_high (hi : High k) (hz : Den z) :
    uf.cls (roomAt l k) ≤ (overdrive k * z).intReal := by
  exact (one_mul _).symm.le.trans (slack l hi hz 1 le_rfl)

lemma bill_high (hi : High k) (hz : Den z) (C : ℝ) (hc : 1 ≤ C) :
    uf.cls (fun n => C * billAt l k n) ≤ charge k (overdrive k * z) := by
  change uf.std C * uf.cls (billAt l k) ≤ _
  rw [charge, bill_factor, intReal_mul, mul_left_comm]
  exact mul_le_mul_of_nonneg_left (slack l hi hz C hc)
    (zero_le_one.trans (one_le_factor _))

lemma room_probe (lo : Probe k) (c) (qp : QP c) :
    c * (overdrive k).intReal ≤ uf.cls (roomAt l k) :=
  (lo.qp_overdrive qp).trans (room_lower l k)

lemma bill_probe (lo : Probe k) (C : ℝ) (hc : 1 ≤ C) (c) (qp : QP c) :
    c * charge k (overdrive k) ≤ uf.cls (fun n => billAt l k n / C) := by
  change _ ≤ uf.cls (billAt l k) / uf.std C
  rw [le_div_iff₀' (by growth [hc] : 0 < uf.std C), ← mul_assoc, charge, bill_factor,
    intReal_mul, mul_left_comm]
  exact mul_le_mul_of_nonneg_left (room_probe l lo _ ((qp_std C).mul qp))
    (zero_le_one.trans (one_le_factor _))

lemma charge_one (k : ℕ → ℕ) (hz : Den z) : 1 ≤ charge k z := by
  rw [charge, intReal_mul]
  exact one_le_mul_of_one_le_of_one_le (one_le_factor _) hz.one_le

lemma billed_probe (lo : Probe k) (hw : Den (overdrive k)) (C : ℝ) (hc : 1 ≤ C) :
    ∀ᶠ n in uf.f, 1 ≤ billAt l k n / C := by
  change (1 : HR) ≤ uf.cls (fun n => billAt l k n / C)
  exact (charge_one k hw).trans ((one_mul _).symm.le.trans (bill_probe l lo C hc _ qp_one))

end OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Desk
