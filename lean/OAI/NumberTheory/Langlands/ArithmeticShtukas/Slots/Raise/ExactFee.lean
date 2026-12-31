module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Slots.Raise.Late
import OAI.NumberTheory.Langlands.Length.LengthBasic

/-! Exactness by length. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Slots.Raise

open scoped Ac

variable {B : Cloud}
variable {X Y Z : B.N}

local notation "Δ" => B.W.Delay
local notation "K" => B.W.coeff

variable {d : ℝ} {v : B.W.Mat X Y} {f : B.W.Mat Y Z}

lemma exact_fee
    (hf : (K f d).Epic) (zero : v ≫ₐ f = 0)
    (cv : B.W.crk d v = max d 0 * (B.W.rank Y - B.W.rank Z)) :
    (K v d).range = (K f d).ker := by
  apply ExactA.iff_range.mp
  apply (len_faithful _).exact_of_rk_add
  · rw [← B.W.coeff_seq, zero, B.W.coeff_zero]
  · unfold Wires.crk at cv
    rw [cv, (len _).rk_epic hf, B.W.len_eval, B.W.len_eval, mul_sub, sub_add_cancel]

lemma exact_monic
    (hv : (K v d).Monic) (hf : (K f d).Epic) (zero : v ≫ₐ f = 0)
    (e : B.W.rank X = B.W.rank Y - B.W.rank Z) :
    (K v d).range = (K f d).ker := by
  apply exact_fee hf zero
  rw [Wires.crk, (len _).rk_monic hv, B.W.len_eval, e]

lemma exact_relay {P : B.N} {g : B.W.Mat X P}
    (hv : (K v d).ker = (K g d).ker) (hg : (K g d).Epic)
    (hf : (K f d).Epic) (zero : v ≫ₐ f = 0)
    (e : B.W.rank P = B.W.rank Y - B.W.rank Z) :
    (K v d).range = (K f d).ker := by
  have k : (len _).rk (K v d) = (len _).rk (K g d) :=
    le_antisymm ((len _).rk_le_of_ker_le hv.ge) ((len _).rk_le_of_ker_le hv.le)
  apply exact_fee hf zero
  rw [Wires.crk, k, (len _).rk_epic hg, B.W.len_eval, e]

lemma epic_cut {i : B.W.Mat Z Y} (e : i ≫ₐ f = aid _) (d : ℝ) : (K f d).Epic := by
  apply Mor.Epic.of_seq (f := K i d)
  rw [← B.W.coeff_seq, e, B.W.coeff_aid, Mor.epic_iff_range, Mor.range_aid]

lemma at_cap {f g : B.W.Mat X Y} {c q a b : ℝ} (h : b ≤ a)
    (cap : d ≤ (q-c)*(a-b)) (e : c ≤ q → Δ (f-g) ((q-c)*(a-b))) :
    K f d = K g d := by
  rw [← B.W.delay_sub_iff]
  rcases le_total c q with l|l
  · exact (e l).mono cap
  exact Wires.delay_nonpos (cap.trans
    (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr l) (sub_nonneg.mpr h)))

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Slots.Raise
