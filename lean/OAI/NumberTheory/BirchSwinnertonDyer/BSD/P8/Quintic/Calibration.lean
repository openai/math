module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Quintic.Roots
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Quintic.Cusp
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.EllTw

/-!
# The modular-symbol calibration

Compare the two odd sums at 8 and at 44 using the Manin table.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Quintic

open Common Complex Chromatic

def medley (x : ℂ) : ℂ := -1 + x^2 - 2*x^3 + 2*x^4

/-- The character on the symbol side, of conductor 44 when j ≠ 0. -/
def rouge (j : Five) := join garnet (psi (-j))

lemma hue_factor (j : Five) : turn garnet (psi (-j)) = -(z (-j)^2) := by
  have e : garnet 11 = -1 := show ((-1:ℤ):ℂ) = _ by simp
  rw [turn,Nat.cast_ofNat,Nat.cast_ofNat,e,show (4:Eleven) = 2^2 by decide,map_pow,psi_two]
  ring

lemma rotate (j : Five) : turn garnet (psi (-j)) * W (z j) = medley (z j) := by
  rw [hue_factor, z.map_neg_eq_inv]
  have nz : z j ≠ 0 := fun e => by simpa [e] using z_five j
  unfold W medley
  field_simp
  linear_combination (2 - 2*z j) * z_five j

lemma W_sum (j) :
    ∑ r : Five, (Table.weight r.val:ℂ) * z (-j*r) = W (z j) := by
  change ∑ r : Fin 5, (Table.weight r.val:ℂ) * z (-j*(show Five from r)) = _
  rw [Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_one]
  simp only [← add_assoc]
  rw [W,z_pow,z_pow]
  change ((2:ℤ):ℂ)* z (-j*0) + ((-1:ℤ):ℂ)* z (-j*1) +
      ((0:ℤ):ℂ)* z (-j*2) + ((1:ℤ):ℂ)* z (-j*3) + ((-2:ℤ):ℂ)* z (-j*4) = _
  push_cast
  simp only [mul_zero,z.map_zero_eq_one, neg_mul, ← mul_neg]
  rw [mul_comm 4 j,mul_comm 2 j, show -(1:Five)=4 from rfl, show -(3:Five)=2 from rfl,
      show -(4:Five)=1 from rfl,mul_one]
  ring_nf


lemma rouge_gauss (j : Five) :
    g (rouge j) = turn garnet (psi (-j)) * (2 * I * G j) := by
  rw [rouge,gauss_join _ _ (by decide),gauss_garnet]
  rfl

namespace Triple
variable {E U V : EC ℚ} (h : Triple E U V)
include h

lemma row (j r : Five) (f : ℚ → ℂ) (hf : f = fun x => ink E (1/4+x)) :
    psi (-j) (digit r) * f (slot (digit r)) +
      psi (-j) (-digit r) * f (slot (-digit r)) =
      Table.weight r.val * z (-j*r) * (2 * ink E (1/8)) := by
  have hp : Function.Periodic f 1 := fun x => by
    rw [hf]; dsimp; rw [← add_assoc,period_ink]
  have dig : digit r = (↑(2^r.val : ℤ) : Eleven) := by simp [digit]
  rw [psi_even, psi_eq _ (digit_ne _), ind_digit, ← mul_add,dig,← Int.cast_neg, tint_cast hp, tint_cast hp]
  push_cast
  rw [hf]
  dsimp only
  rw [neg_div,← sub_eq_add_neg,h.symbols.table ⟨r.val,ZMod.val_lt _⟩,h.symbols.three_eighth]
  ring

theorem table_sum (j : Five) :
    brush (rouge j) (ink E) = medley (z j) * (4 * ink E (1/8)) := by
  have he : psi (-j) (-1) = 1 := (psi_even ..).trans (map_one _)
  rw [rouge, quarter _ _ (by decide) he, brush,sum_eleven,psi_if, _root_.ite_eq_left rfl,zero_mul,zero_add]
  simp_rw [fun r => h.row j r _ rfl]
  rw [← Finset.sum_mul,W_sum,← rotate]
  ring

/-- Calibration and independent nonvanishing. -/
theorem calibration {j : Five} (hj : j ≠ 0) :
    V.hue (psi j) 1 = medley (z j) * (g lapis / g (rouge j)) * U.entireL 1 ∧
      V.hue (psi j) 1 ≠ 0 := by
  have b := h.table_sum j
  have s : brush (rouge j) (ink E) = 2 * g (rouge j) * V.hue (psi j) 1 := by
    rw [rouge,h.odd_sum _ (by decide) (psi_primitive (neg_ne_zero.mpr hj))
      ((psi_even ..).trans (map_one _)),psi_inv,neg_neg]
  rw [s] at b
  have nw : W (z j) ≠ 0 := right_ne_zero_of_mul (by rw [PW hj]; norm_num)
  have nm : medley (z j) ≠ 0 := (rotate j).symm.trans_ne
    (mul_ne_zero (turn_ne _ _ (by decide)) nw)
  have nn : 2 * g (rouge j) * V.hue (psi j) 1 ≠ 0 := by
    rw [b]
    exact mul_ne_zero nm (mul_ne_zero (by norm_num) h.eighth_ne)
  refine ⟨?_,right_ne_zero_of_mul nn⟩
  have nz := right_ne_zero_of_mul (left_ne_zero_of_mul nn)
  rw [h.eight_sum] at b
  field_simp
  linear_combination b / 2

lemma central {v : ℂ} (hv : U.entireL 1 = Real.sqrt 2 * v) {j} (hj : j ≠ 0) :
    V.hue (psi j) 1 = c j * v := by
  rw [(h.calibration hj).1,hv,rouge_gauss,gauss_lapis, ← rotate,c]
  have := G_ne hj
  have := turn_ne garnet (psi (-j)) (by decide)
  field_simp
  rw [show (Real.sqrt 2 : ℂ)^2 = 2 by norm_cast; exact Real.sq_sqrt (by norm_num)]

theorem twisted (j : Five) (hj : j ≠ 0) :
    V.twS ∅ (fun q => psi j q.val) ≠ 0 :=
  (V.twS_eq (psi j) (by simp) _ (fun s _ => (V.differentiable_hue _).analyticAt s)
    (fun _ => V.hasSum_hue _)).trans_ne (h.calibration hj).2

end Triple

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Quintic
