module

public import OAI.ArithmeticGeometry.Langlands.Script.Generic.Fan
public import OAI.ArithmeticGeometry.Langlands.Script.Generic.SeatTranslate
import OAI.NumberTheory.Langlands.ED.Width.WidthCone

/-!
# Reading the Künneth diamond at two overlapping seats
-/

@[expose] public section
noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.Script.Generic

open NumberTheory.Langlands.ED Torsion Code

variable [Division] [TorsionData] {d : Type} [Fintype d]
variable {K J : Type} {W : Width d}
variable {f : K → Param d → K0} {g : J → Param d → K0}
variable {R : Type} [CommRing R] [Algebra K0 R]

namespace Fan
variable (F : Fan W f g)

open Matrix

section
variable [Phases] [PhaseLaws]
omit [Division] [TorsionData] in
private theorem hol_neg (t p : Param d) :
    hol W (-t) p = (hol W t p)⁻¹ := by
  rw [← one_div, eq_div_iff (hol_ne _ _ _), ← hol_add_left, neg_add_cancel]
  simp [hol]

private theorem point (k : K) (j : J) (x t : Param d) :
    ∑ b, F.r b t * F.l k j b x =
      shift W t (f k) x * shift W (-t) (g j) x := by
  rw [F.sum, shift_apply, shift_apply, hol_neg, div_mul_div_comm,
    mul_inv_cancel₀ (hol_ne _ _ _), div_one, sub_eq_add_neg]

private theorem point₂ (k : K) (j : J) (x y t : Param d) :
    ∑ b, shift (W+W) t (F.r b) y * F.l k j b x =
      shift W t (f k) (x+y) * shift W (-t) (g j) (x-y) := by
  have h : hol W t (x + y) * hol W (-t) (x-y) = hol (W+W) t y := by
    rw [hol_neg, ← div_eq_mul_inv, div_eq_iff (hol_ne _ _ _), hol_add,
      ← hol_add_right, ← hol_add_right, show y + y + (x-y) = x + y by abel]
  simp only [shift_apply]
  rw [div_mul_div_comm, h, add_assoc, show x-y + -t = x-(y+t) by abel, ← F.sum]
  simp only [div_mul_eq_mul_div]
  simp only [div_eq_mul_inv, Finset.sum_mul]

end

variable {e : Type} [Fintype e]

omit [Division] [TorsionData] [Fintype e] in
private theorem width (T S : Matrix d e P) :
    (W+W).pull S + (W+W).pull T =
      W.pull (T+S) + W.pull (T-S) := by
  apply Width.ext
  simp [Width.pull_val, Matrix.mul_add, Matrix.add_mul, Matrix.sub_mul, Matrix.mul_sub]
  intro i j
  abel

variable [TorsionLaws] [Division.Laws] [Phases] [PhaseLaws] [UnaryLaws] [InfiniteLaws]

/-- Read the diamond at seat x and parameter t, via translation. -/
theorem single (x : Seat d R) (t : Param d) :
    ∃ u : Rˣ, ∀ k j,
      ∑ b, F.r b t • x.read (W+W) (F.l k j b) =
        ↑u * ((x.translate t).read W (f k) * (x.translate (-t)).read W (g j)) := by
  obtain ⟨u,h⟩ := x.mul _ _ F.w F.w
  refine ⟨u, fun k j => ?_⟩
  rw [Seat.translate_read, Seat.translate_read, ← h _ (gamma_shift (F.mem_f k) _)
    _ (gamma_shift (F.mem_g j) _)]
  simp only [← map_smul, ← map_sum]
  apply congrArg
  funext p
  rw [Finset.sum_apply]
  exact F.point k j p t

/-- Read the diamond at seats Tz, Sz+t from the same underlying z. -/
theorem knot (z : Seat e R) (T S : Matrix d e P) (t : Param d) :
    ∃ u : Rˣ, ∀ k j,
      ∑ b, ((z.push S).translate t).read (W+W) (F.r b) *
            (z.push T).read (W+W) (F.l k j b) =
        ↑u * ((((z.push (T+S)).translate t).read W (f k)) *
              (((z.push (T-S)).translate (-t)).read W (g j))) := by
  obtain ⟨u,h⟩ := z.mul _ _ ((F.w.add F.w).pull S) ((F.w.add F.w).pull T)
  obtain ⟨v,h'⟩ := z.mul _ _ (F.w.pull (T+S)) (F.w.pull (T-S))
  refine ⟨u⁻¹*v, fun k j => ?_⟩
  simp only [Seat.translate_read, Seat.push_read]
  rw [Units.val_mul, mul_assoc, ← h' _ (gamma_pull (gamma_shift (F.mem_f k) _) _)
    _ (gamma_pull (gamma_shift (F.mem_g j) _) _)]
  rw [← width]
  apply u.mul_right_inj.mp
  rw [Units.mul_inv_cancel_left, Finset.mul_sum]
  simp only [← h _ (gamma_pull (gamma_shift (F.mem_r _) _) _)
    _ (gamma_pull (F.mem_l _ _ _) _), ← map_sum]
  apply congrArg
  funext p
  simp only [Finset.sum_apply, Pi.mul_apply, add_mulVec, sub_mulVec]
  exact F.point₂ ..

end Fan

end OAI.ArithmeticGeometry.Langlands.Script.Generic
