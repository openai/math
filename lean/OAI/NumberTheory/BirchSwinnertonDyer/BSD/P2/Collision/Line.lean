module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Collision.Interpolation
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Collision.LineExpr

/-!
# The line axis

Converting vectors into polynomials.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Polynomial Finset
open scoped Classical

namespace BSD.P2.Collision
section Frame

variable {d : Unit → ℕ}

def coord : Canvas.Frame family d ≃ Fin (d () + 1) where
  toFun v :=
    ⟨(v ()).1.x, by
      have h := (v ()).2
      rw [Pencil.line_weight] at h
      omega⟩
  invFun i _ := ⟨⟨(),i,d () - i⟩, by rw [Pencil.line_weight]; exact Nat.add_sub_of_le (Nat.lt_succ_iff.mp i.isLt)⟩
  left_inv v := by
    funext j; cases j
    apply Subtype.ext
    have h := (v ()).2
    rw [Pencil.line_weight] at h
    have eq : d () - (v ()).1.x = (v ()).1.y := by omega
    dsimp only
    rw [eq]
    rfl
  right_inv _ := rfl

abbrev Row (d : Unit → ℕ) := Canvas.Frame family d → Qbar

def poly (z : Row d) : Qbar[X] :=
  ∑ v : Canvas.Frame family d, monomial (coord v) (z v)

def vec (p : Qbar[X]) : Row d := fun v => p.coeff (coord v)

lemma coeff_poly (z : Row d) (i : ℕ) :
    (poly z).coeff i =
      if h : i < d () + 1 then z (coord.symm ⟨i,h⟩) else 0 := by
  rw [poly,finsetSum_coeff]
  split
  · rename_i hi
    rw [sum_eq_single (coord.symm ⟨i,hi⟩)]
    · simp
    · intro v _ hne
      rw [coeff_monomial, _root_.ite_eq_right]
      exact fun h => hne (coord.eq_symm_apply.mpr (Fin.ext h))
    · simp
  · rename_i hi
    exact sum_eq_zero fun v _ => by
      rw [coeff_monomial, _root_.ite_eq_right]
      rintro rfl
      exact hi (coord v).isLt

lemma coeff_poly_coord (z : Row d) (v) : (poly z).coeff (coord v) = z v := by
  rw [coeff_poly,_root_.dite_eq_left (coord v).isLt]
  simp

@[simp] lemma vec_poly (z : Row d) : vec (poly z) = z :=
  funext (coeff_poly_coord z)

lemma poly_vec {p : Qbar[X]} (h : p.natDegree ≤ d ()) :
    poly (vec (d := d) p) = p := by
  ext i
  rw [coeff_poly]
  split
  · simp [vec]
  · exact (coeff_eq_zero_of_natDegree_lt (by omega)).symm

def unary : Canvas.Frame family d ≃ Pencil.line.HMon (d ()) where
  toFun v := v ()
  invFun a _ := a
  left_inv _ := rfl
  right_inv _ := rfl

lemma canvas_taylor (z : Row d) (x : Qbar) (k : ℕ)
    (i : Fin k) :
    (((family ()).taylor (some x) (d ()) k).mulVec
      (fun b => z (unary.symm b))) i =
      (taylor x (poly z)).coeff i := by
  rw [poly,_root_.map_sum,finsetSum_coeff]
  symm
  refine Fintype.sum_equiv unary _ _ (fun v => ?_)
  dsimp only
  rw [Equiv.symm_apply_apply,taylor_monomial, coeff_C_mul, mul_comm]
  congr 1

  rw [← coeff_coe]
  change _ = PowerSeries.coeff _ (Pencil.line.term (some x) (v ()).1)
  congr 1
  simp [PencilData.term]
  rw [add_comm]
  rfl

lemma vanish_iff_canvas (z : Row d) (x : Qbar) (k : ℕ) :
    Vanish (poly z) x k ↔ Canvas.Vanish family d () (some x) k z := by
  rw [Vanish,X_pow_dvd_iff, Canvas.Vanish]
  have h : ∀ (_ : DecidableEq Unit) (m : Canvas.Frame family d) b,
      Function.update m () b = unary.symm b := by
    intro _ m b
    funext u
    change Function.update _ _ _ () = _
    rw [Function.update_self]
    rfl
  simp_rw [h,funext_iff,canvas_taylor,Pi.zero_apply]
  simp [Fin.forall_iff]

lemma deg_poly (z : Row d) : (poly z).natDegree ≤ d () := by
  refine natDegree_le_iff_coeff_eq_zero.mpr fun i hi => ?_
  rw [coeff_poly,_root_.dite_eq_right (by omega)]

lemma poly_sub (x y : Row d) : poly (x-y) = poly x - poly y := by
  simp [poly]

end Frame
end BSD.P2.Collision

end OAI.NumberTheory.BirchSwinnertonDyer
