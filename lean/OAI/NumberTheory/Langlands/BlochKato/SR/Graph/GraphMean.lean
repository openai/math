module

public import OAI.NumberTheory.Langlands.BlochKato.SR.Graph.GraphData
public import OAI.Probability.Langlands.Cov.Hot

/-! # Graph midpoint calculation -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.SR.Graph

open Probability.Langlands

open scoped _root_.Matrix ComplexOrder
open Ink

variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {l : ℝ}

def col (m : Bool) : Matrix (ι ⊕ ι) ι ℂ :=
  Matrix.fromRows 1 (if m then -1 else 1)

lemma rank_col (m : Bool) : (col (ι := ι) m).rank = Fintype.card ι := by
  apply le_antisymm (Matrix.rank_le_card_width _)
  let A : Matrix ι (ι ⊕ ι) ℂ := Matrix.fromCols 1 0
  have e : A * col (ι := ι) m = 1 := by simp [col,A,Matrix.fromCols_mul_fromRows]
  rw [← Matrix.rank_one (R := ℂ), ← e]
  exact Matrix.rank_mul_le_right _ _

def arm (Q D : Cov.Point ι) (t : ℝ) (m : Bool) :=
  Cov.cold (Q.prod D) (col m) t

open _root_.Matrix in
lemma arm_val (Q D : Cov.Point ι) (t : ℝ) (m : Bool) :
    let a := (Real.exp (2*t)-1)
    let k := a • (Q.val⁻¹ + D.val⁻¹)⁻¹
    let c := if m then -k else k
    (arm Q D t m).val = fromBlocks (Q.val+k) c c (D.val+k) := by
  rw [arm, Cov.cold_formula _ _ (rank_col m), ← Cov.Point.val_inv (Q.prod D), Cov.inv_prod]
  cases m <;>
    simp [col, conjTranspose_fromRows_eq_fromCols_conjTranspose,
      fromCols_mul_fromBlocks, fromCols_mul_fromRows,
      fromBlocks_smul, fromBlocks_add]

private structure Four (q d r k : ℝ) : Prop where
  tl : (q+k)*q*(q+k) + k*r⁻¹*(-k) = q⁻¹
  tr : (q+k)*q*(-k) + k*r⁻¹*(d+k) = 0
  bl : k*q*(q+k) + (d+k)*r⁻¹*(-k) = 0
  br : k*q*(-k) + (d+k)*r⁻¹*(d+k) = r

private lemma four {q d r k} (h : Small l q)
    (hd : d = aux l q) (hr : r = l*q^2*d)
    (hk : k = (l-1)*(q⁻¹+d⁻¹)⁻¹) : Four q d r k := by
  have qp := h.pos
  have dp := hd.symm ▸ h.aux_pos
  have lp := zero_lt_one.trans h.big
  have rp : 0 < r := by rw [hr]; positivity
  have k' : (q+d)*k = (l-1)*q*d := by rw [hk]; field_simp; ring
  have j : l*q^4*(q+l*d) = d+l*q := by
    have e : d * (l^2*q^4 - 1) = l*q*(1-q^4) := by
      rw [hd, aux, mul_assoc, inv_mul_cancel₀ h.denom.ne', mul_one]
    linear_combination e
  have off : (q+k)*q = r⁻¹*(d+k) := by
    rw [eq_inv_mul_iff_mul_eq₀ rp.ne', hr]
    apply mul_left_cancel₀ (add_pos qp dp).ne'
    linear_combination (l*q^2*d*q - 1) * k' + d * j
  have det : (q+k)*(d+k) - k*k = l*q*d := by linear_combination k'
  constructor
  · rw [off]
    apply mul_left_cancel₀ qp.ne'
    linear_combination q*r⁻¹ * det - r⁻¹ * hr + inv_mul_cancel₀ rp.ne' - mul_inv_cancel₀ qp.ne'
  · linear_combination -k * off
  · linear_combination k * off
  · linear_combination -(d+k) * off + q * det - hr

private lemma via {p q x : Cov.Point ι}
    (e : p.val * x⁻¹.val * q.val = x.val) :
    Cov.mid p q = x := by
  have cancel (y : Cov.Point ι) := (Matrix.isUnit_iff_isUnit_det _).mp y.isUnit
  symm
  rw [Cov.eq_mid_iff]
  calc
    _ = x.val * p.val⁻¹ * (p.val * x.val⁻¹ * q.val) := by rw [← Cov.Point.val_inv x, e]
    _ = q.val := by
      rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc p.val⁻¹,
        Matrix.nonsing_inv_mul _ (cancel _), Matrix.one_mul, ← Matrix.mul_assoc,
        Matrix.mul_nonsing_inv _ (cancel _), Matrix.one_mul]

open _root_.Matrix in
theorem Target.mean (Q : Cov.Point ι) (t : ℝ) (h : Target l Q) (e : Real.exp (2*t) = l) :
    Cov.mid (arm Q (D l Q) t false) (arm Q (D l Q) t true) =
      (Q⁻¹).prod (R l Q) := by
  obtain ⟨b⟩ := h.board
  let k := (l-1) • (b.q⁻¹ + b.d⁻¹)⁻¹
  have ch : (Real.exp (2*t)-1) • (Q.val⁻¹ + (D l Q).val⁻¹)⁻¹ = b.F k := by
    have p : ∀ i, 0 < (b.q⁻¹ + b.d⁻¹) i :=
      fun _ => add_pos (inv_pos.mpr (b.dq _)) (inv_pos.mpr (b.dd _))
    rw [e, b.e, b.d_val, map_invr _ b.dq, map_invr _ b.dd,
      ← map_add, map_invr _ p, ← map_smul]
  have fs (i) : Four (b.q i) (b.d i) (b.r i) (k i) := four (b.small i) rfl rfl rfl
  apply via
  simp only [arm_val, ch, Bool.false_eq_true, ↓reduceIte, Cov.inv_prod, inv_inv]
  rw [Cov.Point.val_prod, Cov.Point.val_prod, Cov.Point.val_inv, Cov.Point.val_inv,
    b.d_val, b.e, b.r_val, map_invr _ b.dq, map_invr _ b.dr]
  simp only [fromBlocks_multiply, Matrix.mul_zero, add_zero, zero_add,
    ← map_neg, ← map_add, ← map_mul]
  congr 1
  · exact congrArg b.F (funext fun i => (fs i).tl)
  · exact (congrArg b.F (funext fun i => (fs i).tr)).trans (map_zero _)
  · exact (congrArg b.F (funext fun i => (fs i).bl)).trans (map_zero _)
  · exact congrArg b.F (funext fun i => (fs i).br)

end OAI.NumberTheory.Langlands.BlochKato.SR.Graph
