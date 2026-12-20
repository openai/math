module
public import OAI.NumberTheory.BSD.AG.Rel.SurfaceRR
public import OAI.NumberTheory.BSD.AG.Rel.CurveRR
public import OAI.NumberTheory.BSD.AG.Rel.FormCalc
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Data.Int.Star

/-!
# Interpolation on a grid

For generation of Semi bundles. Existence of sections taking a
prescribed value at one point of a grid and vanishing on the rest.
This follows from curve interpolation horizontally, extension to the
surface, and multiplying by factors to kill other horizontal slices.
-/

public section
noncomputable section
namespace OAI.NumberTheory.BSD.C11.AuxGeom.SemiCalc

open AG
open scoped AuxFast Matrix
local notation "k" => Kalg
local notation "Mat" R:max => Matrix (Fin 2) (Fin 2) R

variable {A : Mat ℝ} {L : Line surf.sp} {B : Mat ℤ} {n : ℕ}

private theorem pos_int {ι : Type*} [Fintype ι] {A : Matrix ι ι ℤ}
    (h : (A.map ((↑) : ℤ → ℝ)).PosDef) : A.PosDef := by
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨?_,?_⟩
  · ext i j
    simpa using h.isHermitian.apply i j
  · intro x hx
    let y (i) := (x i : ℝ)
    have hy : y ≠ 0 := by
      intro he
      exact hx (funext fun i => by simpa [y] using congrFun he i)
    apply Int.cast_pos (R := ℝ) |>.mp
    simpa [y,dotProduct,Matrix.mulVec] using h.dotProduct_mulVec_pos hy

theorem buffer (hn : 0 < n) (e : B.map (↑) = (n : ℝ)^2 • A)
    (pos : (A - (2 : ℝ) • 1).PosDef) : (B - n^2 • 1).PosDef := by
  have h : (A - 1).PosDef := by
    rw [two_smul,← sub_sub] at pos
    rw [← sub_add_cancel (A - 1) 1]
    exact pos.add Matrix.PosDef.one
  apply pos_int
  convert h.smul (show 0 < (n : ℝ)^2 by positivity) using 1
  rw [smul_sub,← e]
  ext i j
  rw [Matrix.map_apply,Matrix.sub_apply,Matrix.smul_apply]
  simp [Matrix.one_apply]

private def v : Fin 2 → ℤ := ![1,0]
private def w : Fin 2 → ℤ := ![0,1]
private def W : Mat ℤ := Matrix.vecMulVec w w

private theorem residual (h : (B - n • 1).PosDef) : (B - n • W).PosDef := by
  let D : Mat ℤ := Matrix.diagonal ![n,0]
  have hD : D.PosSemidef := Matrix.PosSemidef.diagonal (fun i => by fin_cases i <;> simp)
  have e : n • (1 : Mat ℤ) = n • W + D := by
    ext i j
    rw [Matrix.smul_apply,Matrix.add_apply,Matrix.smul_apply]
    fin_cases i <;> fin_cases j <;> simp [W,w,D]
  rw [e,← sub_sub] at h
  rw [← sub_add_cancel (B - n • W) D]
  exact h.add_posSemidef hD

private def t (b : M.K) : surf.K := ![0,b]

private theorem col (x : surf.K) {b} (h : x 1 = b) :
    Map.col (t b) v (x 0) = x := by
  funext i
  rw [Map.col_apply]
  fin_cases i <;> simp [t,v,h]

private def cut (b : M.K) : Map surf M := Map.cut (t b) v

private theorem cut_eq (b : M.K) :
    cut b = Map.const (- Map.row w (t b)) + Map.row w := by
  rw [cut,Map.cut,show ![-v 1, v 0] = w by simp [v,w],
    (Map.Additive.row w).comp_sub,Map.comp_id,Map.comp_const,
    sub_eq_add_neg,add_comm,Map.const_neg]

private theorem cut_apply (b : M.K) (x : surf.K) : cut b x = x 1 - b := by
  rw [cut_eq,add_comm,Map.add_apply,Map.const_apply,Map.row_apply,Map.row_apply,
    sub_eq_add_neg]
  simp [w,t,Fin.sum_univ_two]

variable [Curve.CubeAPI]

private theorem cut_form (b : M.K) : Form' (θ (cut b)) W := by
  rw [cut_eq]
  exact FormWith.theta_affine_row (U := ⊤) trivial _

private theorem col_deg (hL : Form' L B) (b : M.K) :
    Deg' (L.pull (Map.col (t b) v).hom) (B 0 0) := by
  have h := hL.col (s := t b) (fun _ => trivial) v
  rw [show v ⬝ᵥ B *ᵥ v = B 0 0 by
    simp [dotProduct,v,Matrix.mulVec,Fin.sum_univ_two]] at h
  exact h

variable [CurveRR] [SurfaceRR]

private theorem fill_slice (hL : Form' L B) (h : (B - W).PosDef)
    (S : Finset M.K) (hS : S.card < B 0 0)
    (b : M.K) (u : M.K → k) :
    ∃ f ∈ Γ' L, ∀ x : surf.K, x 0 ∈ S → x 1 = b → f x = u (x 0) := by
  obtain ⟨g,hg,eg⟩ := CurveRR.interpolate' (col_deg hL b) S hS (fun a => u a)
  have hv : IsCoprime (v 0) (v 1) := ⟨1,0, by simp [v]⟩
  obtain ⟨f,hf,ef⟩ := SurfaceRR.extend' hv (hL.sub (cut_form b)) h hg
  exact ⟨f,hf, fun x hx hb =>
    (congrArg f (col x hb)).symm.trans ((ef _).trans (eg ⟨_,hx⟩))⟩

variable [Curve.CoordAPI] [Curve.ThetaAPI]

/-- Interpolate at a single grid point, with zero values on the rest. -/
theorem grid (hL : Form' L B) (h : (B - n • 1).PosDef)
    (S T : Finset M.K) (hS : S.card = n) (hT : T.card = n)
    (p : surf.K) (hp : p 0 ∈ S) (hq : p 1 ∈ T) (a : k) :
    ∃ f ∈ Γ' L, f p = a ∧
      ∀ x : surf.K, x ≠ p → x 0 ∈ S → x 1 ∈ T → f x = 0 := by
  classical
  let U := T.erase (p 1)
  let D := ∑ b ∈ U, θ (cut b)
  have hD : Form' D (U.card • W) := by
    simpa only [Finset.sum_const] using FormWith.sum U (fun b _ => cut_form b)
  have hpos : ((B - U.card • W) - W).PosDef := by
    rw [sub_sub,← succ_nsmul,show U.card + 1 = n from
      (Finset.card_erase_add_one hq).trans hT]
    exact residual h
  have hdeg : S.card < (B - U.card • W) 0 0 := by
    rw [Matrix.sub_apply,Matrix.smul_apply,show W 0 0 = 0 by simp [W,w],
      smul_zero,sub_zero,hS]
    have := h.diag_pos (i := 0)
    rw [Matrix.sub_apply,Matrix.smul_apply] at this
    simpa using this
  obtain ⟨g,hg,eg⟩ := fill_slice (hL.sub hD) hpos S hdeg (p 1)
    (fun c => if c = p 0 then a else 0)
  let z := ∏ b ∈ U, fun x => zeta (cut b x)
  have hz : z ∈ Γ' D := ΓOn.prod U (fun b _ => zeta_mem' (cut b))
  refine ⟨g*z, ?_, ?_, ?_⟩
  · have := ΓOn.mul hg hz
    rw [sub_add_cancel] at this
    exact this
  · have ez : z p = 1 := by
      unfold z
      rw [Finset.prod_apply]
      refine Finset.prod_eq_one fun b hb => ?_
      rw [cut_apply]
      exact zeta_one (sub_ne_zero.mpr (Finset.mem_erase.mp hb).1.symm)
    rw [Pi.mul_apply,ez,mul_one,eg p hp rfl,ite_eq_left rfl]
  · intro x hx hx₀ hx₁
    rw [Pi.mul_apply]
    by_cases e : x 1 = p 1
    · have : x 0 ≠ p 0 := fun he => hx (funext fun i => by fin_cases i <;> assumption)
      rw [eg x hx₀ e,ite_eq_right this,zero_mul]
    · apply mul_eq_zero_of_right
      unfold z
      rw [Finset.prod_apply]
      refine Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨e,hx₁⟩) ?_
      rw [cut_apply,sub_self,zeta_zero]

end OAI.NumberTheory.BSD.C11.AuxGeom.SemiCalc
