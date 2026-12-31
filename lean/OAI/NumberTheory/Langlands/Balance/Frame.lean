module

public import OAI.NumberTheory.Langlands.Balance.Vol
public import OAI.NumberTheory.Langlands.Balance.Quad

/-!
## Compressed volumes are log-convex; rigidity
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Balance

open Matrix
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator


/-- Injective rectangular matrix. -/
structure Frame (n k : Type) [Fintype k] where
  f : Matrix n k ℂ
  inj : Function.Injective f.mulVec

variable {n k : Type} [Fintype n] [Fintype k]

private theorem null (A : PD n) (Z : Matrix n k ℂ) (h : Zᴴ * A.m * Z = 0) : Z = 0 := by
  classical
  have hy (y) : Z *ᵥ y = 0 := by
    by_contra hh
    have : 0 < q (Z *ᵥ y) A.m := A.pd.re_dotProduct_pos hh
    rw [← q_mul, h] at this; simp [q] at this
  apply ext_of_mulVec_single; intro; rw [hy, zero_mulVec]

variable [DecidableEq n] [DecidableEq k]

omit [Fintype k] [DecidableEq k] in
private theorem cancel (A : PD n) (X : Matrix n k ℂ) :
    A.m * (A⁻¹.m * X) = X :=
  mul_nonsing_inv_cancel_left _ _ (isUnit_iff_ne_zero.mpr A.pd.det_pos.ne')

namespace Frame

variable (F : Frame n k)

def Stable (g : GLm n) : Prop := ∃ r : GLm k, g.val * F.f = F.f * r.val

def cut (A : PD n) : PD k := ⟨_, A.pd.conjTranspose_mul_mul_same F.inj⟩

def D (A : PD n) := (F.cut A).vol

omit [DecidableEq n] [DecidableEq k] in
theorem cut_m (A) : (F.cut A).m = F.fᴴ * A.m * F.f := rfl

omit [DecidableEq n] in
theorem pos (A) : 0 < F.D A := (F.cut A).vol_pos

theorem stable_one : F.Stable 1 := ⟨1, by simp⟩

private theorem inv {g : GLm n} {r : GLm k} (e : g.val * F.f = F.f * r.val) :
    g⁻¹.val * F.f = F.f * r⁻¹.val := by
  calc
    _ = g⁻¹.val * (F.f * (r.val * r⁻¹.val)) := by rw [Units.mul_inv, Matrix.mul_one]
    _ = _ := by
      rw [← Matrix.mul_assoc F.f, ← e, Matrix.mul_assoc g.val,
        ← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]

theorem stable_adjoint {g} (h : F.Stable g) (k : F.Stable (PD.pull 1 g).u) :
    F.Stable (star g) := by
  rw [PD.u_pull, PD.u_one, mul_one] at k
  obtain ⟨s, hs⟩ := k
  obtain ⟨r, hr⟩ := h
  refine ⟨s * r⁻¹, ?_⟩
  rw [Units.val_mul, ← Matrix.mul_assoc, ← hs, Matrix.mul_assoc, ← inv F hr,
    ← Matrix.mul_assoc, ← Units.val_mul, mul_inv_cancel_right]

private theorem restrict {g : GLm n} {r : GLm k} (e : g.val * F.f = F.f * r.val)
    (A) : F.cut (PD.pull A g) = (F.cut A).pull r := by
  apply PD.ext; rw [cut_m, PD.m_pull, PD.m_pull, cut_m]
  calc
    _ = (g.val * F.f)ᴴ * A.m * (g.val * F.f) := by
      simp only [conjTranspose_mul, Matrix.mul_assoc]
    _ = _ := by rw [e]; simp only [conjTranspose_mul, Matrix.mul_assoc]

theorem pair (A : PD n) {g} (h : F.Stable g) :
    F.D (A.pull g) * F.D (A.pull g⁻¹) = F.D A ^ 2 := by
  obtain ⟨r, hr⟩ := h
  unfold D
  rw [restrict F hr, restrict F (inv F hr), PD.pair_vol]

private theorem key (A B : PD n) :
    F.D (A.gm B) ^ 2 ≤ F.D A * F.D B ∧
      (F.D (A.gm B) ^ 2 = F.D A * F.D B → F.Stable (A.gm B).u → F.Stable B.u) := by
  let M := A.gm B
  let Y := A⁻¹.m * (M.m * F.f)
  let r := (F.cut A)⁻¹.u * (F.cut M).u
  let Z := Y - F.f * r.val
  let C := (F.cut A)⁻¹.pull (F.cut M).u
  have aY : A.m * Y = M.m * F.f := cancel ..
  have mY : M.m * Y = B.m * F.f := by
    unfold Y M; rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, PD.gm_m]
  have r1 : (F.cut A).m * r.val = (F.cut M).m := cancel ..
  have r2 : (F.cut M).m * r.val = C.m := by
    unfold C; rw [PD.m_pull, PD.val_u, PD.herm, Matrix.mul_assoc]; rfl
  have orth : F.fᴴ * (A.m * Z) = 0 := by
    unfold Z; rw [Matrix.mul_sub, aY, Matrix.mul_sub, sub_eq_zero]
    simpa only [cut_m, Matrix.mul_assoc] using r1.symm
  have adj : Yᴴ * A.m = F.fᴴ * M.m := by
    simpa only [conjTranspose_mul, PD.herm] using congrArg conjTranspose aY
  have defect : Zᴴ * A.m * Z = (F.cut B).m - C.m := by
    calc
      _ = Yᴴ * A.m * Z := by
        rw [Matrix.mul_assoc, Matrix.mul_assoc Yᴴ]
        have : Zᴴ = Yᴴ - r.valᴴ * F.fᴴ := by unfold Z; simp only [conjTranspose_sub, conjTranspose_mul]
        rw [this, Matrix.sub_mul, Matrix.mul_assoc, orth, Matrix.mul_zero, sub_zero]
      _ = _ := by
        rw [adj, Matrix.mul_assoc]
        unfold Z; rw [Matrix.mul_sub, mY, Matrix.mul_sub, ← r2]
        simp only [cut_m, Matrix.mul_assoc]
  have le : C ≤ F.cut B := by
    apply Matrix.le_iff.mpr; rw [← defect]
    exact A.pd.posSemidef.conjTranspose_mul_mul_same _
  have v : F.D (A.gm B) ^ 2 = F.D A * C.vol :=
    (PD.cross_vol (F.cut A) (F.cut M)).symm.trans (mul_comm ..)
  rw [v]
  constructor
  · exact mul_le_mul_of_nonneg_left (PD.strictMono_vol.monotone le) (F.pos A).le
  · rintro e ⟨s, hs⟩
    have cv : C.vol = (F.cut B).vol := mul_left_cancel₀ (F.pos A).ne' e
    have ce : C = F.cut B := by
      by_contra ne
      exact (PD.strictMono_vol (lt_of_le_of_ne le ne)).ne cv
    have z : Y = F.f * r.val :=
      sub_eq_zero.mp (null A Z (by rw [defect, ce, sub_self]))
    refine ⟨s * r, ?_⟩
    rw [Units.val_mul, ← Matrix.mul_assoc, ← hs, Matrix.mul_assoc, ← z]
    exact mY.symm

theorem convex (A B) : F.D (PD.gm A B) ^ 2 ≤ F.D A * F.D B := (F.key A B).1

theorem tight {A B} (e : F.D (PD.gm A B) ^ 2 = F.D A * F.D B)
    (h : F.Stable (A.gm B).u) : F.Stable A.u ∧ F.Stable B.u := by
  refine ⟨(F.key B A).2 ?_ ?_, (F.key A B).2 e h⟩
  · rw [B.gm_comm, e, mul_comm]
  · rw [B.gm_comm]; exact h

end Frame

theorem PD.q_gm (x : n → ℂ) (A B : PD n) :
    q x (A.gm B).m ^ 2 ≤ q x A.m * q x B.m := by
  by_cases h : x = 0
  · simp [h, q_zero]
  have inj : Function.Injective (replicateCol Unit x).mulVec := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    intro y z e
    funext j; cases j
    apply mul_left_cancel₀ (show x i ≠ 0 from hi)
    simpa [mulVec, dotProduct] using congrFun e i
  let F : Frame n Unit := ⟨_, inj⟩
  have qD (C : PD n) : q x C.m = F.D C := by
    have hy := C.pd.posSemidef.dotProduct_mulVec_nonneg x
    rw [Frame.D, PD.vol, Frame.cut_m, show F.f = replicateCol Unit x from rfl,
      Matrix.mul_assoc, ← replicateCol_mulVec, conjTranspose_replicateCol,
      replicateRow_mul_replicateCol, det_unique, of_apply]
    exact congrArg Complex.re (Complex.norm_of_nonneg' hy).symm
  rw [qD, qD, qD]
  exact F.convex A B

end OAI.NumberTheory.Langlands.Balance
