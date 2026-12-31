module

public import OAI.NumberTheory.Langlands.ED.Physical.Dance

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.ED.Physical

open ArithmeticIntersections
open scoped ComplexConjugate



local notation "a" => axis false
local notation "b" => axis true

private lemma vary {P : MP Bool} (r : Rect P)
    (v : Bool → ℂ)
    (ha : dxy a v P 0 = 0) (hb : dxy b v P 0 = 0)
    (u : Bool → ℂ) : dxy u v P 0 = 0 := by
  have h : u = u false • a + u true • b := by
    funext i; cases i <;> simp [axis,mark]
  rw [h,r.dxy_add_left,r.dxy_smul_left,r.dxy_smul_left]
  simp [ha,hb]

lemma affine_bool {P : MP Bool} (r : Rect P)
    (hess : dxy a a (dxy b b P) 0 = 0) :
    ∃ L : Matrix Bool Bool ℂ →ₗ[ℂ] ℂ, ∀ W, P W = P 0 + L W := by
  refine ⟨r.poly.diff 0,?_⟩
  intro W
  let x := W false
  let y := W true
  have h : W = dir x a + dir y b := by
    ext i j
    cases i <;> simp [dir_apply,x,y,axis,mark]
  have z : dxy x a (dxy y b P) 0 = 0 := by
    apply vary (r.deriv _ _)
    · rw [dxy_comm]; apply vary (r.deriv _ _)
      · rw [r.dxy_repeat_left]; rfl
      · rwa [dxy_comm]
    · rw [dxy_comm]; apply vary (r.deriv _ _)
      · rw [r.dxy_swap_left,dxy_comm]; simp [hess]
      · rw [r.dxy_repeat_left]; rfl
  rw [h, map_add,r.diff,r.diff,← add_assoc]
  simpa [z] using r.two_lines 0 x a y b 1 1

variable [Division] [Division.Laws] {R : Arith} {s : Scalar R}

def liftTest (X : Cargo R Bool) : Cargo R Bool := drift (blow (-reset)) X

variable {X : Cargo R Bool} (v : s.Valid) (x : Test s X)
include v x

omit [Division.Laws] in
lemma Test.loaded : Loaded s X := ⟨v,x.upper,x.pencil⟩

variable [PencilExtension.{0}]

private lemma diag_lift (A B : ℚ) (h : 0 ≤ A+B) :
    diagonal A B ∈ (liftTest X).D ∧
    (liftTest X).rk (diagonal A B).mat = A+1 + (B:ℂ) := by
  have d := x.diag (A+1) B (by linarith)
  have i : diagonal A B + -reset = diagonal (A+1) B := by
    unfold diagonal reset
    rw [add_smul,one_smul]
    abel
  rw [← i] at d
  have u : Loaded s (liftTest X) := (x.loaded v).ride _
  have m : diagonal A B ∈ (liftTest X).D := d.1
  refine ⟨m,?_⟩
  rw [Cargo.rk,u.isRank.eval m]
  change (brank (X.A (diagonal A B + -reset)) : ℂ) = _
  rw [d.2]; push_cast; rfl

theorem Test.vertical : s.Vertical (liftTest X).D (liftTest X).A := by
  have u : Loaded s (liftTest X) := (x.loaded v).ride _
  have j := diag_lift v x 0 0 (by norm_num)
  rw [show diagonal 0 0 = 0 from by simp [diagonal]] at j
  refine ⟨u.pencil,u.upper,j.1,fun _ m => x.neutral _ m,?_⟩
  apply affine_bool (P := (liftTest X).rk) u.isRank.toRect
  have k := (diag_lift v x 1 1 (by norm_num)).2
  have l := (diag_lift v x 1 0 (by norm_num)).2
  have m := (diag_lift v x 0 1 (by norm_num)).2
  simp [diagonal, Width.mat_sq] at j k l m
  norm_num [dxy,axis,j.2,k,l,m]

end OAI.NumberTheory.Langlands.ED.Physical
