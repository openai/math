module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.UBasic

@[expose] public section

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Final

open Filter Symp
open scoped Topology

/-- `(j,m₁,m₂)`; the third mass is `1-m₁-m₂`. -/
abbrev Param := ℝ × ℝ × ℝ

abbrev Loc (d : ℕ) := Param × PC d

/-- Unit spin variation in parameter space. -/
def ej : Param := (1, 0)

/-- Primitive gauge. -/
structure Prim (d : ℕ) where
  scale : Param → ℝ
  wt : Rn d

variable {d : ℕ}

namespace Prim

def level (s : Param → ℝ) : Prim d := ⟨s, 0⟩
def cut (w : Rn d) : Prim d := ⟨fun _ => 1, w⟩

/-- Unscaled bilinear primitive at weights `w`. -/
def bil (w : Rn d) : Bil (PC d) :=
  let q i : PC d →L[ℝ] ℝ := (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.fst ℝ _ _)
  let p i : PC d →L[ℝ] ℝ := (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.snd ℝ _ _)
  ∑ i, ((1 - w i) • (p i).smulRight (q i) - w i • (q i).smulRight (p i))

/-- The primitive itself, on reduced variations. Extend to `Loc` by zero on parameters. -/
def beta (s : Prim d) (x : Loc d) : PC d →L[ℝ] ℝ :=
  s.scale x.1 • bil s.wt x.2

def Good (s : Prim d) (p : Param) : Prop :=
  0 < s.scale p ∧ AnalyticAt ℝ s.scale p

theorem bil_apply (w : Rn d) (z v : PC d) :
    bil w z v = ∑ i, ((1 - w i) * (z.2 i * v.1 i) - w i * (z.1 i * v.2 i)) := by
  open ContinuousLinearMap in
    simp only [bil, sum_apply, sub_apply, smul_apply, smulRight_apply,
      comp_apply, smul_eq_mul, proj_apply, coe_fst', coe_snd']

end Prim

/-- A map and a scalar increment. The group law applies maps right-to-left and adds
the increments (skew product). -/
@[ext] structure Arr (d : ℕ) where
  red : Param → Equiv.Perm (PC d)
  K : Loc d → ℝ

namespace Arr

def f (A : Arr d) (x : Loc d) : PC d := A.red x.1 x.2

/-- Evaluate as a map on `Loc`, preserving parameters. -/
def eval (A : Arr d) (x : Loc d) : Loc d := (x.1, A.f x)

@[simp] theorem fst_eval (A : Arr d) (x) : (A.eval x).1 = x.1 := rfl
@[simp] theorem snd_eval (A : Arr d) (x) : (A.eval x).2 = A.f x := rfl

instance : One (Arr d) := ⟨⟨1, 0⟩⟩
instance : Mul (Arr d) where
  mul B A := ⟨B.red * A.red, fun x => A.K x + B.K (A.eval x)⟩
instance : Inv (Arr d) where
  inv A := ⟨(A.red)⁻¹, fun x => - A.K (x.1, (A.red x.1)⁻¹ x.2)⟩

@[simp] theorem red_one : (1 : Arr d).red = 1 := rfl
@[simp] theorem red_mul (B A : Arr d) : (B * A).red = B.red * A.red := rfl
@[simp] theorem red_inv (A : Arr d) : A⁻¹.red = (A.red)⁻¹ := rfl

@[simp] theorem eval_one (x) : (1 : Arr d).eval x = x := rfl
theorem eval_mul (B A : Arr d) (x) : (B * A).eval x = B.eval (A.eval x) := rfl

@[simp] theorem eval_inv_eval (A : Arr d) (x) : A⁻¹.eval (A.eval x) = x :=
  Prod.ext rfl ((A.red x.1).symm_apply_apply _)
@[simp] theorem eval_eval_inv (A : Arr d) (x) : A.eval (A⁻¹.eval x) = x :=
  Prod.ext rfl ((A.red x.1).apply_symm_apply _)

@[simp] theorem K_one (x) : (1 : Arr d).K x = 0 := rfl
theorem K_mul (B A : Arr d) (x) : (B * A).K x = A.K x + B.K (A.eval x) := rfl
theorem K_inv (A : Arr d) (x) : A⁻¹.K x = -A.K (A⁻¹.eval x) := rfl

instance : Group (Arr d) where
  one_mul A := by
    apply Arr.ext
    · rw [red_mul, red_one, one_mul]
    · funext x
      rw [K_mul, K_one, add_zero]
  mul_one A := by
    apply Arr.ext
    · rw [red_mul, red_one, mul_one]
    · funext x
      rw [K_mul, K_one, eval_one, zero_add]
  mul_assoc A B C := by
    apply Arr.ext
    · simp only [red_mul, mul_assoc]
    · funext x
      simp only [K_mul, eval_mul, add_assoc]
  inv_mul_cancel A := by
    apply Arr.ext
    · rw [red_mul, red_inv, red_one, inv_mul_cancel]
    · funext x
      rw [K_mul, K_inv, eval_inv_eval, add_neg_cancel, K_one]

/-- Longitude increment in these primitive gauges. Only the target gauge `t`
is an argument (testing on pure parameter variation). -/
def yaw (A : Arr d) (t : Prim d) (x : Loc d) : ℝ :=
  t.beta (A.eval x) (fderiv ℝ A.f x (ej, 0)) - fderiv ℝ A.K x (ej, 0)

/-- Clock increment in these primitive gauges. -/
def clock (A : Arr d) (t : Prim d) (x : Loc d) : ℝ :=
  A.K x + x.1.1 * A.yaw t x

/-- Exactness on reduced tangents at `x`. -/
def Exact (A : Arr d) (s t : Prim d) (x : Loc d) : Prop :=
  ∀ v : PC d, fderiv ℝ A.K x (0, v)
    = t.beta (A.eval x) (fderiv ℝ A.f x (0, v)) - s.beta x v

/-- Regular lift as a germ from source gauge `s` to target gauge `t`. -/
structure Reg (A : Arr d) (s t : Prim d) (x : Loc d) : Prop where
  source : s.Good x.1
  target : t.Good x.1
  analytic_f : AnalyticAt ℝ A.f x
  analytic_K : AnalyticAt ℝ A.K x
  exact_nhds : ∀ᶠ z in 𝓝 x, A.Exact s t z

end Arr

end OAI.MathematicalPhysics.NewtonianGravity.Two.Final
