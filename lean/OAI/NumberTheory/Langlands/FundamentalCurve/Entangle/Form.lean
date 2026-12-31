module

public import Mathlib.Analysis.Normed.Module.FiniteDimension

@[expose] public section

open Set Filter Topology
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Entangle

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

structure IsForm (f : V → V → ℝ) : Prop where
  sym x y : f x y = f y x
  add x y z : f (x+y) z = f x z + f y z
  smul (a : ℝ) x y : f (a • x) y = a * f x y

/-- Symmetric bilinear forms with the pointwise topology. -/
def forms (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    Submodule ℝ (V → V → ℝ) where
  carrier := {f | IsForm f}
  zero_mem' := by constructor <;> simp
  add_mem' := by
    rintro f g (hf : IsForm f) (hg : IsForm g)
    constructor
    · intro x y; simp only [Pi.add_apply, hf.sym x y, hg.sym x y]
    · intros; simp only [Pi.add_apply, hf.add, hg.add]; ring
    · intros; simp only [Pi.add_apply, hf.smul, hg.smul]; ring
  smul_mem' := by
    rintro a f (hf : IsForm f)
    constructor
    · intro x y; simp only [Pi.smul_apply, hf.sym x y]
    · intros; simp only [Pi.smul_apply, smul_eq_mul, hf.add]; ring
    · intros; simp only [Pi.smul_apply, smul_eq_mul, hf.smul]; ring

abbrev Form (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] := ↥(forms V)

namespace Form
variable (f : Form V)

def eval := f.val

instance : CoeFun (Form V) (fun _ => V → V → ℝ) := ⟨eval⟩

lemma is : IsForm f := f.2
lemma sym x y : f x y = f y x := (is f).sym x y
@[simp] lemma add1 x y z : f (x+y) z = f x z + f y z := (is f).add x y z
@[simp] lemma smul1 (a : ℝ) x y : f (a • x) y = a * f x y := (is f).smul a x y

@[simp] lemma add2 x y z : f x (y+z) = f x y + f x z := by
  rw [f.sym, f.add1, f.sym y, f.sym z]
@[simp] lemma smul2 (a : ℝ) x y : f x (a • y) = a * f x y := by
  rw [f.sym, f.smul1, f.sym]
@[simp] lemma zero1 x : f 0 x = 0 := by simpa using f.smul1 0 0 x
@[simp] lemma zero2 x : f x 0 = 0 := by rw [f.sym, f.zero1]
@[simp] lemma neg1 x y : f (-x) y = -f x y := by simpa using f.smul1 (-1) x y
@[simp] lemma neg2 x y : f x (-y) = -f x y := by rw [f.sym,f.neg1,f.sym]
@[simp] lemma sub1 x y z : f (x-y) z = f x z - f y z := by simp [sub_eq_add_neg]
@[simp] lemma sub2 x y z : f x (y-z) = f x y - f x z := by simp [sub_eq_add_neg]

variable (g : Form V)
@[simp] lemma add_app x y : (f+g) x y = f x y + g x y := rfl
@[simp] lemma sub_app x y : (f-g) x y = f x y - g x y := rfl
@[simp] lemma smul_app (a : ℝ) x y : (a • f) x y = a * f x y := rfl

@[fun_prop] lemma cont x y : Continuous (fun f : Form V => f x y) := by
  exact (continuous_apply y).comp ((continuous_apply x).comp continuous_subtype_val)
end Form
end OAI.NumberTheory.Langlands.FundamentalCurve.Entangle
