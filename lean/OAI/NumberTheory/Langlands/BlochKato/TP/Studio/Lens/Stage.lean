module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Lens.Dot
public import OAI.NumberTheory.Langlands.BlochKato.TP.DCBasic
import Mathlib.Tactic.Abel

/-!
# Lens: cubical finite snapshots
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Lens

variable (R M : Type) [Ring R] [AddCommGroup M] [Module R M]
variable {n : ℕ}

/-- Outer gluing for total differential. -/
def border (d : (Dot n → M) →ₗ[R] (Dot n → M)) :
    (Dot (n+1) → M) →ₗ[R] (Dot (n+1) → M) where
  toFun x := glue (d (left x)) (d (right x)) (left x - right x - d (both x))
  map_add' _ _ := by apply ternary <;> simp; abel
  map_smul' _ _ := by apply ternary <;> simp [smul_sub]

def delta : ∀ n, (Dot n → M) →ₗ[R] (Dot n → M)
  | 0 => 0
  | n+1 => border R M (delta n)

variable {M}
lemma delta_zero (x : Dot 0 → M) : delta R M 0 x = 0 := by rw [delta]; rfl

lemma delta_succ (x : Dot (n+1) → M) :
    delta R M (n+1) x =
      glue (delta R M n (left x)) (delta R M n (right x))
        (left x - right x - delta R M n (both x)) := by rw [delta]; rfl

variable (M)

def project (n) (k : ℤ) : (Dot n → M) →ₗ[R] (Dot n → M) where
  toFun x i := if (i.wt : ℤ) = k then x i else 0
  map_add' _ _ := by funext i; simp; split <;> simp
  map_smul' _ _ := by funext i; simp

@[simp] lemma project_apply (x : Dot n → M) (i) (k) :
    project R M n k x i = if (i.wt : ℤ) = k then x i else 0 := rfl

set_option backward.isDefEq.respectTransparency.types false in
lemma project_succ (x : Dot (n+1) → M) (k) :
    project R M (n+1) k x =
      glue (project R M n k (left x)) (project R M n k (right x))
        (project R M n (k-1) (both x)) := by
  funext i; cases i <;> simp [Dot.wt, left, right, both, eq_sub_iff_add_eq]

def data (n) : DCData (Ob.of R (Dot n → M)) where
  d := delta R M n
  p := project R M n
  dd x := by
    induction n with
    | zero => simp [delta_zero]
    | succ n ih =>
      rw [delta_succ, delta_succ]
      apply ternary <;> simp [ih]
  pp k j x := by
    funext i
    by_cases e : k = j
    · subst j; by_cases t : (i.wt : ℤ) = k <;> simp [t]
    · by_cases t : (i.wt : ℤ) = k <;> simp [t,e] <;> rfl
  dp k x := by
    induction n generalizing k with
    | zero => simp [delta_zero]
    | succ n ih =>
      simp only [delta_succ, project_succ, left_glue, right_glue, both_glue]
      simp [ih]

abbrev stage (n : ℕ) : DC R := ⟨_, data R M n⟩

lemma d_stage (n) : (stage R M n).d = delta R M n := rfl
lemma p_stage (n) : (stage R M n).p = project R M n := rfl

open DC

def step (n) : stage R M n ⟶d stage R M (n+1) where
  f := {
    toFun := fun x => glue x x 0
    map_add' _ _ := by apply ternary <;> simp
    map_smul' _ _ := by apply ternary <;> simp }
  d_f x := by
    rw [d_stage, d_stage, delta_succ]
    simp
  p_f _ x := by
    rw [p_stage, p_stage, project_succ]
    simp

@[simp] lemma step_f (x : Dot n → M) : (step R M n).f x = glue x x 0 := rfl

lemma step_inj (n) : Function.Injective (step R M n).f :=
  fun _ _ h => congrArg left h

variable {R M} {N : Type} [AddCommGroup N] [Module R N]

/-- Entrywise map at one stage. -/
def coeff (f : M →ₗ[R] N) (n) : stage R M n ⟶d stage R N n where
  f := {
    toFun := fun x i => f (x i)
    map_add' _ _ := by funext i; exact map_add f _ _
    map_smul' _ _ := by funext i; exact f.map_smul _ _ }
  d_f x := by
    change delta R N n (fun i => f (x i)) = fun i => f (delta R M n x i)
    induction n with
    | zero => ext; simp [delta_zero]
    | succ n ih =>
      rw [delta_succ, delta_succ]
      funext i; cases i with
      | l i => exact congrFun (ih (left x)) i
      | r i => exact congrFun (ih (right x)) i
      | b i =>
        simp only [glue_b, Pi.sub_apply, map_sub]
        rw [← congrFun (ih (both x)) i]; rfl
  p_f k x := by
    rw [p_stage,p_stage]; funext i
    by_cases e : (i.wt : ℤ) = k <;> simp [e]

@[simp] lemma coeff_f (f : M →ₗ[R] N) (x : Dot n → M) (i) :
    (coeff f n).f x i = f (x i) := rfl

lemma coeff_step (f : M →ₗ[R] N) (x : Dot n → M) :
    (coeff f (n+1)).f ((step R M n).f x) = (step R N n).f ((coeff f n).f x) := by
  funext i; cases i <;> simp

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Lens
