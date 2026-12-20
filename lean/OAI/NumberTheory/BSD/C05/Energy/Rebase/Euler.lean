module

public import OAI.NumberTheory.BSD.C05.Energy.Rebase.Defs
public import OAI.NumberTheory.BSD.C05.Energy.Euler

/-! Euler forms under single-block rebase. -/

@[expose] public noncomputable section
open scoped Matrix

namespace OAI.NumberTheory.BSD.Paints

variable {ι κ τ : Type} [Fintype ι] [Fintype κ] [Fintype τ]
variable {β : Set.Ioc (0:ℝ) 1} (e : (Paint.mono ι β).Euler) (M : Matrix ι κ ℝ)

/-- Substitute probes contravariantly. -/
def rebaseEuler : (Paint.mono κ β).Euler :=
  (Paint.mono κ β).euler (fun X Y => e (monoPush β M X) (monoPush β M Y))
    (by intros; simp) (by intros; simp) (by intros; simp) (by intros; simp)

lemma rebaseEuler_apply (X Y) :
    rebaseEuler e M X Y = e (monoPush β M X) (monoPush β M Y) := rfl

lemma rebaseEuler_probe (x y) :
    rebaseEuler e M ((Paint.mono κ β).probe () x) ((Paint.mono κ β).probe () y) =
      e ((Paint.mono ι β).probe () (M *ᵥ x)) ((Paint.mono ι β).probe () (M *ᵥ y)) := by
  rw [rebaseEuler_apply, monoPush_probe, monoPush_probe]

lemma rebaseEuler_one [DecidableEq ι] :
    rebaseEuler e (1 : Matrix ι ι ℝ) = e :=
  Biform.ext fun X Y => by rw [rebaseEuler_apply, monoPush_one, monoPush_one]

lemma rebaseEuler_mul (N : Matrix κ τ ℝ) :
    rebaseEuler e (M * N) = rebaseEuler (rebaseEuler e M) N :=
  Biform.ext fun X Y => by simp only [rebaseEuler_apply, monoPush_mul]

def rebaseEulerL (β : Set.Ioc (0:ℝ) 1) (M : Matrix ι κ ℝ) :
    (Paint.mono ι β).Euler →L[ℝ] (Paint.mono κ β).Euler :=
  LinearMap.toContinuousLinearMap {
    toFun := (rebaseEuler · M)
    map_add' := fun _ _ => Biform.ext fun _ _ => rfl
    map_smul' := fun _ _ => Biform.ext fun _ _ => rfl }

lemma rebaseEulerL_apply : rebaseEulerL β M e = rebaseEuler e M := rfl

end OAI.NumberTheory.BSD.Paints
