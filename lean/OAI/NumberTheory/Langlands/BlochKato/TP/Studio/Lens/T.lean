module

import OAI.NumberTheory.Langlands.BlochKato.TP.Film.Colim

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Lens.Stage

/-!
# Lens colimit

A single functor on modules used throughout the TP Frame development.
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Lens

open DC

variable (R M : Type) [Ring R] [AddCommGroup M] [Module R M]

private def hop {i j : ℕ} (a : i ≤ j) : stage R M i ⟶d stage R M j :=
  Nat.leRecOn (C := fun n => stage R M i ⟶d stage R M n) a
    (fun f => (step R M _).comp f) (stage R M i).id

private lemma hop_self (i) : hop R M (le_refl i) = (stage R M i).id :=
  Nat.leRecOn_self _

private lemma hop_step {i j : ℕ} (a : i ≤ j) :
    hop R M (Nat.le_succ_of_le a) = (step R M j).comp (hop R M a) :=
  Nat.leRecOn_succ a _

private lemma hop_inj {i j : ℕ} (a : i ≤ j) : Function.Injective (hop R M a).f := by
  induction j, a using Nat.le_induction with
  | base => rw [hop_self]; exact fun _ _ h => h
  | succ j a ih =>
    rw [hop_step _ _ a]
    exact (step_inj ..).comp ih

private def reel : Film R ℕ where
  X := stage R M
  arr := hop R M
  arr_self _ _ := by rw [hop_self]; rfl
  arr_arr {i j k} a b x := by
    induction k, b using Nat.le_induction with
    | base => rw [hop_self]; rfl
    | succ k b ih =>
      rw [hop_step _ _ b, hop_step _ _ (a.trans b)]
      exact congrArg (step R M _).f ih

/-- The universal Lens: increasing union of finite-channel cubical complexes. -/
def T : DC R := (reel R M).colim

/-- The insertion at layer n. -/
def flash (n) : stage R M n ⟶d T R M := (reel R M).ι n

lemma flash_inj (n) : Function.Injective (flash R M n).f := by
  intro x y h
  obtain ⟨k,a,b,e⟩ := ((reel R M).ι_eq_ι ..).mp h
  exact hop_inj _ _ a e

lemma flash_step (n) (x) :
    (flash R M (n+1)).f ((step R M n).f x) = (flash R M n).f x := by
  rw [show step R M n = hop R M (Nat.le_succ n) by
    rw [hop_step _ _ le_rfl,hop_self]; rfl]
  exact (reel R M).ι_arr (Nat.le_succ n) x

variable {R M}

lemma flash_exists (x : T R M) : ∃ n y, (flash R M n).f y = x := (reel R M).exists_ι x

variable {C : DC R} (f : ∀ n, stage R M n ⟶d C)
  (h : ∀ n x, (f (n+1)).f ((step R M n).f x) = (f n).f x)
include h

set_option backward.isDefEq.respectTransparency.types false in
/-- Descend compatible finite-stage DC arrows. -/
def desc : T R M ⟶d C :=
  (reel R M).desc f (by
    intro i j a x
    change (f j).f ((hop R M a).f x) = _
    induction j, a using Nat.le_induction with
    | base => rw [hop_self]; rfl
    | succ j a ih =>
      rw [hop_step _ _ a, Hom.comp_f, LinearMap.comp_apply, h]
      exact ih)

lemma desc_flash (n) (x) : (desc f h).f ((flash R M n).f x) = (f n).f x := by exact Eq.refl _

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Lens
