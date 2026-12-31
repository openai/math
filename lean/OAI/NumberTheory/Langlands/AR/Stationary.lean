module

public import OAI.NumberTheory.Langlands.AR.Defs
public import OAI.NumberTheory.Langlands.Win.Clock.WinClock

/-!
# Shifts for arithmetic systems

Actions on subobjects by clock shifts in each window. The shifts come from
length-preserving exact functors on the local category. Coherence of the action is
only required on window subobjects.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.AR

variable {I : Type} {n : I → ℝ}

/-- Stationarity data. -/
structure Stationary (R : AR n) where
  clock : ∀ v X, Win.Clock (R.win v X)
  move_sp : ∀ v {X} (U : Sb (R.gen X)) s a b,
    (clock v X).move s (R.sp v U a b) = R.sp v U (a + s) (b + s)
  shift : ∀ v, ℝ → AF (R.L v) (R.L v)
  shift_exact : ∀ v s, (shift v s).Exact
  len_shift : ∀ v s Z, len _ (shift v s Z) = len _ Z
  iso : ∀ v s, AI ((R.win v).seq (Win.map (shift v s))) ((R.win v).seq (Win.shift _ s))
  move_eq : ∀ v X s {a b} (U : Sb (R.win v X a b)),
    (clock v X).move s U = (((iso v s).app X).hom.seg a b).push ((shift v s).sub U)

end OAI.NumberTheory.Langlands.AR
