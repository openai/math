module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.VerticalMonodromy

/-!
# Monodromy of lifted loops
Following the vertical loop characterization in Polarizations.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open Matrix

open scoped unitInterval

variable {T H : Hall} {n : Type} [DecidableEq n] [Fintype n]
  (V : ArithmeticSystem 2 T n)
  (x : T.Mark) (p : Path (T.loc x) (T.loc x))

def climb : C(I,T.Mark) := T.covering.liftPath p x p.source

lemma liftLoop_zero : climb x p 0 = x := T.covering.liftPath_zero ..

lemma liftLoop_loc (i) : T.loc (climb x p i) = p i :=
  congrFun (T.covering.liftPath_lifts p x p.source) i

lemma liftLoop_end : T.loc (climb x p 1) = T.loc x :=
  (liftLoop_loc ..).trans p.target

lemma liftLoop_loopMatrix :
    loopMatrix V x p =
      (V.shift _ _ (liftLoop_end x p)).val.map (algebraMap ℚ ℂ) := rfl

lemma liftLoop_fixed (f : Pass T H) (h : FixedBase f.pt p) (i) :
    f.lift (climb x p i) = f.lift x := by
  suffices f.lift ∘ climb x p = fun _ => f.lift x from congrFun this i
  refine H.covering.eq_of_comp_eq (by fun_prop) continuous_const (funext fun j => ?_) 0
    (congrArg f.lift (liftLoop_zero x p))
  dsimp only [Function.comp_def]
  rw [f.loc_lift,f.loc_lift,liftLoop_loc]
  exact h j

lemma NoVerticalInvariants.detects {V : ArithmeticSystem 2 T n} (f : Pass T H)
    (h : NoVerticalInvariants f.toHom V) (b) (ex : ∃ x, f.lift x = b)
    (v : n → ℂ) (k : ∀ s, f.lift s = b → ∀ t, f.lift t = b → ∀ e,
      (V.shift s t e).val.map (algebraMap ℚ ℂ) *ᵥ v = v) :
    v = 0 := by
  obtain ⟨x,rfl⟩ := ex
  exact h x v fun p hp => k _ (liftLoop_fixed x p f hp 1) _ rfl (liftLoop_end x p)
