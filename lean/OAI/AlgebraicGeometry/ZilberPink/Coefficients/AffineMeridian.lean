module

public import OAI.AlgebraicGeometry.ZilberPink.Coefficients.Meridian
public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.PrincipalOpen

/-!
# Meridians on a punctured line
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Coefficients

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open Matrix

open Filter
open scoped _root_.Topology

lemma plain_meridian {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
    (P : Plain E Unit) {n : Type} [DecidableEq n] [Fintype n]
    (V : ArithmeticSystem 2 P.H n) (w : ℂ → ℂ)
    (g : ∀ᶠ z in high, (fun _ => w (q z)) ∈ P.good)
    (c : ∀ᶠ z in high, ContinuousAt (w ∘ q) z) :
    ∃ a M, Meridian V a M ∧ ∀ᶠ z in high, P.H.loc (a z) (P.X ()) = w (q z) := by
  classical
  let X (t : Unit → ℂ) := if h : t ∈ P.good then P.point t h else P.H.a
  let x z := X (fun _ => w (q z))
  have e : ∀ᶠ z in high, P.coord (x z) = fun _ => w (q z) :=
    g.mono fun z hz => by rw [show x z = _ from dite_eq_left hz, P.coord_point]
  have k : ∀ᶠ z in high, ContinuousAt x z := by
    filter_upwards [c,high_nhds e] with z hz he
    exact P.isOpenEmbedding_coord.isInducing.continuousAt_iff.mpr
      ((continuousAt_pi.mpr (fun _ => hz)).congr (he.mono fun _ h => h.symm))
  obtain ⟨a,ca,la⟩ := high_lift k
  have pe : ∀ᶠ z in high, P.H.loc (a z) = P.H.loc (a (z+1)) := by
    filter_upwards [la, high_step.eventually la] with z l r
    simp [l,r,x,q_step]
  obtain ⟨M,m⟩ := exists_meridian V ca pe
  refine ⟨a,M,m,?_⟩
  filter_upwards [la,e] with z l hz
  exact congrFun ((congrArg P.coord l).trans hz) ()

lemma avoid_q (b c : ℂ) : ∀ᶠ z in high, b + q z ≠ c := by
  rcases eq_or_ne b c with rfl | h
  · exact Eventually.of_forall (fun z => by simp [q_ne])
  · exact (tendsto_q.mono_right nhdsWithin_le_nhds |>.const_add b).eventually
      (eventually_ne_nhds (by simpa))

end OAI.AlgebraicGeometry.ZilberPink.Coefficients
