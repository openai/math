module

public import OAI.NumberTheory.Langlands.BlochKato.Theater.Showing
public import OAI.NumberTheory.Langlands.Period.Closure
public import OAI.NumberTheory.Langlands.Stabilizers
public import OAI.NumberTheory.Langlands.Roll.Records
import OAI.NumberTheory.Langlands.BlochKato.Theater.ProjectClosure
import OAI.NumberTheory.Langlands.ArtinPrime
import OAI.NumberTheory.Langlands.WeightMonodromy.Lift.Closure
import OAI.NumberTheory.Langlands.LMS.CompletionExists
import OAI.NumberTheory.Langlands.BlochKato.PermitTurn
import OAI.NumberTheory.Langlands.BlochKato.World.FiresClosure
import OAI.NumberTheory.Langlands.BlochKato.World.Booth.PassportClosure
import OAI.NumberTheory.Langlands.BlochKato.Kit.HydrationClosure

public section

namespace OAI.NumberTheory.Langlands.BlochKato.Theater

open WeightMonodromy

open scoped Period.Canonical
open FundamentalCurve

theorem showing [HaveStabilizers] {B : Base} [B.Valid] (T : Tower B) [T.Valid]
    (O : Origins T.K) (S : Roll T.K) (hS : S.Ready) : Showing O S := by
  apply withProject
  intro _ _ _ project n m A sound made r hr
  have := Lift.globalLift
  have := World.firesAPI
  have := World.Booth.passport
  have := LMS.completionTheory.{0}
  have := Kit.hydrationAPI

  -- Good movie primes are unramified throughout the tower of artin quotients.
  have ram : ∀ k, ramPrimes (A.C.F k) ⊆ A.C.goodᶜ := by
    intro k p bad good
    have u := (goodPrime_artin_iff T.K (FinPlace.ratEquiv.symm p) (A.C.F k)).mp
      (fun x hx t ht => (A.C.artin_le k) (made.realizes.good good k x hx t ht))
    exact (notMem_ramPrimes _ p).mpr (fun v hv => u v (by rw [v.restrict_rat, hv])) bad

  -- Pick radii before constructing the theater, uniformly in the width.
  obtain ⟨ρ,_,burn⟩ := World.FiresAPI.burn sound.quality ram made.certified
  obtain ⟨R,g,split,h⟩ := project made.realizes hS sound.quality hr
    (fun _ e => e.Permit A.enc ρ ∧ e.AxisFresh ∧ e.Hydrated ∧ e.flip.Hydrated) (by
      intro _ _ _ _ _ _ _ _ _ _ _ hs hd hg hm hj _ _ _ hw _ _ stoked lit hk d _
      obtain ⟨permit,fresh⟩ := lit.descend (burn hs hd hg hm hj hw.toAligned stoked.lit) d
      exact ⟨permit,fresh,hk.hydration.repl d,hk.hydration.flip d⟩)
  refine ⟨R, ⟨g,ρ,?_⟩, ⟨fun k => (h k).2.2.1, fun k => (h k).2.2.2, fun k => (h k).2.1⟩, split⟩
  exact fun k => ⟨(h k).1, (h k).1.flip (A.C.score_valid S k).toSound⟩

end OAI.NumberTheory.Langlands.BlochKato.Theater
