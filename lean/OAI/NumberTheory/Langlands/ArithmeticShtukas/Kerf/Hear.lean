module

public import OAI.NumberTheory.Langlands.LatticeModifications.Stereo.Voice
import OAI.NumberTheory.Langlands.RankedLimit
import OAI.NumberTheory.Langlands.AF.ScalesBasic
import OAI.NumberTheory.Langlands.LengthRanked

/-!
## Comparing masks by carrying through voices
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands


namespace ArithmeticShtukas.Kerf

open LatticeModifications.Stereo Filter Topology
open scoped Ac

variable {A B : Ac} [Abel A] [Abel B] [Measured A] [Measured B]
  {F : AF A B} {r : ℝ}

private lemma through {X : A} (h : F.Scales r) :
    Continuous (F.sub (X := X)) := by
  have : LipschitzWith ⟨r,h.nonneg⟩ (F.sub (X := X)) :=
    LipschitzWith.of_dist_le_mul (fun x y => by
      rw [Sb.dist_eq,Sb.dist_eq,h.sbDist_mul]
      exact le_rfl)
  exact this.continuous

lemma through_heard {M : Type*} [GeneralizedBooleanAlgebra M]
    (h : F.Scales r)
    {X : A} {Y : B} (f : Mor Y (F X))
    {a : M → Sb X} {b : M → Sb Y}
    (step : ∀ z, f.push (b z) ≤ F.sub (a z)) {Ω : M}
    {t u} (ha : Heard a Ω t) (hb : Heard b Ω u) :
    f.push u ≤ F.sub t := by
  have fin (s : Finset M) : f.push (s.inf b) ≤ F.sub (s.inf a) := by
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | @insert z s _ k =>
      rw [Finset.inf_insert,Finset.inf_insert,h.exact.sub_inf]
      exact le_inf ((f.push_mono inf_le_left).trans (step z))
        ((f.push_mono inf_le_right).trans k)
  let := RankMetric.orderClosedTopology (Sb (F X))
  exact le_of_tendsto_of_tendsto
    ((f.continuous_push.tendsto u).comp hb)
    (((through h).tendsto t).comp ha)
    (Eventually.of_forall (fun p => fin p.parts))

end ArithmeticShtukas.Kerf
end OAI.NumberTheory.Langlands
