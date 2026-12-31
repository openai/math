module

public import OAI.NumberTheory.Langlands.WireSys.Act
public import OAI.NumberTheory.Langlands.WireLabel
public import OAI.NumberTheory.Langlands.WireTransverse
public import OAI.NumberTheory.Langlands.Transverse.Tails
public import OAI.MeasureTheory.Langlands.HaarProb

/-!
# Regular label API

See Paper 2. We obtain a stronger form using transverse projections:
label on an **entire wire of mass one** (not just a positive interval).
-/

public section

open MeasureTheory

namespace OAI.CategoryTheory.Langlands

open MeasureTheory.Langlands NumberTheory.Langlands

/-- A faithful action gives a witness to the regular action. -/
class WitnessAPI : Prop where
  regular {C : Ac} [Tensor C] {S : WireSys C} [S.Independent] [S.Complete] [S.HasTransverse]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    (tails : Transverse.Tails S.mass)
    (a : S.RightAct G) (hc : a.IsContinuous) (hi : Function.Injective a.act) :
    ∃ X, S.mass X = 1 ∧ ∃ m : S.Label X G, m.measure = haarProb G ∧
      ∀ g D, a.act g (m.cell D) = m.cell ((· * g⁻¹) ⁻¹' D)

theorem WitnessAPI.regular_sub [WitnessAPI]
    {C : Ac} [Tensor C] {S : WireSys C} [S.Independent] [S.HasTransverse]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    (tails : Transverse.Tails S.mass)
    (a : S.SubRightAct G) [a.sub.sys.Complete]
    (hc : a.action.IsContinuous) (hi : Function.Injective a.action.act) :
    ∃ X, S.mass X = 1 ∧ ∃ m : S.Label X G, m.measure = haarProb G ∧
      (∀ D, a.sub.mem (m.cell D)) ∧
      ∀ g D, a.eval g (m.cell D) = m.cell ((· * g⁻¹) ⁻¹' D) := by
  obtain ⟨X, hX, m, hm, ha⟩ := WitnessAPI.regular (S := a.sub.sys) tails a.action hc hi
  refine ⟨X, hX, a.sub.incl.label m, ?_, fun D => a.sub.incl_mem _, fun g D => ?_⟩
  · simp [WireSys.Emb.label, Meter.measure_push, hm]
  · exact (a.eval_incl g (m.cell D)).trans (congrArg _ (ha g D))

end OAI.CategoryTheory.Langlands
