module

public import OAI.CategoryTheory.Langlands.WitnessAPI.WitnessAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Wires
public import OAI.NumberTheory.Langlands.Base.Coherent
public import OAI.NumberTheory.Langlands.WireSys.MetricClosure
public import OAI.NumberTheory.Langlands.WireSys.OfCategoryComplete

import OAI.CategoryTheory.Langlands.WitnessClosure
import OAI.NumberTheory.Langlands.OfCategoryIndependent

import OAI.NumberTheory.Langlands.TransverseWire
import OAI.NumberTheory.Langlands.Transverse.BaseTailsAPI.BaseClosure
import OAI.NumberTheory.Langlands.Transverse.BaseStrongAPI.StrongClosure

/-! Regular label theorem in base neutrals. -/

namespace OAI.CategoryTheory.Langlands

open MeasureTheory.Langlands NumberTheory.Langlands

open scoped Ac
open _root_.MeasureTheory

private theorem transverse (B : Base) [B.Valid] :
    UniversalTransverse (len B.R.N) ∧ Transverse.Tails (len B.R.N) := by
  let := Transverse.BaseTailsAPI.proved
  let := Transverse.BaseStrongAPI.proved
  exact ⟨(Transverse.BaseStrongAPI.strong B).universal, Transverse.BaseTailsAPI.tails B⟩

public section

variable (B : Base) [B.Valid]
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]

/-- The conclusion: Haar label, all cells in the system and translate equivariantly. -/
@[expose] def RegularLabel {C : Ac.{0}} [Tensor C] {S : WireSys C}
    (a : S.SubRightAct G) : Prop :=
  ∃ X, S.mass X = 1 ∧ ∃ m : S.Label X G, m.measure = haarProb G ∧
    (∀ D, a.sub.mem (m.cell D)) ∧
    ∀ g D, a.eval g (m.cell D) = m.cell ((· * g⁻¹) ⁻¹' D)

/-- Abstract form. -/
theorem witness_abstract (S : WireSys B.R.N)
    [S.Independent] [S.Complete] (hm : S.mass = len B.R.N)
    (a : S.SubRightAct G) (hclosed : a.sub.MetricClosed)
    (hc : a.action.IsContinuous) (hi : Function.Injective a.action.act) :
    RegularLabel a := by
  have := (transverse B).1.hasTransverse S hm
  have tails : Transverse.Tails S.mass := hm.symm ▸ (transverse B).2
  have := hclosed.complete
  let := witnessAPI
  exact WitnessAPI.regular_sub tails a hc hi

/-- Generic cuts on base neutrals. -/
theorem witness_neutral
    (a : B.R.wires.SubRightAct G) (hclosed : a.sub.MetricClosed)
    (hc : a.action.IsContinuous) (hi : Function.Injective a.action.act) :
    RegularLabel a := by
  refine witness_abstract B _ ?_ a hclosed hc hi
  ext X
  exact WireSys.mass_ofCategory B.R.G (B.R.ofN X).gen

/-- Cuts on images in a tensor rank category. -/
theorem witness_images {D : Ac.{0}} [Tensor D] [Abel D] [Measured D]
    [TensorMeasured D] [LengthComplete D]
    (F : TFun B.R.N D) (hm : ∀ X, len D (F X) = len B.R.N X)
    (a : F.wireSys.SubRightAct G) (hclosed : a.sub.MetricClosed)
    (hc : a.action.IsContinuous) (hi : Function.Injective a.action.act) :
    RegularLabel a := by
  refine witness_abstract B _ ?_ a hclosed hc hi
  ext X
  exact (WireSys.mass_ofCategory D (F X)).trans (hm X)

end
end OAI.CategoryTheory.Langlands
