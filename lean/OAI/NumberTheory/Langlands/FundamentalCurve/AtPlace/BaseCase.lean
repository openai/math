module

public import OAI.NumberTheory.Langlands.FundamentalCurve.AtPlace.Data
public import OAI.NumberTheory.Langlands.FundamentalCurve.AtPlace.Remainder
import OAI.NumberTheory.Langlands.FundamentalCurve.AtPlace.Product
import OAI.NumberTheory.Langlands.FundamentalCurve.Wild.Recover

/-!
# From estimates to finite presentation
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands

namespace FundamentalCurve.AtPlace

open Langlands

open Langlands.WeilDegree _root_.MeasureTheory Set _root_.Topology Function

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [StabProjection K] [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
  {F : Type} [Field F] [NumberField F] {ι : ClosureHom ℚ F}
  {v : FinPlace F} {P : Prolong K ι v} (S : Presentation P)

open Wild Langlands.UpperRam
open scoped ENNReal Pointwise

private lemma normalized_eq [UpperRam S.W] (e : S.Estimates)
    (a : ArtinLaw P) (r : Rich (LocalWeil v.Comp)) (h : S.remainder = wildMeasure S.W) (m : ℕ) :
    normalized P m = (kernelSlice S.W m).map S.joint := by
  by_cases hm : m = 0
  · subst m
    rw [S.split_zero e a r,h,kernelSlice, ite_eq_left rfl, Measure.map_add _ _ (by fun_prop),
      Measure.map_map (by fun_prop) (by fun_prop)]
    have : S.joint ∘ (fun x => (x,1)) = Subtype.val := by
      funext x; simp [S.joint_apply]
    rw [this]
    rfl
  rw [S.split_pos e m hm,kernelSlice,ite_eq_right hm,add_zero]
  rfl

private lemma formula [UpperRam S.W] (m : ℕ)
    (h : normalized P m = (kernelSlice S.W m).map S.joint) :
    P.fieldContact.restrict {z | z.1.toAdd = m * step v} =
      periodMass v • mapOffOne (P.D.subtypeₜ.comp S.joint) (kernelSlice S.W m) := by
  have hm : MeasurableSet {z : ZF K ι | z.1.toAdd = m * step v} :=
    (isClosed_eq (by fun_prop) continuous_const).measurableSet
  rw [← P.preserving_massD.map_eq,Measure.restrict_map measurable_subtype_coe hm,
    mapOffOne_eq_restrict_map (map_continuous (P.D.subtypeₜ.comp S.joint)).measurable.aemeasurable]
  have loc : ((P.D.subtypeₜ.comp S.joint) : _ → _) = Subtype.val ∘ S.joint := rfl
  rw [loc,← Measure.map_map measurable_subtype_coe (map_continuous _).measurable, ← h,
    Measure.restrict_map measurable_subtype_coe (measurableSet_singleton _).compl]
  have pre : (Subtype.val : P.D → _) ⁻¹' {1}ᶜ = {1}ᶜ := by
    ext x
    simp
  rw [pre,(finite_normalized P m).restrict_eq, ← Measure.map_smul _ (by fun_prop),scaled]
  rfl

theorem baseCase (e : S.Estimates) (a : ArtinLaw P) (r : Rich (LocalWeil v.Comp)) :
    ∃ X : Data P, X.Formula := by
  obtain ⟨u,h⟩ := Wild.recover (S.remainder_law e a r) r
  let := u
  exact ⟨⟨S,u,h.left,h.image⟩, fun m => formula S m (normalized_eq S e a r h.eq m)⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.AtPlace
