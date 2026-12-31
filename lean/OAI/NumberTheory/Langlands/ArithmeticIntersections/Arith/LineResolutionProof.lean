module

public import OAI.NumberTheory.Langlands.WireSys.ArithModel.LineEnvelope
public import OAI.NumberTheory.Langlands.WireRealization
import OAI.NumberTheory.Langlands.OfCategoryIndependent
import OAI.NumberTheory.Langlands.ArithmeticIntersections.WrapperProto
import OAI.NumberTheory.Langlands.AF.ScalesBasic

/-! Existence of line resolutions -/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac

private theorem qlin {C D : Ac} [Abel C] [Abel D] [QLinear D] {F : AF C D}
    (h : F.Faithful) : QLinear C where
  isIso_nsmul_aid X n hn := h.of_map_isIso (by
    have h : F.map (n • aid X) = n • F.map (aid X) := map_nsmul (F.mapHom ..) ..
    rw [h, AF.map_aid]
    exact QLinear.isIso_nsmul_aid _ _ hn)

public theorem lineResolutionProof [EnvelopeAPI] [LiftAPI]
    [HasWireRealizations.{0}] [HasWireExtensions.{0}] :
    LineResolutionAPI where
  exists_valid {C} _ {S} M _ l := by
    have : S.Independent := M.emb.independent
    obtain ⟨D,_,_,_,_,F,e,hF,he⟩ := S.exists_wire_realization
    obtain ⟨j,i,hj,hi⟩ := hF.exists_wire_extension (G := M.F.wgen) (M.emb.comp (e.inv he))
    have : QLinear D := qlin hj.faithful_one
    refine M.lineResolve_of_gen l (Gen.ofMeasured D) F hF e he j hj.exact hj.len_eq
      i.symm ?_
    intro X p
    exact (hi (e p)).trans (by rw [WireSys.Emb.comp_app, WireSys.Emb.inv_app]; rfl)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
