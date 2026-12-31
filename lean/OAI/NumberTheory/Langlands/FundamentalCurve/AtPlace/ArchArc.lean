module

public import OAI.NumberTheory.Langlands.FundamentalCurve.AtPlace.Symmetric
public import OAI.NumberTheory.Langlands.MotionProjection
public import OAI.NumberTheory.Langlands.ArchGalois
import OAI.NumberTheory.Langlands.ContactTransport

/-!
# From a real to a complex arc
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands

namespace FundamentalCurve.AtPlace

open Langlands

open _root_.NumberField _root_.MeasureTheory Set Function _root_.Topology

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  {F : Type} [Field F] [NumberField F] {ι : ClosureHom ℚ F}
  {v : InfinitePlace F} {P : Prolong K ι v}
  {E : Type} [Field E] [NumberField E] {ι' : ClosureHom ℚ E}
  {w : InfinitePlace E} {Q : Prolong K ι' w}
  (b : LocalArc P Q)

open Langlands.TimeGroup

lemma plus_range (cw : absDegree w.Comp = 2) (x) :
    x ∈ range b.map ↔ P.toGal x = 1 := by
  rw [b.mem_range_map_iff_toGal]
  refine ⟨?_,fun h => ⟨1,(map_one _).trans h.symm⟩⟩
  rintro ⟨σ,h⟩
  rw [← h,AbsGal.eq_one_of_complex cw σ,map_one]

variable [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]

lemma wave_via (rv : absDegree v.Comp = 1) (cw : absDegree w.Comp = 2) (s : Set Q.D) :
    symmWave Q s = 2 * symmWave P (b.map '' s) := by
  have me := b.a.map_isOpenEmbedding.measurableEmbedding
  have hn : absDegree w.Comp = 2 * absDegree v.Comp := by rw [rv,cw,mul_one]

  have ep : MeasurableEmbedding (Subtype.val : P.D → _) :=
     MeasurableEmbedding.subtype_coe P.D.isClosed'.measurableSet
  have eq : MeasurableEmbedding (Subtype.val : Q.D → _) :=
     MeasurableEmbedding.subtype_coe Q.D.isClosed'.measurableSet
  have h : unlambda (P.fieldContact.comap b.a.map) =
      (unlambda P.fieldContact).comap b.a.map :=
    unlambda_comap _ b.a.mapK me
  rw [symmWave,symmWave,ep.comap_apply,eq.comap_apply,b.fieldContact_comap hn,
    unlambda_nsmul,h,Measure.smul_apply,me.comap_apply,image_image,image_image]
  simp_rw [b.coe_map]
  simp

end OAI.NumberTheory.Langlands.FundamentalCurve.AtPlace
