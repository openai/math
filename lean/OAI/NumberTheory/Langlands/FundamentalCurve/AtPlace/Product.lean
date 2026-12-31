module

public import OAI.NumberTheory.Langlands.FundamentalCurve.AtPlace.Split

/-!
# Product inequality for the remainder
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands

namespace FundamentalCurve.AtPlace

open WeilDegree _root_.MeasureTheory Set _root_.Topology Function

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [StabProjection K] [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
  {F : Type} [Field F] [NumberField F] {ι : ClosureHom ℚ F}
  {v : FinPlace F} {P : Prolong K ι v} (S : Presentation P)

open Wild UpperRam
open scoped ENNReal Pointwise

omit [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K] in
private lemma locus_time {d : P.D} (h : d ∈ locus P) : (P.time d).toAdd = 0 := by
  have hz : deg (P.toWeil d) = 0 := deep_le h
  rw [← P.ntime_toWeil d,LocalWeil.ntime_apply_na]
  rw [LocalWeil.deg_eq] at hz
  rw [hz]; simp

private lemma restriction_eq :
    (normalized P 0).restrict (locus P) =
      (periodMass v)⁻¹ • P.massD.restrict (locus P) := by
  have h : locus P ⊆ stepSlice P 0 := fun _ hd =>
    show (P.time _).toAdd = _ by rw [locus_time hd]; simp
  rw [normalized, Measure.restrict_smul,
    Measure.restrict_restrict (measurableSet_locus P), inter_eq_left.mpr h]

omit [StabProjection K] in
private lemma massD_conj (x : P.D) :
    P.massD.map (fun y => x*y*x⁻¹) = P.massD := by
  have emb : MeasurableEmbedding (Subtype.val : P.D → _) :=
    MeasurableEmbedding.subtype_coe P.D.isClosed'.measurableSet
  apply emb.map_injective
  rw [Measure.map_map emb.measurable (by fun_prop)]
  change P.massD.map ((fun y => x.val*y*x.val⁻¹) ∘ Subtype.val) = _
  rw [← Measure.map_map (by fun_prop) emb.measurable,P.preserving_massD.map_eq]
  exact P.good_fieldContact.conj _ x.2

private lemma restricted_conj (x : P.D) :
    ((normalized P 0).restrict (locus P)).map (fun y => x*y*x⁻¹) =
    (normalized P 0).restrict (locus P) := by
  have pre : (fun y => x*y*x⁻¹) ⁻¹' locus P = locus P := by
    ext y
    simp only [locus,mem_preimage,map_mul,map_inv]
    change _ ∈ deep (LocalWeil v.Comp) ↔ _ ∈ deep (LocalWeil v.Comp)
    have c := (inferInstance : (deep (LocalWeil v.Comp)).Normal).conj_mem
    exact ⟨fun h => by simpa [← mul_assoc] using c _ h (P.toWeil x)⁻¹, fun h => c _ h _⟩
  have h := Measure.restrict_map (μ := P.massD)
    (f := fun y => x*y*x⁻¹) (by fun_prop) (measurableSet_locus P)
  rw [massD_conj,pre] at h
  rw [restriction_eq,Measure.map_smul _ (by fun_prop),← h]

namespace Presentation

open MeasureTheory.Langlands Langlands

lemma remainder_conj (e : S.Estimates) (r : Rich (LocalWeil v.Comp)) (x : S.W) :
    S.remainder.map (fun y => x*y*x⁻¹) = S.remainder := by
  apply S.emb.map_injective
  rw [Measure.map_map measurable_subtype_coe (by fun_prop)]
  change S.remainder.map ((fun y => x.val*y*x.val⁻¹) ∘ Subtype.val) = _
  rw [← Measure.map_map (by fun_prop) measurable_subtype_coe,
    S.map_remainder e r,restricted_conj]

private def inclusion : S.W →ₜ* ZF K ι :=
  P.D.subtypeₜ.comp S.W.subtypeₜ

private lemma deep_mass {A : Set S.W} (hA : MeasurableSet A)
    (dA : A ⊆ S.π ⁻¹' deep (LocalWeil v.Comp)) :
    S.remainder A = (periodMass v)⁻¹ * P.fieldContact (S.inclusion '' A) := by
  have h : Subtype.val '' A ⊆ locus P := by
    rintro _ ⟨x,hx,rfl⟩
    exact dA hx
  have m := S.emb.measurableSet_image' hA
  rw [remainder,S.emb.comap_apply,restriction_eq,Measure.smul_apply,
    Measure.restrict_apply m, inter_eq_left.mpr h,smul_eq_mul]
  congr 1
  change (P.fieldContact.comap Subtype.val) _ = P.fieldContact ((Subtype.val ∘ Subtype.val) '' A)
  have emb : MeasurableEmbedding (Subtype.val : P.D → _) :=
    MeasurableEmbedding.subtype_coe P.D.isClosed'.measurableSet
  rw [emb.comap_apply,image_comp]

lemma remainder_mul {A B : Set S.W} (hA : IsCompact A) (hB : IsCompact B)
    (dA : A ⊆ S.π ⁻¹' deep (LocalWeil v.Comp)) (dB : B ⊆ S.π ⁻¹' deep (LocalWeil v.Comp))
    (nA : 1 ∉ A) (nB : 1 ∉ B) (nAB : 1 ∉ A * B) :
    min (S.remainder A) (S.remainder B) ≤ S.remainder (A * B) := by
  have d : A * B ⊆ S.π ⁻¹' deep (LocalWeil v.Comp) := by
    rintro _ ⟨x,hx,y,hy,rfl⟩
    rw [mem_preimage,map_mul]
    exact Subgroup.mul_mem _ (dA hx) (dB hy)
  have c := map_continuous S.inclusion
  have off {X : Set S.W} (h : 1 ∉ X) : 1 ∉ S.inclusion '' X := by
    rintro ⟨x,hx,e⟩
    exact h ((show x = 1 from Subtype.ext (Subtype.ext e)) ▸ hx)
  have scale : ∀ z ∈ S.inclusion '' A, 1 ≤ TimeGroup.scale z := by
    rintro _ ⟨x,hx,rfl⟩
    change 1 ≤ Real.exp (P.time x).toAdd
    rw [locus_time (d := x.val) (dA hx), Real.exp_zero]
  have hoff := off nAB
  rw [image_mul] at hoff
  have h := P.good_fieldContact.triangle (hA.image c) (hB.image c)
    (off nA) (off nB) hoff scale
  rw [ENNReal.ofReal_one,one_mul] at h
  rw [S.deep_mass hA.measurableSet dA,S.deep_mass hB.measurableSet dB,
    S.deep_mass (hA.mul hB).measurableSet d,image_mul]
  rcases min_le_iff.mp h with h|h
  · exact min_le_iff.mpr (.inl (mul_le_mul_right h _))
  · exact min_le_iff.mpr (.inr (mul_le_mul_right h _))

theorem remainder_law (e : S.Estimates) (a : ArtinLaw P) (r : Rich (LocalWeil v.Comp)) :
    Law S.π S.remainder where
  degree _ := rfl
  surj := S.π_surjective
  finite := S.finite_remainder
  proj := S.remainder_proj e a r
  conj x := by
    rw [mapOrZero_eq_map (by fun_prop)]
    exact S.remainder_conj e r x
  mul := S.remainder_mul

end OAI.NumberTheory.Langlands.FundamentalCurve.AtPlace.Presentation
