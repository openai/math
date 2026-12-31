module

public import OAI.NumberTheory.Langlands.AG.AffSpace.Geometry
public import OAI.NumberTheory.Langlands.AG.ProjSpaceOpen
import OAI.NumberTheory.Langlands.AG.IntegralChart
import OAI.NumberTheory.Langlands.AG.Smooth

/-! # Affine and projective space preserve preirreducibility -/

public section

namespace OAI.NumberTheory.Langlands.AG

open _root_.CategoryTheory Space

variable {k : Type} [CommRing k]

namespace AffSpace

open Langlands

variable (X : Space k) (ι : Type)

lemma fiber_preirreducible (x : X.Pt) : IsPreirreducible (ptMap (π X ι) ⁻¹' {x}) := by
  induction x using Pt.inductionField with | point K y =>
  let A := CommAlgCat.of k K
  have : IsDomain (Poly A ι) := inferInstanceAs (IsDomain (MvPolynomial ι K))
  have e : {point y ⊥} = Set.range (ptMap (ofPoint y)) := by
    rw [range_ptMap_ofPoint]
    exact Set.Subset.antisymm (Set.singleton_subset_iff.mpr ⟨_,rfl⟩) (by
      rintro _ ⟨p,rfl⟩
      exact congrArg _ (@Subsingleton.elim (PrimeSpectrum K) _ _ _))
  rw [e, ← (isPullback (ofPoint y) ι).range_ptMap]

  have : IrreducibleSpace (AffSpace (Spec A) ι).Pt :=
    (ptHomeo (asIso (ofSpec A ι))).surjective.irreducibleSpace
      (ptHomeo _).continuous
  rw [← Set.image_univ]
  exact PreirreducibleSpace.isPreirreducible_univ.image _ (continuous_ptMap _).continuousOn

variable [Finite ι]

lemma preirreducible [PreirreducibleSpace X.Pt] : PreirreducibleSpace (AffSpace X ι).Pt := by
  have h := smooth_π X ι
  exact ⟨PreirreducibleSpace.isPreirreducible_univ.preimage_of_isPreirreducible_fiber (ptMap (π X ι))
    (h.flat.isOpenMap h.locallyFinitePresentation) (fiber_preirreducible X ι)⟩

lemma irreducible [IrreducibleSpace X.Pt] : IrreducibleSpace (AffSpace X ι).Pt :=
  let s : X ⟶ AffSpace X ι := lift (𝟙 X) (fun _ => 0)
  { preirreducible X ι with toNonempty := Nonempty.map (ptMap s) inferInstance }

end AffSpace

namespace ProjSpace

variable (X : Space k) {ι : Type}

lemma charts_meet [Nonempty X.Pt] (i j : ι) :
    (Set.range (ptMap (chart X i)) ∩ Set.range (ptMap (chart X j))).Nonempty := by
  obtain ⟨p⟩ := (inferInstance : Nonempty X.Pt)
  induction p using Pt.inductionField with | point K y =>
  let z : Chart X i (CommAlgCat.of k K) := (y, fun _ => 1)
  have e : (Chart.frame z).coeff ((coord X j).eval _) = 1 := by
    by_cases h : j = i
    · subst j; exact Chart.coeff_frame_self z
    · exact Chart.coeff_frame_ne z h
  refine ⟨_, ⟨_, ptMap_point _ z ⊥⟩, ?_⟩
  rw [← chart_app_of_frame _ e]
  exact ⟨_, ptMap_point ..⟩

variable [Finite ι]

lemma dense_chart [PreirreducibleSpace X.Pt] (i : ι) :
    DenseRange (ptMap (chart X i)) := by
  intro p
  have : Nonempty X.Pt := ⟨ptMap (π _ _) p⟩
  obtain ⟨j,q,rfl⟩ := cover_chart X p
  have : PreirreducibleSpace (Chart X j).Pt := AffSpace.preirreducible _ _
  have d : Dense (ptMap (chart X j) ⁻¹' Set.range (ptMap (chart X i))) := by
    obtain ⟨_,⟨r,rfl⟩,e⟩ := charts_meet X j i
    exact ((openImm_chart X i).pt.isOpen_range.preimage (continuous_ptMap _)).dense ⟨r,e⟩
  exact (Set.MapsTo.closure (Set.mapsTo_preimage _ _) (continuous_ptMap _)) (d q)

variable (ι)

lemma preirreducible [PreirreducibleSpace X.Pt] : PreirreducibleSpace (ProjSpace X ι).Pt := by
  cases isEmpty_or_nonempty (ProjSpace X ι).Pt with
  | inl => infer_instance
  | inr h =>
    obtain ⟨p⟩ := h
    obtain ⟨i,_⟩ := cover_chart X p
    have : PreirreducibleSpace (Chart X i).Pt := AffSpace.preirreducible _ _
    constructor
    rw [← (dense_chart X i).closure_range, ← Set.image_univ]
    exact (PreirreducibleSpace.isPreirreducible_univ.image _ (continuous_ptMap _).continuousOn).closure

lemma irreducible [IrreducibleSpace X.Pt] [Nonempty ι] :
    IrreducibleSpace (ProjSpace X ι).Pt := by
  obtain ⟨i⟩ := (inferInstance : Nonempty ι)
  exact { preirreducible X ι with toNonempty := ⟨(charts_meet X i i).choose⟩ }

end ProjSpace
end OAI.NumberTheory.Langlands.AG
