module
import OAI.AlgebraicGeometry.FunctionFieldBSD.KummerCohomology.FFChar

public import OAI.AlgebraicGeometry.FunctionFieldBSD.SurfaceTate.Split
public import OAI.AlgebraicGeometry.FunctionFieldBSD.SurfaceTate.Transport
public import OAI.AlgebraicGeometry.FunctionFieldBSD.Resolution.Spec
import OAI.AlgebraicGeometry.FunctionFieldBSD.Resolution.Relative
import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.GenericFlat
import OAI.AlgebraicGeometry.FunctionFieldBSD.KummerCohomology.CurveGeometry
import OAI.AlgebraicGeometry.FunctionFieldBSD.KummerCohomology.Dim
import Mathlib.AlgebraicGeometry.AlgClosed.Basic

/-!
# Compactify a splitting cover
-/

noncomputable section

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.SurfaceTate

open _root_.AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence


open Limits OAI.NumberTheory.Transcendence.PeriodRelations.EffectivePlaces Mu.CurveGeom Order

variable {k : Type} [Field k] [IsAlgClosed k]
  {S : Scheme.{0}} (s : S ⟶ Sp k) [IsProjective s]
  [SmoothOfRelativeDimension 1 s] [IsIntegral S]
  (U : S.Opens) (φ : Sp k ⟶ S) (mark : φ ≫ s = 𝟙 _)
  (bad : Set.range φ ⊆ (U : Set S)ᶜ)


lemma smooth_one {X Y : Scheme.{0}} (g : X ⟶ Y) [SmoothOfRelativeDimension 1 g] :
    Smooth g :=
  (Scheme.Hom.smoothOfRelativeDimension_iff_rdim.mp
    (inferInstance : SmoothOfRelativeDimension 1 g)).1

variable [Nonempty U.toScheme]

omit [SmoothOfRelativeDimension 1 s] [IsIntegral S] in
include mark bad in
lemma marked_open {B : Scheme.{0}} [IsIntegral B] (f : B ⟶ S)
    [IsFinite f] [Surjective f] (d : krullDim B = 1) :
    ∃ (W : B.Opens) (p : Sp k ⟶ W.toScheme),
      p ≫ W.ι ≫ f = φ ∧ (W : Set B) = f ⁻¹' U ∪ Set.range (p ≫ W.ι) := by
  have := IsProjective.isProper s
  have := QuasiCompact.compactSpace_of_compactSpace (f ≫ s)
  have := LocallyOfFiniteType.isLocallyNoetherian (f ≫ s)
  have : AlgebraicGeometry.IsNoetherian B := ⟨⟩
  obtain ⟨b,hb⟩ := f.surjective (φ (IsLocalRing.closedPoint k))
  let O := f ⁻¹ᵁ U
  have bn : b ∉ O := bad ⟨_,hb.symm⟩
  have e : genericPoint B ∈ O := by
    obtain ⟨y,h⟩ := f.surjective (Classical.ofNonempty : U.toScheme).val
    exact (genericPoint_specializes y).mem_open O.isOpen (show f y ∈ U by rw [h]; exact Subtype.property _)
  have c (x : B) (hx : x ∉ O) := closed d.le x (fun w => hx (w.symm ▸ e))

  let p := pointOfClosedPoint (f ≫ s) b (c _ bn)
  have h : p ≫ f = φ := by
    have w : (p ≫ f) ≫ s = 𝟙 _ := by rw [Category.assoc, pointOfClosedPoint_comp]
    refine congrArg Subtype.val ((pointEquivClosedPoint s).injective
      (a₁ := ⟨_,w⟩) (a₂ := ⟨_,mark⟩) (Subtype.ext ?_))
    change f (p (IsLocalRing.closedPoint k)) = _
    exact (congrArg f (pointOfClosedPoint_apply (f ≫ s) b (c _ bn) _)).trans hb
  let L := (O : Set B) ∪ Set.range p
  have fi := finite d.le O.isOpen.isClosed_compl (fun w => w.ge (Set.mem_univ _) e)
  have sub : Lᶜ ⊆ (O : Set B)ᶜ := Set.compl_subset_compl.mpr Set.subset_union_left
  have op : IsOpen L := by
    rw [← isClosed_compl_iff, ← Set.biUnion_of_singleton Lᶜ]
    exact (fi.subset sub).isClosed_biUnion (fun x hx => c x (sub hx))
  let W : B.Opens := ⟨L,op⟩
  refine ⟨W, IsOpenImmersion.lift W.ι p (by rw [W.range_ι]; exact Set.subset_union_right), ?_, ?_⟩
  · rwa [← Category.assoc,IsOpenImmersion.lift_fac]
  · rw [IsOpenImmersion.lift_fac]; rfl

include mark bad in
public lemma covering [FFAlg k] [Resolution.Available]
    {A : (EtSite U.toScheme).pt → Type*} {a : Sheets A} (l : a.Lisse) :
    ∃ (c : Cover s U φ) (V : Scheme.{0}) (j : V ⟶ c.W.toScheme) (g : V ⟶ U.toScheme),
      j ≫ c.W.ι ≫ c.f = g ≫ U.ι ∧ Nonempty V ∧ IsOpenImmersion j ∧
      (Set.range c.mark)ᶜ ⊆ Set.range j ∧
      Split ((EtSite.map g).pullSheets a) := by
  have := IsProjective.isProper s
  have := smooth_one s
  have out := bad (Set.mem_range_self (Classical.ofNonempty : Sp k))
  have : Nontrivial S := by
    obtain ⟨x,hx⟩ := (Classical.ofNonempty : U.toScheme)
    exact ⟨x, _, ne_of_mem_of_not_mem hx out⟩
  have := LocallyOfFiniteType.isLocallyNoetherian s
  have : IsAffine U.toScheme :=
    affine s U (Set.nonempty_coe_sort.mp (inferInstanceAs (Nonempty U.toScheme))) ⟨_,out⟩
  obtain ⟨X,g,conn,et,fin,t⟩ := split_cover (U.ι ≫ s) l
  have := IsProjective.of_finite g
  have := (g ≫ U.ι ≫ s).isIntegral_of_smooth
  obtain ⟨B,f,i,ib,proj,sm,pb⟩ := Resolution.relative_model (Mu.ff_prime k).pos s U.ι g
    (g ≫ U.ι ≫ s).isRegularLocalRing

  have := IsProjective.isProper f
  have : IsOpenImmersion i := MorphismProperty.of_isPullback pb.flip inferInstance
  have dim : krullDim B = 1 := by
    have : SmoothOfRelativeDimension 1 ((g ≫ U.ι) ≫ s) :=
      smoothOfRelativeDimension_comp 0 1 _ _
    exact (Mu.Dim.open_eq (f ≫ s) i).symm.trans (dim_one ((g ≫ U.ι) ≫ s))
  have : IsDominant f := by
    have h : IsOpen (Set.range (i ≫ f)) := pb.w.symm ▸ (g ≫ U.ι).isOpenMap.isOpen_range
    exact ⟨(h.dense (Set.range_nonempty _)).mono (Set.range_comp_subset_range _ _)⟩
  have := LocallyOfFiniteType.isLocallyNoetherian f
  have := QuasiCompact.compactSpace_of_compactSpace (f ≫ s)
  have : AlgebraicGeometry.IsNoetherian B := ⟨⟩
  have := finite_morphism dim.le f
  have e : Etale (f ∣_ U) := by
    rw [← IsPullback.isoIsPullback_hom_snd _ _ (isPullback_morphismRestrict f U).flip pb]
    infer_instance
  obtain ⟨W,p,wp,hW⟩ := marked_open s U φ mark bad f dim

  have r : Set.range i = f ⁻¹' U := by
    rw [← IsPullback.isoIsPullback_hom_fst _ _ pb (isPullback_morphismRestrict f U).flip,
      Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp, Set.range_eq_univ.mpr (Scheme.Hom.surjective _),
      Set.image_univ, Scheme.Opens.range_ι]
    rfl
  let j := IsOpenImmersion.lift W.ι i (by rw [W.range_ι,hW,r]; exact Set.subset_union_left)
  have w : j ≫ W.ι = i := IsOpenImmersion.lift_fac ..
  have : IsOpenImmersion (j ≫ W.ι) := w.symm ▸ ‹IsOpenImmersion i›
  refine ⟨⟨B,f,ib,(smdim _ _).mpr (by simpa using dim),dim,inferInstance,inferInstance,
      inferInstance,f.flat_over_smooth_curve s (dim_one s).le,e,W,p,wp,hW⟩,
    X,j,g,show j ≫ W.ι ≫ f = _ by rw [← Category.assoc,w,pb.w],
    inferInstance, IsOpenImmersion.of_comp j W.ι, ?_, t⟩
  rw [← r, ← w] at hW
  intro x hx
  rcases hW.le x.property with ⟨y,hy⟩ | ⟨y,hy⟩
  · exact ⟨y, Subtype.ext hy⟩
  · exact (hx ⟨y,Subtype.ext hy⟩).elim

end OAI.AlgebraicGeometry.FunctionFieldBSD.SurfaceTate
