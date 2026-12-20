module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.EtaleCohomology.Desc

import OAI.AlgebraicGeometry.FunctionFieldBSD.EtaleCohomology.DescAffine
import OAI.AlgebraicGeometry.FunctionFieldBSD.EtaleCohomology.Matrix
import OAI.NumberTheory.Transcendence.PeriodRelations.TotalSpace.Existence

/-! # Effective descent of lines -/

namespace OAI.AlgebraicGeometry.FunctionFieldBSD

open _root_.AlgebraicGeometry CategoryTheory Limits OAI.NumberTheory.Transcendence LineBundle OAI.NumberTheory.Transcendence.PeriodRelations

namespace LineDescent

variable {Y : Scheme.{0}}

lemma sigma_frame {ι : Type} {W : ι → Scheme.{0}} (g : ∀ i, W i ⟶ Y) (L : Y.Line)
    (h : ∀ i, ∃ e : (W i).Rawˣ, ((g i).lineMap L).Reg e.val) :
    ∃ e : (∐ W).Rawˣ, ((Sigma.desc g).lineMap L).Reg e.val := by
  choose e he using h
  obtain ⟨T⟩ := TotalSpace.assemblyStepTotExists (fun _ : Unit => L)
  choose j hj cj using fun i => T.universal (g i) (fun _ => (e i).val) (fun _ => he i)
  have hg : Sigma.desc j ≫ T.π = Sigma.desc g := by
    ext1 i
    rw [Sigma.ι_comp_desc_assoc, Sigma.ι_comp_desc, hj]
  have hu : IsUnit ((Sigma.desc j).rawMap (T.coord ())) := Pi.isUnit_iff.mpr (by
    intro z
    obtain ⟨i,w,rfl⟩ : ∃ i, z ∈ Set.range (Sigma.ι W i) := (sigmaOpenCover W).exists_eq z
    rw [← Scheme.Hom.isUnit_rawMap, ← raw_comp, Sigma.ι_comp_desc, cj]
    exact Pi.isUnit_iff.mp (e i).isUnit w)
  rw [← hg, line_comp]
  exact ⟨hu.unit, (T.reg ()).pull (Sigma.desc j)⟩

lemma refine_frame [CompactSpace Y] (L : Y.Line) :
    ∃ (Z : Scheme.{0}) (g : Z ⟶ Y), IsAffine Z ∧ Flat g ∧ Surjective g ∧ (∀ y, SplitAt g y) ∧
      ∃ e : Z.Rawˣ, (g.lineMap L).Reg e.val := by
  have h (y : Y) : ∃ U : Y.Opens, IsAffineOpen U ∧ y ∈ U ∧
      ∃ e : U.toScheme.Rawˣ, (U.ι.lineMap L).Reg e.val := by
    obtain ⟨e,he⟩ := L.exists_frame' y
    obtain ⟨V,hy,h⟩ := he.exists_regOn
    obtain ⟨U,aff,k,le⟩ := exists_isAffineOpen_mem_and_subset (show y ∈ (V : Y.Opens) from hy)
    exact ⟨U,aff,k,Units.map U.ι.rawMap.toMonoidHom e,(h.mono le).pull_ι⟩
  choose U aff mem fr using h
  obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover (fun y => (U y : Set Y))
    (fun y => (U y).isOpen) (fun y _ => Set.mem_iUnion.mpr ⟨y,mem y⟩)
  let W : s → Scheme := fun i => (U i).toScheme
  let g : ∀ i, W i ⟶ Y := fun i => (U i).ι
  have : ∀ i, IsAffine (W i) := fun i => aff i
  have : ∀ i, Flat (g i) := fun i => inferInstanceAs (Flat (U i).ι)
  have cover (y : Y) : ∃ i, y ∈ Set.range (g i) := by
    obtain ⟨i,h,hy⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ y))
    exact ⟨⟨i,h⟩,⟨y,hy⟩,rfl⟩
  refine ⟨_,Sigma.desc g,inferInstance,inferInstance,?_,?_,sigma_frame g L (fun i => fr i)⟩
  · exact Surjective.sigmaDesc_of_union_range_eq_univ
      (Set.eq_univ_of_forall (fun y => Set.mem_iUnion.mpr (cover y)))
  · intro y
    obtain ⟨i,hi⟩ := cover y
    refine ⟨_,Sigma.ι W i,?_⟩
    rw [Sigma.ι_comp_desc]
    exact ⟨inferInstanceAs (IsOpenImmersion (U i).ι),hi⟩

theorem exists_local {X : Scheme.{0}} {f : Y ⟶ X} [Flat f] [Surjective f] [QuasiCompact f]
    (D : Datum f) (x : X) : ∃ A : Local D, x ∈ A.U := by
  obtain ⟨U,hu,hx,_⟩ := exists_isAffineOpen_mem_and_subset (show x ∈ (⊤ : X.Opens) from trivial)
  have : IsAffine U.toScheme := hu
  let V := f ⁻¹ᵁ U
  have : CompactSpace V.toScheme := isCompact_iff_compactSpace.mp (f.isCompact_preimage hu.isCompact)
  obtain ⟨Z,q,_,_,_,hs,e,he⟩ := refine_frame (V.ι.lineMap D.L)
  let g := q ≫ V.ι
  let p := q ≫ f ∣_ U
  have : Surjective (f ∣_ U) := surj_restrict U
  have eq : p ≫ U.ι = g ≫ f := by simp only [p,g,Category.assoc,morphismRestrict_ι,V]
  obtain ⟨H,B,hb,hunit⟩ := affine D g p
    (fun {W} {a b} => by rw [← cancel_mono U.ι, Category.assoc, Category.assoc b, eq,
      ← Category.assoc a g, ← Category.assoc b g]) e (by rw [line_comp]; exact he) ⟨x,hx⟩
  have split (y : Y) (hy : f y ∈ U.ι ''ᵁ B) : SplitAt g y := by
    obtain ⟨T,i,hi,⟨t,et⟩⟩ := hs ⟨y,U.ι_image_le B hy⟩
    refine ⟨T,i,?_⟩
    rw [show i ≫ g = (i ≫ q) ≫ V.ι from (Category.assoc ..).symm]
    exact ⟨inferInstance,t,by rw [Scheme.Hom.comp_apply, et]; rfl⟩
  obtain ⟨A,a⟩ := local_of_split H _ split (fun z hz => hunit z (by
    rw [← Scheme.Hom.comp_apply, ← eq, Scheme.Hom.comp_apply] at hz
    rwa [← U.ι.preimage_image_eq B]))
  refine ⟨A,?_⟩
  rw [a]; exact ⟨⟨x,hx⟩,hb,rfl⟩

end LineDescent

open LineDescent

public instance FPQC.proof : FPQC where
  line f _ _ _ L δ reg cocycle := glue (f := f) ⟨L,δ,reg,cocycle⟩ (exists_local _)
  matrix f := fpqc_matrix f

end OAI.AlgebraicGeometry.FunctionFieldBSD
