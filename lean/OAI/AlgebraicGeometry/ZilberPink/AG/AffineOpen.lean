module

public import OAI.AlgebraicGeometry.ZilberPink.AG.AffineEmbed
public import OAI.AlgebraicGeometry.ZilberPink.AG.QLocal

/-!
# Affine opens
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.AG

open CategoryTheory _root_.AlgebraicGeometry Topology Set
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic

variable {X Y : Type} [Var X] [Var Y] {x : X} {s : Set X}

lemma affine_range {A B : Scheme.{0}} (i : A ⟶ B) [IsOpenImmersion i]
    {U : B.Opens} (h : range i = U) : IsAffine A ↔ IsAffineOpen U := by
  let e := IsOpenImmersion.isoOfRangeEq i U.ι (by rw [h,Scheme.Opens.range_ι])
  change IsAffine A ↔ IsAffine U.toScheme
  exact ⟨fun _ => isAffine_of_isAffineHom e.inv, fun _ => isAffine_of_isAffineHom e.hom⟩

lemma ZO.affine_iff [Fact (ZLC s)] (hs : ZO s) :
    IsAffine (model ↥s).X ↔ IsAffineOpen (X := (model X).X) ⟨_,hs.sch_open⟩ := by
  have := hs.openImm_val.prop
  apply affine_range morph_val.arrow.hom
  rw [← sch_range morph_val,Subtype.range_val]; rfl

lemma ZO.affine_iff_q [QForm X] [Fact (ZLC s)] [d : Fact (Defined s)] (hs : ZO s) :
    IsAffine (qmodel ↥s).X ↔ IsAffineOpen (X := (qmodel X).X) ⟨_,hs.qsch_open d.out⟩ := by
  have := qmorph_val.openImm_arrow hs.openImm_val
  apply affine_range qmorph_val.arrow.hom
  rw [← qsch_range qmorph_val,Subtype.range_val]; rfl

lemma exists_affine_open (h : s ∈ znhds x) :
    ∃ (t : Set X) (_ : Fact (ZLC t)), ZO t ∧ x ∈ t ∧ t ⊆ s ∧ IsAffine (model ↥t).X := by
  obtain ⟨_,hs,⟨U,hU,rfl⟩,hx⟩ := mem_znhds.mp h
  obtain ⟨_,⟨V,hV,rfl⟩,hxV,k⟩ :=
    (model X).X.isBasis_affineOpens.exists_subset_of_mem_open (show supp x ∈ U from hx) hU
  have ht : ZO (supp ⁻¹' (V : Set _)) := ⟨_,V.2,rfl⟩
  refine ⟨_,⟨ht.zlc⟩,ht,hxV,fun _ hy => hs (k hy),?_⟩
  have := Fact.mk ht.zlc
  rw [ht.affine_iff, show (⟨_,ht.sch_open⟩ : (model X).X.Opens) = V from
    SetLike.coe_injective (sch_preimage_supp (constr_open V.2))]
  exact hV

lemma exists_affine_open_q [QForm X] (h : s ∈ qnhds x) :
    ∃ (t : Set X) (_ : Fact (ZLC t)) (_ : Fact (Defined t)),
      ZO t ∧ x ∈ t ∧ t ⊆ s ∧ IsAffine (qmodel ↥t).X := by
  obtain ⟨_,hs,ho,d,hx⟩ := mem_qnhds.mp h
  obtain ⟨_,⟨V,hV,rfl⟩,hxV,k⟩ :=
    (qmodel X).X.isBasis_affineOpens.exists_subset_of_mem_open
      (d.mem_qsch.mpr hx) (ho.qsch_open d)
  have ht := zo_preimage_qsupp.mpr V.2
  have dt := defined_preimage_qsupp (X := X) (V : Set _)
  have := Fact.mk ht.zlc
  have := Fact.mk dt
  refine ⟨_,⟨ht.zlc⟩,⟨dt⟩,ht,hxV,fun _ hy => hs (d.mem_qsch.mp (k hy)),?_⟩
  rw [ht.affine_iff_q, show (⟨_,ht.qsch_open dt⟩ : (qmodel X).X.Opens) = V from
    SetLike.coe_injective qsch_preimage_qsupp]
  exact hV

lemma affine_of_q [QForm X] [IsAffine (qmodel X).X] : IsAffine (model X).X :=
  let ⟨_,_,_,i,_⟩ := exists_closedImm_q (X := X)
  i.affine

end OAI.AlgebraicGeometry.ZilberPink.AG
