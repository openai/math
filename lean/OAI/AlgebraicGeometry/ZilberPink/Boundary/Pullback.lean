module

public import OAI.AlgebraicGeometry.ZilberPink.AG.QBasics
public import OAI.AlgebraicGeometry.ZilberPink.AG.OpenImm
import OAI.AlgebraicGeometry.ZilberPink.AG.QSmoothPt
import OAI.AlgebraicGeometry.ZilberPink.AG.Birational

/-!
# Cutting back an immersion
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.AG
open OAI.NumberTheory.Transcendence Set

variable {X Y : Type} [Var X] [Var Y] [QForm Y] {U : Set X} [Fact (ZLC U)]

/-- Injective morphism with locally closed defined image: cut back to
an open to get immersion with defined image. -/
lemma cutback {f : U → Y} (hir : ZI (univ : Set X))
    (hu : ZO U) (hne : U.Nonempty)
    (hf : Morph f) (hi : Function.Injective f)
    (hz : ZLC (range f)) (hd : Defined (range f)) :
    ∃ (V : Set X) (h : V ⊆ U) (_ : Fact (ZLC V)), ZO V ∧ V.Nonempty ∧
      Imm (f ∘ inclusion h) ∧ Defined (range (f ∘ inclusion h)) := by
  have : Fact (ZLC (range f)) := ⟨hz⟩
  have : Fact (Defined (range f)) := ⟨hd⟩
  let g := rangeFactorization f
  have mg : Morph g := hf.subtype_mk _
  have ig : Function.Injective g := fun _ _ h => hi (congrArg Subtype.val h)
  have sg : Function.Surjective g := rangeFactorization_surjective
  let W := {y : range f | SmoothPt y}
  have hw : ZO W := zo_smoothPt
  have : Fact (ZLC W) := ⟨hw.zlc⟩
  have : Nonempty (range f) := ⟨g (Classical.choice hne.to_subtype)⟩
  have nw : W.Nonempty := dense_smoothPt.nonempty
  let V := Subtype.val '' (g ⁻¹' W)
  have hv : ZO V := (hw.preimage mg).image hu.openImm_val
  have : Fact (ZLC V) := ⟨hv.zlc⟩
  have nv : V.Nonempty := (nw.preimage sg).image _
  have sub : V ⊆ U := by rintro _ ⟨x,-,rfl⟩; exact x.prop
  have mi : Morph (inclusion sub) := morph_val.subtype_mk _
  let a (x : V) : W := ⟨g (inclusion sub x), by
    obtain ⟨y,hy,e⟩ := x.prop
    rw [show inclusion sub x = y from Subtype.ext e.symm]
    exact hy⟩
  have ma : Morph a := (mg.comp mi).subtype_mk _
  have ia : Function.Injective a := fun _ _ e =>
    inclusion_injective sub (ig (congrArg Subtype.val e))
  have sa : Function.Surjective a := by
    rintro ⟨y,hy⟩
    obtain ⟨x,rfl⟩ := sg y
    exact ⟨⟨_,x,hy,rfl⟩,rfl⟩
  have iso := ma.isoMorph_of_normal ⟨ia,sa⟩
    (hv.openImm_val.zi_preimage hir (by obtain ⟨x,hx⟩ := nv; exact ⟨⟨x,hx⟩,trivial⟩))
    (normalVar_of_smooth (hw.smooth_iff.mpr fun _ h => h))
  refine ⟨V,sub,inferInstance,hv,nv,?_⟩
  rw [show f ∘ inclusion sub = Subtype.val ∘ Subtype.val ∘ a from rfl]
  refine ⟨imm_val.comp (imm_val.comp iso.imm),?_⟩
  rw [range_comp,range_comp,sa.range_eq,image_univ,Subtype.range_val]
  exact defined_smoothPt.image qmorph_val

end OAI.AlgebraicGeometry.ZilberPink.AG
