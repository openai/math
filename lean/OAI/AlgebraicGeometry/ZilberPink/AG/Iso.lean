module

public import OAI.AlgebraicGeometry.ZilberPink.AG.ImmZ

/-!
# Isomorphisms
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.AG

open CategoryTheory _root_.AlgebraicGeometry Topology Set
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic

variable {X Y Z : Type} [Var X] [Var Y] [Var Z]

abbrev IsoMorph (f : X → Y) := MorphWith (MorphismProperty.isomorphisms _) f

namespace IsoMorph

variable {f : X → Y}

lemma isIso (hf : IsoMorph f) : IsIso hf.morph.arrow.hom := hf.prop

lemma isIso_arrow (hf : IsoMorph f) : IsIso hf.morph.arrow :=
  have := hf.isIso
  SFT.isIso_of_hom _

lemma mk (hf : Morph f) {g : Y → X} (hg : Morph g)
    (h : Function.LeftInverse g f) (k : Function.LeftInverse f g) : IsoMorph f := by
  have : IsIso hf.arrow := by
    refine ⟨hg.arrow, onPts_injective ?_, onPts_injective ?_⟩
    · ext x
      simpa using h x
    · ext y
      simpa using k y
  exact MorphWith.of_morph hf (inferInstanceAs (IsIso hf.arrow.hom))

lemma onPts (a : model X ⟶ model Y) [IsIso a] : IsoMorph (AG.onPts a) :=
  ⟨a,rfl,inferInstanceAs (IsIso a.hom)⟩

lemma exists_inverse (hf : IsoMorph f) :
    ∃ g, IsoMorph g ∧ Function.LeftInverse g f ∧ Function.LeftInverse f g := by
  have := hf.isIso_arrow
  refine ⟨_,onPts (inv hf.morph.arrow),?_,?_⟩
  · intro x
    simpa only [onPts_comp, Morph.onPts_arrow, onPts_id] using
      congrArg (fun b => AG.onPts b x) (IsIso.hom_inv_id hf.morph.arrow)
  · intro x
    simpa only [onPts_comp, Morph.onPts_arrow, onPts_id] using
      congrArg (fun b => AG.onPts b x) (IsIso.inv_hom_id hf.morph.arrow)

lemma bijective (hf : IsoMorph f) : Function.Bijective f :=
  let ⟨_,_,h,k⟩ := hf.exists_inverse; ⟨h.injective,k.surjective⟩

lemma openImm (hf : IsoMorph f) : OpenImm f :=
  have := hf.isIso
  MorphWith.of_morph hf.morph (inferInstanceAs (IsOpenImmersion _))

lemma closedImm (hf : IsoMorph f) : ClosedImm f :=
  have := hf.isIso
  MorphWith.of_morph hf.morph (inferInstanceAs (IsClosedImmersion _))

lemma imm (hf : IsoMorph f) : Imm f := hf.openImm.imm

lemma symm {e : X ≃ Y} (he : IsoMorph e) : IsoMorph e.symm := by
  obtain ⟨g,hg,_,k⟩ := he.exists_inverse
  exact hg.congr (fun y => e.injective ((k y).trans (e.apply_symm_apply y).symm))

end IsoMorph

lemma Imm.isoMorph {f : X → Y} (hf : Imm f) (h : Function.Surjective f) : IsoMorph f := by
  let e := Equiv.ofBijective f ⟨hf.injective,h⟩
  exact IsoMorph.mk hf.morph
    (hf.morph_of_comp (Morph.id.congr (fun y => (e.apply_symm_apply y).symm)))
    e.symm_apply_apply e.apply_symm_apply

end OAI.AlgebraicGeometry.ZilberPink.AG
