module

public import OAI.AlgebraicGeometry.ZilberPink.AG.PiAffine
public import OAI.AlgebraicGeometry.ZilberPink.AG.QDescent

/-!
# Embeddings in affine space
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.AG

open CategoryTheory _root_.AlgebraicGeometry Topology Set
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic

variable {X : Type} [Var X] {ι : Type} [Finite ι] {f : X → ι → ℂ}

namespace Morph

/-- Tuple of coordinates. -/
def coords (h : Morph f) (i) := (h.apply i).section

@[simp] lemma valΓ_coords (h : Morph f) (x : X) (i) :
    valΓ x (h.coords i) = f x i := (h.apply i).valΓ_section x

lemma comp_piAffine_affCoord (h : Morph f) :
    (h.arrow ≫ piAffine ι).affCoord = h.coords := by
  ext1 i
  rw [SFT.affCoord_comp]
  apply section_ext
  intro x
  rw [valΓ_app,valΓ_piAffine,valΓ_coords]

/-- Evaluation into global sections in these coordinates. -/
def poly (h : Morph f) : MvPolynomial ι ℂ →+* Γ((model X).X, ⊤) :=
  evalΓ _ h.coords

@[simp] lemma valΓ_poly (h : Morph f) (x : X) (p : MvPolynomial ι ℂ) :
    valΓ x (h.poly p) = MvPolynomial.eval (f x) p := by
  induction p using MvPolynomial.induction_on with
  | C c => rw [poly,evalΓ,MvPolynomial.eval₂Hom_C,valΓ_const,MvPolynomial.eval_C]
  | add p q ih jh => rw [map_add,map_add,ih,jh,map_add]
  | mul_X p i ih =>
    rw [map_mul,map_mul,ih,map_mul,MvPolynomial.eval_X,poly,evalΓ,MvPolynomial.eval₂Hom_X',
        valΓ_coords]

lemma immersion_arrow_iff (h : Morph f) :
    IsClosedImmersion h.arrow.hom ↔ IsAffine (model X).X ∧ Function.Surjective h.poly := by
  rw [← MorphismProperty.cancel_right_of_respectsIso @IsClosedImmersion _ (piAffine ι).hom,
    ← SFT.comp_hom, closedImmersion_iff_evalΓ, comp_piAffine_affCoord, poly]

lemma closedImm_iff (h : Morph f) :
    ClosedImm f ↔ IsAffine (model X).X ∧ Function.Surjective h.poly :=
  (show ClosedImm f ↔ IsClosedImmersion h.arrow.hom from
    ⟨fun k => k.prop,MorphWith.of_morph h⟩).trans h.immersion_arrow_iff

lemma poly_bijective (h : Morph f) (k : IsoMorph f) : Function.Bijective h.poly := by
  have := k.isIso_arrow
  rw [poly, ← h.comp_piAffine_affCoord]
  exact evalΓ_bijective _

end Morph

lemma qsection_ext [QForm X] {s t : Γ((qmodel X).X, ⊤)} (h : ∀ x, qvalΓ x s = qvalΓ x t) :
    s = t :=
  (affineLineHom _).symm.injective (qonPts_injective (Y := ℂ)
    (by ext; rw [qonPts_section,qonPts_section,h]))

section
variable [QForm X]

namespace QMorph

/-- Tuple of coordinates. -/
def coords (h : QMorph f) (i) := (h.apply i).section

@[simp] lemma qvalΓ_coords (h : QMorph f) (x : X) (i) :
    qvalΓ x (h.coords i) = f x i := (h.apply i).qvalΓ_section x

lemma comp_qpiAffine_affCoord (h : QMorph f) :
    (h.arrow ≫ qpiAffine ι).affCoord = h.coords := by
  ext1 i
  rw [SFT.affCoord_comp]
  apply qsection_ext
  intro x
  rw [qvalΓ_app,qvalΓ_qpiAffine,qvalΓ_coords]

/-- Evaluation into global sections in these coordinates. -/
def poly (h : QMorph f) : MvPolynomial ι qbar →+* Γ((qmodel X).X, ⊤) :=
  evalΓ _ h.coords

@[simp] lemma qvalΓ_poly (h : QMorph f) (x : X) (p : MvPolynomial ι qbar) :
    qvalΓ x (h.poly p) = MvPolynomial.aeval (f x) p := by
  induction p using MvPolynomial.induction_on with
  | C c => rw [poly,evalΓ,MvPolynomial.eval₂Hom_C,qvalΓ_const,MvPolynomial.aeval_C]; rfl
  | add p q ih jh => rw [map_add,map_add,ih,jh,map_add]
  | mul_X p i ih =>
    rw [map_mul,map_mul,ih,map_mul,MvPolynomial.aeval_X,poly,evalΓ,MvPolynomial.eval₂Hom_X',
        qvalΓ_coords]

lemma immersion_arrow_iff (h : QMorph f) :
    IsClosedImmersion h.arrow.hom ↔ IsAffine (qmodel X).X ∧ Function.Surjective h.poly := by
  rw [← MorphismProperty.cancel_right_of_respectsIso @IsClosedImmersion _ (qpiAffine ι).hom,
    ← SFT.comp_hom, closedImmersion_iff_evalΓ, comp_qpiAffine_affCoord, poly]

lemma closedImm_iff (h : QMorph f) :
    ClosedImm f ↔ IsAffine (qmodel X).X ∧ Function.Surjective h.poly :=
  (show ClosedImm f ↔ IsClosedImmersion h.arrow.hom from
    ⟨h.closedImm_arrow,fun k => MorphWith.of_morph h.morph
      (MorphismProperty.of_isPullback h.comm.pb k)⟩).trans h.immersion_arrow_iff

lemma poly_bijective (h : QMorph f) (k : IsoMorph f) : Function.Bijective h.poly := by
  have := h.isIso_arrow k
  rw [poly, ← h.comp_qpiAffine_affCoord]
  exact evalΓ_bijective _

end QMorph

end

lemma ClosedImm.affine {Y : Type} [Var Y] {g : X → Y} [IsAffine (model Y).X]
    (h : ClosedImm g) : IsAffine (model X).X :=
  have := h.prop
  isAffine_of_isAffineHom h.morph.arrow.hom

lemma QMorph.affine [QForm X] {Y : Type} [Var Y] [QForm Y] {g : X → Y}
    [IsAffine (qmodel Y).X] (h : QMorph g) (k : ClosedImm g) : IsAffine (qmodel X).X :=
  have := h.closedImm_arrow k
  isAffine_of_isAffineHom h.arrow.hom

lemma exists_closedImm [IsAffine (model X).X] :
    ∃ (ι : Type) (_ : Finite ι) (f : X → ι → ℂ), ClosedImm f := by
  obtain ⟨ι,_,a,h⟩ := SFT.exists_closedImmersion_affSpace (model X)
  exact ⟨ι,_,_,a ≫ inv (piAffine ι),rfl, by rw [SFT.comp_hom]; infer_instance⟩

lemma exists_closedImm_q [QForm X] [IsAffine (qmodel X).X] :
    ∃ (ι : Type) (_ : Finite ι) (f : X → ι → ℂ), ClosedImm f ∧ QMorph f := by
  obtain ⟨ι,_,a,h⟩ := SFT.exists_closedImmersion_affSpace (qmodel X)
  let j := a ≫ inv (qpiAffine ι)
  have k := qmorph_qonPts j
  refine ⟨ι,_,_, MorphWith.of_morph k.morph ?_, k⟩
  apply MorphismProperty.of_isPullback k.comm.pb
  rw [arrow_qonPts]
  dsimp only [j, SFT.comp_hom]
  infer_instance

lemma ClosedImm.surjective_poly (h : ClosedImm f) : Function.Surjective h.morph.poly :=
  (h.morph.closedImm_iff.mp h).2

lemma QMorph.surjective_poly [QForm X] (h : QMorph f) (k : ClosedImm f) :
    Function.Surjective h.poly :=
  (h.closedImm_iff.mp k).2

lemma Morph.exists_poly {g : X → ℂ} (hg : Morph g) (h : ClosedImm f) :
    ∃ p : MvPolynomial ι ℂ, ∀ x, MvPolynomial.eval (f x) p = g x := by
  obtain ⟨p,e⟩ := h.surjective_poly hg.section
  exact ⟨p,fun x => by rw [← h.morph.valΓ_poly,e,valΓ_section]⟩

lemma QMorph.exists_poly [QForm X] {g : X → ℂ} (hg : QMorph g)
    (hf : QMorph f) (h : ClosedImm f) :
    ∃ p : MvPolynomial ι qbar, ∀ x, MvPolynomial.aeval (f x) p = g x := by
  obtain ⟨p,e⟩ := hf.surjective_poly h hg.section
  exact ⟨p,fun x => by rw [← hf.qvalΓ_poly,e,qvalΓ_section]⟩

lemma closedImm_of_polynomial [IsAffine (model X).X] (hf : Morph f)
    (h : ∀ g : X → ℂ, Morph g → ∃ p : MvPolynomial ι ℂ, ∀ x, MvPolynomial.eval (f x) p = g x) :
    ClosedImm f := by
  refine hf.closedImm_iff.mpr ⟨inferInstance,fun s => ?_⟩
  obtain ⟨p,e⟩ := h _ (morph_valΓ s)
  exact ⟨p,section_ext (fun x => (hf.valΓ_poly x p).trans (e x))⟩

lemma closedImm_of_polynomial_q [QForm X] [IsAffine (qmodel X).X] (hf : QMorph f)
    (h : ∀ g : X → ℂ, QMorph g →
      ∃ p : MvPolynomial ι qbar, ∀ x, MvPolynomial.aeval (f x) p = g x) :
    ClosedImm f := by
  refine hf.closedImm_iff.mpr ⟨inferInstance,fun s => ?_⟩
  obtain ⟨p,e⟩ := h _ (qmorph_qvalΓ s)
  exact ⟨p,qsection_ext (fun x => (hf.qvalΓ_poly x p).trans (e x))⟩

end OAI.AlgebraicGeometry.ZilberPink.AG
