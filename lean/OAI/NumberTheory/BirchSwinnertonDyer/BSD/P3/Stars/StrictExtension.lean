module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.AdditiveExtend

/-!
# Strictifying timed extension
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars

open CategoryTheory Limits

universe v v' u u'
variable {ι G : Type} [Group G]
variable {p q : Aster ι G → Prop} {b b' : Base ι G} {C : Type u} [Category.{v} C]


open SharedCat

variable [Preadditive C] [FDel C]
variable {X : Subtype p ⥤ C}

/-- Transport the wide system by a fast isomorphism so restriction is strict. -/
lemma TimedExtension.strictify {le : p ≤ q} (E : TimedExtension X le) :
    ∃ (Y : Subtype q ⥤ C) (e : E.wide ≅ Y),
      (∀ A, Del 0 (e.hom.app A)) ∧ (∀ A, Del 0 (e.inv.app A)) ∧
      (restrict le).obj Y = X := by
  have aux (A : Subtype q) : ∃ O, ∃ i : E.wide.obj A ≅ O,
      Del 0 i.hom ∧ Del 0 i.inv ∧ ∀ a : p A.val,
        ∃ h : O = X.obj ⟨_,a⟩, i.inv ≫ E.iso.hom.app ⟨_,a⟩ = eqToHom h := by
    by_cases a : p A.val
    · exact ⟨_, E.iso.app ⟨_,a⟩, E.hom_fast _, E.inv_fast _,
        fun _ => ⟨rfl,(E.iso.app ⟨_,a⟩).inv_hom_id⟩⟩
    · exact ⟨_,Iso.refl _,Del.id _,Del.id _,fun h => (a h).elim⟩
  choose O i f g p using aux
  let e := E.wide.isoCopyObj O i
  exact ⟨_,e,f,g,Functor.ext_of_iso ((restrict le).mapIso e.symm ≪≫ E.iso)
    (fun A => (p (widen le A) A.property).choose)
    (fun A => (p (widen le A) A.property).choose_spec)⟩

variable [LinearOrder ι] [HasFastSums C] [HasFastSplitting C]
variable {ℓ : ℝ} {bw : ι → ℝ}

lemma Fast12.strict (h : Fast12 X ℓ bw) (hp : Span b p q ℓ) :
    ∃ Y : Subtype q ⥤ C, Fast12 Y ℓ bw ∧ (Stars.restrict hp.incl).obj Y = X := by
  obtain ⟨E⟩ := hp.timed_extension h.timed
    (fun i => (h.fixed i).toSubdivision) (fun i => (h.fixed i).shrink)
  obtain ⟨Y,e,f,g,r⟩ := E.strictify
  exact ⟨Y,(hp.fast12 E h).transport e f g,r⟩

lemma Fast12.strict13 (h : Fast12 X ℓ bw) (hp : Stage b ℓ p) :
    ∃ Y : Subtype b.Valid ⥤ C, Fast13 Y ℓ bw ∧ (Stars.restrict hp.valid).obj Y = X := by
  obtain ⟨Y,k,r⟩ := h.strict hp.span
  exact ⟨Y,k.fast13 hp.span.large,r⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars
