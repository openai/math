import OAI.CategoryTheory.DG.HasObjectLabels
import OAI.Geometry.Skein.SeamGrammar.Substitution

/-!
A map of substitution systems acts on terms in normalized contexts and computes each component of
the induced arrow.
-/

/-! ## Normalized rename on terms -/

namespace OAI.CategoryTheory.DG

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category SubstitutionSystem OAI.Geometry.Skein.SeamGrammar.Inset

universe u u' v v'

namespace SubstitutionMap

variable {C : Type u} {D : Type u'}
variable [SubstitutionSystem.{v} C] [SubstitutionSystem.{v'} D]
variable {p : C → D} (R : SubstitutionMap p)
variable {x y : TermContext C} {c : C}

def normalizedTerm (t : Term x c) : Term ((x.post p).normalize) (p c) :=
  substitute (R.term t) (x.post p).fromNormalized

private theorem after_toNormalized (f : x ⟶ y) (i : y.Pos) :
    ((R.arrow f) ≫ (y.post p).toNormalized).term i =
    (((y.post p).normalize_color i).symm.ndrec
      (motive := fun c => Term (x.post p) c) (R.term (f.term i))) := by
  suffices ∀ c (e : (y.post p).color i = c),
      substitute ((y.post p).asVar i c e) (R.arrow f) =
      e.ndrec (motive := fun c => Term (x.post p) c) (R.term (f.term i))
    from this _ _
  rintro _ rfl
  exact substitute_var ..

theorem normalizedTerm_var (x : TermContext C) (i : x.Pos) :
    R.normalizedTerm (var x i) = (x.post p).fromNormalized.term i := by
  rw [normalizedTerm, R.variable_eq]
  exact substitute_var ..

/-- Term `i` of the image arrow. The transport is trivial at literals. -/
theorem map_component (f : x ⟶ y) (i : y.Pos) :
    (R.functor.map f).term i =
    ((y.post p).normalize_color i).symm.ndrec
      (motive := fun c => Term (x.post p).normalize c) (R.normalizedTerm (f.term i)) := by
  change substitute ((R.arrow f ≫ (y.post p).toNormalized).term i) _ = _
  rw [R.after_toNormalized]
  generalize_proofs e
  generalize (y.post p).normalize.color i = c at *
  cases e
  rfl

theorem map_to_one (f : x ⟶ ctx⟦c⟧) :
    R.functor.map f = termArrow (R.normalizedTerm (f.term (0 : Fin 1))) :=
  ((termArrow_eq ..).mpr (R.map_component f (0 : Fin 1)).symm).symm

theorem map_termArrow (t : Term x c) :
    R.functor.map (termArrow t) = termArrow (R.normalizedTerm t) :=
  R.map_to_one (termArrow t)

/-- Normalized reading of substitution is substitution by the normalized image arrow. -/
theorem normalizedTerm_substitute (t : Term y c) (f : x ⟶ y) :
    R.normalizedTerm (substitute t f) = substitute (R.normalizedTerm t) (R.functor.map f) :=
  (termArrow_eq (R.normalizedTerm (substitute t f)) (R.functor.map f ≫
        termArrow (R.normalizedTerm t))).mp
    (by rw [← R.map_termArrow, ← R.map_termArrow, ← R.functor.map_comp]
        exact congrArg _ (termArrow_comp ..))

theorem normalizedTerm_constantTerm (x : TermContext C) (k : Term ctx⟦⟧ c) :
    R.normalizedTerm (weakenClosed x k) = weakenClosed _ (R.normalizedTerm k) := by
  rw [weakenClosed, R.normalizedTerm_substitute, weakenClosed]
  exact congrArg _ (TermContext.hom_ext fun i => Fin.elim0 i)

theorem normalizedTerm_if_constantTerm {k : Term ctx⟦⟧ (p c)} {t : Term x c}
    (h : R.term t = weakenClosed _ k) :
    R.normalizedTerm t = weakenClosed _ k := by
  rw [normalizedTerm, h, weakenClosed_substitute]

theorem normalizedTerm_used (t : Term x c) :
    used (R.normalizedTerm t) = used t := by
  rw [normalizedTerm, used_substitute, R.support]
  change {j | ∃ i ∈ used t, j ∈ used ((x.post p).normalize.asVar i _ _)} = _
  ext j
  simp

end SubstitutionMap

end

end OAI.CategoryTheory.DG
