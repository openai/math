import OAI.CategoryTheory.DG.DGCat.MoritaEquivalence
import OAI.CategoryTheory.DG.NormalizedSubstitution

/-!
Substitution in a two-slot context inserts a constant to the left or right of a term.
-/

namespace OAI.CategoryTheory.DG

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category SubstitutionSystem OAI.Geometry.Skein.SeamGrammar.Inset

universe u u' v v'
variable {C : Type u} [SubstitutionSystem.{v} C] {a b : C}
variable {x : TermContext C}

/-- Pair terms using disjoint sets of inputs. -/
def pairArrow (m : Term x a) (n : Term x b)
    (h : Disjoint (used m) (used n)) :
    x ⟶ ctx⟦a, b⟧ :=
  pair id a m (termArrow n) (Fin.cases h (fun i => Fin.elim0 i))

theorem pairArrow_eq (m : Term x a) (n : Term x b)
    (h : Disjoint (used m) (used n)) (f : x ⟶ ctx⟦a, b⟧) :
    pairArrow m n h = f ↔ m = f.term (0 : Fin 2) ∧ n = f.term (1 : Fin 2) := by
  constructor
  · rintro rfl; exact ⟨rfl, rfl⟩
  · rintro ⟨l, r⟩
    exact TermContext.hom_ext (Fin.cases l (Fin.cases r (fun i => Fin.elim0 i)))

def appendConstant (a : C) (m : Term ctx⟦⟧ b) :
    ctx⟦a⟧ ⟶ ctx⟦a, b⟧ :=
  pairArrow (var ctx⟦a⟧ (0 : Fin 1)) (weakenClosed _ m) (by simp [weakenClosed_used])

def prependConstant (m : Term ctx⟦⟧ a) (b : C) :
    ctx⟦b⟧ ⟶ ctx⟦a, b⟧ :=
  plug id a m ctx⟦b⟧

theorem appendConstant_active (a : C) (m : Term ctx⟦⟧ b) :
    Active (appendConstant a m) := by
  apply (TermContext.active_iff _).mpr
  intro i
  refine ⟨(0 : Fin 2), ?_⟩
  change i ∈ used (var ctx⟦a⟧ (0 : Fin 1))
  rw [used_var]
  exact Subsingleton.elim (α := Fin 1) ..

theorem prependConstant_active (m : Term ctx⟦⟧ a) (b : C) :
    Active (prependConstant m b) := by
  apply (TermContext.active_iff _).mpr
  intro i
  refine ⟨(1 : Fin 2), ?_⟩
  change i ∈ used (var ctx⟦b⟧ (0 : Fin 1))
  rw [used_var]
  exact Subsingleton.elim (α := Fin 1) ..

/-- Pair two constants as a nullary term. -/
def constantPair (m : Term ctx⟦⟧ a) (n : Term ctx⟦⟧ b) :
    ctx⟦⟧ ⟶ ctx⟦a, b⟧ :=
  pairArrow m n (Set.disjoint_left.mpr (fun {i} => Fin.elim0 i))

theorem prependConstant_eq (m : Term ctx⟦⟧ a) (b : C) :
    prependConstant m b =
      pairArrow (weakenClosed _ m) (var ctx⟦b⟧ (0 : Fin 1)) (by simp [weakenClosed_used]) :=
  ((pairArrow_eq ..).mpr ⟨rfl, rfl⟩).symm

theorem termArrow_appendConstant (m : Term ctx⟦⟧ a) (n : Term ctx⟦⟧ b) :
    termArrow m ≫ appendConstant a n = constantPair m n :=
  ((pairArrow_eq ..).mpr ⟨
    (substitute_var (0 : Fin 1) (termArrow m)).symm,
    ((weakenClosed_substitute _ _).trans (weakenClosed_nil _)).symm⟩).symm

theorem termArrow_prependConstant (m : Term ctx⟦⟧ a) (n : Term ctx⟦⟧ b) :
    termArrow n ≫ prependConstant m b = constantPair m n :=
  ((pairArrow_eq ..).mpr ⟨
    ((weakenClosed_substitute _ _).trans (weakenClosed_nil _)).symm,
    (substitute_var (0 : Fin 1) (termArrow n)).symm⟩).symm

namespace SubstitutionMap

variable {D : Type u'} [SubstitutionSystem.{v'} D] {p : C → D} (R : SubstitutionMap p)

theorem map_pairArrow (m : Term x a) (n : Term x b) (h) :
    R.functor.map (pairArrow m n h) =
    pairArrow (R.normalizedTerm m) (R.normalizedTerm n)
      (by rwa [normalizedTerm_used, normalizedTerm_used]) :=
  ((pairArrow_eq ..).mpr
    ⟨(R.map_component (pairArrow m n h) (0 : Fin 2)).symm,
     (R.map_component (pairArrow m n h) (1 : Fin 2)).symm⟩).symm

theorem map_pair (m : Term ctx⟦⟧ a) (n : Term ctx⟦⟧ b) :
    R.functor.map (constantPair m n) =
    constantPair (R.normalizedTerm m) (R.normalizedTerm n) :=
  R.map_pairArrow m n _

theorem map_appendConstant (a : C) (m : Term ctx⟦⟧ b) :
    R.functor.map (appendConstant a m) = appendConstant (p a) (R.normalizedTerm m) := by
  rw [appendConstant, R.map_pairArrow]
  apply (pairArrow_eq ..).mpr
  exact ⟨R.normalizedTerm_var .., R.normalizedTerm_constantTerm ..⟩

theorem map_prependConstant (m : Term ctx⟦⟧ a) (b : C) :
    R.functor.map (prependConstant m b) = prependConstant (R.normalizedTerm m) (p b) := by
  rw [prependConstant_eq, R.map_pairArrow]
  apply (pairArrow_eq ..).mpr
  exact ⟨R.normalizedTerm_constantTerm .., R.normalizedTerm_var ..⟩

end SubstitutionMap

namespace SplitDiagram
open MonoidalCategory

variable (E : SplitDiagram (TermContext C) DG.DGCat)

theorem split_insert {y : TermContext C}
    (c : ContextPartition y ctx⟦a⟧ x) {f : x ⟶ y} (hf : Active f) (m : Term ctx⟦⟧ a)
    (hf₁ : (f ≫ c.fst).term (0 : Fin 1) = weakenClosed _ m)
    (hf₂ : f ≫ c.snd = 𝟙 x) :
    E.map hf ≫ E.splitPartition c = DGCat.leftPt (E.closedTermValue m) (E.obj x) := by
  have eq₁ : f ≫ c.fst = (ContextPartition.leftEmpty x).fst ≫ termArrow m := by
    apply TermContext.hom_ext
    refine Fin.cases ?_ (fun i => Fin.elim0 i)
    exact hf₁.trans (congrArg (substitute m) (TermContext.hom_ext (fun i => Fin.elim0 i)))
  have eq₂ : f ≫ c.snd = (ContextPartition.leftEmpty x).snd ≫ 𝟙 x := by
    rw [hf₂, comp_id]
    rfl
  have e : IsEmpty (Slot (ctx⟦⟧ : TermContext C)) := ⟨fun i => Fin.elim0 i⟩
  have h : (E.unit e).inv ≫ E.map (termArrow_nil m) = DGCat.point (E.closedTermValue m) :=
    DGCat.unit_ext rfl
  have k := E.cons (ContextPartition.leftEmpty x).cuts rfl e
  rw [← tensorHom_id] at k
  rw [splitPartition, E.natural (ContextPartition.leftEmpty x).cuts c.cuts hf (termArrow_nil m)
      (Active.id x) eq₁ eq₂, E.map_id, DGCat.leftPt, ← h, ← k, assoc,
      tensorHom_comp_tensorHom, Iso.hom_inv_id_assoc, id_comp]

theorem splitAt_prependConstant (m : Term ctx⟦⟧ a) (b : C) :
    E.map (prependConstant_active m b) ≫ E.splitPartition (ContextPartition.first a ctx⟦b⟧)
      = DGCat.leftPt (E.closedTermValue m) (E.obj ctx⟦b⟧) :=
  E.split_insert _ _ m
    (substitute_var (0 : Fin 2) (prependConstant m b))
    (TermContext.hom_ext (Fin.cases (substitute_var (1 : Fin 2) (prependConstant m b))
      (fun i => Fin.elim0 i)))

theorem splitAt_appendConstant (a : C) (m : Term ctx⟦⟧ b) :
    E.map (appendConstant_active a m) ≫ E.splitPartition (ContextPartition.first a ctx⟦b⟧)
      = DGCat.rightPt (E.obj ctx⟦a⟧) (E.closedTermValue m) := by
  let c := (ContextPartition.first a ctx⟦b⟧).swap
  have h := E.split_insert c (appendConstant_active a m) m
    (substitute_var (1 : Fin 2) (appendConstant a m))
    (TermContext.hom_ext (Fin.cases (substitute_var (0 : Fin 2) (appendConstant a m))
      (fun i => Fin.elim0 i)))
  change _ ≫ E.split c.cuts.flip = _
  rw [E.flip c.cuts, ←assoc, h, DGCat.leftPt, assoc,
    BraidedCategory.braiding_naturality, leftUnitor_inv_braiding_assoc]; rfl

end SplitDiagram

end

end OAI.CategoryTheory.DG
