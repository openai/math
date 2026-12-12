import OAI.Geometry.Skein.SeamGrammar.Substitution

/-!
Active unary terms give componentwise substitutions and commutation squares with general terms.
-/

namespace OAI.CategoryTheory.DG

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category
open SubstitutionSystem OAI.Geometry.Skein.SeamGrammar.Inset

universe u u' v v'
variable {C : Type u} [SubstitutionSystem.{v} C]
variable {D : Type u'} [SubstitutionSystem.{v'} D]

abbrev TermContext.only {I : Type u} (c : I) : TermContext I := ⟨1, fun _ => c⟩

structure UnaryTerm (a b : C) where
  term : Term (TermContext.only a) b
  active : (0 : Fin 1) ∈ used term

namespace UnaryTerm

variable {a b c : C} {x y : TermContext C}

theorem ext {p q : UnaryTerm a b} (e : p.term = q.term) : p = q := by
  cases p; cases q; cases e; rfl

def single (t : Term x a) : x ⟶ TermContext.only a where
  term _ := t
  apart := by intro _ _ _ _ _; exact Subsingleton.elim (α := Fin 1) ..

def apply (p : UnaryTerm a b) (t : Term x a) : Term x b :=
  substitute p.term (single t)

theorem used_apply (p : UnaryTerm a b) (t : Term x a) :
    used (p.apply t) = used t := by
  rw [apply, used_substitute]
  exact Set.ext fun _ => ⟨fun ⟨_, _, h⟩ => h, fun h => ⟨_, p.active, h⟩⟩

theorem substitute_apply (p : UnaryTerm a b) (t : Term y a) (f : x ⟶ y) :
    substitute (p.apply t) f = p.apply (substitute t f) := by
  rw [apply, ← substitute_comp]
  rfl

def refl (a : C) : UnaryTerm a a where
  term := var _ (0 : Fin 1)
  active := by rw [used_var];rfl

theorem refl_apply (t : Term x a) : (refl a).apply t = t :=
  substitute_var (a := TermContext.only a) (0 : Fin 1) (single t)

def comp (p : UnaryTerm a b) (q : UnaryTerm b c) : UnaryTerm a c where
  term := q.apply p.term
  active := by rw [used_apply]; exact p.active

theorem comp_apply (p : UnaryTerm a b) (q : UnaryTerm b c) (t : Term x a) :
    (p.comp q).apply t = q.apply (p.apply t) :=
  q.substitute_apply p.term (single t)

variable {p : C → D}

def map (r : SubstitutionMap p) (f : UnaryTerm a b) : UnaryTerm (p a) (p b) where
  term := r.term f.term
  active := (Set.ext_iff.mp (r.support _) _).mpr f.active

theorem map_apply (r : SubstitutionMap p) (f : UnaryTerm a b) (t : Term x a) :
    r.term (f.apply t) = (map r f).apply (r.term t) :=
  r.substitution f.term _ (single t).apart (single (r.term t)).apart

def componentwise {n : ℕ} {a b : Fin n → C}
    (f : ∀ i, UnaryTerm (a i) (b i)) : TermContext.mk n a ⟶ TermContext.mk n b where
  term i := (f i).apply (var (TermContext.mk n a) i)
  apart := by
    intro i j k
    dsimp only
    rw [used_apply, used_var, used_apply, used_var]
    exact fun e e' => (Set.mem_singleton_iff.mp e).symm.trans e'

section
variable {n : ℕ} {a b d : Fin n → C}
variable (f : ∀ i, UnaryTerm (a i) (b i)) (g : ∀ i, UnaryTerm (b i) (d i))

theorem slotMap_componentwise (i : Fin n) : slotMap (componentwise f) i = some i := by
  rw [TermContext.slotMap_some_iff]
  change i ∈ used ((f i).apply (var (TermContext.mk n a) i))
  rw [used_apply, used_var]
  rfl

theorem active_componentwise : Active (componentwise f) :=
  fun i => ⟨i, slotMap_componentwise f i⟩

theorem term_componentwise (u : x ⟶ TermContext.mk n a) (i) :
    (u ≫ componentwise f).term i = (f i).apply (u.term i) := by
  change substitute ((f i).apply (var (TermContext.mk n a) i)) u = _
  rw [substitute_apply, substitute_var]

theorem componentwise_refl (x : TermContext C) : componentwise (fun i => refl (x.color i)) = 𝟙 x :=
  TermContext.hom_ext (fun _ => refl_apply _)

theorem componentwise_comp :
    componentwise (fun i => (f i).comp (g i)) = componentwise f ≫ componentwise g := by
  refine TermContext.hom_ext (fun i => ?_)
  rw [term_componentwise]
  exact comp_apply ..

theorem map_componentwise (r : SubstitutionMap p) :
    r.raw.map (componentwise f) = componentwise (fun i => map r (f i)) := by
  refine TermContext.hom_ext (fun i => ?_)
  change r.term ((f i).apply _) = _
  rw [map_apply, r.variable_eq]; rfl

end

variable {q : C → D}

abbrev row (f : ∀ c, UnaryTerm (p c) (q c)) (x : TermContext C) :
    x.post p ⟶ x.post q :=
  componentwise (fun i => f (x.color i))

/-- Commutes on a specific term. -/
def Commutes (r : SubstitutionMap p) (s : SubstitutionMap q) (f : ∀ c, UnaryTerm (p c) (q c))
    (t : Term x a) : Prop :=
  (f a).apply (r.term t) = substitute (s.term t) (row f x)

def Natural (r : SubstitutionMap p) (s : SubstitutionMap q) (f : ∀ c, UnaryTerm (p c) (q c)) :
    Prop :=
  ∀ {x a} (t : Term x a), Commutes r s f t

variable {r : SubstitutionMap p} {s : SubstitutionMap q} {f : ∀ c, UnaryTerm (p c) (q c)}

theorem square (u : x ⟶ y) (h : ∀ i, Commutes r s f (u.term i)) :
    r.raw.map u ≫ row f y = row f x ≫ s.raw.map u := by
  refine TermContext.hom_ext (fun i => ?_)
  rw [row, term_componentwise]
  exact h i

def Natural.trans (h : Natural r s f) : r.raw ⟶ s.raw where
  app := row f
  naturality _ _ u := square u fun _ => h _

theorem map_substitute (r : SubstitutionMap p) (t : Term y a) (u : x ⟶ y) :
    r.term (substitute t u) = substitute (r.term t) (r.raw.map u) :=
  r.substitution _ _ u.apart (r.raw.map u).apart

theorem Commutes.substitute {t : Term y a} (h : Commutes r s f t)
    (u : x ⟶ y) (hu : ∀ i, Commutes r s f (u.term i)) :
    Commutes r s f (substitute t u) := by
  unfold Commutes at *
  rw [map_substitute, map_substitute, ← substitute_apply, h, ← substitute_comp, ← substitute_comp,
      square u hu]

end UnaryTerm

end

end OAI.CategoryTheory.DG
