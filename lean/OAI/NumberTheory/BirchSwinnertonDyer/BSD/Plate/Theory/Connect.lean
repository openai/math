module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Eval
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.DG.Cohomology

/-!
# Zigzags of theories on cohomology

Here we just define a predicate `Theory.Connect` witnessing a family
of maps on (whole-diagram) cohomology realized by such a zigzag of
quasi-isomorphisms (through theories concentrated in nonnegative
degrees). Will be useful so Galois transport can immediately fuel
more general constructions respecting zigzags.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Theory

open CategoryTheory

variable {C C' : Type*} [Category* C] [Category* C']

/-- Families of cohomology maps. -/
abbrev Pass (T U : Theory C) :=
  ∀ D : Dia C, (D.eval T).H.Hom (D.eval U).H

variable {T U V : Theory C}

/-- Theory map on cohomology of diagrams. -/
@[instance_reducible] def Hom.pass (u : T.Hom U) : Pass T U :=
  fun D => (u.eval D).H

namespace Pass

def Iso (p : Pass T U) : Prop := ∀ D, Function.Bijective (p D)

def Natural (p : Pass T U) : Prop :=
  ∀ {D E : Dia C} {k : ℤ} (f : D.Hom E k) x,
    p D ((f.eval T).H x) = (f.eval U).H (p E x)

@[instance_reducible] def id (T : Theory C) : Pass T T := fun D => (D.eval T).H.id

@[instance_reducible] def comp (p : Pass U V) (q : Pass T U) : Pass T V :=
  fun D => (p D).comp (q D)

def inv (p : Pass T U) (h : p.Iso) : Pass U T :=
  fun D => (p D).inverse₀ (h D)

@[instance_reducible] def pre (p : Pass T U) (F : C' ⥤ C) :
    Pass (T.pre F) (U.pre F) :=
  fun D => p (D.map F)

lemma ext {p q : Pass T U} (h : ∀ D x, p D x = q D x) : p = q :=
  funext fun D => DG.Hom.ext (h D)

@[simp] lemma id_apply (T : Theory C) (D : Dia C) (x) : id T D x = x := rfl

@[simp] lemma comp_apply (p : Pass U V) (q : Pass T U) (D) (x) :
    p.comp q D x = p D (q D x) := rfl

variable {p : Pass T U}

@[simp] lemma inv_apply (h : p.Iso) (D) (x) : p.inv h D (p D x) = x :=
  DG.Hom.inverse₀_apply _ _ _

@[simp] lemma apply_inv (h : p.Iso) (D) (x) : p D (p.inv h D x) = x :=
  DG.Hom.apply_inverse₀ _ _ _

lemma eq_inv_iff (h : p.Iso) (D) (x y) : x = p.inv h D y ↔ p D x = y := by
  rw [← (h D).injective.eq_iff, apply_inv]

lemma inv_eq_iff (h : p.Iso) (D) (x y) : p.inv h D x = y ↔ x = p D y := by
  rw [← (h D).injective.eq_iff, apply_inv]

lemma iso_id (T : Theory C) : (id T).Iso := fun _ => Function.bijective_id

lemma Iso.comp {q : Pass U V} (k : q.Iso) (h : p.Iso) : (q.comp p).Iso :=
  fun D => (k D).comp (h D)

lemma Iso.inv (h : p.Iso) : (p.inv h).Iso := fun D => (p D).bijective_inverse _

lemma Iso.pre (h : p.Iso) (F : C' ⥤ C) : (p.pre F).Iso := fun _ => h _

lemma natural_id (T : Theory C) : (id T).Natural := fun _ _ => rfl

lemma Natural.comp {q : Pass U V} (k : q.Natural) (h : p.Natural) : (q.comp p).Natural := by
  intro D E i f x
  rw [comp_apply, comp_apply, h f, k f]

lemma Natural.inv (h : p.Natural) (e : p.Iso) : (p.inv e).Natural := by
  intro D E i f x
  rw [inv_eq_iff, h f, apply_inv]

lemma inv_pre (e : p.Iso) (F : C' ⥤ C) :
    (p.inv e).pre F = (p.pre F).inv (e.pre F) := rfl

lemma inv_inv (e : p.Iso) : (p.inv e).inv e.inv = p := by
  apply Pass.ext
  intro D x
  rw [inv_eq_iff, inv_apply]

end Pass

lemma Hom.natural_pass (u : T.Hom U) : u.pass.Natural :=
  fun f x => DG.Hom.H_comm (u.eval_natural f) x

lemma Hom.pass_pre (u : T.Hom U) (F : C' ⥤ C) :
    (u.pre F).pass = u.pass.pre F := by
  apply funext
  intro D
  unfold pass Pass.pre
  rw [u.eval_pre]

lemma Hom.pass_comp (v : U.Hom V) (u : T.Hom U) :
    (v.comp u).pass = v.pass.comp u.pass := by
  funext D
  unfold pass Pass.comp
  rw [eval_comp, DG.Hom.H_comp]

lemma pass_id (T : Theory C) : T.id.pass = Pass.id T := by
  funext D
  unfold Hom.pass Pass.id
  rw [Hom.eval_id, DG.Hom.H_id]

/-- Family realized by a zigzag of theory quasi-isomorphisms.
All intermediate theories nonnegative. -/
inductive Connect : (T U : Theory C) → Pass T U → Prop
  | direct {T U : Theory C} (u : T.Hom U)
      (ht : ∀ X, (T.obj X).GE 0) (hu : ∀ X, (U.obj X).GE 0)
      (e : u.pass.Iso) : Connect T U u.pass
  | comp {T U V : Theory C} {p : Pass U V} {q : Pass T U}
      (h : Connect U V p) (k : Connect T U q) : Connect T V (p.comp q)
  | inv {T U : Theory C} {p : Pass T U}
      (h : Connect T U p) (e : p.Iso) : Connect U T (p.inv e)

namespace Connect

variable {p : Pass T U}

lemma iso (h : Connect T U p) : p.Iso := by
  induction h with
  | direct _ _ _ e => exact e
  | comp _ _ h k => exact h.comp k
  | inv _ e _ => exact e.inv

lemma natural (h : Connect T U p) : p.Natural := by
  induction h with
  | direct u => exact u.natural_pass
  | comp _ _ h k => exact h.comp k
  | inv _ e h => exact h.inv e

lemma ge (h : Connect T U p) :
    (∀ X, (T.obj X).GE 0) ∧ (∀ X, (U.obj X).GE 0) := by
  induction h with
  | direct _ h k => exact ⟨h,k⟩
  | comp _ _ h k => exact ⟨k.1,h.2⟩
  | inv _ _ h => exact h.symm

lemma id (T : Theory C) (h : ∀ X, (T.obj X).GE 0) : Connect T T (Pass.id T) := by
  rw [← pass_id]
  exact .direct _ h h (pass_id T ▸ Pass.iso_id T)

lemma pre (h : Connect T U p) (F : C' ⥤ C) :
    Connect (T.pre F) (U.pre F) (p.pre F) := by
  induction h with
  | direct u h k e =>
    rw [← u.pass_pre]
    exact .direct _ (fun _ => h _) (fun _ => k _)
      ((u.pass_pre F).symm ▸ e.pre F)
  | comp _ _ h k => exact h.comp k
  | inv _ e h => exact h.inv (e.pre F)

universe u

/-- Transport any predicate on tuples of classes that is invariant
under quasi-isomorphisms. -/
lemma transfer (h : Connect T U p) {ι : Type u} (D : ι → Dia C)
    (P : (V : Theory C) → (∀ i, ((D i).eval V).H) → Prop)
    (step : ∀ (V W : Theory C)
      (_ : ∀ X, (V.obj X).GE 0) (_ : ∀ X, (W.obj X).GE 0)
      (u : V.Hom W), u.pass.Iso →
      ∀ x, (P V x ↔ P W (fun i => u.pass (D i) (x i)))) :
    ∀ x, (P T x ↔ P U (fun i => p (D i) (x i))) := by
  induction h with
  | direct u h k e => exact step _ _ h k u e
  | comp _ _ h k => exact fun x => (k x).trans (h _)
  | @inv V W q _ e h =>
    intro x
    rw [h (fun i => q.inv e (D i) (x i))]
    simp only [Pass.apply_inv]

end Connect

namespace Pass

variable {T' U' V' : Theory C}

/-- Commuting comparison square. -/
def Square (p : Pass T U) (q : Pass T' U') (l : Pass T T') (r : Pass U U') : Prop :=
  ∀ D x, r D (p D x) = q D (l D x)

variable {p : Pass T U} {q : Pass T' U'} {l : Pass T T'} {r : Pass U U'}

lemma square_iff : Square p q l r ↔ r.comp p = q.comp l :=
  ⟨fun h => Pass.ext h, fun h D x => congrArg (fun u => u D x) h⟩

lemma Square.comp {p' : Pass U V} {q' : Pass U' V'} {s : Pass V V'}
    (k : Square p' q' r s) (h : Square p q l r) :
    Square (p'.comp p) (q'.comp q) l s := by
  intro D x
  rw [comp_apply, comp_apply, k, h]

lemma Square.flip (h : Square p q l r) : Square l r p q :=
  fun D x => (h D x).symm

lemma Square.inv (h : Square p q l r) (e : p.Iso) (f : q.Iso) :
    Square (p.inv e) (q.inv f) r l := by
  intro D x
  rw [eq_inv_iff, ← h, apply_inv]

lemma square_direct (a : T.Hom U) (b : T'.Hom U')
    (u : T.Hom T') (v : U.Hom U')
    (h : ∀ X x, v.app X (a.app X x) = b.app X (u.app X x)) :
    Square a.pass b.pass u.pass v.pass := by
  rw [square_iff, ← Hom.pass_comp, ← Hom.pass_comp,
    show v.comp a = b.comp u from Hom.ext h]

lemma comp_assoc (s : Pass U U') (r : Pass T U) (t : Pass V T) :
    (s.comp r).comp t = s.comp (r.comp t) := rfl

lemma Iso.left {s : Pass U V} (h : (s.comp p).Iso) (e : p.Iso) :
    s.Iso :=
  fun D => (Function.Bijective.of_comp_iff _ (e D)).mp (h D)

lemma Iso.right {s : Pass U V} (h : (s.comp p).Iso) (e : s.Iso) :
    p.Iso :=
  fun D => (Function.Bijective.of_comp_iff' (e D) _).mp (h D)

lemma iso_of_inverse {s : Pass U T}
    (hs : s.comp p = id T) (ht : p.comp s = id U) : p.Iso := by
  intro D
  have left : Function.LeftInverse (s D) (p D) :=
    fun x => congrArg (fun u => u D x) hs
  have right : Function.RightInverse (s D) (p D) :=
    fun x => congrArg (fun u => u D x) ht
  exact ⟨left.injective, right.surjective⟩

lemma Iso.vertex (u : T.Hom U) (h : u.pass.Iso) (X : C) :
    (u.app X).QI :=
  h (.of X)

end Pass

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Theory
