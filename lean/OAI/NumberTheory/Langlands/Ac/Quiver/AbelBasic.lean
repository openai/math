module

public import OAI.NumberTheory.Langlands.AcBasic
public import Mathlib.Algebra.Group.Subgroup.Basic

/-!
# Diagrams in an additive category

* `Q : Ac.Quiver`: a small quiver. `Q.cat C` category of diagrams.
* `Q.eval i`: evaluation AF. `Q.arrow e X`: transition map.
* `Q.const C`, `Q.map F`, `Q.lift` into diagrams.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.Ac

universe u

structure Quiver : Type (u+1) where
  Vertex : Type u
  Edge : Type u
  src : Edge → Vertex
  tgt : Edge → Vertex

namespace Quiver

variable (Q : Ac.Quiver)

-- Do not use these internal definitions; API via eval.
structure Diag (C : Ac) where
  obj : Q.Vertex → C
  tr (e : Q.Edge) : Mor (obj (Q.src e)) (obj (Q.tgt e))

variable {C D : Ac}

def diagHom (X Y : Q.Diag C) : AddSubgroup (∀ i, Mor (X.obj i) (Y.obj i)) where
  carrier := {f | ∀ e, f _ ≫ₐ Y.tr e = X.tr e ≫ₐ f _}
  zero_mem' e := (Mor.zero_seq _ _).trans (Mor.seq_zero _ _).symm
  add_mem' {f g} hf hg e := by
    rw [Pi.add_apply, Pi.add_apply, Mor.add_seq, Mor.seq_add, hf, hg]
  neg_mem' {f} hf e := by rw [Pi.neg_apply, Pi.neg_apply, Mor.neg_seq, Mor.seq_neg, hf]

def diagSeq {X Y Z : Q.Diag C} (f : Q.diagHom X Y) (g : Q.diagHom Y Z) : Q.diagHom X Z :=
  ⟨fun i => f.val i ≫ₐ g.val i, fun e => by
    rw [Mor.seq_assoc, g.property e, ← Mor.seq_assoc, f.property e, Mor.seq_assoc]⟩

def cat (C : Ac) : Ac where
  Carrier := Q.Diag C
  Hom X Y := Q.diagHom X Y
  id X := ⟨fun i => aid (X.obj i), fun _ => (Mor.aid_seq _).trans (Mor.seq_aid _).symm⟩
  seq f g := Q.diagSeq f g
  id_seq _ := Subtype.ext (funext fun _ => Mor.aid_seq _)
  seq_id _ := Subtype.ext (funext fun _ => Mor.seq_aid _)
  seq_assoc f g h := Subtype.ext (funext fun i => Mor.seq_assoc (f.val i) (g.val i) (h.val i))
  add_seq f g h := Subtype.ext (funext fun i => Mor.add_seq (f.val i) (g.val i) (h.val i))
  seq_add f g h := Subtype.ext (funext fun i => Mor.seq_add (f.val i) (g.val i) (h.val i))
  zero := ⟨fun _ => 0, fun _ => 0⟩
  id_zero := Subtype.ext (funext fun _ => Mor.aid_zero C)
  plus X Y := ⟨fun i => bip (X.obj i) (Y.obj i), fun e => bip.map (X.tr e) (Y.tr e)⟩
  fst := ⟨fun _ => bip.fst, fun _ => (bip.map_fst _ _).symm⟩
  snd := ⟨fun _ => bip.snd, fun _ => (bip.map_snd _ _).symm⟩
  inl := ⟨fun _ => bip.inl, fun _ => bip.inl_map _ _⟩
  inr := ⟨fun _ => bip.inr, fun _ => bip.inr_map _ _⟩
  inl_fst X Y := Subtype.ext (funext fun i => bip.inl_fst (X.obj i) (Y.obj i))
  inl_snd X Y := Subtype.ext (funext fun i => bip.inl_snd (X.obj i) (Y.obj i))
  inr_fst X Y := Subtype.ext (funext fun i => bip.inr_fst (X.obj i) (Y.obj i))
  inr_snd X Y := Subtype.ext (funext fun i => bip.inr_snd (X.obj i) (Y.obj i))
  total X Y := Subtype.ext (funext fun i => bip.total (X.obj i) (Y.obj i))

variable {X Y Z : Q.cat C}

@[instance_reducible]
def eval (i : Q.Vertex) : AF (Q.cat C) C where
  obj X := Diag.obj X i
  map f := f.1 i
  map_aid _ := rfl
  map_seq _ _ := rfl
  map_add _ _ := rfl

def arrow (e : Q.Edge) (X : Q.cat C) : Mor (Q.eval (Q.src e) X) (Q.eval (Q.tgt e) X) :=
  Diag.tr X e

theorem natural (e : Q.Edge) (f : Mor X Y) :
    (Q.eval _).map f ≫ₐ Q.arrow e Y = Q.arrow e X ≫ₐ (Q.eval _).map f := f.2 e

theorem ext {f g : Mor X Y} (h : ∀ i, (Q.eval i).map f = (Q.eval i).map g) : f = g :=
  Subtype.ext (funext h)

@[instance_reducible]
def obj (A : Q.Vertex → C) (m : ∀ e, Mor (A (Q.src e)) (A (Q.tgt e))) : Q.cat C := ⟨A, m⟩

def hom (f : ∀ i, Mor (Q.eval i X) (Q.eval i Y))
    (h : ∀ e, f _ ≫ₐ Q.arrow e Y = Q.arrow e X ≫ₐ f _) : Mor X Y := ⟨f, h⟩

@[simp] theorem eval_hom (f : ∀ i, Mor (Q.eval i X) (Q.eval i Y)) (h) (i) :
    (Q.eval i).map (Q.hom f h) = f i := rfl

@[simp] theorem eval_obj (A : Q.Vertex → C) (m) (i) : Q.eval i (Q.obj A m) = A i := rfl

@[simp] theorem arrow_obj (A : Q.Vertex → C) (m) (e) : Q.arrow e (Q.obj A m) = m e := rfl

def iso (a : ∀ i, IsoA (Q.eval i X) (Q.eval i Y))
    (h : ∀ e, (a _).hom ≫ₐ Q.arrow e Y = Q.arrow e X ≫ₐ (a _).hom) : IsoA X Y where
  hom := Q.hom _ h
  inv := Q.hom (fun i => (a i).inv) fun e => by
    calc
      _ = (a _).inv ≫ₐ (Q.arrow e X ≫ₐ (a _).hom) ≫ₐ (a _).inv := by simp
      _ = _ := by rw [← h]; simp
  hom_inv := Q.ext fun i => (a i).hom_inv
  inv_hom := Q.ext fun i => (a i).inv_hom

@[simp] theorem eval_iso_hom (a : ∀ i, IsoA (Q.eval i X) (Q.eval i Y)) (h) (i) :
    (Q.eval i).map (Q.iso a h).hom = (a i).hom := rfl

@[simp] theorem eval_iso_inv (a : ∀ i, IsoA (Q.eval i X) (Q.eval i Y)) (h) (i) :
    (Q.eval i).map (Q.iso a h).inv = (a i).inv := rfl

@[instance_reducible]
def lift (f : Q.Vertex → AF C D) (m : ∀ e, AT (f (Q.src e)) (f (Q.tgt e))) :
    AF C (Q.cat D) where
  obj X := Q.obj (fun i => f i X) (fun e => (m e).app X)
  map g := Q.hom (fun i => (f i).map g) fun e => (m e).natural g
  map_aid X := Q.ext fun i => (f i).map_aid X
  map_seq g g' := Q.ext fun i => (f i).map_seq g g'
  map_add g g' := Q.ext fun i => (f i).map_add g g'

@[instance_reducible]
def const (C : Ac) : AF C (Q.cat C) :=
  Q.lift (fun _ => AF.id C) (fun _ => ⟨fun X => aid X,
    fun _ => (Mor.seq_aid _).trans (Mor.aid_seq _).symm⟩)

@[instance_reducible]
def map (F : AF C D) : AF (Q.cat C) (Q.cat D) :=
  Q.lift (fun i => (Q.eval i).seq F) fun e => {
    app := fun X => F.map (Q.arrow e X)
    natural := fun {X Y} f => by
      change F.map _ ≫ₐ _ = _ ≫ₐ F.map _
      rw [← F.map_seq, ← F.map_seq, Q.natural]
  }

@[simp] theorem eval_const (X : C) (i) : Q.eval i (Q.const C X) = X := rfl
@[simp] theorem arrow_const (X : C) (e) : Q.arrow e (Q.const C X) = aid X := rfl

@[simp] theorem eval_map_const_map {X Y : C} (f : Mor X Y) (i) :
    (Q.eval i).map ((Q.const C).map f) = f := rfl

@[simp] theorem eval_map (F : AF C D) (i) :
    Q.eval i (Q.map F X) = F (Q.eval i X) := rfl

@[simp] theorem arrow_map (F : AF C D) (e) :
    Q.arrow e (Q.map F X) = F.map (Q.arrow e X) := rfl

@[simp] theorem eval_map_map_map (F : AF C D) (f : Mor X Y) (i) :
    (Q.eval i).map ((Q.map F).map f) = F.map ((Q.eval i).map f) := rfl

end Quiver
end OAI.NumberTheory.Langlands.Ac
