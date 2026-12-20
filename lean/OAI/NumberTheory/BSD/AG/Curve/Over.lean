module
public import OAI.NumberTheory.BSD.AG.Curve.Coord
public import OAI.NumberTheory.BSD.AG.Space.Limits

/-!
# The relative curve

Take product with a base space (written first). In particular we have
the curve over a ring A: `Curve.over E (Spec A)`, with structure morphism
`Hom.fst`. Use `Curve.graph` for sections and `Curve.bc` for base change.

This file also states rigidity results.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.AG.Curve

open RankCircuits.EC (Geo)

variable {E F : Geo} {A : Type} [CommRing A] {S T U : Space} {R : LR}

/-- The elliptic curve over base S. -/
abbrev «over» (E : Geo) (S : Space) := S.prod (Curve E)

/-- S has good base rings at all points. -/
def GoodOn (E : Geo) (S : Space) : Prop :=
  ∀ ⦃R : LR⦄, S R → Smooth E R

theorem GoodOn.pull (h : GoodOn E T) (g : Hom S T) : GoodOn E S :=
  fun _ s => h (g s)

theorem good_spec (E : Geo) (A : Type) [CommRing A] [Smooth E A] : GoodOn E (Spec A) :=
  fun _ i => Smooth.map E i

theorem smooth_of_good (h : GoodOn E (Spec A)) : Smooth E A := by
  rw [Smooth.iff_denom]
  apply isUnit_of_lr
  intro R i
  rw [map_intCast]
  exact (Smooth.iff_denom E R).mp (h i)

theorem good_over (E : Geo) (A : Type) [CommRing A] [Smooth E A]
    (S : Space) [Over A S] : GoodOn E S :=
  (good_spec E A).pull (base A S)

theorem GoodOn.smooth (h : GoodOn E S) (f : Hom (Spec A) S) : Smooth E A :=
  smooth_of_good (h.pull f)

theorem GoodOn.prod (h : GoodOn E S) (T : Space) : GoodOn E (S.prod T) :=
  h.pull (Hom.fst S T)

/-- Graph of a relative point. -/
@[implicit_reducible] def graph (f : Hom S (Curve E)) : Hom S (Curve.over E S) :=
  (Hom.id S).pair f

@[simp] theorem graph_apply (f : Hom S (Curve E)) (s : S R) :
    graph f s = (s, f s) := rfl

@[simp] theorem fst_graph (f : Hom S (Curve E)) :
    (Hom.fst S _).comp (graph f) = Hom.id S := rfl

@[simp] theorem snd_graph (f : Hom S (Curve E)) :
    (Hom.snd S _).comp (graph f) = f := rfl

/-- Origin section of the relative curve. -/
@[implicit_reducible] def origin (E : Geo) (S : Space) : Hom S (Curve.over E S) :=
  graph 0

@[simp] theorem origin_apply (E : Geo) (s : S R) :
    origin E S s = (s,0) := rfl

@[simp] theorem fst_origin (E : Geo) (S : Space) :
    (Hom.fst S _).comp (origin E S) = Hom.id S := rfl

@[simp] theorem snd_origin (E : Geo) (S : Space) :
    (Hom.snd S _).comp (origin E S) = 0 := rfl

/-- Shift by a relative point. -/
@[implicit_reducible] def shift (f : Hom S (Curve E)) :
    Hom (Curve.over E S) (Curve.over E S) :=
  (Hom.fst _ _).pair (Hom.snd _ _ + f.comp (Hom.fst _ _))

@[simp] theorem shift_apply (f : Hom S (Curve E)) (p : Curve.over E S R) :
    shift f p = (p.1, p.2 + f p.1) := rfl

@[simp] theorem shift_zero :
    shift (0 : Hom S (Curve E)) = Hom.id _ :=
  Hom.ext _ _ (fun _ => by simp)

@[simp] theorem shift_shift (f g : Hom S (Curve E)) :
    (shift g).comp (shift f) = shift (f+g) :=
  Hom.ext _ _ (fun _ => by simp [add_assoc])

theorem isIso_shift (f : Hom S (Curve E)) : (shift f).IsIso :=
  ⟨shift (-f), by simp, by simp⟩

@[simp] theorem shift_graph (f g : Hom S (Curve E)) :
    (shift g).comp (graph f) = graph (f+g) := rfl

@[simp] theorem shift_origin (f : Hom S (Curve E)) :
    (shift f).comp (origin E S) = graph f := by simp [origin]

/-- Base change on relative curves. -/
@[implicit_reducible] def bc (E : Geo) (g : Hom S T) :
    Hom (Curve.over E S) (Curve.over E T) :=
  g.prod (Hom.id _)

@[simp] theorem bc_apply (E : Geo) (g : Hom S T) (p : Curve.over E S R) :
    bc E g p = (g p.1, p.2) := rfl

@[simp] theorem bc_id (E : Geo) (S : Space) :
    bc E (Hom.id S) = Hom.id _ := rfl

theorem bc_comp (E : Geo) (f : Hom T U) (g : Hom S T) :
    bc E (f.comp g) = (bc E f).comp (bc E g) := rfl

theorem cart_bc (E : Geo) (g : Hom S T) :
    Cart (Hom.fst _ _) (bc E g) g (Hom.fst _ _) where
  comm := rfl
  lifts u v h := by
    refine ⟨u.pair ((Hom.snd _ _).comp v), ⟨rfl, ?_⟩, ?_⟩
    · exact congrArg (fun a => a.pair ((Hom.snd _ _).comp v)) h
    · rintro w ⟨rfl,rfl⟩
      rfl

theorem bc_graph (f : Hom T (Curve E)) (g : Hom S T) :
    (bc E g).comp (graph (f.comp g)) = (graph f).comp g := rfl

theorem bc_origin (E : Geo) (g : Hom S T) :
    (bc E g).comp (origin E S) = (origin E T).comp g := rfl

theorem bc_shift (f : Hom T (Curve E)) (g : Hom S T) :
    (bc E g).comp (shift (f.comp g)) = (shift f).comp (bc E g) := rfl

section

variable (A : Type) [CommRing A] [Over A S]

theorem isOver_graph (f : Hom S (Curve E)) : (graph f).IsOver A := fun _ => rfl

theorem isOver_origin (E : Geo) : (origin E S).IsOver A := fun _ => rfl

theorem isOver_shift (f : Hom S (Curve E)) : (shift f).IsOver A := fun _ => rfl

theorem isOver_bc [Over A T] (E : Geo) {g : Hom S T} (h : g.IsOver A) : (bc E g).IsOver A :=
  fun a => congrArg (Hom.fst S (Curve E)).reg (h a)

end

/-- Relative-curve point over the identity of the test local ring. -/
@[implicit_reducible] def atPt (p : Curve E R) : Curve.over E (Spec R) R :=
  (.id _, p)

@[simp] theorem fst_atPt (p : Curve E R) : (atPt p).1 = RingHom.id _ := rfl
@[simp] theorem snd_atPt (p : Curve E R) : (atPt p).2 = p := rfl

theorem test_atPt (p : Curve E R) : test (atPt p) = graph (test p) := by
  apply test_ext
  simp [atPt]

theorem bc_atPt (p : Curve E R) (s : S R) :
    bc E (test s) (atPt p) = (s,p) :=
  Prod.ext (test_id _) rfl

/-- Two forms of rigidity. They hold without good-base hypotheses:
at a test local ring with bad reduction one of the factors is trivial,
and otherwise we can apply good reduction rigidity over that ring. -/
class RigidAPI : Prop where
  global {E : Geo} {S : Space} (x : O (Curve.over E S)) :
    (Hom.fst _ _).reg ((origin E S).reg x) = x
  square {E F G : Geo} {S : Space}
      (f : Hom (Curve.over F (Curve.over E S)) (Curve G)) {R : LR} (s : S R)
      (p : Curve E R) (q : Curve F R) :
    f ((s,p),q) + f ((s,0),0) = f ((s,p),0) + f ((s,0),q)

variable [RigidAPI]

theorem reg_const (x : O (Curve.over E S)) (s : S R) (p q : Curve E R) :
    x.val (s,p) = x.val (s,q) := by
  rw [← RigidAPI.global x]
  rfl

theorem const_of_reg {x : Val (Curve.over E S)} (hx : Reg x) (s : S R) (p q : Curve E R) :
    x (s,p) = x (s,q) :=
  reg_const ⟨x,hx⟩ s p q

theorem reg_bijective (E : Geo) (S : Space) :
    Function.Bijective (Hom.fst S (Curve E)).reg :=
  ⟨fun _ _ h => congrArg (origin E S).reg h,
    fun x => ⟨_,RigidAPI.global x⟩⟩

theorem scalar_bijective (E : Geo) (A : Type) [CommRing A] :
    Function.Bijective (algebraMap A (O (Curve.over E (Spec A)))) :=
  (reg_bijective E (Spec A)).comp (Spec.equiv A).bijective

theorem scalar_of_reg {x : Val (Curve.over E (Spec A))} (hx : Reg x) :
    ∃ a : A, ∀ ⦃R : LR⦄ (i : Spec A R) (p : Curve E R), x (i,p) = i a := by
  obtain ⟨a,ha⟩ := (scalar_bijective E A).surjective ⟨x,hx⟩
  exact ⟨a,fun _ i p => congrArg (fun y => y.val (i,p)) ha.symm⟩

theorem affine_const {T : Space} [Affine T] (f : Hom (Curve.over E S) T) (s : S R)
    (p q : Curve E R) : f (s,p) = f (s,q) := by
  obtain ⟨B, _, g, r, _, h⟩ := Affine.witness (X := T)
  have l (x : T R) : g (r x) = x := congrArg (fun t => t.app x) h
  rw [← l (f (s,p)), ← l (f (s,q))]
  exact congrArg (g.app (R := R)) (RingHom.ext fun b => reg_const (fromSpec (r.comp f) b) s p q)

theorem hom_square (f : Hom (Curve.over E S) (Curve F)) (s : S R) (p q : Curve E R) :
    f (s,p+q) + f (s,0) = f (s,p) + f (s,q) := by
  let g : Hom (Curve.over E (Curve.over E S)) (Curve.over E S) :=
    ((Hom.fst _ _).comp (Hom.fst _ _)).pair
      (((Hom.snd _ _).comp (Hom.fst _ _)) + Hom.snd _ _)
  simpa [g] using RigidAPI.square (f.comp g) s p q

theorem hom_add (f : Hom (Curve.over E S) (Curve F)) (s : S R) (h : f (s,0) = 0)
    (p q : Curve E R) :
    f (s,p+q) = f (s,p) + f (s,q) := by
  simpa [h] using hom_square f s p q

end OAI.NumberTheory.BSD.AG.Curve
