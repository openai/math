module

public import OAI.NumberTheory.Langlands.AbelConcrete
public import Mathlib.Algebra.Group.Subgroup.Ker
public import Mathlib.Algebra.Group.Hom.End
public import Mathlib.Algebra.Ring.Hom.Defs
import OAI.NumberTheory.Langlands.SbFactor
import Mathlib.Algebra.Ring.Subring.Defs
import Mathlib.Algebra.Colimit.DirectLimit

/-!
# Wiring grids

A minimal Ind-object calculus for the TP construction.
Contexts (budgets for wires) form a nonempty join-semilattice.
Inclusions give a filtered system in an `Abel` category.
We talk about elements of the *space*, the union of these wires:
more precisely the direct limit on `El`.

The *actors* form the ring of endomorphisms. We always require that on
each wire the action is representable by some arrow. For us actions
often come with bounds the target context can satisfy (e.g. shifts).
-/

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.Script

open scoped Ac

/-- A grid on a semilattice. -/
structure Grid (C : Ac.{0}) [Abel C] (P : Type) [SemilatticeSup P] [Nonempty P] where
  obj : P → C
  inc {p q} : p ≤ q → Mor (obj p) (obj q)
  monic {p q} (h : p ≤ q) : (inc h).Monic
  trans {p q r} (h : p ≤ q) (k : q ≤ r) : inc h ≫ₐ inc k = inc (h.trans k)

namespace Grid

variable {C : Ac.{0}} [Abel C] {P : Type} [SemilatticeSup P] [Nonempty P]
variable (g : Grid C P) {p q r : P}

attribute [simp] trans

@[simp] theorem inc_inc (h : p ≤ q) (k : q ≤ r) (x : El (g.obj p)) :
    g.inc k (g.inc h x) = g.inc (h.trans k) x := by
  rw [← Mor.seq_apply, g.trans]

@[simp] theorem inc_self : g.inc (le_refl p) = aid _ := by
  apply Mor.ext
  intro x
  rw [Mor.aid_apply]
  apply g.monic (le_refl p)
  rw [inc_inc]

private def step (p q) (h : p ≤ q) : El (g.obj p) →+ El (g.obj q) :=
  (g.inc h).addHom

private instance : DirectedSystem (fun p => El (g.obj p)) (g.step · · ·) where
  map_self p x := by change g.inc (le_refl p) x = x; simp
  map_map _ _ _ h k x := g.inc_inc h k x

/-- Ambient group of elements. -/
def Space : Type :=
  DirectLimit (fun p => El (g.obj p)) g.step

@[no_expose] instance : AddCommGroup g.Space := by unfold Space; infer_instance

/-- Inclusion of the elements of a wire. -/
def incl (p : P) : El (g.obj p) →+ g.Space where
  toFun x := ⟦⟨p, x⟩⟧
  map_zero' := (DirectLimit.zero_def (f := g.step) p).symm
  map_add' x y := (DirectLimit.add_def (f := g.step) p x y).symm

@[simp] theorem incl_inc (h : p ≤ q) (x : El (g.obj p)) :
    g.incl q (g.inc h x) = g.incl p x :=
  Quotient.sound ⟨q, le_rfl, h, g.inc_inc _ _ _⟩

theorem incl_injective (p) : Function.Injective (g.incl p) := by
  intro x y h
  obtain ⟨q, k, _, hxy⟩ := Quotient.exact h
  exact g.monic k hxy

theorem exists_incl (x : g.Space) : ∃ p y, g.incl p y = x := by
  obtain ⟨⟨p, y⟩, rfl⟩ := Quotient.exists_rep x
  exact ⟨p, y, rfl⟩

/-- The wire as subgroup of the ambient group. -/
@[expose] def wire (p : P) : AddSubgroup g.Space :=
  (g.incl p).range

theorem mem_wire {x} : x ∈ g.wire p ↔ ∃ y, g.incl p y = x :=
  Iff.rfl

@[simp] theorem incl_mem (p : P) (x) : g.incl p x ∈ g.wire p :=
  ⟨x, rfl⟩

theorem wire_mono : Monotone g.wire := by
  rintro p q h _ ⟨x, rfl⟩
  exact ⟨_, g.incl_inc h x⟩

section
variable {X : Type} [AddCommGroup X] (f : ∀ p, El (g.obj p) →+ X)
    (h : ∀ {p q} (k : p ≤ q) x, f q (g.inc k x) = f p x)

/-- Extend a coherent family of additive maps. -/
def desc : g.Space →+ X where
  toFun := DirectLimit.lift g.step (f ·) fun _ _ k x => (h k x).symm
  map_zero' := DirectLimit.lift_zero f _
  map_add' := DirectLimit.lift_add f _

@[simp] theorem desc_incl (p x) : g.desc f h (g.incl p x) = f p x := (rfl)

end

/-- An additive endomorphism is an actor if it is given on every input wire
by an arrow to some output wire. -/
@[expose] def IsActor (a : g.Space →+ g.Space) : Prop :=
  ∀ p, ∃ q, ∃ f : Mor (g.obj p) (g.obj q),
    ∀ x, g.incl q (f x) = a (g.incl p x)

private def actors : Subring (AddMonoid.End g.Space) where
  carrier := {a | g.IsActor a}
  zero_mem' p := ⟨p, 0, fun x => by rw [Mor.zero_apply, map_zero]; rfl⟩
  add_mem' {a b} ha hb p := by
    obtain ⟨q, f, hf⟩ := ha p
    obtain ⟨r, d, hd⟩ := hb p
    exact ⟨q ⊔ r, (f ≫ₐ g.inc le_sup_left) + (d ≫ₐ g.inc le_sup_right), fun x => by
      rw [Mor.add_apply, map_add, Mor.seq_apply, Mor.seq_apply, incl_inc, incl_inc,
        hf, hd]
      rfl⟩
  neg_mem' ha p := by
    obtain ⟨q, f, hf⟩ := ha p
    exact ⟨q, -f, fun x => by rw [Mor.neg_apply, map_neg, hf]; rfl⟩
  one_mem' p := ⟨p, aid _, fun x => by rw [Mor.aid_apply]; rfl⟩
  mul_mem' ha hb p := by
    obtain ⟨q, d, hd⟩ := hb p
    obtain ⟨r, f, hf⟩ := ha q
    exact ⟨r, d ≫ₐ f, fun x => by rw [Mor.seq_apply, hf, hd]; rfl⟩

/-- Endomorphism ring; `a * b` acts by `a` after `b`. -/
def Actor : Type := g.actors

@[no_expose] instance : Ring g.Actor := by unfold Actor; infer_instance

def action : g.Actor →+* AddMonoid.End g.Space :=
  g.actors.subtype

namespace Actor

variable {g} (a b : g.Actor)

@[expose] def act : g.Space →+ g.Space :=
  g.action a

instance : CoeFun g.Actor (fun _ => g.Space → g.Space) :=
  ⟨fun f => f.act⟩

@[simp] theorem action_apply (x) : g.action a x = a x := rfl

def ofIsActor (f) (h : g.IsActor f) : g.Actor := ⟨f, h⟩

@[simp] theorem ofIsActor_act (f) (h : g.IsActor f) : (ofIsActor f h).act = f := (rfl)

theorem isActor : g.IsActor a.act :=
  a.2

@[ext] theorem ext {a b : g.Actor} (h : ∀ x, a x = b x) : a = b :=
  Subtype.ext (AddMonoidHom.ext h)

theorem ext_incl {a b : g.Actor} (h : ∀ p x, a (g.incl p x) = b (g.incl p x)) :
    a = b := by
  apply ext
  intro x
  obtain ⟨_, _, rfl⟩ := g.exists_incl x
  exact h _ _

@[simp] theorem zero_apply (x) : (0 : g.Actor) x = 0 := (rfl)
@[simp] theorem one_apply (x) : (1 : g.Actor) x = x := (rfl)
@[simp] theorem mul_apply (x) : (a * b) x = a (b x) := (rfl)

@[simp] theorem add_apply (x) : (a + b) x = a x + b x := (rfl)
@[simp] theorem neg_apply (x) : (-a) x = -a x := (rfl)
@[simp] theorem sub_apply (x) : (a - b) x = a x - b x := (rfl)

/-- An actor sends a wire into a wire. -/
@[expose] def Sends (p q : P) : Prop :=
  ∀ ⦃x⦄, x ∈ g.wire p → a x ∈ g.wire q

/-- An actor's shift is bounded by `s`. -/
@[expose] def Shifts [Add P] (s : P) : Prop :=
  ∀ p, a.Sends p (p + s)

theorem exists_sends (p : P) : ∃ q, a.Sends p q := by
  obtain ⟨q, _, h⟩ := a.isActor p
  exact ⟨q, by rintro _ ⟨x, rfl⟩; exact ⟨_, h x⟩⟩

variable {a}

theorem Sends.exists_mor (h : a.Sends p q) :
    ∃ f : Mor (g.obj p) (g.obj q), ∀ x, g.incl q (f x) = a (g.incl p x) := by
  obtain ⟨r, d, hd⟩ := a.isActor p
  have hi : q ≤ q ⊔ r := le_sup_left
  have hj : r ≤ q ⊔ r := le_sup_right
  have hl : (d ≫ₐ g.inc hj).range ≤ (g.inc hi).range := by
    rintro _ ⟨x, rfl⟩
    obtain ⟨y, hy⟩ := h (g.incl_mem _ x)
    refine ⟨y, g.incl_injective _ ?_⟩
    rw [Mor.seq_apply, incl_inc, incl_inc, hy, hd]
  obtain ⟨f, hf⟩ := (g.monic hi).exists_lift _ hl
  refine ⟨f, fun x => ?_⟩
  rw [← incl_inc g hi, ← Mor.seq_apply, hf, Mor.seq_apply, incl_inc, hd]

/-- Arrow realizing an actor sending one wire into another. -/
def Sends.mor (h : a.Sends p q) : Mor (g.obj p) (g.obj q) := h.exists_mor.choose

@[simp] theorem Sends.incl_mor (h : a.Sends p q) (x) :
    g.incl q (h.mor x) = a (g.incl p x) := h.exists_mor.choose_spec x

end Actor

section
variable (v : P → P) (f : ∀ p, Mor (g.obj p) (g.obj (v p)))

/-- Compatibility for an actor defined by a family of morphisms into (possibly
non-monotone in the input context) output wires. -/
@[expose] def Natural : Prop :=
  ∀ {p q : P} (h : p ≤ q),
    g.inc h ≫ₐ f q ≫ₐ g.inc (le_sup_right (a := v p)) =
      f p ≫ₐ g.inc le_sup_left

variable (hf : g.Natural v f)

private def actorAct : g.Space →+ g.Space :=
  g.desc (fun p => (g.incl (v p)).comp (f p).addHom) fun {p q} h x => by
    change g.incl _ (f q _) = g.incl _ (f p _)
    rw [← incl_inc g (show v q ≤ v p ⊔ v q from le_sup_right),
        ← Mor.seq_apply, ← Mor.seq_apply, hf h, Mor.seq_apply, incl_inc]

private theorem actorAct_incl (p x) :
    g.actorAct v f hf (g.incl p x) = g.incl _ (f p x) := (rfl)

/-- Bundle an actor from a family of morphisms. -/
def actor : g.Actor :=
  .ofIsActor (g.actorAct v f hf) fun p =>
    ⟨_, f p, fun x => (g.actorAct_incl v f hf p x).symm⟩

@[simp] theorem actor_incl (p x) :
    g.actor v f hf (g.incl p x) = g.incl _ (f p x) :=
  g.actorAct_incl v f hf p x

theorem actor_sends (p) : (g.actor v f hf).Sends p (v p) := by
  rintro _ ⟨x, rfl⟩
  rw [actor_incl]
  exact g.incl_mem ..

end
end Grid
end OAI.NumberTheory.Langlands.BlochKato.TP.Script
