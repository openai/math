module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.View
public import Mathlib.Data.Fintype.Card

/-!
# Fake oracles

A low-level proof system for feasibility with few constraints. Each test
asks whether the reported bits on three signals agree with those of
some witness. Different tests may use different witnesses.
This is **nonuniform**, on promises; ideal for
working with finite relations. The bound counts ternary constraints, not pins.

Throughout: `Ω` is a type (actual witnesses); `Ω → Bool` is a *signal*.
-/

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim

/-- A fake: a putative evaluation on all signals, preserving constants. -/
structure Fake (Ω : Type) where
  bit : (Ω → Bool) → Bool
  bit_const (b : Bool) : bit (fun _ ↦ b) = b

variable {Ω Θ α β : Type} [View α] [View β]

namespace Fake

instance : CoeFun (Fake Ω) (fun _ ↦ (Ω → Bool) → Bool) := ⟨bit⟩

attribute [simp] bit_const

def trueAt (ω : Ω) : Fake Ω where
  bit s := s ω
  bit_const _ := rfl

@[simp] lemma trueAt_apply (ω : Ω) (s : Ω → Bool) : trueAt ω s = s ω := rfl

def push (f : Fake Ω) (p : Ω → Θ) : Fake Θ where
  bit s := f (fun ω ↦ s (p ω))
  bit_const := f.bit_const

@[simp] lemma push_apply (f : Fake Ω) (p : Ω → Θ) (s : Θ → Bool) :
    f.push p s = f (fun ω ↦ s (p ω)) := rfl

@[simp] lemma trueAt_push (ω : Ω) (p : Ω → Θ) :
    (trueAt ω).push p = trueAt (p ω) := rfl

/-- Fakes agree on all observables of x. -/
def Same (f g : Fake Ω) (x : Ω → α) : Prop :=
  ∀ s, Obs s → f (fun ω ↦ s (x ω)) = g (fun ω ↦ s (x ω))

/-- The fake reading of x constitutes the value a. -/
def Sees (f : Fake Ω) (x : Ω → α) (a : α) : Prop :=
  ∀ s, Obs s → f (fun ω ↦ s (x ω)) = s a

@[simp] lemma same_trueAt (f : Fake Ω) (ω : Ω) (x : Ω → α) :
    f.Same (trueAt ω) x ↔ f.Sees x (x ω) := Iff.rfl

@[simp] lemma trueAt_sees (ω : Ω) (x : Ω → α) (a : α) :
    (trueAt ω).Sees x a ↔ x ω = a := ⟨fun h ↦ View.separate h, by rintro rfl s _; rfl⟩

@[simp] lemma sees_bool (f : Fake Ω) (x : Ω → Bool) (a : Bool) :
    f.Sees x a ↔ f x = a := by
  refine ⟨fun h ↦ h id rfl, ?_⟩; rintro h _ rfl; exact h

@[simp] lemma same_bool (f g : Fake Ω) (x : Ω → Bool) :
    f.Same g x ↔ f x = g x := by
  refine ⟨fun h ↦ h id rfl, ?_⟩; rintro h _ rfl; exact h

lemma sees_const (f : Fake Ω) (a : α) : f.Sees (fun _ ↦ a) a := fun _ _ ↦ f.bit_const _

variable {f g f' : Fake Ω} {x : Ω → α} {a b : α}

lemma Same.refl (f : Fake Ω) (x : Ω → α) : f.Same f x := fun _ _ ↦ rfl

lemma Same.symm (h : f.Same g x) : g.Same f x := fun s hs ↦ (h s hs).symm

lemma Same.trans (h : f.Same g x) (k : g.Same f' x) : f.Same f' x :=
  fun s hs ↦ (h s hs).trans (k s hs)

lemma Same.sees (h : f.Same g x) (k : g.Sees x a) : f.Sees x a :=
  fun s hs ↦ (h s hs).trans (k s hs)

lemma Sees.unique (h : f.Sees x a) (k : f.Sees x b) : a = b :=
  View.separate fun s hs ↦ (h s hs).symm.trans (k s hs)

lemma Sees.same (h : f.Sees x a) (k : g.Sees x a) : f.Same g x :=
  fun s hs ↦ (h s hs).trans (k s hs).symm

@[simp] lemma same_push (f g : Fake Ω) (p : Ω → Θ) (x : Θ → α) :
    (f.push p).Same (g.push p) x ↔ f.Same g (fun ω ↦ x (p ω)) := Iff.rfl

@[simp] lemma sees_push (f : Fake Ω) (p : Ω → Θ) (x : Θ → α) (a : α) :
    (f.push p).Sees x a ↔ f.Sees (fun ω ↦ x (p ω)) a := Iff.rfl

lemma Same.map (h : f.Same g x) {p : α → β} (hp : Wired p) :
    f.Same g (fun ω ↦ p (x ω)) := by
  intro s hs
  rcases hp s hs with ho|⟨b,hb⟩
  · exact h _ ho
  · rw [show (fun ω ↦ s (p (x ω))) = _ from funext (fun _ ↦ hb _), bit_const, bit_const]

lemma Sees.map (h : f.Sees x a) {p : α → β} (hp : Wired p) :
    f.Sees (fun ω ↦ p (x ω)) (p a) := by
  intro s hs
  rcases hp s hs with ho|⟨b,hb⟩
  · exact h _ ho
  · rw [show (fun ω ↦ s (p (x ω))) = _ from funext (fun _ ↦ hb _), bit_const, hb]

@[simp] lemma same_prod (f g : Fake Ω) (y : Ω → α × β) :
    f.Same g y ↔ f.Same g (fun ω ↦ (y ω).1) ∧ f.Same g (fun ω ↦ (y ω).2) := by
  refine ⟨fun h ↦ ⟨h.map Wired.id.fst, h.map Wired.id.snd⟩, ?_⟩
  rintro ⟨h,k⟩ _ (⟨s,hs,rfl⟩|⟨s,hs,rfl⟩)
  · exact h _ hs
  · exact k _ hs

@[simp] lemma sees_prod (f : Fake Ω) (y : Ω → α × β) (v : α × β) :
    f.Sees y v ↔ f.Sees (fun ω ↦ (y ω).1) v.1 ∧ f.Sees (fun ω ↦ (y ω).2) v.2 := by
  refine ⟨fun h ↦ ⟨h.map Wired.id.fst, h.map Wired.id.snd⟩, ?_⟩
  rintro ⟨h,k⟩ _ (⟨s,hs,rfl⟩|⟨s,hs,rfl⟩)
  · exact h _ hs
  · exact k _ hs

variable {ι : Type} {δ : ι → Type} [∀ i, View (δ i)]

@[simp] lemma same_pi (f g : Fake Ω) (y : Ω → ∀ i, δ i) :
    f.Same g y ↔ ∀ i, f.Same g (fun ω ↦ y ω i) := by
  refine ⟨fun h i ↦ h.map (Wired.id.app i), ?_⟩
  rintro h _ ⟨i,s,hs,rfl⟩; exact h i s hs

@[simp] lemma sees_pi (f : Fake Ω) (y : Ω → ∀ i, δ i) (v : ∀ i, δ i) :
    f.Sees y v ↔ ∀ i, f.Sees (fun ω ↦ y ω i) (v i) := by
  refine ⟨fun h i ↦ h.map (Wired.id.app i), ?_⟩
  rintro h _ ⟨i,s,hs,rfl⟩; exact h i s hs

lemma Sees.app {y : Ω → ∀ i, δ i} {v} (h : f.Sees y v) (i : ι) :
    f.Sees (fun ω ↦ y ω i) (v i) := sees_pi .. |>.mp h i

lemma Same.app {y : Ω → ∀ i, δ i} (h : f.Same g y) (i : ι) :
    f.Same g (fun ω ↦ y ω i) := same_pi .. |>.mp h i
end Fake

/-- A family of ternary tests. Paying for testing 3 signals
enforces any relation among them that's actually valid. -/
structure TestsOn (Ω : Type) where
  T : Type
  [ft : Fintype T]
  sig : T → Fin 3 → Ω → Bool

attribute [instance] TestsOn.ft

namespace TestsOn

variable (s : TestsOn Ω)

def size := Fintype.card s.T

/-- Fake passes these tests. -/
def pass (f : Fake Ω) : Prop := ∀ t, ∃ ω, ∀ i, f (s.sig t i) = s.sig t i ω

lemma actual (ω : Ω) : s.pass (.trueAt ω) := fun _ ↦ ⟨ω, fun _ ↦ rfl⟩

/-- Agreement on tested signals. -/
def agree (f g : Fake Ω) : Prop := ∀ t i, f (s.sig t i) = g (s.sig t i)

end TestsOn

/-- We can enforce with c ternary tests:
* law P f for the fake;
* determinism requirement: given premise V f ω, all tested
  signals agree between the fake f and the actual witness ω.

This is the most common form of a checks judgement here.
Example: x is an array of inputs to a circuit; we want some
law relating the inputs and other signals to be true of the fake;
our premise can be "f sees x correctly". Thus we ensure the
circuit is deterministic given honest inputs. -/
def Tests (c : ℕ) (P : Fake Ω → Prop) (V : Fake Ω → Ω → Prop) : Prop :=
  ∃ s : TestsOn Ω, s.size ≤ c ∧ ∀ f, s.pass f →
    P f ∧ ∀ ω, V f ω → s.agree f (.trueAt ω)

/-- We can enforce with c tests: P f g; given V f g,
tests agree between the two fakes. Thus e.g. we can sometimes
ensure a circuit is deterministic on *all* admissible inputs. -/
def Checks (c : ℕ) (P V : Fake Ω → Fake Ω → Prop) : Prop :=
  ∃ s : TestsOn Ω, s.size ≤ c ∧ ∀ f g, s.pass f → s.pass g →
    P f g ∧ (V f g → s.agree f g)

/-- x→y deterministic reading: y observables can be computed
from x observables (on genuine inputs). The cost is ternary tests.
Only a promise computation; asserts nothing for fake-supplied
inputs incompatible with all actual witnesses. -/
def Reads (c : ℕ) (x : Ω → α) (y : Ω → β) : Prop :=
  Tests c (fun f ↦ ∀ ω, f.Sees x (x ω) → f.Sees y (y ω))
    (fun f ω ↦ f.Sees x (x ω))

/-- Function runnable at given cost. -/
def Runs (c : ℕ) (y : α → β) : Prop := Reads c id y

/-- Stable reading: like Reads, with determinism for all
admissible (including fake) inputs. -/
def Stable (c : ℕ) (x : Ω → α) (y : Ω → β) : Prop :=
  Checks c (fun f g ↦ f.Same g x → f.Same g y) (fun f g ↦ f.Same g x)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim
