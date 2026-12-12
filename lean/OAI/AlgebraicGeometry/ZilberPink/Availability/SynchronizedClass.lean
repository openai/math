module

public import OAI.AlgebraicGeometry.ZilberPink.Grid.Lattice.Small

/-!
# Synchronized classes

A traffic is a class of families closed under positive-primitive operations.
A transmission also requires a joint-size equality across packets.

Credits throughout (e.g. §§F,L,T, earlier periods release on synchronization).
-/

@[expose] public section
noncomputable section
namespace OAI.AlgebraicGeometry.ZilberPink.Availability

open Filter
open Nonstandard Grid ValuedLattice

variable [M : World] [Arith M] [SmallKit M]
variable {ρ : ★ℝ}

abbrev ObjectFamily {I : Type*} (b : I → ValuedLattice ρ) (A : Wire) :=
  ∀ i : I, (b i).Obj A

structure SynchronizedClass {I : Type*} (b : I → ValuedLattice ρ) where
  Sync {A : Wire} : ObjectFamily b A → Prop
  nonneg : 0 ≤ ρ
  small_ {A : Wire} {x : ObjectFamily b A} : Sync x → A.Small ρ
  top {A : Wire} (h : A.Small ρ) : Sync (⊤ : ObjectFamily b A)
  bot {A : Wire} (h : A.Small ρ) : Sync (⊥ : ObjectFamily b A)
  prod_ {A B : Wire} {x : ObjectFamily b A} {y : ObjectFamily b B} (hx : Sync x) (hy : Sync y) :
    Sync (fun i => ValuedLattice.prod (x i) (y i))
  push_ {A B : Wire} {x} (hx : Sync x) (h : B.Small ρ) (f : Hom A B) :
    Sync (fun i => ValuedLattice.push f (x i))
  pull_ {A B : Wire} {x} (hx : Sync x) (h : A.Small ρ) (f : Hom A B) :
    Sync (fun i => ValuedLattice.pull f (x i))

namespace SynchronizedClass

variable {I : Type*} {b : I → ValuedLattice ρ} {T : SynchronizedClass b} {A B : Wire}

namespace Sync

variable {x : ObjectFamily b A} {y : ObjectFamily b B}

lemma small (h : T.Sync x) : A.Small ρ := T.small_ h

lemma congr (h : T.Sync x) {y} (e : ∀ i, x i = y i) : T.Sync y :=
  (funext e) ▸ h

lemma prod (h : T.Sync x) (k : T.Sync y) :
    T.Sync (fun i => ValuedLattice.prod (x i) (y i)) := T.prod_ h k

lemma push (h : T.Sync x) (f : Hom A B) (s : B.Small ρ) :
    T.Sync (fun i => ValuedLattice.push f (x i)) := T.push_ h s f

lemma pull (h : T.Sync x) (f : Hom B A) (s : B.Small ρ) :
    T.Sync (fun i => ValuedLattice.pull f (x i)) := T.pull_ h s f

lemma sup (h : T.Sync x) {y} (k : T.Sync y) :
    T.Sync (fun i => x i ⊔ y i) := by
  apply ((h.prod k).push (.coprod (.id A) (.id A)) h.small).congr
  intro i
  simp [push_coprod]

lemma inf (h : T.Sync x) {y} (k : T.Sync y) :
    T.Sync (fun i => x i ⊓ y i) := by
  apply ((h.prod k).pull (.prod (.id A) (.id A)) h.small).congr
  intro i
  simp [pull_pair]

lemma residue (h : T.Sync x) (p : DropSpec A B) :
    T.Sync (fun i => ValuedLattice.residue p (x i)) :=
  (h.push p.q (p.surj.small T.nonneg h.small)).pull p.i (p.small T.nonneg h.small)

end Sync

end SynchronizedClass

universe u

structure SynchronizedLattices (ρ : ★ℝ) (P : Type) where
  Desk : Type u
  board : Desk × P → ValuedLattice ρ
  traffic : SynchronizedClass board
  wind : Filter Desk
  [proper : wind.NeBot]
  broadcast {A : Wire} {x : ObjectFamily board A} (s : traffic.Sync x) :
    ∀ᶠ d in wind, ∀ p q, size (x (d,p)) = size (x (d,q))

attribute [instance] SynchronizedLattices.proper

namespace SynchronizedLattices

variable {P : Type} (U : SynchronizedLattices ρ P)

abbrev Spot := U.Desk × P

/-- Sync notation. -/
abbrev Sync {A} := (U.traffic.Sync (A := A))

variable {A B : Wire} {x y : ObjectFamily U.board A} {z : ObjectFamily U.board B}

private lemma test {b : ValuedLattice ρ} (x y : b.Obj A) :
    x ≤ y ↔ size (x ⊔ y) = size y :=
  ⟨fun h => by rw [sup_of_le_right h], fun e =>
    le_sup_left.trans_eq (eq_of_size_le le_sup_right e.le).symm⟩

lemma le (s : U.Sync x) (t : U.Sync y) :
    ∀ᶠ d in U.wind, ∀ p q, x (d,p) ≤ y (d,p) ↔ x (d,q) ≤ y (d,q) := by
  filter_upwards [U.broadcast (s.sup t), U.broadcast t] with d e h p q
  rw [test,test,e p q,h p q]

lemma arr (s : U.Sync x) (t : U.Sync z) (f : Hom A B) :
    ∀ᶠ d in U.wind, ∀ p q, Arr f (x (d,p)) (z (d,p)) ↔ Arr f (x (d,q)) (z (d,q)) := by
  simpa only [← push_le] using U.le (s.push f t.small) t

end SynchronizedLattices

end OAI.AlgebraicGeometry.ZilberPink.Availability
