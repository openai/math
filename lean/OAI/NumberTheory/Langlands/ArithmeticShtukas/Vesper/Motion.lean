module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Vesper.VesperRing

/-!
Placings by analytic poses. A placing remembers exact synthetic poses.
Tests against actual poses use representatives after changing associated
tags. No need for simultaneous choices of these representatives.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Vesper
open LatticeModifications FieldSetup Scope.Quake

variable {F : Type} [Field F] [NumberField F]
variable {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}
variable (v : Vesper l y)

/-- ABI shadow for FrameStill. -/
abbrev Matches {a : S.QuakeShape} {t u : S.clock.Panel → StringTag p}
    (x : (a.play l t).Pair) (x' : (a.play l u).Pair) : Prop :=
  x.label = x'.label ∧
    ∃ (X : ((a.play l t).tags false).Framed) (Y : ((a.play l u).tags false).Framed),
      X.string = x.string false ∧ Y.string = x'.string false ∧ X.data = Y.data ∧
        Tags.Framed.Alike (Fr.ideal p 1) X Y

structure Stringer (s : ℕ) where
  pair (z : v.b.End) : ((v.point z.val).quake s).Pair
  grip (z z') : Grip 1 (pair z) (pair z')
  still (z z') : Matches (pair z) (pair z')
  regular : RegularPairs v.root.ring pair

structure Placing (Z : Finset ℕ) where
  path (s : Z) : v.Stringer s.val
  offset : Badge → Offset S.n F

namespace Placing
variable {v} {Z Z' : Finset ℕ} (x : v.Placing Z)

def restrict (h : Z' ⊆ Z) : v.Placing Z' :=
  ⟨fun s => x.path ⟨_, h s.prop⟩, x.offset⟩

def pose (z : v.b.End) : (v.point z.val).Pose Z :=
  ⟨fun s => (x.path s).pair z, x.offset⟩

variable {t : Venue l y}

/-- Tests the posed strings at a guest venue of the given point. -/
def Models (z : v.b.End) (P : t.Pose Z) : Prop :=
  x.offset = P.offset ∧ ∀ s, Touch ⊥ ((x.path s).pair z) (P.pair s)

lemma Models.restrict {z} {P : t.Pose Z} {x : v.Placing Z} (h : x.Models z P) (e : Z' ⊆ Z) :
    (x.restrict e).Models z (P.restrict e) :=
  ⟨h.1, fun _ => h.2 _⟩

lemma models_pose (z) : x.Models z (x.pose z) :=
  ⟨rfl, fun _ => Touch.refl ..⟩

lemma exists_model (z : v.b.End) (h : v.Guest z.val Z t) :
    ∃ P : t.Pose Z, x.Models z P := by
  have m (s : Z) : ∃ p : (t.quake s.val).Pair, Touch ⊥ ((x.path s).pair z) p :=
    touch_bot_of_assoc (h _ s.prop) _
  choose p hp using m
  exact ⟨⟨p,x.offset⟩,rfl,hp⟩

end Placing

/-- Endpoint extension property. -/
def Flexible : Prop :=
  ∀ (s : ℕ), v.Tunes s → ∀ z P, ∃ L : v.Stringer s, L.pair z = P

variable {v} {Z : Finset ℕ} {t : Venue l y}

lemma Flexible.extend (h : v.Flexible) (hz : ∀ s ∈ Z, v.Tunes s) {z : v.b.End}
    (ht : v.Guest z.val Z t) (P : t.Pose Z) :
    ∃ x : v.Placing Z, x.Models z P := by
  have m (s : Z) : ∃ L : v.Stringer s.val, Touch ⊥ (L.pair z) (P.pair s) := by
    obtain ⟨q,hq⟩ : ∃ q : ((v.point z.val).quake s.val).Pair, Touch ⊥ (P.pair s) q :=
      touch_bot_of_assoc (fun i => (ht _ s.prop i).symm) _
    obtain ⟨L,e⟩ := h s.val (hz _ s.prop) z q
    exact ⟨L,e.symm ▸ hq.symm⟩
  choose l hl using m
  exact ⟨⟨l,P.offset⟩,rfl,hl⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Vesper
