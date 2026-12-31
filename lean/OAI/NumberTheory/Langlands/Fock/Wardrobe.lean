module

public import OAI.NumberTheory.Langlands.Fock.Chassis
public import OAI.NumberTheory.Langlands.Fock.Lobby

/-!
# Wardrobe

Categorical data before squeezing. Requires coherence for the exterior
products on actual grades; and products on the full net (no coherence
here, just compatibilities for probe slots). The internal seam
`WardrobeLaw` asks to deduce pairability at the origin.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Fock

open Probe

abbrev Floor := Finset ℕ

/-- Exterior operations. -/
abbrev Bin (C D : Floor → Ac.{0}) :=
  ∀ {s t u : Floor}, Cut s t u → BiAF (C s) (D t) (D u)

/-- Operation at the origin. -/
abbrev origin {C D} (a : Bin C D) : BiAF (C ∅) (D ∅) (D ∅) := a (.lunit ∅)

structure Wardrobe (Λ : Type) (C D : Floor → Ac.{0}) where
  showAt : ∀ {s t i}, Step s i t → AF (D s) (C t)
  prod : Λ → Bin C C
  act : Λ → Bin C D

lemma Lane.step {u : Grade} {i : ℕ} (h : .inr i ∈ u) :
    Step (others u i) i (slots u) := by
  rw [others_eq h]
  exact Step.erase (mem_slots.mpr h)

namespace Wardrobe

variable {Λ : Type}

section
variable {C D : Floor → Ac.{0}} (w : Wardrobe Λ C D)

abbrev base (l : Λ) : BiAF (C ∅) (D ∅) (D ∅) :=
  origin (w.act l)

@[instance_reducible]
def chassis (L : Labels Λ) :
    Chassis (fun u => C (Lane.slots u)) (fun u b => D (Lane.others u b)) where
  prod p := w.prod (L.tag p) p.pass
  see h := w.showAt (Lane.step h)
  act p := fun h => w.act (L.tag p) (p.active h)

lemma chassis_pair (L : Labels Λ) (i j) :
    (w.chassis L).act (Lane.pcut i j) (Lane.right_mem j) = w.base L.pair :=
  congrArg w.base (L.pair_eq i j)
end

open DG
variable {C D : Floor → DGCat.{0}} [∀ s, Stable (C s)] [∀ s, Stable (D s)]

abbrev ring (C : Floor → DGCat.{0}) [∀ s, Stable (C s)] (s) := (C s).triCat.ac

variable (w : Wardrobe Λ (ring C) (ring D))

abbrev binary (a : Bin (ring C) (ring D)) : Net.MulFun C D D :=
  fun e => (a e).trio

abbrev projection (i) : Net.AddFun D C i :=
  fun e => (w.showAt e).trio

structure Ready (L : Labels Λ)
    {dial : ℕ → Dial} (m : Net dial C) (n : Net dial D) (P : Val (C ∅)) (Q : Val (D ∅)) : Prop where
  passive : P.1.Passive
  project (i) : n.Projector m Q P i (w.projection i)
  prod (l) : m.Tensor m m P P P (binary (w.prod l))
  act (l) : m.Tensor n n P Q Q (binary (w.act l))
  good : (w.chassis L).Good

end Wardrobe

open DG

class WardrobeLaw : Prop where
  pair {Λ : Type} {L : Labels Λ}
    {C D : Floor → DGCat.{0}} [∀ s, Stable (C s)] [∀ s, Stable (D s)]
    {dial : ℕ → Dial} {m : Net dial C} {n : Net dial D} {P : Val (C ∅)} {Q : Val (D ∅)}
    {w : Wardrobe Λ (Wardrobe.ring C) (Wardrobe.ring D)}
    (h : w.Ready L m n P Q)
    (r : Roll P.1 Q.1 Q.1 (w.base L.pair)) :
    (lobby w.base L.pair r).Pairable

end OAI.NumberTheory.Langlands.Fock
