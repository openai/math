module

public import OAI.NumberTheory.Langlands.BlochKato.Surface.Slot
public import OAI.NumberTheory.Langlands.BlochKato.Tone

/-!
# Thermal scripts

In SR/SW energy models on P9 section systems, ordinary reference changes encoded
by a finite list of thermal readings over disjoint prescribed profile slots.
Here we use a **script**: the resulting temperature field on the surface (it is
independent of the presentation). The price and energy laws use valid scripts:
those realized by such a finite list.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato

open Section Lab EN

/-- Field of temperatures. Compare `Tone`. A realized script `s` assigns at each
ordinary point a tone `t`, prescribing a thermal state there. Several heatings on one
slot are allowed by combining them into a single tone, e.g. distinct temperatures for
two readings in product coordinates. Validity requires fixed temperature proportions
on each slot. -/
abbrev Script (D : DivSys) (A : Lab finiteKit) := A → A → D

namespace Script

variable {D : DivSys} {A : Lab finiteKit} {ι : Type} [Fintype ι]

/-- One slot. -/
def single (d : D) (t : Tone A) : Script D A := fun a b => t a b • d

/-- Script given by a chart (finite slot family). -/
def chart (d : ι → D) (t : ι → Tone A) : Script D A := ∑ i, single (d i) (t i)

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G] {B : Surface G}

/-- Relative field. -/
def rel (s : Script B.D A) (z : TimeGroup G) : Tone A :=
  fun a b => B.age (s a b) z

/-- Axis field. -/
def axis (s : Script B.D A) (i : Bool) (p : Nat.Primes) (z : Phase G p) : Tone A :=
  fun a b => B.depth p (B.side i (s a b)) z

/-- Project to relative slots only. -/
def relOnly (s : Script B.D A) : Script B.D A :=
  fun a b => B.rel (B.age (s a b))

/-- Project to one axis only. -/
def axisOnly (s : Script B.D A) (i : Bool) : Script B.D A :=
  fun a b => B.axis i (B.side i (s a b))

/-- Conditions on a chart. -/
structure Good {κ : Type} (d : κ → B.D) (t : κ → Tone A) : Prop where
  slot (i) : B.Slot (d i)
  sep : Pairwise fun i j => d i ⊓ d j = 0
  tone (i) : (t i).Good

/-- Valid thermal script. -/
def Valid (s : Script B.D A) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (d : ι → B.D) (t : ι → Tone A),
    Good d t ∧ chart d t = s

lemma Good.valid {d : ι → B.D} {t : ι → Tone A} (h : Good d t) :
    (chart d t).Valid := ⟨_, inferInstance, _, _, h, rfl⟩

lemma Valid.single {d : B.D} (hd : B.Slot d) {t : Tone A} (ht : t.Good) :
    (single d t).Valid :=
  ⟨Unit, inferInstance, fun _ => d, fun _ => t,
    ⟨fun _ => hd, fun _ _ h => (h (Subsingleton.elim ..)).elim, fun _ => ht⟩, by simp [chart]⟩

lemma Valid.zero : (0 : Script B.D A).Valid :=
  ⟨Empty, inferInstance, 0, 0, ⟨by rintro ⟨⟩, by rintro ⟨⟩, by rintro ⟨⟩⟩, by simp [chart]⟩

end Script
end OAI.NumberTheory.Langlands.BlochKato
