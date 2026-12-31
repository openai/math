module

public import OAI.Analysis.Langlands.AgeBasic
public import OAI.NumberTheory.Langlands.BlochKato.Tone

/-!
# Relative pulses for the catalytic χ lower bound

Paper 9 SW D4–5 and SR §§20–22. This file: the slot and reading vocabulary.
The convention is the *same* slot coordinate, hence age and Galois label, even
when a pulse plans to use the horizontal catalyst instead of vertical. An
orientation is a `Bool` (`true` = vertical); watch the inverse in
the arithmetic test, where the orientation will matter.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato

open Analysis.Langlands

open Lab

variable (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
variable (L : Type)

/-- Coarse labels are used to vary thermal prescriptions.
`same` means belonging to the same batch of labels: in implementations,
a coset avoiding all its complex conjugates. -/
structure Stencil where
  label : G → L
  clopen (l : L) : IsClopen {g | label g = l}
  same : L → L → Prop

/-- Pulse data: hidden register `Y`, output (also used for an independent
mask) `Z`. -/
structure Pulse (Y Z : ALab finiteKit) where
  age : Age G
  read : L → Y →+ Z

variable {G L} {Y Z C : ALab finiteKit}

namespace Stencil

/-- The pitch window limitation for catalysts. -/
def Narrow (f : Age G) : Prop :=
  ∃ a b : ℝ, b - a < 1 / 10 ∧ f.InPitch (Set.Icc a b)

/-- Compatible profiles: proportional or disjoint. This gives precise
control of taking several pulses at once. -/
def Aligned (f g : Age G) : Prop :=
  f ⊓ g = 0 ∨ ∃ t : ℝ, 0 < t ∧ f = t • g

/-- Thickness bound in the chosen orientation. -/
def Thickness (i : Bool) (f : Age G) (T : ℝ) : Prop :=
  ∀ z, (if i then Age.u z * f z else f z) ≤ T

variable (S : Stencil G L)

/-- Dependence only on the coarse label and pitch. -/
def Coarse (f : Age G) : Prop :=
  ∀ z w : TimeGroup G, z.1 = w.1 → S.label z.2 = S.label w.2 → f z = f w

/-- Candidate age profile. -/
structure Slot (f : Age G) : Prop where
  nonneg : 0 ≤ f
  coarse : S.Coarse f
  narrow : Narrow f
  same : ∀ z w, f z ≠ 0 → f w ≠ 0 → S.same (S.label z.2) (S.label w.2)

end Stencil

namespace Pulse

/-- Heat the reading. -/
def tone (p : Pulse G L Y Z) (l : L) : Tone Y.lab :=
  Tone.single (p.read l) 1

/-- Add a mask. -/
def maskWith (p : Pulse G L Y Z) (ν : C →+ Z) : Pulse G L (Y.prod C) Z :=
  ⟨p.age, fun l => (p.read l).coprod ν⟩

/-- Add a fresh mask. -/
def mask (p : Pulse G L Y Z) : Pulse G L (Y.prod Z) Z :=
  p.maskWith (.id Z)

variable (p : Pulse G L Y Z) (ν : C →+ Z)

@[simp] theorem age_maskWith : (p.maskWith ν).age = p.age := rfl
@[simp] theorem age_mask : p.mask.age = p.age := rfl

@[simp] theorem read_maskWith (l) (u : Y.prod C) :
    (p.maskWith ν).read l u = p.read l u.1 + ν u.2 := rfl

@[simp] theorem read_mask (l) (u : Y.prod Z) :
    p.mask.read l u = p.read l u.1 + u.2 := rfl

theorem read_maskWith_surjective (h : Function.Surjective ν) (l) :
    Function.Surjective ((p.maskWith ν).read l) := by
  intro z
  obtain ⟨c,hc⟩ := h z
  exact ⟨(0,c), by simpa using hc⟩

theorem read_mask_surjective (l) :
    Function.Surjective (p.mask.read l) :=
  read_maskWith_surjective _ _ Function.surjective_id l

end Pulse

namespace Stencil

variable {ι : Type} {Z : ι → ALab finiteKit}

/-- Admissible packet of profiles for assembly on one hidden variable. -/
structure Chord (S : Stencil G L) (p : (j : ι) → Pulse G L Y (Z j)) : Prop where
  slot (j : ι) : S.Slot (p j).age
  aligned (i j : ι) : Aligned (p i).age (p j).age

end Stencil

end OAI.NumberTheory.Langlands.BlochKato
