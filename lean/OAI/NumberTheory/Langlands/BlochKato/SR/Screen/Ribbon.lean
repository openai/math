module

public import OAI.NumberTheory.Langlands.BlochKato.SR.Rates
public import OAI.NumberTheory.Langlands.BlochKato.SR.PressureInk
public import OAI.NumberTheory.Langlands.BlochKato.SR.Positive

/-!
# Arithmetic readings indexed by inverse label

A ribbon uses `record` convention for lookup. To interface with yield
laws we transpose the convention. `Code` means having encoder support
on one side for one color budget.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.SR

open Cal EN Lab Filter _root_.MeasureTheory
open scoped Topology

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  {n m : ℕ} {B : Movie K n m} {S : Roll K} {T : Screen B S} {a : T.R}

namespace Screen

structure Ribbon (T : Screen B S) (i : T.I) (Y Z : ALab finiteKit) where
  read : T.Label i → Y →+ Z

namespace Ribbon

open Analysis.Langlands

variable {i : T.I} {Y Z C : ALab finiteKit} (p : T.Ribbon i Y Z)

def Full : Prop := ∀ g, Function.Surjective (p.read g)

def tone (g : T.Label i) : Tone Y.lab := Tone.single (p.read g) 1

theorem Full.piping {p : T.Ribbon i Y Z} (h : p.Full) (g) :
    Piping (T.E i).X Y (p.tone g) (T.inkRate i Z) := by
  simpa only [one_pow, one_mul] using! Piping.single (T.E i).X zero_le_one _ (h g)

theorem chime (g) : Tone.Chime Y (p.tone g) := .single _ zero_le_one

/-- Output encoded on side v (in the current orientation) at budget N. -/
def Code (v : Bool) (N : ℕ) : Prop :=
  (B.enc N).Realizes (T.k i) (fun g => p.read (if v then g else g⁻¹))

/-- Add independent mask. -/
def shade (ν : C →+ Z) : T.Ribbon i (Y.prod C) Z where
  read g := (p.read g).coprod ν

@[simp] theorem read_shade (ν : C →+ Z) (g x) :
    (p.shade ν).read g x = p.read g x.1 + ν x.2 := rfl

theorem full_shade {ν : C →+ Z} (h : Function.Surjective ν) :
    (p.shade ν).Full := by
  intro g z
  obtain ⟨c,rfl⟩ := h z
  exact ⟨(0,c), by simp⟩

variable (f : Age B.C.base.G)

def pulse : Pulse (T.Gr i) (T.Label i) Y Z where
  age := T.pull i f
  read l := p.read l⁻¹

theorem pulse_shade (ν : C →+ Z) :
    (p.shade ν).pulse f = (p.pulse f).maskWith ν := rfl

theorem ink : (T.stencil i).ink (T.surface i) (p.pulse f) = T.ink i f p.tone := by
  rw [T.ink_formula]; rfl

theorem eligible {v N L} (slot : (T.stencil i).Slot (T.pull i f))
    (thick : Stencil.Thickness v (T.pull i f) L)
    (free : WordFree B.D.ℓ (T.k i) Z) (h : p.Code v N) :
    (p.pulse f).Eligible (B.enc N) v L where
  slot := slot
  thickness := thick
  free := free
  realizes := by
    cases v
    · exact h
    · simpa [pulse, Code] using h

end Ribbon
end Screen
end OAI.NumberTheory.Langlands.BlochKato.SR
