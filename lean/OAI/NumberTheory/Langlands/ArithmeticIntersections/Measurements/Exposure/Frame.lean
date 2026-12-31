module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Exposure.Lens
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.ResidentAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Ops

/-!
# Raw spectrum — passive observations
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Exposure

open Vertical

variable {p : ℕ} [Fact p.Prime] {N L X : Type} [Finite L]

def surrounds (c : LocalScene p N) (P : Probe c.D.data L)
    (K : Kit c.s p N L) : Scope c.D.data L :=
  fun s => ∃ H T, H.Good ∧ (K.pull s.key).Sub H ∧ T.Legal H.osc ∧ s.load = total c (P.pull s.key) H T

theorem budget_iff (c : LocalScene p N) (P : Probe c.D.data L) (K : Kit c.s p N L) (x r) :
    (surrounds c P K).Budget x r ↔ Through c P K x r :=
  ⟨fun h M _ f _ g le _ l => h ⟨M,f,_⟩ ⟨_,_,g,le,l,rfl⟩,
   fun h _ ⟨_,_,g,le,l,e⟩ => e ▸ h _ g le l⟩

variable (D : Stage p N (.fixed L))

def backdrop : Window p N := ⟨D.c,D.U,D.thick⟩

variable {D} (u : World D)

def aperture : Lens (backdrop D) L :=
  fun n => surrounds (D.c n) (D.bg n) (u.k n)

local notation "w" => backdrop D
local notation "s" => Lens.state (aperture u)

theorem allows_iff (z : (w).State L) : u.Allows z ↔ (w).Free s z := by
  rw [Lens.free_iff]
  exact ⟨fun h ε he => (h ε he).mono fun _ => (budget_iff _ _ _ _ _).mpr,
    fun h ε he => (h ε he).mono fun _ => (budget_iff _ _ _ _ _).mp⟩

theorem held_iff [Finite X] [Oscillator.Process] [Literal.Helpers] (x : L → X) (b) :
    (w).Held s b x ↔ Bits u.Holds b x := by
  rw [Window.held_iff, ← allows_iff]
  exact World.allows_record

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Exposure
