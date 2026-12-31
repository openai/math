module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.ScenePath
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Watch
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Listen
public import OAI.NumberTheory.Langlands.LatticeModifications.PlayedAPI

/-!
# Observation of a scene
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse

open EN Lab ArithmeticIntersections.Meters LatticeModifications

namespace Scene

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] {E : GField} {A : Lab finiteKit}
  (s : Scene ι E κ) (P : PlaceTower) {p : Nat.Primes}
  (v : AbovePrime E p)
  {G : Geo finiteKit} (M : PhysicalModel p G)
  (z : Watch s.Λ A)
  (b : GL ι ℚ_[p.val]) (t : ℝ)

/-- Environment with canonical upper lattice. -/
abbrev env : Traj.Env p ι := ⟨s.Λ, s.Λ.fin p.val, b⟩

abbrev through : Prop := Fr.Bounds (s.Λ.fin p.val) b (s.path P v) t

abbrev digit := (s.env b).point M (s.path P v) t

abbrev sample := listen (s.env b).lab (z.view b) (s.digit P v M b t)

/-- `y` is the observation result using denominator lattice `b`. -/
abbrev plays (y : State G A) : Prop :=
  Heard (s.env b).lab (z.view b) t (s.digit P v M b t) y

end Scene
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse
