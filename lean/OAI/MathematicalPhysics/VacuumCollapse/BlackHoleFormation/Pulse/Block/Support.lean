module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Block.Evolution

/-!
# Auxiliary operations on cells
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Block

set_option autoImplicit false

@[expose] public section
noncomputable section

open Set Filter AP AP.Scri
open scoped ContDiff Topology SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

namespace Cell

variable {P : Type}

def wider (c : Cell P) (t : ℝ) : Cell P :=
  ⟨fun v => c.top v + t, c.u⟩

end Cell

class SupportAPI : Prop where
  /-- Small roof lift. -/
  widen {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {k : ℕ} {K : Set P} {e : P → ℝ} {c : Cell P} {d : Cue P} {x y : P → Face}
    (h : c.Plays k K e d x y) (hK : IsCompact K) :
    ∀ᶠ t in 𝓝 (0 : ℝ), (c.wider t).Plays k K e d x y
  /-- Play also at nearby parameters. -/
  nearby {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {k : ℕ} {K : Set P} {e : P → ℝ} {c : Cell P} {d : Cue P} {x y : P → Face}
    (h : c.Plays k K e d x y) :
    ∀ᶠ p in 𝓝ˢ K, c.Plays k {p} e d x y
  /-- Return to the usual angular scale. -/
  squeeze {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {k : ℕ} {K : Set P} {c : Cell P} {d : Cue P} {x y : P → Face} {r : ℝ}
    (hk : 1 ≤ k) (hr : r ≠ 0)
    (h : c.Plays k K (fun _ => r) (d.amp (fun _ => r))
      (fun p => (x p).stretch r) (fun p => (y p).stretch r)) :
    (c.squeeze r).Valid k K (d.pulse r) x y

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Block
