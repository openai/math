module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.ControlHypothesesForLensEstimates
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.Cable
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.Contract

/-!
# Wash API

A calibrated packet operation on the sink grid (axial pitch `N`).
Each output port has a model scalar, a linear functional of just
its parent packet; the output field is close to the scalar
times a common canonical packet. The kit (functionals, packet,
readout) is independent of choices of lanes, offsets and timing.

See also `LocalizedVorticity.LimitingProfile` for facts about the leading-order functionals.
-/

open OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

public noncomputable section

open Set Filter

namespace VorticityPreparation.LocalizedVorticity

open Lens

variable {ι κ : Type}

@[expose] section

/-- In physical coordinates, the port positions (offset from the lattice
of axial pitch `P` in cell units). `d` specifies the dock assignment of the inputs.
The outputs are indexed by all kept branches (no erasure outputs, and two
outputs for each split input). Different parents can contribute coincident
outputs; in physical space this superposes their weighted fields. -/
structure WashPorts (p : Cell) (P : ℝ) (c : ι → R3) (c' : κ → R3) (d : ι → Dock)
    (parent : κ → ι) (branch : κ → Dock) : Prop where
  anchor (i) : WashSink P (p.h⁻¹ • c i - (d i).offset P)
  keep (j) : branch j ∈ (d (parent j)).keeps
  unique (i) (b) : b ∈ (d i).keeps → ∃! j, parent j = i ∧ branch j = b
  output (j) : c' j = c (parent j) - p.h • (branch j).offset P

theorem WashPorts.center {p : Cell} {c : ι → R3}
    (hc : ∀ i, WashSink p.N (p.h⁻¹ • c i)) :
    WashPorts p p.N c c (fun _ => .center) id (fun _ => .center) where
  anchor i := by simpa [Dock.offset] using hc i
  keep _ := Finset.mem_singleton_self _
  unique i b hb :=
    ⟨i, ⟨rfl, (Finset.mem_singleton.mp hb).symm⟩, fun _ hj => hj.1⟩
  output _ := by simp [Dock.offset]

abbrev WashResult (p : Cell) (k : WashKit) (parent : κ → ι) (branch : κ → Dock)
    (v : Wire ι) (w : Wire κ) : Prop :=
  Effect p k.toRegister w (fun b j => v.ink b (parent j))
    (fun j => k.scalar (branch j) (v.f (parent j))) (p.E ^ (-2.925 : ℝ))

end

namespace Wash

@[expose] section

abbrev Valid (p : Cell) (v : Wire ι) : Prop :=
  v.Valid p (p.N ^ (0.6 : ℝ)) (p.E ^ (0.000001 : ℝ))

/-- Take a valid wire to new, shaped packets. Predict at branch `j`
from parent `i` by applying the `arm j` functional of the kit to the
input field at `i`. The error per output is at most `E ^ (-2.925)` in
sup norm; this is before accounting for the ink weight, which is
itself unchanged from parent to child. -/
def spec (p : Cell) (k : WashKit) (par : κ → ι) (arm : κ → Dock) : WireSpec ι κ :=
  ⟨Valid p, WashResult p k par arm⟩

/-- On any seated input layout and consistent dock and output layout,
print a cable implementing the wash specification on those wires. -/
def Builder (p : Cell) (r : Rig) (R : ℝ) (k : WashKit) : Prop :=
  ∀ {ι κ : Type} [Fintype ι] [Fintype κ] {c : ι → R3} {c' : κ → R3} {d parent branch},
    Seated p R c → WashPorts p p.N c c' d parent branch →
    ∀ a b, b - a ∈ Icc (p.tick r) 1 →
    Prints p r a b c c' (spec p k parent branch)

/-- A kit indexed by lattice pitch, independent even of the rig and cell. -/
structure Canonical (k : ℝ → WashKit) : Prop where
  good : ∀ᶠ N in atTop, (k N).Good N
  builder : ForPockets fun p r R => Builder p r R (k p.N)

end -- expose

def kit : ℝ → WashKit := Classical.epsilon Canonical

class API : Prop where
  canonical : ∃ k, Canonical k

theorem canonical_kit [API] : Canonical kit :=
  Classical.epsilon_spec API.canonical

end Wash
end VorticityPreparation.LocalizedVorticity

end

end OAI.MathematicalPhysics.NavierStokes
