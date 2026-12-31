module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Old.Ideal.Ideal
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Old.LawBridgeAddress

/-!
# Existence of the ideal ingress and control of the horizon address

Interface for VI §JC2. `IdealAPI.make` gives sequences of
ideal slabs, still in the old solution. With a given core row
we get a past rig and a limiting
angular address map. We can still choose AP rotation and
the radius parameter; the actual address maps converge to
that limiting map precomposed with the rotation.

We also give `IdealAPI.shift` so the preferred time origin
can be chosen later, stage by stage.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Old

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open SmoothBranching

open Set Filter
open SmoothBranching.ADS _root_.Star SmoothBranching.ADS.Star
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise

namespace Ideal

structure Strand where
  ε : ℕ → ℝ
  b : ℕ → Slab
  g : ℕ → Fields
  D : V 3 → ℝ
  δ : ℝ

/-- The sequence giving smaller and smaller copies of the old configuration.
In the construction AP advanced time is set to zero at the cut.
This time origin can still be shifted for each member of the sequence.
-/
structure Ready (k : ℕ∞ω) (m : ℝ) (s : Strand) (r : NP.Rig) (c : Core) (mass : ℝ)
    (A : V 3 → V 3) : Prop where
  start (i) : Start k m (s.ε i) (s.b i) (s.g i) s.D s.δ r c mass
  gathers : Gathers k m s.ε (fun i => (s.b i).v) (fun i => (s.g i).a) s.D s.δ
  edge {n} : rad n = 1 →
    TendsCAt k atTop (fun i => depthEdge m (s.ε i) (s.b i)) s.D n
  addr {n} : rad n = 1 →
    Tendsto (fun z : ℕ × V 3 => (s.b z.1).addr (s.g z.1).G z.2)
      (atTop ×ˢ 𝓝[{x | rad x = 1}] n) (𝓝 (A n))

end Ideal

open Old.Ideal

class IdealAPI : Prop where
  make [CoreKit] [CoreClean] {k j : ℕ} (h8 : 8 ≤ k) (hk : k + 1000 ≤ j)
      {row : Row} (hr : row.Valid j) :
      ∃ r : NP.Rig, r.Good ∧
      ∃ A : V 3 → V 3, SphereIso A ∧
        ∀ R : Mat 3 3, Rᵀ * R = 1 →
        ∀ m : ℝ, 0.9 < m → ∃ s : Strand, Ready k m s r row.sample row.mass (fun n => A (R *ᵥ n))

  shift {k m ε b g D δ r c mass} (hs : Start k m ε b g D δ r c mass) (v : ℝ) :
      ∃ b' : Slab, ∃ g' : Fields, Start k m ε b' g' D δ r c mass ∧
        b'.v = v ∧
        g'.a = (fun p => g.a (p + tx (b.v - v) 0)) ∧
        b'.edge = b.edge ∧ b'.addr g'.G = b.addr g.G

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Old
