module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Old.LawBridgeWeb
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Old.Slab
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorPath

/-!
# Address at pulse entry

At the entry seam of the AP slab, follow the horizon back through the
fixed old spacetime. The readout sends AP angles to angles at the fold.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Old

set_option autoImplicit false
noncomputable section

open SmoothBranching

open Set Filter
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open SmoothBranching.ADS _root_.Star SmoothBranching.ADS.Star

namespace Slab

def ch (b : Slab) : Set (V 4) := {p ∈ b.late.K | b.h p = 0}

def web (b : Slab) (G : V 4 → Mat 4 4) : Web where
  G := G
  h := b.h
  K := b.ch
  f := b.late.f
  top n := b.late.χ (ap b.v (b.edge n) n)

abbrev addr (b : Slab) (G : V 4 → Mat 4 4) := (b.web G).addr

def Transverse (b : Slab) (G : V 4 → Mat 4 4) : Prop :=
  ∀ p ∈ b.ch, b.late.f p = 0 → 0 < fderiv ℝ b.late.f p (Eikonal.direction G b.h p)

variable (b : Slab) (G : V 4 → Mat 4 4)

/-- The generators indexed by AP angles, linearly parametrized in slab time. -/
def line (n : V 3) (t : ℝ) : V 4 :=
  let p := (b.web G).top n
  (b.web G).flow.flow (p 0) p (t * p 0)

structure Lines (sec : V 3 → ℝ) : Prop where
  bij : BijOn (Function.uncurry (b.line G)) ({n | rad n = 1} ×ˢ Icc 0 1) b.ch
  cont : ContinuousOn (Function.uncurry (b.line G)) ({n | rad n = 1} ×ˢ Icc 0 1)
  causal {n} : rad n = 1 → (Lor.ofSlice G).CausalOn (b.line G n) (Icc 0 1)
  zero {n} : rad n = 1 → b.line G n 0 = tx 0 (sec (b.addr G n) • b.addr G n)
  one {n} : rad n = 1 → b.line G n 1 = b.late.χ (ap b.v (b.edge n) n)
  bot {n t} : rad n = 1 → t ∈ Icc 0 1 → (b.line G n t 0 = 0 ↔ t = 0)
  top {n t} : rad n = 1 → t ∈ Icc 0 1 → (b.late.f (b.line G n t) = 0 ↔ t = 1)

end Slab

class AddressAPI : Prop extends WebAPI where
  regular {k : ℕ∞ω} (hk : 2 ≤ k) {b : Slab} {G}
      (hl : b.Later k) (hv : FutureVac k b G) (ht : b.Transverse G) :
      (b.web G).Regular

  valid {k : ℕ∞ω} (hk : 2 ≤ k) {b : Slab} {r} {G} {j : ℕ} {c : Core}
      (hc : Clean j c) (hs : b.Shape k r c.sec)
      (hv : FutureVac k b G) (ht : b.Transverse G) :
      (b.web G).Valid

  path {k : ℕ∞ω} (hk : 2 ≤ k) {b : Slab} {r} {G} {j : ℕ} {c : Core}
      (hc : Clean j c) (hs : b.Shape k r c.sec)
      (hv : FutureVac k b G) (ht : b.Transverse G) :
      b.Lines G c.sec

  addr_tends {ι : Type} {l : Filter ι} {b : Slab} {G} (hw : (b.web G).Valid)
      {k : ℕ∞ω} (hc : b.toCut.Regular k)
      {b' : ι → Slab} {G' : ι → V 4 → Mat 4 4}
      (hG : ∀ p ∈ b.ch, TendsCAt 2 l G' G p)
      (hh : ∀ p ∈ b.ch, TendsCAt 2 l (fun i => (b' i).h) b.h p)
      (hv : Tendsto (fun i => (b' i).v) l (𝓝 b.v))
      (hχ : ∀ p ∈ b.hi, TendsCAt 1 l (fun i => (b' i).late.χ) b.late.χ p)
      {n} (hn : rad n = 1) (he : TendsCAt 1 l (fun i => (b' i).edge) b.edge n) :
      TendsCAt 1 l (fun i => (b' i).addr (G' i)) (b.addr G) n

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Old
