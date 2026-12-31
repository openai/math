module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Old.LawBridgeAddress
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Old.Filling
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Old.Collar.Collar

/-!
# Stability of the old solution up to its incoming cut

The contract is a single step of stability (used finitely many
times). The only varying input is the quiet-side filling. The
stability statement emphatically does not need continuity of
repairs as a gauge/presentation choice. We match continuations in
finite regularity and on a through-cut margin, including just
through the Cauchy horizon.

For the quiet fillings we accept the weak convergence furnished
by the vertex chop. In particular we track fields on open through
neighborhoods away from scri; at scri we ask for convergence of
the indicated quantities after even ramification. This in turn
gives suitably strong convergence for the AP system.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Old

set_option autoImplicit false

@[expose] public section
noncomputable section
open SmoothBranching
open scoped VacuumCollapse.Extensions.Matrix

open Set Filter
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

open SmoothBranching.ADS _root_.Star SmoothBranching.ADS.Star

/-- Chart overlap at scri, also used on a fixed band through the cut. -/
structure Aligned (ε : ℝ) (Y : V 4 → V 4) (L : V 4 → ℝ) (f : Filling)
    (g : V 4 → Mat 4 4) (p : V 4) : Prop where
  metric : Coord.IsMetricAt 1 g p
  link : ∀ᶠ q in 𝓝[Collar.side] p, Collar.Link 0 ε Y L f.toCap g q

/-- Through the incoming compact face, in AP gauge. -/
def OnCut (k : ℕ∞ω) (c : Cut) (a : Cartan.Cap) : Prop :=
  ∀ p ∈ c.cut, ∀ᶠ q in 𝓝[Collar.side] p, Collar.Center k a q

/-- Raw old solution, without the continuation/axis extension on
the pulse side. -/
structure Sol where
  b : Slab
  G : V 4 → Mat 4 4
  R : V 4 → ℝ
  c : Core
  /-- Metric in AP gauge with divided curvature data. -/
  cap : Cartan.Cap

def Sol.fields (s : Sol) (fill : Filling) : Fields := ⟨fill.g, fill.Ω, s.G, s.cap.g, s.R⟩

abbrev Sol.address (s : Sol) := s.b.addr s.G

structure Sol.Good (k : ℕ) (row : Row) (ε : ℝ) (r : NP.Rig) (fill : Filling)
    (s : Sol) : Prop where
  shape : s.b.Shape k r s.c.sec
  join : Joins s.b (s.fields fill) r s.c row.mass
  fits : Match k ε s.b (s.fields fill)
  reply : row.reply s.c
  zero : s.c.lam = 0
  center : OnCut k s.b.toCut s.cap

structure CapConv (k : ℕ) (new : ℕ → Cartan.Cap) (s : Sol) : Prop where
  /-- Stability through a fixed margin near every point on the cut. -/
  valid {p} : p ∈ s.b.cut → ∀ᶠ z in atTop ×ˢ 𝓝[Collar.side] p,
    Collar.Center k (new z.1) z.2
  tends : ∃ m : ℕ, 0 < m ∧ Even m ∧ ∀ p ∈ s.b.cut, ∀ᶠ q in 𝓝[Collar.side] p,
    Collar.Ram m k atTop (fun i => Collar.pack (new i)) (Collar.pack s.cap) q

/-- Perturbed solutions approaching the reference through the incoming face. -/
structure Sol.Step (k : ℕ) (row : Row) (ε : ℝ) (r : NP.Rig) (u : ℕ → Filling)
    (new : ℕ → Sol) (s : Sol) : Prop where
  good : ∀ᶠ i in atTop, (new i).Good k row ε r (u i)
  same_v (i) : (new i).b.v = s.b.v
  edge {n} : rad n = 1 → TendsCAt k atTop (fun i => (new i).b.edge) s.b.edge n
  addr {n} : rad n = 1 → TendsCAt 1 atTop (fun i => (new i).address) s.address n
  cap : CapConv k (fun i => (new i).cap) s
  scri {p} : p ∈ s.b.lo → W p = 0 → ∀ᶠ z in atTop ×ˢ 𝓝 p,
    W z.2 = 0 → (new z.1).b.past.χ z.2 = s.b.past.χ z.2 ∧
      Aligned ε (new z.1).b.past.χ (new z.1).R (u z.1) (new z.1).cap.g z.2

/-- The finite regularity charges (here 500) are generous upper
bounds, not meant to be sharp. -/
class PerturbAPI : Prop where
  step [CoreKit] [CoreClean] {row : Row} {J k : ℕ} (hr : row.Valid J)
    (hk : 42 ≤ k) (hj : k + 500 ≤ J)
    {ε : ℝ} (he : 0 < ε) {r : NP.Rig} (hg : r.Good)
    {a : V 4 → V 4} {f : Filling} {u : ℕ → Filling}
    (hf : f.Good r a) (hu : ∀ᶠ i in atTop, (u i).Good r a)
    (hc : Filling.Conv r atTop u f)
    {s : Sol} (hs : s.Good (k+500) row ε r f) :
    ∃ new, Sol.Step k row ε r u new s

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Old
