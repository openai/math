module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide.Spine.Flown
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Stage
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.OpticK.ORoot
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSiloWardenHealthy
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Plate.Core
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseFourierDefs

/-!
# Common setup for a ray normalization

Input is a spatial-graph Hamiltonian on annulus variables. Already through any preliminary
normalizations; close to the bare graph (naked time-independent geometry) on the set that
will be used.

The output path is a small homotopy of these spatial graphs. Time in the graph coordinates
isn't to be confused with the path parameter. We augment this interface with the island
receipt and the special support, spectral and arithmetic hypotheses in subsequent files.

This packages the normalization parts of both the junction and emission stations.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Ray

set_option autoImplicit false

@[expose] public section

noncomputable section

open ZoomCalc

open T.Glide
open scoped Matrix

variable [Zoom]

/-! ## Coordinates -/

/-- Positions `q=(t,z,p,s)` in the annulus chart; momenta `(N,n_p,n_s)`. -/
abbrev Point := Plate.Pt K

abbrev Graph := Plate.Fn K

/-- Penrose position chart. -/
def pen (b : Spine K) (p α : K) (u : X4) : X4 :=
  b.moveChart p (dil α u)

/-- Spatial covector of the glider, normalized to `N=1`. -/
def gl (b : Spine K) (q : X4) : KV 3 :=
  let l := b.g q *ᵥ b.vel q
  (l 1)⁻¹ • ksp l

def cart (b : Spine K) (z : Point) : Point :=
  (b.chart z.1, ksp ((T.Glide.jac b.chart z.1)⁻¹ᵀ *ᵥ ktx 0 z.2))

/-- Naked graph Hamiltonian in annulus chart. -/
def pil (b : Spine K) (z : Point) : K :=
  OpticK.root (b.gCart (cart b z).1) (cart b z).2

/-! ## Periods -/

structure Tempo where
  freq : K
  m : K

namespace Tempo

variable (t : Tempo)

/-- Deck shift condition (`T=2π/freq`). -/
structure Deck (v : X4) : Prop where
  time : Turn (t.freq * v 0)
  axial : Turn (t.m * v 1)
  pitch : v 2 = 0
  circuit : Turn (v 3)

def Periodic (H : Graph) : Prop :=
  ∀ z : Point, z.2 ≠ 0 → ∀ v, t.Deck v → H (z.1+v,z.2) = H z

/-- Full azimuthal-period convention, `k` the Fourier index on the unit torus. -/
def freqOf (k : K × K) : Freq := (k.1 * t.freq, k.2)

/-- The frequency occurs along the time × axial orbit of a point. -/
def Active (H : Graph) (z : Point) (σ : Freq) : Prop :=
  ∃ k, CartInt k ∧ t.freqOf k = σ ∧ fourierCoeffZ (fun u : K × K =>
    KC.ofK (H (slide (u.1 * (2*K.pi/t.freq)) (u.2 * (2*K.pi)) z.1, z.2))) k ≠ 0

end Tempo

/-- Hard (nonaxial) here. -/
def Hard (H : Graph) (z : Point) : Prop :=
  ∃ a, H (slide 0 a z.1, z.2) ≠ H z

variable [Request] [Design] [Forecast]

structure Tempo.Valid (t : Tempo) (p : Params) : Prop where
  freq_pos : 0 < t.freq
  freq_price : Price 0 t.freq
  m_pos : 0 < t.m
  m_price : Price (p.fy (-p.b')) t.m
  m_int : IntK t.m

/-! ## Scene -/

/-- Shared fixed parameters. `b` the naked chart. We measure positions also using
`ann.x` (even if `ann` is built on a different spine). -/
structure Scene extends Params where
  b : Spine K
  ann : Ann K
  center : K

namespace Scene

variable (s : Scene)

/-- log cost for geometry -/
abbrev geo := s.fy ((s.v 241.8)⁻¹)

structure Ready : Prop where
  center_pos : 0 < s.center
  regular : s.b.Regular s.geo
  flown : s.b.Flown s.geo
  scale : Pos s.geo s.ann.a

def On (z : Point) : Prop := |s.ann.x (z.1 2) - s.center| ≤ 0.01 * s.center

/-- Health assumption at the indicated pitch only. -/
def HealthyAt (p : K) : Prop :=
  ∀ q, q 2 = p → Healthy (s.b.gCart (s.b.chart q))

/-- log width cost -/
abbrev width := s.fy (c 40)

/-- log receipt cost -/
abbrev bill := s.fy (c 45)

/-- incoming closeness to naked -/
abbrev fund := s.fy (0.5 * s.cost)

/-- smallness of path -/
abbrev paid := s.fy (0.1 * s.cost)

/-- smallness of drift error -/
abbrev fee := s.fy (s.v 241.26)

end Scene

/-! ## Spatial homotopy -/

def strip : Set (K × Point) := {x | Price 0 x.1 ∧ x.2 ∈ Plate.band}

structure Small (s : Scene) (t : Tempo) (F : Plate.Family K) : Prop where
  conic (v) : Price 0 v → Plate.Conic (F v)
  periodic (v) : Price 0 v → t.Periodic (F v)
  support {z : Point} : z.2 ≠ 0 → ∀ v, Price 0 v → F v z ≠ 0 →
    |s.ann.x (z.1 2) - s.center| ≤ 0.001 * s.center
  hol (x) : x ∈ strip → Hol (Function.uncurry F) (disc s.width x)
  lifts : LiftsOn (Function.uncurry F) strip
  paid (v) : Price 0 v → Plate.Paid s.paid (F v)

def err (L G : Plate.Family K) (v : K) (z : Point) : K :=
  difZ (fun u => L u z) v 1 - Plate.drift (L v) (G v) z

/-- Homotopy from `H` to `H'` with a small generator and much smaller drift error. -/
def Route (s : Scene) (t : Tempo) (H H' : Graph) : Prop :=
  ∃ D G : Plate.Family K,
    Small s t D ∧ Small s t G ∧ D 0 = 0 ∧ H + D 1 = H' ∧
    ∀ v, Price 0 v → Plate.Paid s.fee (err (fun u => H + D u) G v)

variable {s : Scene} {t : Tempo} {H H' : Graph}

theorem Route.conic (r : Route s t H H') (h : Plate.Conic H) : Plate.Conic H' := by
  obtain ⟨D,_,d,_,_,rfl,_⟩ := r
  intro z hz a ha
  rw [Pi.add_apply, Pi.add_apply, h hz ha, d.conic 1 Price.one hz ha, mul_add]

theorem Route.periodic (r : Route s t H H') (h : t.Periodic H) : t.Periodic H' := by
  obtain ⟨D,_,d,_,_,rfl,_⟩ := r
  intro z hz v hv
  rw [Pi.add_apply, Pi.add_apply, h _ hz _ hv, d.periodic 1 Price.one _ hz _ hv]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Ray
