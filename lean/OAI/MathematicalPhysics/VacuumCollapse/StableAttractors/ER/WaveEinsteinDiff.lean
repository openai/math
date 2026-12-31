module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Diff.GeoTensorDiffAux
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinSymbol

/-!
# Einstein operators on differential rings

As in Geo.Tensor.Diff. For an input jet `j`, `j.Exact D` expresses
that its derivative slots agree with the derivations D.
`j.Scaled D σ τ` says σ is the square-scale (so the physical metric
is σ • j.g, and its inverse is τ • u).

Here we also give the differential-ring gauge and constraint operators.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER

set_option autoImplicit false

variable {R ι : Type} [CommRing R]

def d4 (D : Diff (Fin 4) R) (f : ι → R) : Four (ι → R) :=
  fun i k => D i (f k)

def dd4 (D : Diff (Fin 4) R) (f : ι → R) : Four (Four (ι → R)) :=
  fun i j k => D i (D j (f k))

namespace Inp

structure Exact (j : Inp R) (D : Diff (Fin 4) R) : Prop where
  p : j.p = d4 D j.g
  q : j.q = dd4 D j.g
  da : j.da = d4 D j.a

/-- Exact metric jet with zero data. -/
def metricInput (D : Diff (Fin 4) R) (g : Ten R) : Inp R :=
  mk g (d4 D g) (dd4 D g) 0

structure Scaled (j : Inp R) (D : Diff (Fin 4) R) (σ τ : R) : Prop where
  mul : σ * τ = 1
  grad (i) : D i σ = 2 * j.z i * σ

variable [Algebra ℚ R]

/-- Physical Christoffel symbols. -/
def Gamma (j : Inp R) (u : Ten R) : Four (Ten R) :=
  Raw.gamma u (Raw.physD j.g j.p j.z)

/-- Stress divergence D of V E1 (uses physical connection but
rescaled inverse metric). -/
def divergence (j : Inp R) (D : Diff (Fin 4) R) (u : Ten R) (f : Ten R) : Four R :=
  Raw.div u (j.Gamma u) f (d4 D f)

def J (j : Inp R) (D : Diff (Fin 4) R) (v : Four R) : Ten R :=
  Raw.J j.g j.p j.z v (d4 D v)

def B (j : Inp R) (D : Diff (Fin 4) R) (u : Ten R) (c : Four R) : Ten R :=
  Raw.B j.g u j.a c (d4 D c)

def xAux (j : Inp R) (D : Diff (Fin 4) R) (u : Ten R) (r : R) (v : Four R) : Four R :=
  j.xF u r v (d4 D v) (dd4 D v)

def cAux (j : Inp R) (D : Diff (Fin 4) R) (u : Ten R) (r : R) (c : Four R) : Four R :=
  j.cF u r c (d4 D c) (dd4 D c)

end Inp

namespace Raw

variable [Algebra ℚ R]

/-- Variation of the operator B with c held fixed. -/
def deltaB (g u : Ten R) (a : Aux R) (h : Ten R) (δa : Aux R)
    (c : Four R) (dc : Four (Four R)) : Ten R :=
  getVar (B (withVar g h) (withU u h) (withVar a δa)
    (withVar c 0) (fun i => withVar (dc i) 0))

end Raw

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER
