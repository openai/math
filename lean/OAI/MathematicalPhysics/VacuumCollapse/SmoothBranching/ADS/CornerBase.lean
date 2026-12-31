module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WallBoundaryBase
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSliced

/-!
# The corner test for compatibility

In ADf3 one uses smooth compatible data with the given marking. We took
the formal Einstein compatibility condition on the *whole initial slice*
in `IData.Admissible`. Here we connect this with the description by
constraints and formal *corner* jets, as in the compatibility discussion
of ABV Sec. 2 (here vacuum). We keep the same compactified coordinate
gauge for comparing the formal conditions.

This characterization is `CornerTheory`. No smallness condition; the
slice and wall meet transversely, not necessarily orthogonally.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS

set_option autoImplicit false

@[expose] public section

noncomputable section

open scoped ContDiff Matrix Matrix.Norms.Elementwise

namespace Corner

/-! ### Regular formulas

With compact metric a and physical metric g = z⁻² a.
`grad` = z³ ∂g, `conn` = z Γ(g), `gradConn` = z² ∂Γ(g).
-/

def grad (a : Rep) (p : V 4) (i : Fin 4) : Mat 4 4 :=
  defZ p • pd i a p - (2 * pd i defZ p) • a p

def conn (a : Rep) (p : V 4) : T3 4 := fun i j k =>
  2⁻¹ * ∑ l, (a p)⁻¹ i l * (grad a p j k l + grad a p k j l - grad a p l j k)

def gradConn (a : Rep) (p : V 4) (i : Fin 4) : T3 4 :=
  defZ p • pd i (conn a) p - pd i defZ p • conn a p
/-- z² (Ric g + 3g). -/
def defect (a : Rep) : Rep := fun p => Matrix.of fun j l =>
  (∑ i, (gradConn a p i i l j - gradConn a p l i i j +
    ∑ k, (conn a p i i k * conn a p k l j - conn a p i l k * conn a p k i j))) +
    3 * a p j l

/-- Compact first form of the slice. -/
def form (a : Rep) (x : V 3) : Mat 3 3 :=
  sliceMetric (a (tx 0 x))

/-- z² times physical second form of the slice. -/
def second (a : Rep) (x : V 3) : Mat 3 3 :=
  sliceLapse (a (tx 0 x)) •
    Matrix.of fun i j => conn a (tx 0 x) 0 i.succ j.succ

/-! ### Data -/

/-- At this fixed angular direction, tangential metric conformal
to the cylinder metric. Linear test; positivity when m₀₀ < 0. -/
def WallLine (x : sph 2) (m : Mat 4 4) : Prop :=
  pull m (jac cyl (flat 4) cylMap (0,x)) = (- m 0 0) • cylMetric (0,x)

abbrev Spatial := V 3 → Mat 3 3

/-- Corner compatibility test on compactified data h,k. Here x : sph 2
is a spatial point on the boundary. The jets are represented as usual by
a globally smooth tensor a (away from the edge it needn't be Lorentzian).
Metric signature and spacelikeness at the corner are implicit: when h
is positive definite on the closed ball, the spatial block is positive
at the corner and the 00-entry is required to be negative. -/
structure Witness (h k : Spatial) (a : Rep) : Prop where
  smooth : ContDiff ℝ ∞ a
  symm (p) : (a p).IsSymm
  time (x : sph 2) : a (tx 0 x.1) 0 0 < 0
  matchH (x : sph 2) (n : ℕ) :
    iteratedFDeriv ℝ n (form a) x.1 = iteratedFDeriv ℝ n h x.1
  matchK (x : sph 2) (n : ℕ) :
    iteratedFDeriv ℝ n (second a) x.1 = iteratedFDeriv ℝ n k x.1
  vacuum (x : sph 2) (n : ℕ) :
    iteratedFDeriv ℝ n (defect a) (tx 0 x.1) = 0
  marking (x : sph 2) (n : ℕ) :
    WallLine x (pds (List.replicate n 0) a (tx 0 x.1))

def unscale (h : Spatial) : Spatial :=
  (interior disk).indicator (fun x => (defZ (tx 0 x) ^ 2)⁻¹ • h x)

/-- Smooth symmetric compactified data (extensions); data constraints in
physical variables on the interior. -/
structure Data (d : IData) (h k : Spatial) : Prop where
  eqH : d.h = unscale h
  eqK : d.k = unscale k
  smoothH : ContDiff ℝ ∞ h
  smoothK : ContDiff ℝ ∞ k
  symmH (x) : (h x).IsSymm
  symmK (x) : (k x).IsSymm
  pos : ∀ x ∈ disk, (h x).PosDef
  ham : ∀ x ∈ interior disk, Coord.ham d.h d.k x = -6
  mom : ∀ x ∈ interior disk, Coord.mom d.h d.k x = 0

end Corner

/-- Compatibility via the corner test plus constraints. -/
def IData.CornerCompatible (d : IData) : Prop :=
  ∃ h k, Corner.Data d h k ∧ ∃ a, Corner.Witness h k a

class CornerTheory : Prop where
  admissible_iff_cornerCompatible (d : IData) :
    d.Admissible ↔ d.CornerCompatible

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS
