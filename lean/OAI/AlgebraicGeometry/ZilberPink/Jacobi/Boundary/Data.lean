module

public import OAI.AlgebraicGeometry.ZilberPink.Jacobi.Affine.Morphism
public import OAI.AlgebraicGeometry.ZilberPink.Jacobi.Coinvariant.IntegralBasis
public import OAI.AlgebraicGeometry.ZilberPink.Jacobi.Tangential.Periods
public import OAI.AlgebraicGeometry.ZilberPink.Jacobi.Deformation.Diagram

/-!
# A boundary scene
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Jacobi
open OAI.NumberTheory.Transcendence Analytic Groups Pink AG PurePeriod Matrix Set Filter _root_.Topology
open scoped Plot PointedDomain Matrix.Norms.Operator
open scoped Flank
open PeriodBounds.MarkedSystems

variable [DomainLaws] [PureDomainLaws] {s : System} {J : PointedDomain} {S B : Flank s}
  (E : IntermediateField ℚ ℂ) [FiniteDimensional ℚ E]
  (sng : JacobiPresentation s J S B) (k : GeometricPeriods B)

/-- A page chart. -/
structure Leaf where
  W : AffineChart E
  canvas : W.Pt → k.C.T
  qc : QMorph canvas
  oc : OpenImm canvas
  mem (p) : canvas p ∈ k.P.U
  z : k.P.I → W.A
  z_eq (p : W.Pt) : p ∘ z = k.P.z (canvas p)
  A : k.P.I → Matrix B.P.n B.P.n W.A
  A_eq (p : W.Pt) (i) : (A i).map p = k.P.A i (canvas p)
  pairing : Matrix B.P.n B.P.n W.A
  pairing_eq (p : W.Pt) : pairing.map p = k.P.P (canvas p)
  openPart : AffineChart.Away W (∏ i ∈ k.P.b, z i)
  big : openPart.U.Pt → B.X
  ob : OpenImm big
  big_eq (p) : k.C.u (big p) = canvas (openPart.loc.pt p)
  painted_big : Painted B.shell.M openPart.U.H big

/-- A comparison of all the spaces over a common number field. -/
structure Scene where
  i_mem : Complex.I ∈ E
  L : Leaf E k
  D : Delta L.W L.z k.P.b k.rate
  X : AffineChart E
  coord : ∃ (ι : Type) (_ : Finite ι) (ξ : ι → X.A), Charted E ξ

  j : X.Pt → sng.Base
  op : OpenImm j
  cm (p) : J.CM (j p) → QPt p

  small : X.Pt → S.X
  qs : QMorph small
  hits {x p} : sng.π x = j p → S.π (sng.r x) = small p
  painted_small : Painted S.shell.M X.H small

  v : Hom X.H L.W.H
  w : k.P.I → X.A
  side (p : X.Pt) : k.Side (L.canvas (v.pt p)) (p ∘ w)
  awaits {x} {p : X.Pt} : sng.π x = j p →
    k.Awaits sng x (L.canvas (v.pt p)) (p ∘ w)

variable {E sng k}

abbrev Leaf.V (l : Leaf E k) := l.openPart.U

namespace Scene

variable (r : Scene E sng k)

def ash (p : r.X.Pt) := r.L.canvas (r.v.pt p)

def spot {x p} (h : sng.π x = r.j p) : Spot sng k :=
  ⟨x,r.ash p,p ∘ r.w,r.side p,r.awaits h⟩

lemma unit (i) (m : i ∈ k.P.b) : IsUnit (r.w i) :=
  unit_hall r.X.H fun p => (r.side p).unit i m

lemma sigma_exists :
    ∃ a : Hom r.X.H r.D.R.H, r.D.v.comp a = r.v ∧
      a.ψ r.D.t = 0 ∧ ∀ i, a.ψ (r.D.w i) = r.w i := by
  have e (i) : r.v.ψ (r.L.z i) = 0 ^ k.rate i * r.w i := by
    refine ext_hall r.X.H (fun p => ?_)
    rw [map_mul,map_pow,map_zero]
    exact (congrFun (r.L.z_eq (r.v.pt p)) i).trans ((r.side p).coord i)
  obtain ⟨a,v,t,w⟩ := r.D.core.lift (AffineChart.algHom r.v) 0 r.w e r.unit
  exact ⟨AffineChart.hom a, Hom.ext (RingHom.ext v), t, w⟩

def σ := r.sigma_exists.choose

lemma σv : r.D.v.comp r.σ = r.v := r.sigma_exists.choose_spec.1
lemma σt : r.σ.ψ r.D.t = 0 := r.sigma_exists.choose_spec.2.1
lemma σw (i) : r.σ.ψ (r.D.w i) = r.w i := r.sigma_exists.choose_spec.2.2 i

abbrev edge := r.D.edge r.σ r.σt
abbrev proj := r.D.proj r.L.openPart

end Scene

variable [HodgeRealization]

/-- A coin with frames for this scene. -/
structure Tune (r : Scene E sng k) (c : IntegralCoordinates sng.toScore) where
  cut : c.toRateQuotient.Stencil
  good (p : r.X.Pt) : cut.Open (tone k.P.grade) (twin (k.res (r.ash p)))
  out : Matrix c.t (space B.toPointedDomain) r.X.A
  out_eq (p : r.X.Pt) : out.map p = cut.out (k.res (r.ash p))
  residue : Matrix c.t c.t r.X.A
  residue_eq (p : r.X.Pt) :
    residue.map p = cut.echo (k.res (r.ash p)) (k.res (r.ash p))
  ink : k.P.I → Matrix c.t c.t r.X.A
  ink_eq (p : r.X.Pt) (i) :
    (ink i).map p = cut.echo (k.res (r.ash p)) (k.ink (r.ash p) (p ∘ r.w) i)

end OAI.AlgebraicGeometry.ZilberPink.Jacobi
