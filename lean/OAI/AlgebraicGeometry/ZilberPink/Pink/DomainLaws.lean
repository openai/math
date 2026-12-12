module

public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.Topology.Covering.Basic
public import OAI.NumberTheory.Transcendence.Geo.Analytic.Chart
public import OAI.AlgebraicGeometry.ZilberPink.AG.Connectivity
public import OAI.AlgebraicGeometry.ZilberPink.Pink.DomainAction
public import OAI.AlgebraicGeometry.ZilberPink.Pink.GroupPlots


@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Pink

open OAI.NumberTheory.Transcendence Groups Matrix Analytic AG Set Filter Topology

attribute [local instance 100] LieRing.ofAssociativeRing

open scoped Plot PointedDomain

/-- Seats API. -/
class DomainLaws : Prop where
  -- Alignment.
  align_iff {G : QGrp} (g : G) (h h' : Hodge G) :
    Hodge.Align g h h' ↔ ∃ a, Tendsto (fun t : ℂˣ => (h' (t,1))⁻¹ * g * h (t,1))
      (comap Units.val (𝓝 0)) (𝓝 a)
  align_map {G H : QGrp} (f : G.Hom H) {g : G} {h h' : Hodge G} :
    Hodge.Align g h h' → Hodge.Align (f g) (h.map f) (h'.map f)
  align_inj {G H : QGrp} (f : G.Hom H) (hf : Function.Injective f) (g : G) (h h' : Hodge G) :
    Hodge.Align (f g) (h.map f) (h'.map f) ↔ Hodge.Align g h h'
  -- On domain.
  continuous_h (D : Datum) (s) : Continuous (fun x => D.h x s)
  h_inj (D : Datum) (x y : D.X) : (D.h x).F = (D.h y).F → D.h x = D.h y
  t2 (m : PointedDomain) : T2Space m.dom
  second (m : PointedDomain) : SecondCountableTopology m.dom
  manifold (m : PointedDomain) : CManifold m.dom
  flag_chart {m : PointedDomain} (x : m.dom) :
    ∃ u : m.dom → m.P, u x = 1 ∧ HolAt u x ∧
      ∀ᶠ y in 𝓝 x, Hodge.Align (u y) (m.h x) (m.h y)
  flag_open {m : PointedDomain} (x : m.dom) :
    ∃ a : m.P → m.dom, a 1 = x ∧ HolAt a 1 ∧
      ∀ᶠ g in 𝓝 1, Hodge.Align g (m.h x) (m.h (a g))
  -- Moves.
  continuous_act (m : PointedDomain) : ContinuousSMul m.moves m.dom
  hol_act (m : PointedDomain) (g : m.P) (x) : HolAt (m.act g) x
  moves_iff (m : PointedDomain) (g : m.D.plus) (x : m.dom) :
    g.val ∈ m.moves ↔ g • x.val ∈ connectedComponent m.p
  moves_conn (m : PointedDomain) (g : m.D.plus) :
    g ∈ connectedComponent 1 → g.val ∈ m.moves
  transitive (m : PointedDomain) (x y : m.dom) :
    ∃ g ∈ connectedComponent (1 : m.moves), g • x = y
  zdense (m : PointedDomain) : Groups.zClosure (Subtype.val '' connectedComponent (1 : m.moves)) = univ
  -- Morphisms.
  hom_mk {m n : PointedDomain} (f : m.P.Hom n.P) (x : m.dom) (y : n.dom)
      (hh : ∀ s, f (m.h x s) = n.h y s) (inj : Function.Injective n.D.h) :
    ∃ r : m.Hom n, r.φ = f ∧ r.onDom x = y
  hom_hol {m n : PointedDomain} (r : m.Hom n) (x) : HolAt r.onDom x
  hom_surj {m n : PointedDomain} (r : m.Hom n) :
    Function.Surjective r.φ → Function.Surjective r.onDom
  hom_section {m n : PointedDomain} (r : m.Hom n) (hr : Function.Surjective r.φ) (x : m.dom) :
    ∃ i : n.dom → m.dom, i (r.onDom x) = x ∧ HolAt i (r.onDom x) ∧
      ∀ᶠ y in 𝓝 (r.onDom x), r.onDom (i y) = y
  hom_act {m n : PointedDomain} (r : m.Hom n) {g} (hg : g ∈ m.moves) :
    r.φ g ∈ n.moves ∧ ∀ x, r.onDom (m.act g x) = n.act (r.φ g) (r.onDom x)
  hom_level {m n : PointedDomain} (r : m.Hom n) (K : m.Level) (L : n.Level)
      (h : ∀ k ∈ K.val, r.φ.af k ∈ L.val) :
    (∀ g ∈ m.Gamma K, r.φ g ∈ n.Gamma L) ∧
    ∀ s : System, ∃ f : m.Base s K → n.Base s L,
      Morph f ∧ ∀ x, f (m.proj s K x) = n.proj s L (r.onDom x)
  -- Quotients.
  arithmetic (m : PointedDomain) (K) : Arithmetic (m.Gamma K)
  proj_surj (m : PointedDomain) (s : System) (K) : Function.Surjective (m.proj s K)
  proj_fiber (m : PointedDomain) (s : System) (K) (x y) :
    m.proj s K x = m.proj s K y ↔ ∃ g ∈ m.Gamma K, m.act g x = y
  proj_hol (m : PointedDomain) (s : System) (K) (x) : HolAt (m.proj s K) x
  qp (m : PointedDomain) (s : System) (K) :
    _root_.AlgebraicGeometry.IsQuasiProjective (model (m.Base s K)).π
  zi (m : PointedDomain) (s : System) (K) : ZI (univ : Set (m.Base s K))
  cm_proj (m : PointedDomain) (s : System) (K) (x) :
    m.CM (m.proj s K x) ↔ (m.h x).Toric
  cm_dense (m : PointedDomain) (s : System) (K) :
    zcl {y : m.Base s K | m.CM y} = univ
  -- IntegralNeat level.
  smooth {m : PointedDomain} {K} (h : m.IntegralNeat K) (s : System) :
    _root_.AlgebraicGeometry.Smooth (model (m.Base s K)).π
  cover {m : PointedDomain} {K} (h : m.IntegralNeat K) (s : System) :
    IsCoveringMap (m.proj s K)
  inv {m : PointedDomain} {K} (h : m.IntegralNeat K) (s : System) (x) :
    ∃ i : m.Base s K → m.dom, HolAt i (m.proj s K x) ∧
      ∀ᶠ y in 𝓝 x, i (m.proj s K y) = y
  free {m : PointedDomain} {K} (h : m.IntegralNeat K) {g} (hg : g ∈ m.Gamma K) {x} :
    m.act g x = x → g = 1
