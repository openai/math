module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Monodromy
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.KStep
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Concrete

/-!
# Fiber values on a carousel (interface)

On an affine path base we can sample scalar values simultaneously at
all geometric points upstairs, with transport rules and a trace in the
base. This is used for descent arguments in the nearby variant.
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory

set_option autoImplicit false
open CategoryTheory Site

/-- Residue value field at a probe. -/
abbrev Site.Pt.geo {X} (p : etale.Pt X) : GeoFld := p.probe

abbrev Site.Pt.baseValue {R : Type} [CommRing R] (p : etale.Pt (spec R)) : R →+* p.geo :=
  (p.x.app (𝟙 _)).hom.toRingHom

abbrev Site.Pt.Step.geoMap {X} {p q : etale.Pt X} (s : Pt.Step p q) :
    p.geo →+* q.geo :=
  (s.σ.app (𝟙 _)).hom.toRingHom

/-- A system of rings of values. -/
structure Values {R : Type} [CommRing R] (p : etale.Pt (spec R)) where
  vals {I : Type 1} [Finite I] (C : Carousel p I) :
    Subring (∀ q, Journey p q → I → q.geo)
  base {I} [Finite I] (C : Carousel p I) (r : R) :
    (fun q _ _ => q.baseValue r) ∈ vals C
  inv {I} [Finite I] (C : Carousel p I) {f} (hf : f ∈ vals C)
    {q} (γ : Journey p q) (a : Loop p) (i) :
    f q (a.trans γ) i = f q γ (C.act a i)
  step {I} [Finite I] (C : Carousel p I) {f} (hf : f ∈ vals C)
    {q r} (γ : Journey p q) (s : Pt.Step q r) (i) :
    f r (γ.trans s.journey) i = s.geoMap (f q γ i)
  separates {I} [Finite I] (C : Carousel p I) {q} (γ : Journey p q) {i j} (h : i ≠ j) :
    ∃ f ∈ vals C, f q γ i ≠ f q γ j
  pre {I J} [Finite I] [Finite J] (C : Carousel p I) (D : Carousel p J) (g : I → J)
    (comm : ∀ a i, g (C.act a i) = D.act a (g i)) {f} (hf : f ∈ vals D) :
    (fun q γ i => f q γ (g i)) ∈ vals C
  trace {I} [Fintype I] (C : Carousel p I) {f} (hf : f ∈ vals C) :
    ∃ r : R, ∀ q γ, ∑ i, f q γ i = q.baseValue r

/-- A system exists on each affine path base. -/
class ValuesAPI : Prop where
  exists_sys {R : Type} [CommRing R] (h : etale.PathBase (spec R)) (p) :
    Nonempty (Values (R := R) p)

end OAI.AlgebraicGeometry.Langlands.EtaleTheory
