module

public import OAI.AlgebraicGeometry.ZilberPink.Jacobi.Routes.Exactness
public import OAI.AlgebraicGeometry.ZilberPink.Jacobi.Routes.Arrival
public import OAI.AlgebraicGeometry.ZilberPink.Jacobi.Spread.Component
import OAI.NumberTheory.Transcendence.Geo.An.Connectivity
import OAI.NumberTheory.Transcendence.Geo.Smooth.DimensionSmooth

/-!
# Geometric routes: density

Check the criterion for belonging to the closure of the topological
image, via a finite cover. Pass to a geometrically connected refinement,
whose points over the fixed embedding of its field are path connected.
Color detects arriving over that embedding.
-/

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Jacobi
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Curves.Paths Curves _root_.AlgebraicGeometry CategoryTheory
open Fieldlet Route

public abbrev Fieldlet.base (k : Fieldlet) : Sp k.E ⟶ Sp ℚ :=
  Sp.map (algebraMap ..)
public instance (k : Fieldlet) : Etale k.base := (fet _).2
public instance (k : Fieldlet) : IsFinite k.base := (fet _).1

namespace Model
variable {X : SchFT qbar} {k : Fieldlet} (M : Model X k)

public abbrev base : M.V.X ⟶ Sp ℚ := M.V.π ≫ k.base

variable [Smooth X.π] [PathConnectedSpace (X.pt pinTop)]

public lemma irr : IrreducibleSpace M.V.X := by
  have := (X.connected_complex_pt_iff pinTop).mp inferInstance
  have := X.π.isIntegral_of_smooth
  have : Surjective k.top := ⟨fun _ => ⟨Classical.ofNonempty,Subsingleton.elim ..⟩⟩
  have := MorphismProperty.of_isPullback (P := @Surjective) M.cart.pb.flip this
  exact M.cart.hom.surjective.irreducibleSpace M.cart.hom.continuous

attribute [local instance] irr

variable {x y : X.pt pinTop} (r : ComplexEtalePath (M.ar x) (M.ar y))
variable {Y : SchFT qbar} {l : Fieldlet} (N : Model Y l)

/-- Color detects remaining over the field. -/
lemma reaches (g : N.V.X ⟶ M.V.X) [Etale g] [IsFinite g]
    (z : Y.pt pinTop) (hz : g.pt (N.ar z) = M.ar x)
    (hr : color M.base r = 1) : arrival g r (N.ar z) hz ∈ Set.range N.ar := by
  have he : arrival l.base (color M.base r) (N.V.π.pt (N.ar z)) (Subsingleton.elim ..) =
      N.V.π.pt (arrival g r (N.ar z) hz) :=
    arrival_send g _ _ _ (Subsingleton.elim ..) _ _ _ _ _ _
  rw [hr, arrival_one, ar_over] at he
  exact N.mem_range_ar.mpr he.symm

public abbrev cpt (f : Y ⟶ X) : C(Y.pt pinTop, X.pt pinTop) :=
  ⟨_,f.continuous_pt _⟩

public lemma arrival_map (g : N.V.X ⟶ M.V.X) [Etale g] [IsFinite g]
    (f : Y ⟶ X) (comm : ∀ u, g.pt (N.ar u) = M.ar (f.pt u))
    {z w : Y.pt pinTop} (p : ProPath z w) :
    arrival g (cross M.ar (p.map (cpt f))) (N.ar z) (comm z) = N.ar w := by
  rw [cross_map, ← send_cross N.ar g _ comm]
  exact arrival_send_self ..

/-- Approximate at the level of this refinement. -/
lemma approx [PathConnectedSpace (Y.pt pinTop)] (g : N.V.X ⟶ M.V.X) [Etale g] [IsFinite g]
    (f : Y ⟶ X) (comm : ∀ u, g.pt (N.ar u) = M.ar (f.pt u))
    (z : Y.pt pinTop) (hz : g.pt (N.ar z) = M.ar x)
    (hr : color M.base r = 1) :
    ∃ p : ProPath x y, arrival g (cross M.ar p) (N.ar z) hz = arrival g r (N.ar z) hz := by
  obtain ⟨w,hw⟩ := M.reaches r N g z hz hr
  have ex := M.ar_injective ((comm z).symm.trans hz)
  have ey : f.pt w = y := M.ar_injective (by rw [← comm,hw,pt_arrival])
  subst x y
  let p : ProPath z w := .of (.mk (PathConnectedSpace.somePath ..))
  exact ⟨_,(M.arrival_map N g f comm p).trans hw⟩

public lemma onto_cross (hr : color M.base r = 1) : r ∈ Set.range (cross M.ar) := by
  apply (isCompact_range (continuous_cross _)).isClosed.closure_subset
  refine mem_closure_iff_nhds.mpr (fun S hS => ?_)
  obtain ⟨Z,g,_,_,z,hz,h⟩ := basis r hS
  obtain ⟨l,Y,N,i,f,w,_,_,_,rfl,comm⟩ := M.refine_component g hz
  have e := (Scheme.pt.pt_comp ..).trans hz
  obtain ⟨p,hp⟩ := M.approx r N (i ≫ g) f (fun u => (Scheme.pt.pt_comp ..).trans (comm u)) w e hr
  exact ⟨_,h _ (by
    rw [arrival_res _ _ _ rfl _ _ e, arrival_res _ _ _ rfl r _ e, hp]),p,rfl⟩

end Model

end OAI.AlgebraicGeometry.ZilberPink.Jacobi
