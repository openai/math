module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GeoBasic
public import Mathlib.Topology.ContinuousMap.Algebra

/-!
# Topology of points

Over any topological ring R we use the final topology from affine probes.
Equivalently we test with points over rings of continuous R-valued functions.
This formulation behaves especially well at the level of definitional equality
under base change.

Use `open scoped OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Analytic` for the topology instances. When a set
of scheme points is definitionally e.g. a product type, its topology as scheme
points need not be definitionally the product topology. Use explicit
homeomorphisms rather than changing the type.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

namespace BSD.Common

variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]
  [TopologicalSpace T] [IsTopologicalRing T] {X Y : Sch R} {f : R →+* T}

namespace Sch

/-- R-algebra structure map on a ring of continuous functions. -/
abbrev plotRing (f : R →+* T) (Z : Type) [TopologicalSpace Z] : R →+* C(Z, T) :=
  (algebraMap T C(Z, T)).comp f

variable {Z : Type} [TopologicalSpace Z]

/-- Evaluate a plot at a point. -/
@[instance_reducible]
def plotEval (X : Sch R) (f : R →+* T) (x : X.pt (plotRing f Z)) (z : Z) : X.pt f :=
  X.map (ContinuousMap.evalAlgHom T T z).toRingHom (by rfl) x

/-- Final topology for plots. Factoring here makes the strict base-change
compatibility of `pointTopology` cheaper definitionally: it suffices to compare
the plot data once. -/
@[instance_reducible]
def finalPlots (A : Type)
    (P : ∀ (Z : Type) [TopologicalSpace Z], (B : Type) × (B → Z → A)) :
    TopologicalSpace A where
  IsOpen U := ∀ (Z : Type) [TopologicalSpace Z] (x : (P Z).1),
    IsOpen ((P Z).2 x ⁻¹' U)
  isOpen_univ := fun _ _ _ => isOpen_univ
  isOpen_inter _ _ h k := fun _ _ x => (h _ x).inter (k _ x)
  isOpen_sUnion s h := fun _ _ x => by
    rw [Set.preimage_sUnion]
    exact isOpen_biUnion fun u hu => h u hu _ x

/-- The affine-probe topology on points. -/
@[instance_reducible]
def pointTopology (X : Sch R) (f : R →+* T) : TopologicalSpace (X.pt f) :=
  finalPlots _ fun Z _ => ⟨X.pt (plotRing f Z), X.plotEval f⟩

end Sch

@[instance_reducible]
def GS.pointTopology (G : GS R) (f : R →+* T) : TopologicalSpace (G.pt f) :=
  G.space.pointTopology f

namespace Analytic

attribute [scoped instance] Sch.pointTopology GS.pointTopology

end Analytic

open scoped Analytic

namespace Sch

variable {Z : Type} [TopologicalSpace Z]

theorem continuous_plotEval (x : X.pt (plotRing f Z)) :
    Continuous (X.plotEval f x) :=
  continuous_def.mpr fun _ h => h _ x

theorem continuous_iff_plotEval {B : Type*} [TopologicalSpace B] (p : X.pt f → B) :
    Continuous p ↔ ∀ {Z : Type} [TopologicalSpace Z] (x : X.pt (plotRing f Z)),
      Continuous (p ∘ X.plotEval f x) :=
  ⟨fun h {_} _ x => h.comp (continuous_plotEval x), fun h =>
    continuous_def.mpr fun _ ho _ _ x => ho.preimage (h x)⟩

def curveHom (i : Z → S →+* T) (h : ∀ s, Continuous fun z => i z s) : S →+* C(Z, T) where
  toFun s := ⟨fun z => i z s, h s⟩
  map_zero' := ContinuousMap.ext fun z => map_zero (i z)
  map_one' := ContinuousMap.ext fun z => map_one (i z)
  map_add' s t := ContinuousMap.ext fun z => map_add (i z) s t
  map_mul' s t := ContinuousMap.ext fun z => map_mul (i z) s t

/-- Continuous families via affine probes. -/
theorem continuous_family {g : R →+* S} (x : X.pt g) (i : Z → S →+* T)
    (hi : ∀ z, (i z).comp g = f) (h : ∀ s, Continuous fun z => i z s) :
    Continuous (fun z => X.map (i z) (hi z) x) := by
  have eq : (curveHom i h).comp g = plotRing f Z := by
    ext r z
    exact DFunLike.congr_fun (hi z) r
  apply (continuous_plotEval (X.map _ eq x)).congr
  intro z
  exact X.map_map _ eq _ _ _

theorem NatHom.continuous_app (u : X ⟶ Y) (f : R →+* T) : Continuous (u.app f) := by
  rw [continuous_iff_plotEval]
  intro Z _ x
  apply (continuous_plotEval (u.app _ x)).congr
  exact fun z => (u.naturality _ _ x).symm

theorem continuous_map (X : Sch R) [TopologicalSpace S] [IsTopologicalRing S]
    {g : R →+* S} (i : S →+* T) (hi : i.comp g = f) (h : Continuous i) :
    Continuous (X.map i hi) := by
  rw [continuous_iff_plotEval]
  intro Z _ x
  let j (z : Z) := (ContinuousMap.evalAlgHom S S z).toRingHom
  refine (continuous_family x (fun z => i.comp (j z)) (fun z => hi)
    (fun s => h.comp s.continuous)).congr (fun z => ?_)
  exact (X.map_map (j z) (g := g) rfl i hi x).symm

end Sch

namespace GS

variable {G H : GS R}

theorem NatHom.continuous_app (u : G ⟶ H) (f : R →+* T) : Continuous (u.app f) :=
  u.space.continuous_app f

theorem continuous_map (G : GS R) [TopologicalSpace S] [IsTopologicalRing S]
    {g : R →+* S} (i : S →+* T) (hi : i.comp g = f) (h : Continuous i) :
    Continuous (G.map i hi) :=
  G.space.continuous_map i hi h

end GS

end BSD.Common

end OAI.NumberTheory.BirchSwinnertonDyer
