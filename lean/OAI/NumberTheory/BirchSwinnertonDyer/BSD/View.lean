module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.All
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.GeometryQP
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.ProductTopology
public import Mathlib.Analysis.Complex.Basic

/-!
# Two viewpoints for logarithmic sheaves

* Algebraic: all complex points with Zariski topology.
* Holomorphic: complex points over a fixed map, analytic topology.

`v : View R`, `v.site X` underlying topological space,
`v.K` ring of constants. Use `open scoped OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Analytic`.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory AlgebraicGeometry Filter Topology
open BSD.Common

namespace BSD.Plate

open scoped BSD.Common.Analytic

variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]
variable {X Y Z : QP R}


lemma _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Sch.All.continuous_mk {Z : Sch R} (r : R →+* ℂ) :
    Continuous (Sch.All.mk (X := Z) r) :=
  Sch.All.inducing_support.continuous_iff.mpr (Z.continuous_support r)

inductive View (R : Type) [CommRing R] where
| alg
| hol (r : R →+* ℂ)

namespace View

@[instance_reducible]
def site : View R → QP R → Type
  | .alg, X => X.space.All
  | .hol r, X => X.space.pt r

@[instance_reducible]
def K : View R → Type
  | .alg => R
  | .hol _ => ℂ

instance : (v : View R) → TopologicalSpace (v.site X)
  | .alg => (inferInstance : TopologicalSpace X.space.All)
  | .hol r => (inferInstance : TopologicalSpace (X.space.pt r))

instance : (v : View R) → CommRing v.K
  | .alg => (inferInstance : CommRing R)
  | .hol _ => (inferInstance : CommRing ℂ)

@[instance_reducible]
def atPt : (v : View R) → v.site X → X.space.All
  | .alg => fun x => x
  | .hol r => Sch.All.mk r

@[instance_reducible]
def map : (v : View R) → (X ⟶ Y) → C(v.site X, v.site Y)
  | .alg => fun f => (⟨_, f.hom.continuous_allApp⟩ : C(X.space.All, Y.space.All))
  | .hol r => fun f => (⟨_, f.hom.continuous_app r⟩ : C(X.space.pt r, Y.space.pt r))

/-- Realize scalars as functions (constant on fibers). -/
@[instance_reducible]
def val : (v : View R) → (X : QP R) → v.K →+* (X.space.All → ℂ)
  | .alg, _ => RingHom.pi (fun x => x.r)
  | .hol _, _ => RingHom.pi (fun _ => RingHom.id ℂ)

variable (v : View R)

lemma continuous_atPt : Continuous (v.atPt (X := X)) := by
  cases v
  · exact continuous_id (X := X.space.All)
  · exact Sch.All.continuous_mk _

lemma injective_atPt : Function.Injective (v.atPt (X := X)) := by
  cases v
  · exact Function.injective_id
  · exact Sch.All.injective_mk _

lemma map_id (X : QP R) : v.map (𝟙 X) = .id _ := by cases v <;> rfl

lemma map_comp (f : X ⟶ Y) (g : Y ⟶ Z) :
    v.map (f ≫ g) = (v.map g).comp (v.map f) := by cases v <;> rfl

lemma atPt_map (f : X ⟶ Y) (x : v.site X) :
    v.atPt (v.map f x) = f.hom.allApp (v.atPt x) := by cases v <;> rfl

lemma mem_range_map (f : X ⟶ Y) (y : v.site Y) :
    y ∈ Set.range (v.map f) ↔ v.atPt y ∈ Set.range f.hom.allApp := by
  cases v
  · exact Iff.rfl
  · rename_i r; exact (f.hom.mem_range_allApp ⟨r, y⟩).symm

lemma isOpenEmbedding_map (f : X ⟶ Y) [IsOpenImmersion f.hom.scheme.left] :
    IsOpenEmbedding (v.map f) := by
  cases v
  · exact f.hom.isOpenEmbedding_allApp
  · exact f.hom.isOpenEmbedding_app _

lemma isClosedEmbedding_map (f : X ⟶ Y) [IsClosedImmersion f.hom.scheme.left] :
    IsClosedEmbedding (v.map f) := by
  cases v
  · exact f.hom.isClosedEmbedding_allApp
  · exact f.hom.isClosedEmbedding_app _

lemma comp_val (f : X ⟶ Y) (s : v.K) :
    v.val Y s ∘ f.hom.allApp = v.val X s := by cases v <;> rfl

lemma val_fiber (s : v.K) {r : R →+* ℂ} (x y : X.space.pt r) :
    v.val X s ⟨r, x⟩ = v.val X s ⟨r, y⟩ := by cases v <;> rfl

lemma atPt_surjFiber (x : v.site X) (t : X.space.pt (v.atPt x).r) :
    ∃ y : v.site X, v.atPt y = ⟨_, t⟩ := by
  cases v
  · exact ⟨⟨_, t⟩, rfl⟩
  · exact ⟨t, rfl⟩

/-- Same-site germs of functions on the universal points. -/
@[instance_reducible]
def nh : (w : View R) → w.site X → Filter X.space.All
  | .alg => fun (x : X.space.All) => 𝓝 x
  | .hol r => fun (x : X.space.pt r) => Filter.map (Sch.All.mk r) (𝓝 x)

lemma nh_eq (x : v.site X) : v.nh x = Filter.map v.atPt (𝓝 x) := by
  cases v
  · exact (Filter.map_id (f := 𝓝 (x : X.space.All))).symm
  · rfl

lemma eventually_nh {x : v.site X} {P : X.space.All → Prop} :
    (∀ᶠ z in v.nh x, P z) ↔ ∀ᶠ y in 𝓝 x, P (v.atPt y) := by rw [nh_eq]; rfl

lemma center {x : v.site X} {P : X.space.All → Prop} (h : ∀ᶠ z in v.nh x, P z) :
    P (v.atPt x) := (v.eventually_nh.mp h).self_of_nhds

lemma persistent {x : v.site X} {P : X.space.All → Prop} (h : ∀ᶠ z in v.nh x, P z) :
    ∀ᶠ y in 𝓝 x, ∀ᶠ z in v.nh y, P z := by
  simp only [eventually_nh] at *
  exact h.eventually_nhds

lemma nh_le (x : v.site X) : v.nh x ≤ 𝓝 (v.atPt x) := by
  rw [nh_eq]
  exact v.continuous_atPt.tendsto x

lemma fiber_nh (x : v.site X) :
    Tendsto (Sch.All.mk _) (𝓝 (v.atPt x).pt) (v.nh x) := by
  cases v
  · exact (Sch.All.continuous_mk _).tendsto _
  · exact le_rfl

lemma comp_atPt (f : X ⟶ Y) : f.hom.allApp ∘ v.atPt = v.atPt ∘ v.map f :=
  funext fun x => (v.atPt_map f x).symm

lemma map_nh (f : X ⟶ Y) (x : v.site X) :
    Tendsto f.hom.allApp (v.nh x) (v.nh (v.map f x)) := by
  rw [Tendsto, nh_eq, nh_eq, Filter.map_map,
    comp_atPt, ← Filter.map_map]
  exact Filter.map_mono ((v.map f).continuous.tendsto x)

lemma map_nh_open (f : X ⟶ Y) [IsOpenImmersion f.hom.scheme.left] (x : v.site X) :
    Filter.map f.hom.allApp (v.nh x) = v.nh (v.map f x) := by
  rw [nh_eq, nh_eq, Filter.map_map,
    comp_atPt,
    ← Filter.map_map, (v.isOpenEmbedding_map f).map_nhds_eq]

end View

namespace QP

@[instance_reducible]
def bcAll (X : QP R) (a : R →+* S) :
    C((X.bc a).space.All, X.space.All) :=
  ⟨_, X.space.continuous_allProj a⟩

@[instance_reducible]
def fiberAll (X : QP R) (r : R →+* ℂ) :
    C(X.space.pt r, X.space.All) :=
  ⟨_, Sch.All.continuous_mk r⟩

end QP

end BSD.Plate

end OAI.NumberTheory.BirchSwinnertonDyer
