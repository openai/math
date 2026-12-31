module

public import Mathlib.Topology.Algebra.PontryaginDual

/-!
# Pontryagin duality API
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

open Topology Function

namespace OAI.Analysis.Langlands

open ContinuousMonoidHom

section
variable {G : Type*} [Monoid G] [TopologicalSpace G]

variable [LocallyCompactSpace G]

lemma continuous_eval_pd :
    Continuous (fun x : PontryaginDual G × G ↦ x.1 x.2) :=
  continuous_eval (F := G →ₜ* Circle)

/-- Evaluation into Pontryagin bidual. -/
def bidual (G : Type*) [Monoid G] [TopologicalSpace G] [LocallyCompactSpace G] :
    G →ₜ* PontryaginDual (PontryaginDual G) where
  toFun x :=
    { toFun := fun χ ↦ χ x
      map_one' := rfl
      map_mul' := fun _ _ ↦ rfl
      continuous_toFun := continuous_eval_pd.comp (continuous_id.prodMk continuous_const) }
  map_one' := PontryaginDual.ext fun χ ↦ _root_.map_one χ
  map_mul' x y := PontryaginDual.ext fun χ ↦ _root_.map_mul χ x y
  continuous_toFun := continuous_of_continuous_uncurry _
    (continuous_eval_pd.comp continuous_swap)

@[simp] lemma bidual_apply (x : G) (χ : PontryaginDual G) :
    bidual G x χ = χ x := rfl

end

universe u v

/-- Statements of Pontryagin duality and the map dualities.
Use explicit hypothesis `(pd : PontryaginAPI.{0,0})` (for groups in `Type`). -/
structure PontryaginAPI : Prop where
  bidual_homeo (G : Type u) [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] :
    IsHomeomorph (bidual G)
  dense_iff {G : Type u} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G]
    {H : Type v} [CommGroup H] [TopologicalSpace H] [IsTopologicalGroup H]
    [T2Space H] [LocallyCompactSpace H] (f : G →ₜ* H) :
    DenseRange (PontryaginDual.map f) ↔ Injective f
  surjective {G : Type u} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G]
    {H : Type v} [CommGroup H] [TopologicalSpace H] [IsTopologicalGroup H]
    [T2Space H] [LocallyCompactSpace H] (f : G →ₜ* H)
    (hf : IsClosedEmbedding f) : Surjective (PontryaginDual.map f)
  open_iff {G : Type u} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G]
    {H : Type v} [CommGroup H] [TopologicalSpace H] [IsTopologicalGroup H]
    [T2Space H] [LocallyCompactSpace H] (f : G →ₜ* H) :
    IsOpenMap (PontryaginDual.map f) ↔ IsProperMap f
  injective_iff {G : Type u} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G]
    {H : Type v} [CommGroup H] [TopologicalSpace H] [IsTopologicalGroup H]
    [T2Space H] [LocallyCompactSpace H] (f : G →ₜ* H) :
    Injective (PontryaginDual.map f) ↔ DenseRange f
  closedEmbedding_iff {G : Type u} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G]
    {H : Type v} [CommGroup H] [TopologicalSpace H] [IsTopologicalGroup H]
    [T2Space H] [LocallyCompactSpace H] (f : G →ₜ* H) :
    IsClosedEmbedding (PontryaginDual.map f) ↔ IsOpenMap f ∧ Surjective f
  proper_iff {G : Type u} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G]
    {H : Type v} [CommGroup H] [TopologicalSpace H] [IsTopologicalGroup H]
    [T2Space H] [LocallyCompactSpace H] (f : G →ₜ* H) :
    IsProperMap (PontryaginDual.map f) ↔ IsOpenMap f

end OAI.Analysis.Langlands
