module

public import OAI.NumberTheory.Transcendence.Geo.Analytic.Models
public import OAI.NumberTheory.Transcendence.Groups.Affine.Regular

/-!
# Compatibility class relating Plots to Preaffine structures.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Pink

open OAI.NumberTheory.Transcendence Groups Matrix Analytic

namespace Plot

variable {T : Type} [TopologicalSpace T] [Plots T] {X Y : Type}

/-- All coordinates regular (`RegAt`) upon precomposition. -/
def regularFns (k : Reg) (p : T → X) (t : T) : Subalgebra ℂ (X → ℂ) where
  carrier := {f | RegAt k (f ∘ p) t}
  add_mem' := RegAt.add
  mul_mem' := RegAt.mul
  algebraMap_mem' _ := regAt_const

lemma pull_regularFns (k : Reg) (p : T → X) (t : T) (f : X → Y) :
    (regularFns k p t).comap (functionPull f) = regularFns k (f ∘ p) t := rfl

/-- Plots determined by preaffine coordinates. -/
class ViaCoords (X : Type) [Preaffine X] [TopologicalSpace X] [Plots X] : Prop where
  test {k : Reg} {T : Type} [TopologicalSpace T] [Plots T] (p : T → X) (t : T) :
    RegAt k p t ↔ coords X ≤ regularFns k p t

variable [Preaffine X] [TopologicalSpace X] [Plots X]
  [Preaffine Y] [TopologicalSpace Y] [Plots Y]
  {k : Reg}

/-- Regular maps are holomorphic. -/
lemma regAt [ViaCoords X] [ViaCoords Y] {f : X → Y} (hf : Regular f) (x : X) :
    RegAt k f x := by
  rw [ViaCoords.test]
  intro h hh
  exact ((ViaCoords.test _ _).mp regAt_id) (hf hh)

lemma regAt_iff [ViaCoords X] [ViaCoords Y] {f : X → Y} (hf : ZInducing f)
    (p : T → X) (t : T) :
    RegAt k (f ∘ p) t ↔ RegAt k p t := by
  rw [ViaCoords.test, ViaCoords.test, show coords X = _ from hf,
    Subalgebra.map_le, pull_regularFns]

lemma via [ViaCoords Y] {f : X → Y} (hf : ZInducing f)
    (he : ∀ {k : Reg} {T : Type} [TopologicalSpace T] [Plots T] (p : T → X) (t),
      RegAt k p t ↔ RegAt k (f ∘ p) t) : ViaCoords X where
  test p t := by
    rw [he, ViaCoords.test, show coords X = _ from hf, Subalgebra.map_le, pull_regularFns]

instance [ViaCoords X] {p : X → Prop} : ViaCoords (Subtype p) :=
  via zInducing_subtype_val (fun _ _ => regAt_subtype)

instance : ViaCoords ℂ where
  test p t := by
    change _ ↔ Algebra.adjoin ℂ ({id} : Set (ℂ → ℂ)) ≤ _
    rw [Algebra.adjoin_le_iff, Set.singleton_subset_iff]
    rfl

instance [ViaCoords X] [ViaCoords Y] : ViaCoords (X × Y) where
  test p t := by
    rw [regAt_prod, ViaCoords.test, ViaCoords.test]
    change _ ↔ (coords X).map (functionPull Prod.fst) ⊔ (coords Y).map (functionPull Prod.snd) ≤ _
    rw [sup_le_iff, Subalgebra.map_le, Subalgebra.map_le]
    rfl

instance {I : Type} [Finite I] {P : I → Type} [∀ i, Preaffine (P i)]
    [∀ i, TopologicalSpace (P i)] [∀ i, Plots (P i)] [∀ i, ViaCoords (P i)] :
    ViaCoords (∀ i, P i) where
  test p t := by
    rw [regAt_pi]
    simp_rw [ViaCoords.test]
    change _ ↔ (⨆ i, (coords (P i)).map (functionPull (fun x : (∀ j, P j) => x i))) ≤ _
    rw [iSup_le_iff]
    simp_rw [Subalgebra.map_le]
    rfl
