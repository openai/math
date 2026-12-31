module

public import OAI.NumberTheory.Langlands.AG.API
public import OAI.NumberTheory.Langlands.AG.DimensionRelative
public import OAI.NumberTheory.Langlands.CategoryTheory.IsPullback.PointPullback
public import Mathlib.Topology.NoetherianSpace
public import Mathlib.Topology.Sober

/-! # Dimension of charted spaces: interface -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.AG
open Space _root_.CategoryTheory TopologicalSpace

def Hits {k : Type} [Field k] {X Y : Space k} (f : X ⟶ Y) (n : ℤ) : Prop :=
  ∀ ⦃y⦄, HasDim y n → y ∈ Set.range (ptMap f)

class ChartDimAPI (k : Type) [Field k] : Prop extends ChartedAPI k where
  Charted_noetherian {X : Space k} (hx : Charted X) : NoetherianSpace X.Pt
  Charted_t0 {X : Space k} (hx : Charted X) : T0Space X.Pt
  Charted_quasiSober {X : Space k} (hx : Charted X) : QuasiSober X.Pt
  Charted_exists_dimLE {X : Space k} (hx : Charted X) : ∃ n, DimLE X n
  Charted_finite_hasDim {X : Space k} (hx : Charted X) {n} (hd : DimLE X n) :
    Set.Finite {x : X.Pt | HasDim x n}
  Charted_dimCl_map_le {X Y : Space k} (hx : Charted X) (hy : Charted Y)
    (f : X ⟶ Y) (x : X.Pt) : dimCl (ptMap f x) ≤ dimCl x
  Charted_dimCl_etale {X Y : Space k} (hx : Charted X) (hy : Charted Y)
    {f : X ⟶ Y} (hf : Etale f) (x : X.Pt) : dimCl (ptMap f x) = dimCl x
  Charted_dimCl_immersion {X Y : Space k} (hx : Charted X) (hy : Charted Y)
    {f : X ⟶ Y} (hf : Immersion f) (x : X.Pt) : dimCl (ptMap f x) = dimCl x
  Charted_min_etale {X Y : Space k} (hx : Charted X) (hy : Charted Y)
    {f : X ⟶ Y} (hf : Etale f) (x : X.Pt) : IsMin (ptMap f x) ↔ IsMin x
  Charted_dimLE_etale {X Y : Space k} (hx : Charted X) (hy : Charted Y)
    {f : X ⟶ Y} (hf : Etale f) {n} (hd : DimLE Y n) : DimLE X n
  Charted_dimLE_immersion {X Y : Space k} (hx : Charted X) (hy : Charted Y)
    {f : X ⟶ Y} (hf : Immersion f) {n} (hd : DimLE Y n) : DimLE X n
  Charted_dimLE_dense {X Y : Space k} (hx : Charted X) (hy : Charted Y)
    {f : X ⟶ Y} (hf : DenseRange (ptMap f)) {n} (hd : DimLE X n) : DimLE Y n
  Charted_lift_hasDim {X Y : Space k} (hx : Charted X) (hy : Charted Y) (f : X ⟶ Y)
    {n} (hd : DimLE X n) (x : X.Pt) : HasDim (ptMap f x) n → HasDim x n
  Charted_hits_dense {X Y : Space k} (hx : Charted X) (hy : Charted Y)
    {f : X ⟶ Y} (hf : DenseRange (ptMap f)) {n} (hd : DimLE Y n) : Hits f n
  closed_immersion {X Y : Space k} {i : X ⟶ Y} (hi : ClosedImm i) : Immersion i
  injective_pt {X Y : Space k} {i : X ⟶ Y} (hi : Immersion i) : Function.Injective (ptMap i)
  mono {X Y : Space k} {i : X ⟶ Y} (hi : Immersion i) : Mono i

alias Charted.noetherian := ChartDimAPI.Charted_noetherian
alias Charted.t0 := ChartDimAPI.Charted_t0
alias Charted.quasiSober := ChartDimAPI.Charted_quasiSober
alias Charted.exists_dimLE := ChartDimAPI.Charted_exists_dimLE
alias Charted.finite_hasDim := ChartDimAPI.Charted_finite_hasDim
alias Charted.dimCl_map_le := ChartDimAPI.Charted_dimCl_map_le
alias Charted.dimCl_etale := ChartDimAPI.Charted_dimCl_etale
alias Charted.dimCl_immersion := ChartDimAPI.Charted_dimCl_immersion
alias Charted.min_etale := ChartDimAPI.Charted_min_etale
alias Charted.dimLE_etale := ChartDimAPI.Charted_dimLE_etale
alias Charted.dimLE_immersion := ChartDimAPI.Charted_dimLE_immersion
alias Charted.dimLE_dense := ChartDimAPI.Charted_dimLE_dense
alias Charted.lift_hasDim := ChartDimAPI.Charted_lift_hasDim
alias Charted.hits_dense := ChartDimAPI.Charted_hits_dense

variable {k : Type} [Field k] {X Y Z T : Space k} {n : ℤ}

lemma Hits.of_surjective {f : X ⟶ Y} (h : Function.Surjective (ptMap f)) : Hits f n :=
  fun y _ => h y

variable [ChartDimAPI k]

lemma Charted.hasDim_etale (hx : Charted X) (hy : Charted Y)
    {f : X ⟶ Y} (hf : Etale f) (x : X.Pt) : HasDim (ptMap f x) n ↔ HasDim x n := by
  unfold HasDim; rw [hx.dimCl_etale hy hf]

lemma Charted.hasDim_immersion (hx : Charted X) (hy : Charted Y)
    {f : X ⟶ Y} (hf : Immersion f) (x : X.Pt) : HasDim (ptMap f x) n ↔ HasDim x n := by
  unfold HasDim; rw [hx.dimCl_immersion hy hf]

lemma PQPChart.charted {u : Y ⟶ X} (hu : PQPChart u) : Charted Y :=
  hu.domain.charted

lemma PQPChart.dimLE {u : Y ⟶ X} (hu : PQPChart u) (hx : Charted X) (hd : DimLE X n) :
    DimLE Y n :=
  hu.charted.dimLE_etale hx hu.etale hd

lemma PQPChart.hasDim {u : Y ⟶ X} (hu : PQPChart u) (hx : Charted X) (y : Y.Pt) :
    HasDim (ptMap u y) n ↔ HasDim y n :=
  hu.charted.hasDim_etale hx hu.etale y

end OAI.NumberTheory.Langlands.AG
