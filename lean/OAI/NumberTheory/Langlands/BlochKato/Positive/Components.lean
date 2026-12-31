module

public import OAI.NumberTheory.Langlands.PositiveDeterminant
public import Mathlib.Topology.NoetherianSpace

/-!
# The determinant nonvanishing conclusion, per component

Classical Zariski topology of points, using Mathlib's components.
-/

set_option autoImplicit false

@[expose] public section

namespace OAI.NumberTheory.Langlands.BlochKato.Positive

open LAG Set TopologicalSpace

variable (k : Type) [Field k] (X : Type) [Coord k X]

/-- Zariski topology from polynomial coordinates. -/
@[instance_reducible]
def zar : TopologicalSpace X where
  IsOpen s := ZClosed k sᶜ
  isOpen_univ := by simpa using (zClosed_empty (k := k) (X := X))
  isOpen_inter _ _ a b := by rw [compl_inter]; exact a.union b
  isOpen_sUnion _ h := by
    simp only [sUnion_eq_biUnion, compl_iUnion]
    exact zClosed_iInter fun s => zClosed_iInter fun hs => h s hs

variable {X}

lemma isClosed_zar (s : Set X) : @IsClosed _ (zar k X) s ↔ ZClosed k s := by
  let := zar k X
  rw [← isOpen_compl_iff]
  change ZClosed k sᶜᶜ ↔ _
  rw [compl_compl]

lemma zar_noetherian [LAG.Affine k X] : @NoetherianSpace X (zar k X) := by
  let := zar k X
  have := isNoetherianRing_coord k X
  exact (wellFounded_gt.onFun (f := fun s : Opens X => vanIdeal k (s : Set X)ᶜ)).mono
    (fun s t h => vanIdeal_lt s.isOpen ((OrderIso.compl (Set X)).lt_iff_lt.mpr h))

/-- The nonzero locus is open and dense in each component, both conventions. -/
def Each (f : X → k) : Prop :=
  letI := zar k X
  let U := {x | f x ≠ 0}
  IsOpen U ∧
    (∀ Z ∈ irreducibleComponents X, Z ⊆ closure (Z ∩ U)) ∧
    ∀ x, connectedComponent x ⊆ closure (connectedComponent x ∩ U)

lemma each [LAG.Affine k X] (f : X → k) (r : Regular k f)
    (d : ZDense k {x | f x ≠ 0}) : Each k f := by
  let := zar k X
  have := zar_noetherian k (X := X)
  let U := {x | f x ≠ 0}
  have hu : IsOpen U :=
    ((isClosed_zar k _).mpr (zClosed_eq r (regular_const (y := 0)))).isOpen_compl
  have hd : Dense U :=
    fun x => zClosure_minimal subset_closure ((isClosed_zar k _).mp isClosed_closure)
      (d.mem_zClosure x)

  have ir (Z) (hZ : Z ∈ irreducibleComponents X) : Z ⊆ closure (Z ∩ U) := by
    apply subset_closure_inter_of_isPreirreducible_of_isOpen hZ.1.2 hu
    obtain ⟨o,ho,ne,le⟩ := NoetherianSpace.exists_isOpen_nonempty_subset_irreducibleComponent Z hZ
    obtain ⟨x,hx,a⟩ := hd.inter_open_nonempty o ho ne
    exact ⟨x,le hx,a⟩
  refine ⟨hu,ir,fun x y hy => ?_⟩
  rw [connectedComponent_eq hy]
  have h := irreducibleComponent_mem_irreducibleComponents y
  have t := h.1.isConnected.isPreconnected.subset_connectedComponent mem_irreducibleComponent
  exact closure_mono (inter_subset_inter_left U t) (ir _ h mem_irreducibleComponent)

variable {k} {G : Type} [Group G]

/-- Apply to `pos_determinant` to read “each component” explicitly. -/
theorem Determinant.components {V : FRep k G} (h : Determinant (tautological V)) :
    Each k (Δ (tautological V) (radical (tautological V)) inferInstance) :=
  each _ _ h.regular h.dense

end OAI.NumberTheory.Langlands.BlochKato.Positive
