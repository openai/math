module

public import OAI.AlgebraicTopology.AugmentedComplex.EulerCharacteristic
public import OAI.AlgebraicTopology.AugmentedSingular.PuncturedEuclidean

/-! Open-cover formulas for Euler characteristic, derived from the exact sequence of chains. -/

namespace OAI

@[expose] public section

/-!
# Euler bookkeeping for open covers
-/
set_option autoImplicit false
noncomputable section
namespace AlgebraicTopology.AugmentedSingular
open Function Metric Set Filter Topology TopologicalSpace ContinuousMap AugmentedComplex AugmentedComplex.Subcomplex Suspension LinearMap
open scoped unitInterval
universe u v w w'
variable {k : Type u} [Field k]
variable {X : Type v} {Y : Type w} {Z : Type w'} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
variable {A B : Set X} {e a b c d : ℤ}
-- value `e=1-tally` (usual finite Euler convention, whether empty or nonempty). No Euler claims
-- for spaces with unbounded homology. The valuation used to calculate Betti numbers is the one
-- of *this* very real singular chain complex.
def HasEulerCharacteristic (k : Type u) [Field k] (X : Type v) [TopologicalSpace X] (e : ℤ) :=
    (chain k X).HasEulerCharacteristic (1-e)
namespace HasEulerCharacteristic
lemma homotopyEquiv (f : X≃ₕ Y) (p : HasEulerCharacteristic k X e) :
    HasEulerCharacteristic k Y e :=
    (AugmentedComplex.HasEulerCharacteristic.iff_quasiIso (quasiIso_homotopyEquiv f)).mp p
lemma homeomorph (f : X ≃ₜ Y) (p : HasEulerCharacteristic k X e) :
    HasEulerCharacteristic k Y e := homotopyEquiv f.toHomotopyEquiv p
lemma on_chart : AugmentedComplex.HasEulerCharacteristic (supportedComplex k A).complex
    (1-e) ↔ HasEulerCharacteristic k A e :=
    (AugmentedComplex.HasEulerCharacteristic.iff_quasiIso (subspaceInclusion_iso _)).symm
lemma empty [IsEmpty X] : HasEulerCharacteristic k X 0 := by
 let A := chain k X; have h : RankOneAt A 0 := Suspension.empty
 have f (n) : FiniteDimensional k (A.H n) := by
   cases n with
   | zero => exact Module.Finite.equiv (Nonempty.some h.rank_one).symm
   | succ n => let _ := vanishes_iff.mp (h.vanishes_elsewhere (n+1) (by omega)); infer_instance
 have p := HasEulerCharacteristic.of_vanishing_above (n := 0) (fun i x => h.vanishes_elsewhere i (by omega)) f
 change A.HasEulerCharacteristic (1-0)
 exact (show A.partialEulerSum 0 = 1-(0 : ℤ) by rw [partialEulerSum, (Nonempty.some h.rank_one).finrank_eq]; simp) ▸ p
lemma contractible [ContractibleSpace X] :
    HasEulerCharacteristic k X 1 := by unfold HasEulerCharacteristic; rw [sub_self]; exact HasEulerCharacteristic.of_acyclic (fun _ => Suspension.contractible_vanishes)
lemma cell_cover (a : IsOpen A) (b : IsOpen B) (h : univ ⊆ A ∪ B) :
    (cellUnion k A B).inclusion.QuasiIso :=
 quasiIso_of_interior_cover (A := A) (B := B) (by rw [a.interior_eq, b.interior_eq]; exact h)
lemma intersection_record (p : HasEulerCharacteristic k ↥(A ∩ B) e) :
    AugmentedComplex.HasEulerCharacteristic
    ((supportedComplex k A).inter (supportedComplex k B)).complex
    (1-e) := by rw [← meet]; exact on_chart.mpr p

variable (p : Set.univ ⊆ interior A ∪ interior B)
include p
lemma open_cover (x : HasEulerCharacteristic k A a) (y : HasEulerCharacteristic k B b)
    (i : HasEulerCharacteristic k ↥(A ∩ B) c) : HasEulerCharacteristic k X (a+b-c) := by
  have e := HasEulerCharacteristic.right_of_shortExact (unionSeq ..) (intersection_record i) (HasEulerCharacteristic.directSum (on_chart.mpr x) (on_chart.mpr y))
  unfold HasEulerCharacteristic; rw [show 1-(a+b-c) = 1-a+(1-b)-(1-c) by ring]; exact (AugmentedComplex.HasEulerCharacteristic.iff_quasiIso (quasiIso_of_interior_cover p)).mp e
lemma left_of_cover (y : HasEulerCharacteristic k B b) (i : HasEulerCharacteristic k ↥(A ∩ B) c)
    (x : HasEulerCharacteristic k X e) : HasEulerCharacteristic k A (e+c-b) := by
  have p' := HasEulerCharacteristic.middle_of_shortExact (unionSeq ..) (intersection_record i) ((AugmentedComplex.HasEulerCharacteristic.iff_quasiIso (quasiIso_of_interior_cover p)).mpr (show AugmentedComplex.HasEulerCharacteristic (chain k X) (1-e) from x))
  apply on_chart.mp; rw [show 1-(e+c-b) = 1-c+(1-e)-(1-b) by ring]; exact HasEulerCharacteristic.left_of_directSum p' (on_chart.mpr y)
lemma intersection_of_cover (x : HasEulerCharacteristic k A a)
    (y : HasEulerCharacteristic k B b) (z : HasEulerCharacteristic k X e) :
    HasEulerCharacteristic k ↥(A ∩ B) (a+b-e) := by
  apply on_chart.mp; rw [meet, show 1-(a+b-e) = 1-a+(1-b)-(1-e) by ring]; exact HasEulerCharacteristic.left_of_shortExact (unionSeq ..) (HasEulerCharacteristic.directSum (on_chart.mpr x) (on_chart.mpr y)) ((AugmentedComplex.HasEulerCharacteristic.iff_quasiIso (quasiIso_of_interior_cover p)).mpr z)
end HasEulerCharacteristic
end AlgebraicTopology.AugmentedSingular

end

end

end OAI
