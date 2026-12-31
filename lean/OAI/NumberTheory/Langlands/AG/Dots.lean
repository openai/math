module

public import OAI.NumberTheory.Langlands.AG.Partition
public import OAI.NumberTheory.Langlands.AG.Branch.Defs
public import Mathlib.Topology.LocallyConstant.Basic
public import OAI.NumberTheory.Langlands.AG.SpaceBase
import OAI.NumberTheory.Langlands.AG.Finite
import OAI.NumberTheory.Langlands.AG.BranchBasic
import OAI.NumberTheory.Langlands.AG.UnramDiag
import Mathlib.RingTheory.Etale.Pi

/-!
# Finite discrete copy labels
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.AG

open Set _root_.CategoryTheory AG Space

variable (k : Type) [CommRing k] (α : Type)

/-- A discrete space of copy labels. -/
def dots : Space k :=
  Spec (OpenPartition.piAlg (fun _ : α => CommAlgCat.of k k))

namespace dots

variable {k α} [Finite α]
variable {A B : CommAlgCat.{0} k}

variable (k) in
def pin (i : α) : Spec (baseAlg k) ⟶ dots k α :=
  Spec.map (OpenPartition.eval _ i)

variable (k α) in
lemma partition : OpenPartition (pin k (α := α)) :=
  OpenPartition.specPi _

def which (p : (dots k α).Pt) : α := ((partition k α).cover p).choose

lemma mem_which (p : (dots k α).Pt) :
    p ∈ range (ptMap (pin k (which p))) := ((partition k α).cover p).choose_spec

lemma which_eq_iff {p : (dots k α).Pt} {i : α} :
    which p = i ↔ p ∈ range (ptMap (pin k i)) := by
  constructor
  · rintro rfl; exact mem_which p
  · rintro ⟨x,rfl⟩
    obtain ⟨_,e⟩ := mem_which (ptMap (pin k i) x)
    exact (partition ..).uniq e

def hue (x : dots k α A) (p : PrimeSpectrum A) : α := which (point x p)

lemma hue_map (x : dots k α A) (φ : A ⟶ B) (p) :
    hue ((dots k α).map φ x) p = hue x (primeMap φ p) := by simp [hue]

lemma lc_hue (x : dots k α A) : IsLocallyConstant (hue x) := by
  intro s
  apply isOpen_iff_mem_nhds.mpr
  intro p hp
  have hu := (((partition k α).openImm (hue x p)).isOpenMap.isOpen_range).preimage
    (continuous_point x)
  refine Filter.mem_of_superset (hu.mem_nhds (show p ∈ _ from mem_which _)) ?_
  intro q hq
  have : hue x q = hue x p := which_eq_iff.mpr hq
  change hue x q ∈ s
  exact this.symm ▸ show hue x p ∈ s from hp

variable (A) in
def spot (i : α) : dots k α A := (pin k i).app (fromBase A)

omit [Finite α] in
lemma spot_map (i : α) (φ : A ⟶ B) :
    (dots k α).map φ (spot A i) = spot B i := by
  erw [spot,← Hom.naturality,spot]
  exact congrArg _ (fromBase_unique _).symm

lemma hue_spot (i : α) (p : PrimeSpectrum A) : hue (spot A i) p = i :=
  which_eq_iff.mpr ⟨_,ptMap_point ..⟩

lemma spot_hue (hA : IsField A) (x : dots k α A) (p : PrimeSpectrum A) :
    spot A (hue x p) = x := by
  let : Field A := hA.toField
  have hm := mem_which (point x (IsLocalRing.closedPoint A))
  rw [Subsingleton.elim (IsLocalRing.closedPoint A) p] at hm
  obtain ⟨w,e⟩ := ((partition k α).openImm (hue x p)).exists_lift_localRing x
    (by rw [Subsingleton.elim (IsLocalRing.closedPoint A) p]; exact hm)
  exact (congrArg _ (fromBase_unique w)).trans e

variable (k α) in
lemma branch : Branch (dots k α).toPt := by
  let B := OpenPartition.piAlg (fun _ : α => baseAlg k)
  let f := fromBase B
  have un : FormallyUnramified (Spec.map f) := by
    apply locally_spec.mpr
    change (algebraMap k (α → k)).FormallyUnramified
    apply RingHom.formallyUnramified_algebraMap.mpr
    have : Algebra.FormallyEtale k (α → k) :=
      (Algebra.FormallyEtale.pi_iff _).mpr (fun _ => inferInstance)
    infer_instance
  have fin : FiniteMap (Spec.map f) := by
    apply (finiteMap_spec _).mpr
    change (algebraMap k (α → k)).Finite
    exact RingHom.finite_algebraMap.mpr inferInstance
  rw [show (dots k α).toPt = Spec.map f ≫ (ptIso k).inv from Subsingleton.elim ..]
  exact Branch.comp ⟨fin, un.unram_diag fin.finiteType.locallyFiniteType⟩ (Branch.of_isIso _)

end OAI.NumberTheory.Langlands.AG.dots
