module

public import OAI.NumberTheory.Langlands.AG.SpaceResidue
public import OAI.NumberTheory.Langlands.AG.Bund
public import Mathlib.RingTheory.Support
import OAI.NumberTheory.Langlands.AG.PointEq
import OAI.NumberTheory.Langlands.IsBCTensor
import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
import Mathlib.RingTheory.Spectrum.Prime.Module
import Mathlib.RingTheory.LocalRing.Module

/-! # Small support -/

@[expose] public section
open CategoryTheory
noncomputable section

namespace OAI.NumberTheory.Langlands.AG.QC

variable {k : Type} [CommRing k] {X Y : Space k} {A : CommAlgCat.{0} k} {M N : QC X}


open Space

/-- Locus of nonzero fibers (tested on field-valued points). For finite
modules this is ordinary support, but in general can be smaller. -/
def smallSupport (M : QC X) : Set X.Pt :=
  {t | ∃ (K : Type) (_ : Field K) (_ : Algebra k K)
    (x : X (CommAlgCat.of k K)), point x ⊥ = t ∧ Nontrivial (M.obj x)}

variable {K : Type} [Field K] [Algebra k K]

private lemma nontrivial_map {x : X (CommAlgCat.of k K)}
    [Nontrivial A] (φ : CommAlgCat.of k K ⟶ A) :
    Nontrivial (M.obj (X.map φ x)) ↔ Nontrivial (M.obj x) := by
  let : Algebra K A := φ.hom.toRingHom.toAlgebra
  let e := (IsBC.fromTensor (R := K) (S := A) (M.isBC φ (x := x) rfl)).toEquiv
  exact Iff.trans ⟨fun _ => e.nontrivial, fun _ => e.symm.nontrivial⟩ (by simp)

lemma smallSupport_field (M : QC X) (x : X (CommAlgCat.of k K)) :
    point x ⊥ ∈ M.smallSupport ↔ Nontrivial (M.obj x) := by
  refine ⟨?_, fun h => ⟨K, _, _, x, rfl, h⟩⟩
  rintro ⟨L, _, _, y, e, h⟩
  obtain ⟨_, _, _, φ, ψ, _, _, eq⟩ := (point_eq_iff_field ..).mp e
  exact (nontrivial_map ψ).mp (by rw [← eq]; exact (nontrivial_map φ).mpr h)

lemma smallSupport_point (M : QC X) (x : X A) (p : PrimeSpectrum A) :
    point x p ∈ M.smallSupport ↔ Nontrivial (M.obj (X.map (toResidue p) x)) := by
  rw [← point_toResidue]
  exact smallSupport_field ..

lemma smallSupport_pull (a : Y ⟶ X) (M : QC X) :
    ((pull a).obj M).smallSupport = ptMap a ⁻¹' M.smallSupport := by
  ext t
  induction t using Pt.inductionField with
  | point K x =>
    rw [Set.mem_preimage, ptMap_point, smallSupport_field, smallSupport_field]
    rfl

lemma smallSupport_iso (e : M ≅ N) :
    M.smallSupport = N.smallSupport := by
  ext t
  induction t using Pt.inductionField with
  | point K x =>
    rw [smallSupport_field, smallSupport_field]
    let g : M.obj x ≃ N.obj x :=
      ⟨e.hom.app x, e.inv.app x, inv_hom_app e x, hom_inv_app e x⟩
    exact ⟨fun _ => g.symm.nontrivial, fun _ => g.nontrivial⟩

end OAI.NumberTheory.Langlands.AG.QC

namespace OAI.NumberTheory.Langlands.AG.QC

variable {k : Type} [CommRing k] {X Y : Space k} {A : CommAlgCat.{0} k} {M N : QC X}

open Space

lemma IsFinite.smallSupport (h : M.IsFinite) (x : X A) :
    point x ⁻¹' M.smallSupport = Module.support A (M.obj x) := by
  have := h x
  ext p
  rw [Set.mem_preimage, smallSupport_point,
    Module.mem_support_iff_nontrivial_residueField_tensorProduct]
  let e := (IsBC.fromTensor (R := A) (S := residueAlg p)
    (M.isBC (toResidue p) (x := x) rfl)).toEquiv
  exact ⟨fun _ => e.nontrivial, fun _ => e.symm.nontrivial⟩

lemma IsFinite.subsingleton_iff (h : M.IsFinite) (x : X A) :
    Subsingleton (M.obj x) ↔ ∀ p, point x p ∉ M.smallSupport := by
  rw [← Module.support_eq_empty_iff (R := A), ← h.smallSupport,
    Set.eq_empty_iff_forall_notMem]
  rfl

lemma IsFinite.isClosed_smallSupport (h : M.IsFinite) :
    IsClosed M.smallSupport := by
  rw [pt_isClosed]
  intro A x
  have := h x
  rw [h.smallSupport]
  exact Module.isClosed_support ..

end OAI.NumberTheory.Langlands.AG.QC
