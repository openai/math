module
public import OAI.NumberTheory.Langlands.AG.QC.SmallSupport
public import OAI.NumberTheory.Langlands.AG.QC.Surjective
import OAI.NumberTheory.Langlands.AG.QC.IsIsoOf
import OAI.NumberTheory.Langlands.AG.PointEq
import OAI.NumberTheory.Langlands.AG.QC.Abelian
import OAI.NumberTheory.Langlands.IsBCTensor
import Mathlib.RingTheory.Flat.LocallyFree

/-! # Rank and open loci -/


public section
open CategoryTheory
noncomputable section

namespace OAI.NumberTheory.Langlands.AG.QC

variable {k : Type} [CommRing k] {X Y : Space k} {A : CommAlgCat.{0} k} {M N : QC X}


open Space

variable {K : Type} [Field K] [Algebra k K]

private lemma finrank_map (M : QC X) (x : X (CommAlgCat.of k K))
    {L : Type} [Field L] [Algebra k L] (φ : CommAlgCat.of k K ⟶ CommAlgCat.of k L) :
    Module.finrank L (M.obj (X.map φ x)) = Module.finrank K (M.obj x) := by
  let : Algebra K L := φ.hom.toRingHom.toAlgebra
  exact ((IsBC.fromTensor (R := K) (S := L)
    (M.isBC φ (x := x) rfl)).finrank_eq).symm.trans Module.finrank_baseChange

private lemma exists_rank (M : QC X) (t : X.Pt) :
    ∃ n, ∀ (L : Type) [Field L] [Algebra k L] (x : X (CommAlgCat.of k L)),
      point x ⊥ = t → n = Module.finrank L (M.obj x) := by
  induction t using Pt.inductionField with
  | point K y =>
    refine ⟨Module.finrank K (M.obj y), ?_⟩
    intro L _ _ x e
    obtain ⟨_, _, _, φ, ψ, -, -, h⟩ := (point_eq_iff_field ..).mp e
    rw [← finrank_map M y ψ, ← finrank_map M x φ, h]

/-- Dimension of the fiber at a point, via field-valued points (junk if infinite). -/
def fiberRank (M : QC X) (t : X.Pt) : ℕ := (exists_rank M t).choose

lemma fiberRank_field (M : QC X) (x : X (CommAlgCat.of k K)) :
    M.fiberRank (point x ⊥) = Module.finrank K (M.obj x) :=
  (exists_rank M _).choose_spec K x rfl

lemma fiberRank_pull (a : Y ⟶ X) (M : QC X) (t : Y.Pt) :
    ((pull a).obj M).fiberRank t = M.fiberRank (ptMap a t) := by
  induction t using Pt.inductionField with
  | point K x => rw [ptMap_point, fiberRank_field, fiberRank_field]; rfl

lemma fiberRank_iso (e : M ≅ N) (t : X.Pt) :
    M.fiberRank t = N.fiberRank t := by
  induction t using Pt.inductionField with
  | point K x =>
    rw [fiberRank_field, fiberRank_field]
    exact (appEquiv e x).finrank_eq

lemma IsBundle.fiberRank (h : M.IsBundle) (x : X A) (p : PrimeSpectrum A) :
    M.fiberRank (point x p) = Module.rankAtStalk (M.obj x) p := by
  obtain ⟨_, _⟩ := h x
  rw [Module.rankAtStalk_eq, ← point_toResidue]
  exact (fiberRank_field ..).trans ((IsBC.fromTensor (R := A) (S := residueAlg p)
    (M.isBC (toResidue p) (x := x) rfl)).finrank_eq).symm

lemma IsBundle.isFinite (h : M.IsBundle) : M.IsFinite :=
  fun _ x => (h x).finite

lemma IsBundle.isFP (h : M.IsBundle) : M.IsFP := by
  intro A x
  obtain ⟨_, _⟩ := h x
  exact Module.finitePresentation_of_projective ..

lemma IsFP.isFinite (h : M.IsFP) : M.IsFinite := by
  intro A x; have := h x; infer_instance

lemma IsBundle.locally_constant (h : M.IsBundle) : IsLocallyConstant M.fiberRank := by
  intro s
  rw [pt_isOpen]
  intro A x
  have := h.isFP x
  have := (h x).projective
  rw [← Set.preimage_comp]
  have : M.fiberRank ∘ point x = Module.rankAtStalk (M.obj x) := funext (h.fiberRank x)
  rw [this]
  exact Module.isLocallyConstant_rankAtStalk s

lemma HasRank.fiberRank {n : ℕ} (h : M.HasRank n) (t : X.Pt) : M.fiberRank t = n := by
  induction t with
  | point A x p => exact (h.isBundle.fiberRank x p).trans ((h x).rank p)

lemma IsBundle.hasRank_iff (h : M.IsBundle) (n : ℕ) :
    M.HasRank n ↔ ∀ t, M.fiberRank t = n :=
  ⟨fun H => H.fiberRank, fun H _ x =>
    ⟨h x, fun p => (h.fiberRank x p).symm.trans (H _)⟩⟩

open Limits

variable (f : M ⟶ N)

/-- Surjectivity locus, on fibers. -/
def surjLocus (f : M ⟶ N) : Set X.Pt := (cokernel f).smallSupportᶜ

private lemma coker_finite (h : N.IsFinite) : (cokernel f).IsFinite := by
  intro A x
  have := h x
  exact Module.Finite.of_surjective ((cokernel.π f).appL x) (surjective_cokernel_app f x)

private lemma app_surj (x : X A) :
    Function.Surjective (f.app x) ↔ Subsingleton ((cokernel f).obj x) := by
  constructor
  · intro H
    have hz (m : (cokernel f).obj x) : m = 0 := by
      obtain ⟨n, rfl⟩ := surjective_cokernel_app f x m
      exact (exact_cokernel_app f x n).mpr (H n)
    exact ⟨fun m n => (hz m).trans (hz n).symm⟩
  · exact fun h n => (exact_cokernel_app f x n).mp (Subsingleton.elim ..)

lemma surjLocus_field (x : X (CommAlgCat.of k K)) :
    point x ⊥ ∈ surjLocus f ↔ Function.Surjective (f.app x) := by
  rw [app_surj, surjLocus, Set.mem_compl_iff, smallSupport_field, not_nontrivial_iff_subsingleton]

lemma surjLocus_pull (a : Y ⟶ X) :
    surjLocus ((pull a).map f) = ptMap a ⁻¹' surjLocus f := by
  ext t
  induction t using Pt.inductionField with
  | point K x =>
    rw [Set.mem_preimage, ptMap_point, surjLocus_field, surjLocus_field]
    rfl

lemma IsFinite.surj_iff (h : N.IsFinite) (x : X A) :
    Function.Surjective (f.app x) ↔ ∀ p, point x p ∈ surjLocus f :=
  (app_surj f x).trans ((coker_finite f h).subsingleton_iff x)

lemma IsFinite.isOpen_surjLocus (h : N.IsFinite) : IsOpen (surjLocus f) :=
  (coker_finite f h).isClosed_smallSupport.isOpen_compl

lemma IsFinite.surjective_pull_iff (h : N.IsFinite) (a : Y ⟶ X) :
    Surjective ((QC.pull a).map f) ↔ ∀ t, ptMap a t ∈ surjLocus f := by
  constructor
  · intro H t
    induction t with
    | point A x p => exact (h.surj_iff f (a.app x)).mp (H x) p
  · exact fun H _ x => (h.surj_iff f (a.app x)).mpr fun p => H (point x p)

section

variable (hM : M.IsBundle) (hN : N.IsBundle)

include hM hN

lemma bijective_of_surjective_rank (x : X A)
    (hs : Function.Surjective (f.app x))
    (hr : ∀ p, M.fiberRank (point x p) = N.fiberRank (point x p)) :
    Function.Bijective (f.app x) := by
  obtain ⟨_, _⟩ := hM x
  obtain ⟨_, _⟩ := hN x
  apply Module.bijective_of_surjective_of_rankAtStalk_eq (φ := f.appL x) hs
  intro m _
  rw [← hM.fiberRank, ← hN.fiberRank, hr]

lemma isIso_iff_surjective_rank :
    IsIso f ↔ Surjective f ∧ ∀ t, M.fiberRank t = N.fiberRank t :=
  ⟨fun _ => ⟨Surjective.of_isIso f, fiberRank_iso (asIso f)⟩, fun ⟨hs, hr⟩ =>
    isIso_of_app_bijective f (by
      intro A x; exact bijective_of_surjective_rank f hM hN x (hs x) (fun _ => hr _))⟩

lemma exists_open_iso :
    ∃ U : Set X.Pt, IsOpen U ∧ ∀ {Y : Space k} (a : Y ⟶ X),
      IsIso ((pull a).map f) ↔ ∀ t, ptMap a t ∈ U := by
  refine ⟨surjLocus f ∩ {t | M.fiberRank t = N.fiberRank t},
    (hN.isFinite.isOpen_surjLocus f).inter
      ((hM.locally_constant.prodMk hN.locally_constant) {p | p.1 = p.2}), ?_⟩
  intro Y a
  rw [isIso_iff_surjective_rank _ (hM.pull _) (hN.pull _),
    hN.isFinite.surjective_pull_iff, ← forall_and]
  simp only [fiberRank_pull, Set.mem_inter_iff, Set.mem_ofPred]

end
end OAI.NumberTheory.Langlands.AG.QC
