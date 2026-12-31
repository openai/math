module

public import OAI.NumberTheory.Langlands.AG.QC.Sec.Nonvanishing
public import OAI.NumberTheory.Langlands.AG.QC.Generated
public import OAI.NumberTheory.Langlands.AG.QC.Sec.TensorSec
public import OAI.NumberTheory.Langlands.AG.QC.Line.IsFrame
public import OAI.NumberTheory.Langlands.AG.SpaceResidue

import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Generation and nonvanishing
-/

public section

open CategoryTheory

namespace OAI.NumberTheory.Langlands.AG.QC

open Space

variable {k : Type} [CommRing k] {X : Space k} {A : CommAlgCat.{0} k}
  {M N : QC X} {L : Line X}

lemma Sec.point_mem_nonvanishing_bot [IsDomain A] (s : M.Sec)
    (h : M.IsBundle) (x : X A) :
    point x ⊥ ∈ s.nonvanishing ↔ s.eval x ≠ 0 := by
  rw [s.point_mem_nonvanishing h]
  constructor
  · rintro ⟨t, ht⟩ e
    exact ht (by rw [e, map_zero]; exact Ideal.zero_mem _)
  · intro hs
    have := (h x).projective
    exact Module.Projective.exists_dual_ne_zero A hs

lemma Sec.nonvanishing_zero : (0 : M.Sec).nonvanishing = ∅ := by
  apply Set.eq_empty_of_forall_notMem
  rintro _ ⟨_, _, _, _, t, ht⟩
  exact ht (by rw [Sec.eval_zero, map_zero]; exact Ideal.zero_mem _)

lemma Sec.nonvanishing_tensor (s : M.Sec) (t : N.Sec) (h : N.IsBundle) :
    (s.tensor t).nonvanishing = s.nonvanishing ∩ t.nonvanishing := by
  apply Set.Subset.antisymm
  · apply Set.subset_inter
    · rw [← t.map_right]; exact s.nonvanishing_map_subset _
    · rw [← s.map_left]; exact t.nonvanishing_map_subset _
  · rintro _ ⟨⟨A, x, p, rfl, a, ha⟩, ht⟩
    obtain ⟨b, hb⟩ := (t.point_mem_nonvanishing h x p).mp ht
    refine ⟨A, x, p, rfl, (TensorProduct.lid A A).toLinearMap.comp (TensorProduct.map a b), ?_⟩
    rw [Sec.eval_tensor, LinearMap.comp_apply, TensorProduct.map_tmul,
        LinearEquiv.coe_coe, TensorProduct.lid_tmul, smul_eq_mul]
    exact p.isPrime.mul_notMem ha hb

lemma Generates.exists_nonvanishing {ι : Type*} {s : ι → L.sheaf.Sec}
    (hs : Generates s) (p : X.Pt) : ∃ i, p ∈ (s i).nonvanishing := by
  cases p with
  | point A x p =>
    obtain ⟨m, d, hm⟩ := L.exists_pair_notMem x p.asIdeal p.isPrime.ne_top
    by_contra! h
    apply hm
    clear hm
    induction m using hs.induction with
    | mem i =>
      by_contra hi
      exact h i ⟨_, _, _, rfl, d, hi⟩
    | zero => rw [map_zero]; exact Ideal.zero_mem _
    | add _ _ ha hb => rw [map_add]; exact p.asIdeal.add_mem ha hb
    | smul _ _ ha => rw [map_smul]; exact p.asIdeal.smul_mem _ ha

lemma Line.generates_iff {ι : Type*} (s : ι → L.sheaf.Sec) :
    Generates s ↔ ∀ p, ∃ i, p ∈ (s i).nonvanishing := by
  refine ⟨Generates.exists_nonvanishing, fun hs A x ↦ ?_⟩
  rw [Submodule.eq_top_iff']
  intro m
  let S := Submodule.span A (Set.range fun i ↦ (s i).eval x)
  change m ∈ S
  let I := S.comap (LinearMap.toSpanSingleton A _ m)
  suffices h : (1 : A) ∈ I by
    change (1 : A) • m ∈ S at h
    rwa [one_smul] at h
  by_contra h
  obtain ⟨J, hJ, hIJ⟩ := Ideal.exists_le_maximal I ((Ideal.eq_top_iff_one I).not.mpr h)
  obtain ⟨i, hi⟩ := hs (point x ⟨J, hJ.isPrime⟩)
  obtain ⟨d, hd⟩ := ((s i).point_mem_nonvanishing L.isLine.isBundle _ _).mp hi
  refine hd (hIJ ?_)
  change d _ • m ∈ S
  rw [L.exchange]
  exact S.smul_mem _ (Submodule.subset_span ⟨i, rfl⟩)

lemma Line.generated_iff (L : Line X) :
    L.sheaf.Generated ↔ ∀ p, ∃ s : L.sheaf.Sec, p ∈ s.nonvanishing :=
  Line.generates_iff id

lemma Sec.mem_nonvanishing_add_of_not {s t : M.Sec} {p : X.Pt}
    (ht : p ∉ t.nonvanishing) :
    p ∈ (s + t).nonvanishing ↔ p ∈ s.nonvanishing := by
  have hn {A} (x : X A) (q : PrimeSpectrum A) (hq : point x q = p)
      (d : M.obj x →ₗ[A] A) : d (t.eval x) ∈ q.asIdeal := by
    by_contra h
    exact ht ⟨_, _, _, hq, d, h⟩
  constructor
  · rintro ⟨A, x, q, hq, d, hd⟩
    rw [Sec.eval_add, map_add] at hd
    exact ⟨A, x, q, hq, d, fun h ↦ hd (q.asIdeal.add_mem h (hn _ _ hq d))⟩
  · rintro ⟨A, x, q, hq, d, hd⟩
    refine ⟨A, x, q, hq, d, ?_⟩
    rw [Sec.eval_add, map_add]
    exact fun h ↦ hd (by simpa using q.asIdeal.sub_mem h (hn _ _ hq d))

lemma Sec.nonvanishing_add_subset (s t : M.Sec) :
    (s + t).nonvanishing ⊆ s.nonvanishing ∪ t.nonvanishing :=
  fun _ h ↦ or_iff_not_imp_right.mpr fun ht ↦ (Sec.mem_nonvanishing_add_of_not ht).mp h

end OAI.NumberTheory.Langlands.AG.QC
