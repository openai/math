module

import all OAI.NumberTheory.Transcendence.PeriodRelations.Groebner.ImageDegree
public import OAI.AlgebraicGeometry.ZilberPink.AG.DegreeUnion
import OAI.AlgebraicGeometry.ZilberPink.AG.DegreeHypersurface
import OAI.AlgebraicGeometry.ZilberPink.AG.FiberComponent

/-!
# Bézout via iterating a hypersurface bound
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.AG

open CategoryTheory _root_.AlgebraicGeometry Topology Set
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic

namespace Degree

open OAI.NumberTheory.Transcendence.PeriodRelations.Groebner Groups Filter MvPolynomial

variable {I : Type} [Finite I] {s t : Set (I → ℂ)} {d : ℕ}

private lemma hyperslice (hs : ZI s) (hc : ZC s)
    (p : MvPolynomial I ℂ) (hd : p.totalDegree ≤ d)
    (nx : ∃ x ∈ s, aeval x p ≠ 0) :
    let t := s ∩ {x | aeval x p = 0}
    ZC t ∧ (∀ z, Comp t z → dimZ z + 1 = dimZ s) ∧
      ∑ z ∈ components t, deg z ≤ deg s * d := by
  intro t
  let f (x : I → ℂ) := aeval x p
  have m : Morph f := Morph.aeval morph_apply _
  have i : t ⊆ s := inter_subset_left
  have ct : ZC t := hc.inter (zc_singleton.preimage m)
  refine ⟨ct,?_⟩
  rcases t.eq_empty_or_nonempty with e | ne
  · rw [e]
    simp [← mem_components]
  have := ne.to_subtype
  have := domain hs
  obtain ⟨x,hx,nx⟩ := nx
  have nz : aeval (tuple s) p ≠ 0 := by
    intro h
    apply nx
    rw [← tuple_eval (⟨x,hx⟩ : s),h]
    rfl
  have eq : res i (aeval (tuple s) p) = 0 := by
    rw [res_aeval]
    ext y
    rw [tuple_eval]
    exact y.property.2
  obtain ⟨lt,b⟩ := ImageDegree.cut (hp s) (hp t)
    (D := d) (fun n => by
      have k := ImageDegree.cut_hilbert (res i) (aeval_productsLe hd _) nz eq n
      rwa [res_tuple] at k)
  rw [hp_dim,hp_dim] at lt b
  have hz (z) (h : Comp t z) : dimZ z + 1 = dimZ s := by
    have := m.dimZ_comp_lower (t := {0}) hc.zlc hs h
    have h1 : dimZ (f '' s) ≤ 1 :=
      (dimZ_mono (subset_univ _)).trans dimZ_univ_complex.le
    have h2 := dimZ_mono h.subset
    omega
  have de : dimZ s = dimZ t + 1 := by
    obtain ⟨z,h,-⟩ := exists_mem_comp ne.some_mem
    have := dimZ_mono h.subset
    have he := hz _ h
    omega
  refine ⟨hz,(deg_components_le ct (fun z h => by have := hz z h; omega)).trans ?_⟩
  rw [← Nat.cast_le (α := ℚ), Nat.cast_mul, deg_cast, deg_cast]
  exact b de

private lemma split {u : Set (I → ℂ)} (hu : s ∩ t ⊆ u) (i : u ⊆ s) :
    ∑ z ∈ components (s ∩ t), deg z ≤
      ∑ v ∈ components u, ∑ z ∈ components (v ∩ t), deg z := by
  classical
  choose! v h k using fun z (hz : z ∈ components (s ∩ t)) =>
    (mem_components.mp hz).zi.exists_comp ((mem_components.mp hz).subset.trans hu)
  rw [← Finset.sum_fiberwise_of_maps_to (fun _ hz => mem_components.mpr (h _ hz))]
  refine Finset.sum_le_sum fun a ha => Finset.sum_le_sum_of_subset ?_
  intro z hz0
  obtain ⟨hz,rfl⟩ := Finset.mem_filter.mp hz0
  have c := mem_components.mp hz
  exact mem_components.mpr (c.restrict
    (subset_inter (k z hz) (c.subset.trans inter_subset_right))
    (inter_subset_inter_left _ ((h z hz).subset.trans i)))

lemma intersect (hs : ZI s) (hc : ZC s) (hd : 1 ≤ d)
    (P : Set (MvPolynomial I ℂ)) (hP : ∀ p ∈ P, p.totalDegree ≤ d)
    (ht : t = {x | ∀ p ∈ P, aeval x p = 0}) :
    ∑ z ∈ components (s ∩ t), deg z ≤ deg s * d ^ dimZ s := by
  induction he : dimZ s using Nat.strong_induction_on generalizing s with
  | h n ih =>
    by_cases h : s ⊆ t
    · rw [inter_eq_self_of_subset_left h, hs.components_eq, Finset.sum_singleton]
      exact Nat.le_mul_of_pos_right _ (pow_pos hd _)
    obtain ⟨x,hx,hxt⟩ := not_subset.mp h
    rw [ht, mem_ofPred_eq] at hxt
    push Not at hxt
    obtain ⟨p,hp,hx0⟩ := hxt
    obtain ⟨cu,dz,b⟩ := hyperslice hs hc p (hP p hp) ⟨x,hx,hx0⟩
    rw [he] at dz
    refine (split (u := s ∩ {x | aeval x p = 0}) (fun _ h =>
      ⟨h.1,(ht.subset h.2) p hp⟩) inter_subset_left).trans ?_
    apply le_of_mul_le_mul_right _ (show 0 < d from hd)
    rw [Finset.sum_mul,mul_right_comm (deg s)]
    apply le_trans _ (Nat.mul_le_mul_right _ b)
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun z hz => ?_
    have c := mem_components.mp hz
    have e := dz _ c
    rw [← e, pow_succ, ← mul_assoc]
    exact Nat.mul_le_mul_right _ (ih _ (by omega) c.zi (c.zc cu) rfl)

end Degree

end OAI.AlgebraicGeometry.ZilberPink.AG
