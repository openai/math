module
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.Algebra.Order.AbsoluteValue.Basic
public import Mathlib.Basic.Real.Basic

open Module
public section
namespace OAI.NumberTheory.BSD

variable {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V]

/--
Maximum-determinant selection principle at an absolute value.
Related determinant argument and update identity: seed files
`OAI.NumberTheory.Transcendence/Arith/{Geometry/Count,Gauge/Det}.lean`.
-/
lemma basis_subset_bounded [_root_.Finite ι] (b : Basis ι K V)
    (v : AbsoluteValue K ℝ) (s : Set V) (hs : s.Finite)
    (h : Submodule.span K s = ⊤) :
    ∃ b' : Basis ι K V, (∀ i, b' i ∈ s) ∧ ∀ x ∈ s, ∀ i, v (b'.repr x i) ≤ 1 := by
  classical
  let := Fintype.ofFinite ι
  let t := {a : Basis ι K V | ∀ i, a i ∈ s}
  have ht : t.Finite :=
    (Set.Finite.pi' (fun _ : ι => hs)).preimage DFunLike.coe_injective.injOn
  have ht' : t.Nonempty := by
    obtain ⟨u, hu, hspan, hlin⟩ := exists_linearIndependent K s
    let c := Basis.mk hlin (by rw [Subtype.range_coe, hspan, h])
    refine ⟨c.reindex (c.indexEquiv b), fun i => ?_⟩
    rw [Basis.reindex_apply, Basis.mk_apply]
    exact hu (Subtype.prop _)
  obtain ⟨a, ha, hmax⟩ := Set.exists_max_image t (fun a => v (b.det a)) ht ht'
  refine ⟨a, ha, fun x hx i => ?_⟩
  by_contra! hgt
  let f := Function.update (⇑a) i x
  have hf : a.det f = a.repr x i := by
    rw [Basis.det_apply, Basis.toMatrix_update, ← Matrix.cramer_apply]
    simp [Matrix.cramer_one]
  have hf0 : IsUnit (a.det f) := by
    rw [isUnit_iff_ne_zero, hf]
    intro hzero
    rw [hzero, map_zero] at hgt
    exact not_lt_of_ge zero_le_one hgt
  obtain ⟨hl, hspan⟩ := a.is_basis_iff_det.mpr hf0
  let c := Basis.mk hl hspan.ge
  have hc : ⇑c = f := Basis.coe_mk ..
  apply (hmax c ?_).not_gt
  · rw [← b.det_mul_det a c, map_mul, hc, hf]
    exact lt_mul_of_one_lt_right (v.pos (b.isUnit_det a).ne_zero) hgt
  · intro j
    rw [hc]
    by_cases e : j = i
    · simpa [f, e] using hx
    · simpa [f, e] using ha j

/-- Local projector onto an arbitrary subspace with all entries bounded by one. -/
lemma exists_retraction [Fintype ι] (s : Submodule K (ι → K)) (v : AbsoluteValue K ℝ) :
    ∃ M : Matrix ι ι K, (∀ i j, v (M i j) ≤ 1) ∧
      (∀ x, M.mulVec x ∈ s) ∧ ∀ x ∈ s, M.mulVec x = x := by
  classical
  let e := Pi.basisFun K ι
  let t := s.mkQ '' Set.range ⇑e
  obtain ⟨b, hb, hb'⟩ := basis_subset_bounded (Module.finBasis K ((ι → K) ⧸ s)) v t
    ((Set.finite_range _).image _) (by
      dsimp [t]
      rw [← Submodule.map_span, e.span_eq, Submodule.map_top, s.range_mkQ])
  simp only [t, ← Set.range_comp, Set.mem_range, Function.comp_apply] at hb
  choose i hi using hb
  have hinj : Function.Injective i := fun j j' h =>
    b.injective (by rw [← hi, ← hi, h])
  let g := b.constr K (fun j => e (i j))
  have hg : s.mkQ ∘ₗ g = LinearMap.id :=
    b.ext (fun j => by simp only [g, LinearMap.comp_apply, Basis.constr_basis, hi, LinearMap.id_apply])
  refine ⟨LinearMap.toMatrix' (LinearMap.id - g ∘ₗ s.mkQ), ?_, ?_, ?_⟩
  · intro k j
    rw [LinearMap.toMatrix'_apply, show Pi.single j 1 = e j by simp [e]]
    change v (e j k - g (s.mkQ (e j)) k) ≤ _
    by_cases hm : k ∈ Set.range i
    · obtain ⟨l, rfl⟩ := hm
      by_cases hj : j = i l
      · subst j; rw [hi]; simp only [g, Basis.constr_basis]; simp
      · simp only [g, Basis.constr_apply_fintype, Finset.sum_apply, e, Pi.basisFun_apply,
          Pi.smul_apply, Pi.single_apply, hinj.eq_iff]
        simpa [e, Ne.symm hj] using hb' (s.mkQ (e j)) ⟨_, ⟨_, rfl⟩, rfl⟩ l
    · have hn : ∀ l, k ≠ i l := fun l h => hm ⟨_, h.symm⟩
      simp [g, Basis.constr_apply_fintype, Finset.sum_apply, e, Pi.single_apply, hn]
      split <;> simp
  · intro x
    rw [LinearMap.toMatrix'_mulVec, ← Submodule.Quotient.mk_eq_zero]
    change s.mkQ (x - g _) = 0
    rw [map_sub, ← LinearMap.comp_apply, hg, LinearMap.id_apply, sub_self]
  · intro x hx
    rw [LinearMap.toMatrix'_mulVec]
    simp [show s.mkQ x = 0 from (Submodule.Quotient.mk_eq_zero _).mpr hx]

end OAI.NumberTheory.BSD
