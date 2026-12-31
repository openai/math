module

import Mathlib.FieldTheory.Galois.Infinite

public import OAI.ArithmeticGeometry.Langlands.PlusSt.Bounds
public import OAI.NumberTheory.Langlands.DeRhamPeriodDimensions

/-!
# Split bounds

Over the prime local field, given a smooth period matrix,
split its columns over algebraic constants to match de Rham
jumps (and obtain opposite bounds on inverse rows).
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

namespace OAI.ArithmeticGeometry.Langlands.PlusSt

open LinearAlgebra.Langlands NumberTheory.Langlands

open Module
open scoped TensorProduct Topology

variable {ι : Type} [Fintype ι]

theorem exists_reindex {f g : ι → ℤ} (h : Finset.univ.val.map f = Finset.univ.val.map g) :
    ∃ e : ι ≃ ι, ∀ i, g (e i) = f i := by
  have hc (n : ℤ) : Fintype.card {i // f i = n} = Fintype.card {i // g i = n} := by
    have hh := congrArg (Multiset.count n) h
    rw [Multiset.count_map, Multiset.count_map] at hh
    rw [Fintype.card_subtype, Fintype.card_subtype]
    simp_rw [eq_comm (a := n)] at hh
    exact hh
  exact ⟨_, Equiv.ofFiberEquiv_map fun n => Fintype.equivOfCardEq (hc n)⟩

variable {p : ℕ} [Fact p.Prime] {E : Type} [Field E] [Algebra ℚ_[p] E]

abbrev gid (p : ℕ) [Fact p.Prime] := MonoidHom.id (Gp p)

theorem gid_open : IsOpen (Set.range (gid p)) := by simp [gid]

theorem gid_filter : 𝓝 1 ≤ (𝓝 1).map (gid p) := by simp [gid]

theorem gid_fixed : fixedBase (gid p) = ⊥ := by
  rw [fixedBase, show (gid p).range = ⊤ from top_unique fun g _ => ⟨g, rfl⟩, InfiniteGalois.fixedField_bot]

theorem exists_label : Nonempty (fixedBase (gid p) →ₐ[ℚ_[p]] ℚ_[p]) := by
  rw [gid_fixed]
  exact ⟨(IntermediateField.botEquiv ..).toAlgHom⟩

variable [PeriodRings] {X : FRep E (Gp p)} {τ : fixedBase (gid p) →ₐ[ℚ_[p]] E}

theorem gid_fiber : X.DdRFiber (gid p) τ = X.DdR (gid p) := by
  refine inf_eq_left.mpr fun x _ a => ?_
  have hm := gid_fixed.le a.property
  obtain ⟨r, hr⟩ := IntermediateField.mem_bot.mp hm
  have e : algebraMap ℚ_[p] _ r = a := Subtype.ext hr
  change PT.rmul _ _ _ (algebraMap (QpBar p) _ ↑a) x = _
  rw [← hr, ← IsScalarTower.algebraMap_apply, ← e, τ.commutes, PT.rmul_algebraMap,
    algebraMap_smul]

variable [PeriodRingFacts] {c : Basis ι E (X.DdR (gid p))} {d : ι → ℤ}

theorem fitted_labels (h : Fitted (PT.fil p E X) c d) :
    X.htLabels (gid p) τ = Finset.univ.val.map (fun i => -d i) := by
  have hdim (n) : X.dimDdRFil (gid p) τ n =
      finrank E ↥(X.DdR (gid p) ⊓ PT.fil p E X n) := by
    rw [FRep.dimDdRFil, gid_fiber, FRep.DdRFil, ← inf_assoc, inf_idem]
  simp only [FRep.htLabels, hdim]
  exact h.labels PT.fil_anti

variable (b : Basis ι E X)

include b in
theorem exists_fitted (ha : X.DRAdmissible (gid p)) :
    ∃ (c : Basis ι E (X.DdR (gid p))) (d : ι → ℤ), Fitted (PT.fil p E X) c d := by
  have := ha.finiteDdR gid_open
  have h : finrank E X = finrank E (X.DdR (gid p)) := by
    rw [ha.finrank_DdR gid_open, gid_fixed, IntermediateField.finrank_bot, one_mul]
    rfl
  exact Fitted.exists_basis PT.fil_anti PT.exists_mem_fil PT.eq_zero_of_forall_mem_fil
    (b.map (LinearEquiv.ofFinrankEq _ _ h))

include b in
theorem fitted_of_labels (ha : X.DRAdmissible (gid p))
    (ht : X.htLabels (gid p) τ = Finset.univ.val.map (fun i => -d i)) :
    ∃ c : Basis ι E (X.DdR (gid p)), Fitted (PT.fil p E X) c d := by
  obtain ⟨c, d', h⟩ := exists_fitted b ha
  obtain ⟨e, he⟩ := exists_reindex (ht.symm.trans (fitted_labels h))
  have hd (i) : d i = d' (e i) := neg_injective (he i).symm
  refine ⟨c.reindex e.symm, ⟨fun i => ?_, fun v hv i hi => ?_⟩⟩
  · rw [hd, Basis.reindex_apply]
    exact h.mem (e i)
  · rw [hd] at hi
    rw [Basis.repr_reindex_apply]
    exact h.vanishing v hv (e i) hi

theorem fitted_full (h : Fitted (PT.fil p E X) c d) {n : ℤ} (hn : ∀ i, n ≤ d i) :
    X.DdR (gid p) ≤ X.DdRFil (gid p) n := by
  refine fun y hy => ⟨hy, ?_⟩
  let v : X.DdR (gid p) := ⟨y, hy⟩
  change (v : PT ..) ∈ PT.fil p E X n
  rw [← c.sum_repr v, Submodule.coe_sum]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (PT.fil_anti (hn i) (h.mem i))

omit [Fintype ι] [PeriodRingFacts] in
theorem fitted_bot (h : Fitted (PT.fil p E X) c d) {n : ℤ} (hn : ∀ i, d i < n) :
    X.DdRFil (gid p) n = ⊥ := by
  refine bot_unique fun y hy => ?_
  let v : X.DdR (gid p) := ⟨y, hy.1⟩
  have hv : v = 0 := c.repr.injective (by
    rw [map_zero]
    exact Finsupp.ext fun i => h.vanishing v hy.2 i (hn i))
  exact congrArg Subtype.val hv

def perMatrix (c : Basis ι E (X.DdR (gid p))) : Matrix ι ι (Dr p E) :=
  Matrix.of fun u v => PT.coords b (c v) u

omit [PeriodRingFacts] in
theorem per_col (y : X.DdR (gid p)) :
    PT.coords b y =
      (perMatrix b c).mulVec (fun i => algebraMap _ _ (c.repr y i)) := by
  nth_rw 1 [← c.sum_repr y]
  rw [Submodule.coe_sum, map_sum]
  funext u
  rw [Finset.sum_apply, Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Submodule.coe_smul_of_tower, ← algebraMap_smul (Dr p E), map_smul,
    Pi.smul_apply, smul_eq_mul, mul_comm]
  rfl

variable [DecidableEq ι]

omit [PeriodRingFacts] in
theorem per_smooth :
    SmoothDR (𝓝 1) (gid p) (X.toMatrix b) (perMatrix b c) := by
  refine Filter.Eventually.of_forall
    ((X.mem_periods_col_iff (M := perMatrix b c) (BdR.rep (gid p)) b).mp fun v => ?_)
  rw [show (perMatrix b c).col v = PT.coords b (c v) by rfl]
  rw [LinearEquiv.symm_apply_apply]
  exact (c v).property

theorem per_inv (ha : X.DRAdmissible (gid p)) :
    ∃ T, perMatrix b c * T = 1 := by
  have := fixedBase.finite (p := p) gid_open
  have := Infinite.of_injective (algebraMap ℚ_[p] E) (algebraMap ℚ_[p] E).injective
  obtain ⟨M, hu, he⟩ := FRep.Admissible.matrix ha (BdR.regular gid_open) b
  let y (v : ι) : X.DdR (gid p) := ⟨_, (X.mem_periods_col_iff _ b).mpr he v⟩
  let S : Matrix ι ι (Dr p E) := Matrix.of fun i v => algebraMap _ _ (c.repr (y v) i)
  have hM : M = perMatrix b c * S := Matrix.ext fun u v => by
    have h : PT.coords b (y v) = M.col v := (PT.coords b).apply_symm_apply _
    exact congrFun (h.symm.trans (per_col (c := c) b (y v))) u
  obtain ⟨R, hR⟩ := hu.exists_right_inv
  exact ⟨S*R, by rwa [← mul_assoc, ← hM]⟩

variable [Sen.TateH0]

theorem per_row (ha : X.DRAdmissible (gid p)) (h : Fitted (PT.fil p E X) c d)
    {T} (hT : perMatrix b c * T = 1) :
    ∀ u v, T u v ∈ fil p E (-d u) := by
  refine fun u => row_test b ha gid_open u fun m y hy => ?_
  let v : X.DdR (gid p) := ⟨y, hy.1⟩
  change T.mulVec (PT.coords b v) u ∈ _
  rw [per_col (c := c) b v, Matrix.mulVec_mulVec, mul_eq_one_comm.mp hT, Matrix.one_mulVec]
  by_cases hu : d u < m
  · rw [h.vanishing v hy.2 u hu, map_zero]
    exact Submodule.zero_mem _
  · refine fil_anti (by omega : -d u + m ≤ 0) ?_
    rw [Algebra.algebraMap_eq_smul_one]
    exact Submodule.smul_mem _ _ fil_one

variable {b}

theorem Smooth.split {Y Z : Matrix ι ι (St p E)}
    (hy : Smooth (𝓝 1) (gid p) (X.toMatrix b) Y) (hz : Y * Z = 1)
    (ha : X.DRAdmissible (gid p)) (h : Fitted (PT.fil p E X) c d) :
    ∃ P Q : Matrix ι ι (E ⊗[ℚ_[p]] QpBar p), P * Q = 1 ∧
      (∀ u v, (Y.map (st p E) * P.map (bar p E)) u v ∈ fil p E (d v)) ∧
      (∀ u v, (Q.map (bar p E) * Z.map (st p E)) u v ∈ fil p E (-d u)) := by
  obtain ⟨T, hT⟩ := per_inv (c := c) b ha
  have hs := per_smooth (c := c) b
  obtain ⟨P, hP⟩ := (hy.inv hz).dr.lift gid_filter hs
  obtain ⟨Q, hQ⟩ := (hs.inv hT).lift gid_filter hy.dr
  have hZ : Y.map (st p E) * Z.map (st p E) = 1 := by
    rw [← Matrix.map_mul, hz, Matrix.map_one _ (map_zero _) (map_one _)]
  refine ⟨P, Q, ?_, ?_, ?_⟩
  · have he : (P * Q).map (bar p E) = (1 : Matrix ι ι _).map (bar p E) := by
      rw [Matrix.map_mul, hP, hQ, Matrix.map_one _ (map_zero _) (map_one _),
        mul_assoc, ← mul_assoc (perMatrix b c), hT, one_mul, mul_eq_one_comm.mp hZ]
    exact Matrix.ext fun u v => bar_injective (Matrix.ext_iff.mpr he u v)
  · rw [hP, ← mul_assoc, hZ, one_mul]
    exact fun u v => (PT.mem_fil_coords b).mp (h.mem v) u
  · rw [hQ, mul_assoc, hZ, mul_one]
    exact per_row b ha h hT

end OAI.ArithmeticGeometry.Langlands.PlusSt
