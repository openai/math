module

public import OAI.LinearAlgebra.Langlands.Fitted
public import OAI.NumberTheory.Langlands.BarEval
public import OAI.NumberTheory.Langlands.PeriodConstants
public import OAI.NumberTheory.Langlands.PeriodFiber
public import OAI.NumberTheory.Langlands.FRep.Labels

/-!
# Dimensions of de Rham periods and labels

Results by elementary comparison theory (not using graded comparison).
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands

open Module

variable [PeriodRings] {p : ℕ} [Fact p.Prime] {E : Type} [Field E] [Algebra ℚ_[p] E]

namespace PT

variable [PeriodRingModel] {X : Type} [AddCommGroup X] [Module E X]

theorem fil_anti : Antitone (fil p E X) := by
  intro m n h x hx
  refine fil_induction ((fil p E X m).zero_mem) ?_ ?_ x hx
  · exact fun y _ ha => tmul_mem_fil _ (BdR.fil_anti p h ha)
  · exact fun _ _ _ _ => Submodule.add_mem _

theorem exists_mem_fil (x : PT ℚ_[p] E X (BdR p)) : ∃ n, x ∈ fil p E X n := by
  induction x using PT.induction_on with
  | zero => exact ⟨0, Submodule.zero_mem _⟩
  | tmul y a =>
    obtain ⟨n, ha⟩ := BdR.exists_mem_fil a
    exact ⟨n, tmul_mem_fil _ ha⟩
  | add x y ih ih' =>
    obtain ⟨m, hx⟩ := ih
    obtain ⟨n, hy⟩ := ih'
    exact ⟨min m n, Submodule.add_mem _ (fil_anti (min_le_left _ _) hx)
      (fil_anti (min_le_right _ _) hy)⟩

theorem eq_zero_of_forall_mem_fil [FiniteDimensional E X] (x : PT ℚ_[p] E X (BdR p))
    (h : ∀ n, x ∈ fil p E X n) : x = 0 := by
  let b := finBasis E X
  apply (coords b).injective
  rw [map_zero]
  refine funext fun i => TensorBase.coeff_ext fun L => ?_
  rw [Pi.zero_apply, map_zero]
  exact BdR.eq_zero_of_forall_mem_fil fun n =>
    TensorBase.mem_baseChange.mp ((mem_fil_coords b).mp (h n) i) L

theorem rmul_mem_fil {m n : ℤ} {a : BdR p} (ha : a ∈ BdR.fil p m)
    {x : PT ℚ_[p] E X (BdR p)} (hx : x ∈ fil p E X n) :
    rmul ℚ_[p] E X a x ∈ fil p E X (m + n) := by
  refine fil_induction ?_ ?_ ?_ x hx
  · simp
  · intro y b hb
    rw [rmul_tmul]
    exact tmul_mem_fil _ (BdR.mul_mem_fil ha hb)
  · intro y _ z _ hy hz
    rw [map_add]
    exact Submodule.add_mem _ hy hz

end PT

namespace FRep

variable [PeriodRingFacts] {G : Type} [Group G] {i : G →* Gp p} {X : FRep E G}

namespace DRAdmissible

open LinearAlgebra.Langlands

variable (h : X.DRAdmissible i) (hi : IsOpen (Set.range i))

include h hi

theorem comparison : PT.Comparison (BdR.base i) (X.DdR i) :=
  Admissible.comparison h (BdR.regular hi)

private theorem dimension :
    FiniteDimensional E (X.DdR i) ∧
    finrank E (X.DdR i) = finrank ℚ_[p] (fixedBase i) * X.dim := by
  have := fixedBase.finite hi
  have : Infinite E := Infinite.of_injective _ (algebraMap ℚ_[p] E).injective
  exact (h.comparison hi).dimension

theorem finiteDdR : FiniteDimensional E (X.DdR i) := (h.dimension hi).1

theorem finrank_DdR : finrank E (X.DdR i) = finrank ℚ_[p] (fixedBase i) * X.dim :=
  (h.dimension hi).2

theorem finiteDdRFil (n : ℤ) : FiniteDimensional E (X.DdRFil i n) := by
  have := h.finiteDdR hi
  exact Submodule.finiteDimensional_of_le inf_le_left

variable (τ : fixedBase i →ₐ[ℚ_[p]] E)

theorem finiteDdRFiber : FiniteDimensional E (X.DdRFiber i τ) := by
  have := h.finiteDdR hi
  exact Submodule.finiteDimensional_of_le inf_le_left

variable [IsAlgClosed E]

theorem finrank_DdRFiber : finrank E (X.DdRFiber i τ) = X.dim := by
  have := fixedBase.finite hi
  exact (h.comparison hi).finrank_fiber τ

theorem finrank_DdRFil (n : ℤ) :
    finrank E (X.DdRFil i n) = ∑ᶠ σ, X.dimDdRFil i σ n := by
  have := fixedBase.finite hi
  have := h.finiteDdRFil hi n
  rw [PT.finrank_eq_sum (BdR.base i) (D := X.DdRFil i n), finsum_eq_sum_of_fintype]
  · refine Finset.sum_congr rfl fun σ _ => ?_
    unfold dimDdRFil DdRFiber
    rw [inf_right_comm (X.DdR i), inf_eq_right.mpr
      (show X.DdRFil i n ≤ X.DdR i from inf_le_left)]
    rfl
  · intro a x hx
    refine ⟨(h.comparison hi).const _ _ hx.1, ?_⟩
    have := PT.rmul_mem_fil (BdR.bar_mem_fil (a : QpBar p)) hx.2
    rw [zero_add] at this
    exact this

omit h hi [PeriodRingFacts] [IsAlgClosed E] in
private theorem dim_eq (n : ℤ) : X.dimDdRFil i τ n =
    finrank E ↥(X.DdRFiber i τ ⊓ PT.fil p E X n) := by
  rw [dimDdRFil, DdRFil, ← inf_assoc, inf_eq_left.mpr
    (show X.DdRFiber i τ ≤ X.DdR i from inf_le_left)]

theorem fitted {ι : Type} [Fintype ι] (b : Basis ι E X) :
    ∃ (c : Basis ι E (X.DdRFiber i τ)) (d : ι → ℤ), Fitted (PT.fil p E X) c d ∧
      X.htLabels i τ = Finset.univ.val.map (fun j => -d j) := by
  have := h.finiteDdRFiber hi τ
  let e : X ≃ₗ[E] (X.DdRFiber i τ) :=
    LinearEquiv.ofFinrankEq _ _ (h.finrank_DdRFiber hi τ).symm
  obtain ⟨c, d, hd⟩ := Fitted.exists_basis PT.fil_anti PT.exists_mem_fil
    PT.eq_zero_of_forall_mem_fil (b.map e)
  refine ⟨c, d, hd, ?_⟩
  simp only [htLabels, dim_eq]
  exact hd.labels PT.fil_anti

theorem card_htLabels : (X.htLabels i τ).card = X.dim := by
  obtain ⟨_, _, _, e⟩ := h.fitted hi τ (finBasis E X)
  rw [e]
  simp [FRep.dim]

theorem dimDdRFil_eq (n : ℤ) : X.dimDdRFil i τ n =
    ((X.htLabels i τ).filter (· ≤ -n)).card := by
  obtain ⟨c, d, hd, e⟩ := h.fitted hi τ (finBasis E X)
  rw [e, Multiset.filter_map, Multiset.card_map, dim_eq, hd.dim PT.fil_anti]
  simp only [Function.comp_def, neg_le_neg_iff]
  rfl

theorem codim_DdRFil (n : ℤ) :
    finrank E (X.DdR i) - finrank E (X.DdRFil i n) =
      ∑ᶠ σ, ((X.htLabels i σ).filter (-n < ·)).card := by
  have := fixedBase.finite hi
  rw [h.finrank_DdR hi, h.finrank_DdRFil hi, finsum_eq_sum_of_fintype,
    finsum_eq_sum_of_fintype]
  symm
  apply Nat.eq_sub_of_add_eq
  rw [← Finset.sum_add_distrib]
  have hp (σ : fixedBase i →ₐ[ℚ_[p]] E) :
      ((X.htLabels i σ).filter (-n < ·)).card + X.dimDdRFil i σ n = X.dim := by
    rw [h.dimDdRFil_eq hi, ← Multiset.card_add, ← h.card_htLabels hi σ]
    have := Multiset.filter_add_not (-n < ·) (X.htLabels i σ)
    simp only [not_lt] at this
    rw [this]
  simp only [hp, Finset.sum_const, Finset.card_univ, AlgHom.card, smul_eq_mul]

theorem DdRFil_bot (n : ℤ) :
    X.DdRFil i n = ⊥ ↔ ∀ σ, ∀ w ∈ X.htLabels i σ, -n < w := by
  have := fixedBase.finite hi
  have := h.finiteDdRFil hi n
  rw [← Submodule.finrank_eq_zero, h.finrank_DdRFil hi, finsum_eq_sum_of_fintype,
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)]
  simp only [Finset.mem_univ, forall_true_left, h.dimDdRFil_eq hi, Multiset.card_eq_zero,
    Multiset.filter_eq_nil, not_le]

theorem DdRFil_full (n : ℤ) :
    X.DdRFil i n = X.DdR i ↔ ∀ σ, ∀ w ∈ X.htLabels i σ, w ≤ -n := by
  have := fixedBase.finite hi
  have := h.finiteDdR hi
  have he : X.DdRFil i n = X.DdR i ↔ finrank E (X.DdR i) - finrank E (X.DdRFil i n) = 0 :=
    ⟨fun e => by rw [e, tsub_self], fun e => Submodule.eq_of_le_of_finrank_le inf_le_left
      (Nat.sub_eq_zero_iff_le.mp e)⟩
  rw [he, h.codim_DdRFil hi, finsum_eq_sum_of_fintype,
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)]
  simp only [Finset.mem_univ, forall_true_left, Multiset.card_eq_zero,
    Multiset.filter_eq_nil, not_lt]

end DRAdmissible
end FRep

end OAI.NumberTheory.Langlands
