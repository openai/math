module

public import OAI.NumberTheory.Langlands.PeriodBaseChange
public import OAI.NumberTheory.Langlands.PeriodConstants

/-!
The dimension criterion for de Rham admissibility.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open scoped TensorProduct
open Module

set_option autoImplicit false

namespace RegularAction

variable {k G A K : Type}
    [Field k] [Group G] [Field A] [Algebra k A] [Field K] [Algebra k K]
    [Algebra K A] [IsScalarTower k K A]
    {σ : Representation k G A}
    (h : RegularAction σ (IsScalarTower.toAlgHom k K A))
    (X : FRep k G)

include h in
private theorem transform (g : G) (a : A) (x : A ⊗[k] X) :
    TensorProduct.map (σ g) (X.ρ g) (a • x) =
      σ g a • TensorProduct.map (σ g) (X.ρ g) x := by
  induction x using TensorProduct.inductionOn with
  | tmul => rw [TensorProduct.smul_tmul', smul_eq_mul, TensorProduct.map_tmul,
      TensorProduct.map_tmul, TensorProduct.smul_tmul', smul_eq_mul, h.mul]
  | add _ _ i j => rw [smul_add, map_add, map_add, smul_add, i, j]

/-- Ordinary tensor action made linear over the field of constants. -/
def transformMap (g : G) : A ⊗[k] X →ₗ[K] A ⊗[k] X where
  toFun := TensorProduct.map (σ g) (X.ρ g)
  map_add' := map_add _
  map_smul' := by
    intro c x
    rw [RingHom.id_apply, ← algebraMap_smul A c x, h.transform, show σ g (algebraMap K A c)
      = algebraMap K A c from h.fixed c g, algebraMap_smul]

/-- The space of periods, as a K-space in the ordinary tensor product. -/
def invariant : Submodule K (A ⊗[k] X) where
  carrier := {x | ∀ g, h.transformMap X g x = x}
  zero_mem' g := map_zero _
  add_mem' hx hy g := by rw [map_add, hx, hy]
  smul_mem' c x hx g := by rw [map_smul, hx]

theorem mem_invariant (x : A ⊗[k] X) :
    x ∈ h.invariant X ↔ ∀ g, TensorProduct.map (σ g) (X.ρ g) x = x := Iff.rfl

include h in
private theorem span_info {M : Type} [AddCommGroup M] [Module K M] [Module A M]
    [IsScalarTower K A M] [FiniteDimensional A M]
    (T : G → M →ₗ[K] M) (ht : ∀ g a x, T g (a • x) = σ g a • T g x)
    (S : Submodule K M) (hs : ∀ x ∈ S, ∀ g, T g x = x) :
    FiniteDimensional K S ∧ finrank K S ≤ finrank A M ∧
      (Submodule.span A (S : Set M) = ⊤ ↔ finrank K S = finrank A M) := by
  let b := Free.chooseBasis K S
  have ind : LinearIndependent A (S.subtype ∘ b) := by
    apply PeriodAux.semiperiod_independent (fun g => σ g) T (fun _ _ => 1) ht
      (fun _ _ ha hx => (smul_eq_zero.mp hx).resolve_left ha) _ _ (fun _ => ())
    · intro i g
      rw [one_smul]
      exact hs _ (b i).property g
    · intro t
      exact (b.linearIndependent.map' S.subtype S.ker_subtype).linearIndepOn _
    · intro _ _ a d _ hd ha
      simp only [mul_one] at ha
      obtain ⟨c, hc⟩ := h.frac a d hd ha
      exact ⟨rfl, c, by rw [Algebra.smul_def]; exact hc⟩
  have := ind.finite
  let := Fintype.ofFinite (Free.ChooseBasisIndex K S)
  have e : Submodule.span K (Set.range (S.subtype ∘ b)) = S := by
    rw [Set.range_comp, ← Submodule.map_span, b.span_eq, Submodule.map_top, Submodule.range_subtype]
  refine ⟨b.finiteDimensional_of_finite, ?_⟩
  rw [finrank_eq_card_basis b, ← finrank_span_eq_card ind,
    ← Submodule.span_span_of_tower K A (Set.range _), e]
  exact ⟨Submodule.finrank_le _, Submodule.eq_top_iff_finrank_eq⟩

theorem invariant_info : FiniteDimensional K (h.invariant X) ∧
    finrank K (h.invariant X) ≤ finrank k X ∧
    (Submodule.span A (h.invariant X : Set (A ⊗[k] X)) = ⊤ ↔
      finrank K (h.invariant X) = finrank k X) := by
  rw [← finrank_baseChange (R := A) (S := k) (M' := X)]
  exact h.span_info (h.transformMap X) (h.transform X) (h.invariant X) (fun _ hx => hx)

variable (A)

private def into : A ⊗[k] X ≃ₗ[k] PT k k X A :=
  TensorProduct.comm _ _ _ ≪≫ₗ (PT.equivTensor k k X A).symm

variable {A}

private theorem into_tmul (a : A) (x : X) :
    into A X (a ⊗ₜ[k] x) = PT.tmul k k x a := by
  rw [into, LinearEquiv.trans_apply, TensorProduct.comm_tmul, PT.equivTensor_symm_tmul]

private theorem into_smul (a : A) (x : A ⊗[k] X) :
    into A X (a • x) = PT.rmul k k X a (into A X x) := by
  induction x using TensorProduct.inductionOn with
  | tmul => rw [TensorProduct.smul_tmul', smul_eq_mul, into_tmul, into_tmul, PT.rmul_tmul]
  | add _ _ i j => rw [smul_add, map_add, map_add, map_add, i, j]

private theorem into_period (x : A ⊗[k] X) :
    into A X x ∈ X.periods σ ↔ x ∈ h.invariant X := by
  change (∀ g, X.diag σ g (into A X x) = into A X x) ↔ _
  rw [h.mem_invariant]
  apply forall_congr' fun g => ?_
  have eq : X.diag σ g (into A X x) = into A X (TensorProduct.map (σ g) (X.ρ g) x) := by
    induction x using TensorProduct.inductionOn with
    | tmul => rw [into_tmul, TensorProduct.map_tmul, into_tmul, FRep.diag_tmul]
    | add _ _ i j => rw [map_add, map_add, map_add, map_add, i, j]
  rw [eq]
  exact (into A X).injective.eq_iff

theorem admissible_iff_finrank : X.Admissible σ ↔ finrank K (h.invariant X) = finrank k X := by
  let S := Submodule.span A (h.invariant X : Set (A ⊗[k] X))
  rw [← (h.invariant_info X).2.2, Submodule.eq_top_iff']
  constructor
  · intro adm x
    suffices ∀ y : PT k k X A, (into A X).symm y ∈ S from
      (into A X).symm_apply_apply x ▸ this (into A X x)
    intro y
    induction y using adm.induction with
    | add _ _ hy hz => rw [map_add]; exact S.add_mem hy hz
    | period a y hy =>
      obtain ⟨z, rfl⟩ := (into A X).surjective y
      rw [← into_smul, LinearEquiv.symm_apply_apply]
      exact S.smul_mem _ (Submodule.subset_span ((h.into_period X z).mp hy))
  · intro sp
    apply FRep.admissible_iff.mpr
    intro y
    obtain ⟨z, rfl⟩ := (into A X).surjective y
    induction sp z using Submodule.span_induction with
    | mem z hz => exact FRep.mem_periodSpan ((h.into_period X z).mpr hz)
    | zero => rw [map_zero]; exact (X.periodSpan σ).zero_mem
    | add _ _ _ _ i j => rw [map_add]; exact (X.periodSpan σ).add_mem i j
    | smul _ _ _ i => rw [into_smul]; exact FRep.periodSpan_rmul _ i

end RegularAction

namespace FRep

variable {p : ℕ} [Fact p.Prime] [PeriodRings] [PeriodRingFacts]
    {G : Type} [Group G] {i : G →* Gp p} (hi : IsOpen (Set.range i))
    {E : Type} [Field E] [Algebra ℚ_[p] E] [FiniteDimensional ℚ_[p] E] (X : FRep E G)

include hi in
theorem regularDR : RegularAction (BdR.rep i)
    (IsScalarTower.toAlgHom ℚ_[p] (fixedBase i) (BdR p)) := BdR.regular hi

/-- The ordinary tensor product definition of the space of de Rham periods. -/
def invariantDR :
    Submodule (fixedBase i) (BdR p ⊗[ℚ_[p]] (X.restrictScalars ℚ_[p])) :=
  (regularDR hi).invariant (X.restrictScalars ℚ_[p])

theorem mem_invariantDR (x : BdR p ⊗[ℚ_[p]] (X.restrictScalars ℚ_[p])) :
    x ∈ X.invariantDR hi ↔ ∀ g, TensorProduct.map (BdR.rep i g)
      ((X.restrictScalars ℚ_[p]).ρ g) x = x := Iff.rfl

theorem invariantDR_finite :
    FiniteDimensional (fixedBase i) (X.invariantDR hi) ∧
    finrank (fixedBase i) (X.invariantDR hi) ≤ finrank ℚ_[p] (X.restrictScalars ℚ_[p]) := by
  obtain ⟨a, b, _⟩ := (regularDR hi).invariant_info (X.restrictScalars ℚ_[p])
  exact ⟨a, b⟩

/-- The dimension criterion. -/
theorem dRAdmissible_iff_finrank :
    X.DRAdmissible i ↔
      finrank (fixedBase i) (X.invariantDR hi) = finrank ℚ_[p] (X.restrictScalars ℚ_[p]) :=
  (X.admissible_restrict_iff ℚ_[p] _).symm.trans
    ((regularDR hi).admissible_iff_finrank (X.restrictScalars ℚ_[p]))

end FRep

end OAI.NumberTheory.Langlands
