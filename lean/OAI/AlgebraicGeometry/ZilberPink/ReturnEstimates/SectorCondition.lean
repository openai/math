module

public import OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates.Cost
public import OAI.NumberTheory.Transcendence.Arith.AlgHeight.Mv

/-!
# Sector safety: definition and packaging

The fixed open sectors, being semialgebraic over algebraic numbers, have
finite Safe cost. This cost propagates easily to products. We need it
limited even in nonstandard worlds; will charge as an instrument cost.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates

open Set Filter Topology MvPolynomial OAI.NumberTheory.Transcendence

variable {ι κ : Type}

def flatten (x : ι → ℂ) : ι ⊕ ι → ℝ :=
  Sum.elim (Complex.re ∘ x) (Complex.im ∘ x)

/-- Test equivalence for real semialgebraic membership. As in PeriodBounds.ReturnBounds.Heights.Sampling,
here in the simpler case of integer polynomials. -/
def SignEq (d : ℝ) (x y : ι → ℝ) : Prop :=
  ∀ p : MvPolynomial ι ℤ, Arith.IntMvSize d d p →
    SignType.sign (aeval x p) = SignType.sign (aeval y p)

/-- `U` is open along `A`, sign-testable, with radius lower bound on algebraic samples.
Only `A ∩ U` matters. -/
structure Safe [Fintype ι] (c : ℕ) (A U : Set (ι → ℂ)) : Prop where
  openAlong {x} : x ∈ A → x ∈ U → U ∈ 𝓝[A] x
  table {x y} : x ∈ A → y ∈ A → SignEq c (flatten x) (flatten y) → x ∈ U → y ∈ U
  margin {x y} {d : ℝ} : x ∈ A → y ∈ A → 2 ≤ d → (∀ i, Cost d d (x i)) →
    dist y x < Real.exp (-(d^c)) → x ∈ U → y ∈ U

/-- Integer version of `Arith.MvSize.rename` (proof adaptation). -/
theorem intSize_rename {d h : ℝ} {p : MvPolynomial κ ℤ} (hp : Arith.IntMvSize d h p)
    {idx : κ → ι} (hidx : Function.Injective idx) :
    Arith.IntMvSize d h (rename idx p) := by
  refine ⟨(Nat.cast_le.mpr (totalDegree_rename_le ..)).trans hp.deg, fun i ↦ ?_⟩
  change ‖AddMonoidAlgebra.coeff (rename idx p) i‖ ≤ _
  by_cases hi : i ∈ range (Finsupp.mapDomain idx)
  · obtain ⟨j, rfl⟩ := hi
    rw [coeff_rename_mapDomain _ hidx]
    exact hp.coeff _
  · rw [coeff_rename_eq_zero idx p i (fun j hj ↦ (hi ⟨j, hj⟩).elim), norm_zero]
    exact (Real.exp_pos _).le

theorem SignEq.mono {d d' : ℝ} {x y : ι → ℝ} (h : SignEq d x y) (hle : d' ≤ d) :
    SignEq d' x y :=
  fun p hp ↦ h p (hp.mono hle hle)

theorem SignEq.pull {d : ℝ} {x y : ι → ℝ} (h : SignEq d x y)
    {idx : κ → ι} (hidx : Function.Injective idx) :
    SignEq d (x ∘ idx) (y ∘ idx) :=
  fun _ hp ↦ by simpa only [aeval_rename] using h _ (intSize_rename hp hidx)

theorem flatten_pre (x : ι → ℂ) (idx : κ → ι) :
    flatten (x ∘ idx) = flatten x ∘ Sum.map idx idx := by
  funext j
  cases j <;> rfl

namespace Safe

variable [Fintype ι] {c : ℕ} {A A' U V : Set (ι → ℂ)}

theorem pull (h : Safe c A U) [Fintype κ] {B : Set (κ → ℂ)}
    {idx : ι → κ} (hidx : Function.Injective idx)
    (hmap : MapsTo (fun x ↦ x ∘ idx) B A) :
    Safe c B ((fun x ↦ x ∘ idx) ⁻¹' U) where
  openAlong hx hxU :=
    let hc : Continuous (fun x : κ → ℂ ↦ x ∘ idx) := continuous_pi fun _ ↦ continuous_apply _
    hc.continuousAt.continuousWithinAt.tendsto_nhdsWithin hmap (h.openAlong (hmap hx) hxU)
  table hx hy he := h.table (hmap hx) (hmap hy) (by
    simpa only [flatten_pre] using he.pull (Sum.map_injective.mpr ⟨hidx, hidx⟩))
  margin hx hy hd hc hr := h.margin (hmap hx) (hmap hy) hd (fun _ ↦ hc _) <|
    (dist_pi_lt_iff (Real.exp_pos _)).mpr fun _ ↦ (dist_pi_lt_iff (Real.exp_pos _)).mp hr _

theorem mono (h : Safe c A U) {c' : ℕ} (hle : c ≤ c') : Safe c' A U where
  openAlong := h.openAlong
  table hx hy he := h.table hx hy (he.mono (Nat.cast_le.mpr hle))
  margin hx hy hd hc hr :=
    h.margin hx hy hd hc <| hr.trans_le <| Real.exp_le_exp.mpr <|
      neg_le_neg <| pow_le_pow_right₀ (one_le_two.trans hd) hle

theorem monoA (h : Safe c A U) (hsub : A' ⊆ A) : Safe c A' U :=
  h.pull Function.injective_id hsub

theorem congrU (h : Safe c A U) (he : ∀ x ∈ A, x ∈ U ↔ x ∈ V) : Safe c A V where
  openAlong hx hxV :=
    mem_of_superset (inter_mem self_mem_nhdsWithin (h.openAlong hx ((he _ hx).mpr hxV)))
      (fun _ hmem ↦ (he _ hmem.1).mp hmem.2)
  table hx hy he' hxV := (he _ hy).mp <| h.table hx hy he' ((he _ hx).mpr hxV)
  margin hx hy hd hc hr hxV := (he _ hy).mp <| h.margin hx hy hd hc hr ((he _ hx).mpr hxV)

theorem iInter {α : Sort*} [Finite α] {s : α → Set (ι → ℂ)}
    (h : ∀ i, Safe c A (s i)) : Safe c A (⋂ i, s i) where
  openAlong hx hxS := iInter_mem.mpr fun i ↦ (h i).openAlong hx (mem_iInter.mp hxS i)
  table hx hy he hxS := mem_iInter.mpr fun i ↦ (h i).table hx hy he (mem_iInter.mp hxS i)
  margin hx hy hd hc hr hxS :=
    mem_iInter.mpr fun i ↦ (h i).margin hx hy hd hc hr (mem_iInter.mp hxS i)

end Safe

end OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates
