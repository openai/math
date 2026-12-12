module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.ProductFormula
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Sector.Defs
import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.View.Push
import OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Arch.Word
import OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Sector.Basic

/-!
# Product formula comparison of pressures

Shift the score of a graded array down (or up, depending on sign)
proportionally to a weight making the coefficients absolutely summable.
Then compare the new cold pressure and the old pressure at a finite family
of thermal places. As in ERH §11.3, apply the arithmetic price comparison
to a single common sector.
-/

public section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Arch

open NumberField OAI.NumberTheory.Transcendence Arith Tensor

variable {K A : Type} [Field K] [NumberField K] [Field A]

section View
variable {X : Type} {V : View Plane X}

/-- Product formula applies also to sparse layouts described by separating views. -/
theorem pf_view {H : ColdPrice A} {i : K →+* A} (pf : H.ProductFormulaAt i)
    [Finite X] (sep : V.Separates)
    {T : X → K} (hne : T ≠ 0) (hint : ∀ x, IsIntegral ℤ (T x))
    (s : Finset (FinPlace K)) {τ : ℝ} (hτ : 0 < τ) :
    ∃ P : ∀ v : s, H.Sample i τ v,
      0 ≤ (∑ v : s, v.val.place.weight *
        (((P v).price.cost V (i ∘ T)).unbotD 0 - (H.cost V (i ∘ T)).unbotD 0)) +
        τ * Price.arch T := by
  have ne : V.expand T ≠ 0 := (sep.expand_eq_zero T).not.mpr hne
  have int : ∀ y, IsIntegral ℤ (V.expand T y) := by
    intro y
    by_cases hy : y ∈ Set.range V.encode
    · obtain ⟨x, rfl⟩ := hy
      rw [sep.expand_encode T]
      exact hint x
    · rw [V.expand_of_notMem T hy]
      exact isIntegral_zero
  have arch : Price.arch T = Price.arch (V.expand T) := by
    unfold Price.arch Price.archEu
    let := Fintype.ofFinite X
    let := Fintype.ofFinite V.Space
    refine Finset.sum_congr rfl fun v _ =>
      congrArg (fun x => (Place.inf v).weight * Real.log (Real.sqrt x)) ?_
    rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype]
    exact Fintype.sum_of_injective V.encode sep.injective _ _
      (fun y hy => by simp [V.expand_of_notMem T hy]) (fun x => by rw [sep.expand_encode T])
  unfold Price.cost
  rw [V.expand_hom i T, arch]
  exact pf V.layout ne int s hτ

end View

open Graded
variable {L X I : Type} [Finite L] [Finite X] [Finite I]

private theorem pf_arithmetic {V : Type} [Fintype V]
    (w : V → ℝ) (hw : ∀ v, 0 ≤ w v) (M : ℝ) (hM : M = ∑ v, w v)
    (n : ℝ) (hn : 0 < n) (C c arch τ : ℝ)
    (hτ : 0 ≤ τ) (harch : arch ≤ n * C + c)
    (cost neg pos negPrice : ℝ) (thermal posPrice : V → ℝ)
    (hpf : 0 ≤ (∑ v, w v * (thermal v - cost)) + τ * arch)
    (hneg : M * (n * negPrice) ≤ M * (cost + neg) + τ * n)
    (hsco : M * (pos - neg) = τ * c)
    (hprice : ∀ v, (thermal v + pos) / n ≤ posPrice v) :
    M * negPrice ≤ (∑ v, w v * posPrice v) + τ * (C + 1) := by
  apply le_of_mul_le_mul_left _ hn
  have hp : ∑ v, w v * thermal v + M * pos ≤ n * ∑ v, w v * posPrice v := by
    rw [hM, Finset.sum_mul, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun v _ => ?_
    rw [← mul_add, mul_comm n, mul_assoc]
    exact mul_le_mul_of_nonneg_left ((div_le_iff₀ hn).mp (hprice v)) (hw v)
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, ← hM] at hpf
  linarith [mul_le_mul_of_nonneg_left harch hτ]

/-- Product formula estimate on a graded array. Here `neg` and `pos` are the
systems with and without the score adjustment respectively; `budget` is the
absolute-summability penalty. `r` is the (assumed real) cold pressure;
`q` is the (assumed real) family of pressures for thermal samples. -/
theorem pf_pressure {H : ColdPrice A} {i : K →+* A}
    (pf : H.ProductFormulaAt i)
    (a : L → Deg X I → 𝓞 K) (budget : Deg X I →+ ℝ)
    (hs : ∀ v : InfinitePlace K, Summable fun p : L × Deg X I =>
      v (a p.1 p.2) * Real.exp (-budget p.2)) :
    ∃ C : ℝ, ∀ (s : Finset (FinPlace K)) (M τ : ℝ) (_ : M = ∑ v : s, v.val.place.weight)
      (_ : 0 < M) (_ : 0 < τ)
      (neg pos : Graded A L X I)
      (_ : ∀ n d, neg.sectorView n d = pos.sectorView n d)
      (_ : neg.coeff = fun l d => i (a l d))
      (_ : pos.coeff = fun l d => i (a l d))
      (_ : ∀ d, M * (pos.score d - neg.score d) = τ * budget d)
      (r : ℝ) (q : ∀ v : s, H.Sample i τ v → ℝ)
      (_ : neg.pressure H.toPrice = r)
      (_ : ∀ v P, pos.pressure (P : H.Sample i τ v.val).price = q v P),
      ∃ P : ∀ v : s, H.Sample i τ v,
        M * r ≤ (∑ v, v.val.place.weight * q v (P v)) + τ * C := by
  obtain ⟨C, hC⟩ := arch_words (fun p : L × Deg X I => (a p.1 p.2 : K)) (fun p => budget p.2) hs
  refine ⟨C + 1, ?_⟩
  intro s M τ hm hM hτ neg pos view cn cp score r q hr hq
  -- One sector close to the optimum at the adjusted score
  obtain ⟨n, hn, d, ne, near⟩ :=
    (neg.lt_pressure_iff (p := H.toPrice) (e := ((r - τ / M : ℝ) : EReal))).mp <| by
      rw [hr]
      exact EReal.coe_lt_coe_iff.mpr (sub_lt_self _ (div_pos hτ hM))
  rw [EReal.coe_lt_coe_iff] at near
  have same : pos.sector n d = neg.sector n d := by funext; simp only [sector, cn, cp]
  -- Lift this sector to an integral tensor over the number field
  let T (x : (Fin n → L) × Word n d) : K := ∏ j, (a (x.1 j) (x.2 j) : K)
  have map : i ∘ T = neg.sector n d := by
    funext
    simp only [Function.comp_apply, T, map_prod, sector, cn]
  have ne' : T ≠ 0 := fun h => ne (by rw [← map, h]; ext; simp)
  have int (x) : IsIntegral ℤ (T x) :=
    show T x ∈ (integralClosure ℤ K) from
      prod_mem fun j _ => (a (x.1 j) (x.2 j)).property
  have harch : Price.arch T ≤ n * C + budget d := by
    refine hC n (fun (x : (Fin n → L) × Word n d) j => (x.1 j, x.2 j)) ?_ _ ?_ T (fun _ => rfl) ne'
    · intro x y h
      exact Prod.ext (funext fun j => congrArg Prod.fst (congrFun h j))
        (Word.ext fun j => congrArg Prod.snd (congrFun h j))
    · intro x
      simp only [← map_sum, Word.sum_eq]
  -- Samples may depend on the near-optimal sector
  obtain ⟨P, hP⟩ := pf_view pf (neg.sectorView_separates n d) ne' int s hτ
  rw [map] at hP
  have n_pos : (0 : ℝ) < n := by exact_mod_cast hn
  refine ⟨P, pf_arithmetic (fun v : s => v.val.place.weight) (fun v => v.val.place.weight_pos.le)
    M hm n n_pos C _ _ _ hτ.le harch ((neg.cost H.toPrice n d).unbotD 0) _ _ _
    (fun v => (neg.cost (P v).price n d).unbotD 0) _ hP ?_ (score d) ?_⟩
  · rw [rate, sub_lt_iff_lt_add, div_add_div _ _ n_pos.ne' hM.ne',
      lt_div_iff₀ (mul_pos n_pos hM)] at near
    linarith
  · intro v
    have h := pos.rate_le_pressure (P v).price hn (same.symm ▸ ne)
    simpa only [hq, rate, Graded.cost, same, ← view, EReal.coe_le_coe_iff] using h

end OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Arch
