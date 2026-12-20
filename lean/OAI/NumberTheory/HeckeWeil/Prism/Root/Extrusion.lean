module

public import OAI.NumberTheory.HeckeWeil.Prism.Root.Regular
public import OAI.NumberTheory.HeckeWeil.Prism.Root.Hinge

@[expose] public noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Prism.Insertion

open T MvPolynomial MeasureTheory

local notation "PairS" => Pair Site

variable {K : Type} [Field K] {T : Tariff K} [Quiet T]
variable (P : Price Site T)
variable {Y I : Type}

/-- A complete tap family includes the coordinate forms at
their row pairs. -/
def Full (r : Y → PairS) (a : I → PairS) (A : I → Y → ℤ) : Prop :=
  ∀ y, ∃ i, a i = r y ∧ A i = coord y

/-- Duplicate placements with the second copy translated by `d`. -/
def extrude (a : I → PairS) (d : PairS) : I ⊕ I → PairS :=
  Sum.elim a (fun i => a i + d)

lemma Regular.extrude {r : Y → PairS} {a : I → PairS} {A : I → Y → ℤ}
    (h : Regular r a A) {d : PairS} (hd : d.b < 0) :
    Regular r (extrude a d) (Sum.elim A A) :=
  h.join fun i y hy => .inr (by
    rw [Pair.add_b]
    exact (add_lt_of_neg_right _ hd).trans_le (h i y hy).le)

private lemma halved {V : Type} [AddCommGroup V] [Module ℝ V] {x y z : V}
    (h : y + z = x + x) :
    (1 / 2 : ℝ) • y + (1 / 2 : ℝ) • z = x := by
  rw [← smul_add, h, smul_add, ← add_smul]
  norm_num

private lemma bounded_doubles {α : Type} (f : α → ℝ) (b c : ℝ)
    (h : ∀ x, b ≤ f x ∧ f x ≤ c ∧ ∃ y, f y = f x + f x)
    (x : α) : f x = 0 := by
  have hu : BddAbove (Set.range f) := ⟨c, by rintro _ ⟨i, rfl⟩; exact (h i).2.1⟩
  have hl : BddBelow (Set.range f) := ⟨b, by rintro _ ⟨i, rfl⟩; exact (h i).1⟩
  have : Nonempty α := ⟨x⟩
  have hu' : ⨆ i, f i ≤ (⨆ i, f i) / 2 := by
    apply ciSup_le
    intro i
    obtain ⟨j, hj⟩ := (h i).2.2
    linarith [le_ciSup hu j]
  have hl' : (⨅ i, f i) / 2 ≤ ⨅ i, f i := by
    apply le_ciInf
    intro i
    obtain ⟨j, hj⟩ := (h i).2.2
    linarith [ciInf_le hl j]
  linarith [le_ciSup hu x, ciInf_le hl x]

variable [SaleAPI] [Fintype Y] [Fintype I]

variable (r : Y → PairS) (a : I → PairS) (A : I → Y → ℤ)

private def E (d : PairS) : EReal :=
  cost P r (extrude a d) (Sum.elim A A)

private def H (Y : Type) [Fintype Y] (d : PairS) : ℝ :=
  Fintype.card Y * ∫ p, (d p)⁺ ∂bose 0

private lemma E_zero : E P r a A 0 = cost P r a A := by
  apply le_antisymm
  · apply cost_mono_reindex P
    rintro (i | i)
    · exact ⟨i, rfl, rfl⟩
    · exact ⟨i, (add_zero _).symm, rfl⟩
  · exact cost_mono_reindex P fun i => ⟨.inl i, rfl, rfl⟩

private lemma half_cost (r₁ r₂ : Y → PairS) (a₁ a₂ : I → PairS) :
    cost P ((1 / 2 : ℝ) • r₁ + (1 / 2 : ℝ) • r₂) ((1 / 2 : ℝ) • a₁ + (1 / 2 : ℝ) • a₂) A ≤
      (↑(1 / 2 : ℝ) : EReal) * cost P r₁ a₁ A + (↑(1 / 2 : ℝ) : EReal) * cost P r₂ a₂ A :=
  cost_convex P r₁ a₁ A r₂ a₂ (by norm_num) (by norm_num) (by norm_num)

private lemma E_midpoint (d : PairS)
    (r₁ r₂ : Y → PairS) (a₁ a₂ : I → PairS) (d₁ d₂ : PairS)
    (hr : r₁ + r₂ = r + r) (ha : a₁ + a₂ = a + a) (hd : d₁ + d₂ = d + d) :
    E P r a A d + E P r a A d ≤ E P r₁ a₁ A d₁ + E P r₂ a₂ A d₂ := by
  have he : extrude a₁ d₁ + extrude a₂ d₂ = extrude a d + extrude a d := by
    funext i
    cases i with
    | inl i => exact congrFun ha i
    | inr i =>
      have h : a₁ i + a₂ i = a i + a i := congrFun ha i
      simp only [extrude, Pi.add_apply, Sum.elim_inr]
      rw [add_add_add_comm, h, hd, add_add_add_comm]
  have hh : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have h := half_cost P (Sum.elim A A) r₁ r₂ (extrude a₁ d₁) (extrude a₂ d₂)
  rw [halved hr, halved he] at h
  have eq (p : EReal) : (↑(1 / 2 : ℝ) : EReal) * p + (↑(1 / 2 : ℝ) : EReal) * p = p := by
    rw [← EReal.right_distrib_of_nonneg (EReal.coe_nonneg.mpr hh) (EReal.coe_nonneg.mpr hh),
      ← EReal.coe_add]
    norm_num
  have h' := add_le_add h h
  rw [add_add_add_comm, eq, eq] at h'
  exact h'

private lemma E_double [Price.ScoreRules] (h : Full r a A) (d : PairS) :
    E P r a A (d + d) + cost P r a A = E P r a A d + E P r a A d := by
  apply le_antisymm
  · -- Add the second layer. Since the first layer is a translated
    -- copy of the complete initial list, the increment is bounded
    -- by the cost of adding the first layer.
    have inc := incremental_cost (fun y => r y + d) (fun i => a i + d) A
      (fun i => a i + d + d) A (tab P r (extrude a d) (Sum.elim A A)) X
      (fun y => by
        obtain ⟨i, hi, hi'⟩ := h y
        rw [← lin_coord y X]
        exact model_taps_of_mem ⟨.inr i, congrArg (· + d) hi, hi'⟩)
      (fun i => model_taps_of_mem ⟨.inr i, rfl, rfl⟩)
      (roots K K r)
    have e : Sum.elim (fun i => a i + d) (fun i => a i + d + d) =
        fun k => extrude a d k + d := by funext k; cases k <;> rfl
    rw [model_addTaps, tab_price, tab_price, e, cost_translate P, cost_translate P] at inc
    refine le_trans (add_le_add_left (cost_mono_reindex P ?_) _) inc
    rintro (i | i)
    · exact ⟨.inl (.inl i), rfl, rfl⟩
    · exact ⟨.inr i, add_assoc _ _ _, rfl⟩
  · rw [← E_zero P r a A]
    exact E_midpoint P r a A d r r a a (d + d) 0 rfl rfl (add_zero _)

variable [WidthRules] [Price.ScoreRules] [KernelAPI]

private lemma H_wires {d : PairS} (hd : d.b < 0) :
    (↑(H Y d) : EReal) =
      cost P r (fun p : Σ _ : Y, Unit => r p.1 + d) (fun p => coord p.1) := by
  rw [diagonal P r (fun y (_ : Unit) => r y + d)]
  simp_rw [wire P _ _ hd]
  simp [H, EReal.nsmul_eq_mul]

omit [SaleAPI] [WidthRules] [Price.ScoreRules] in
private lemma H_double {d : PairS} (hd : d.b < 0) :
    H Y (d + d) = H Y d + H Y d := by
  have e (x : ℝ) : (x + x)⁺ = x⁺ + x⁺ := by
    rw [← two_mul, ← two_mul]
    change max _ 0 = _ * max _ 0
    simpa only [mul_zero] using (mul_max_of_nonneg x 0 (by norm_num : (0 : ℝ) ≤ 2)).symm
  simp only [H, Pair.add_apply, e]
  have hi := integrable_pair_bose 0 hd
  rw [integral_add hi hi, mul_add]

-- Lower bound by keeping the shifted coordinate taps.
private lemma H_le (h : Full r a A) {d : PairS} (hd : d.b < 0) :
    (↑(H Y d) : EReal) ≤ E P r a A d := by
  rw [H_wires P r hd]
  refine cost_mono_reindex P fun p => ?_
  obtain ⟨i, hi, hi'⟩ := h p.1
  exact ⟨.inr i, congrArg (· + d) hi, hi'⟩

-- At zero base placements, this is also an upper bound:
-- all other taps are redundant.
private lemma E_collapsed {d : PairS} (hd : d.b < 0) :
    E P 0 0 A d ≤ (↑(H Y d) : EReal) := by
  rw [H_wires P 0 hd]
  apply cost_mono P
  rintro (i | i)
  · exact combo_has _ (fun y => model_row P _ _ _ y)
  · refine combo_has _ fun y => ?_
    rw [← lin_coord y X]
    exact model_taps_of_mem ⟨⟨y, ()⟩, rfl, rfl⟩

-- At the placements midway between doubled base (with shift zero)
-- and zero base with doubled shift, we get an upper bound
-- of H plus a constant.
private lemma E_bound {d : PairS} (hd : d.b < 0) :
    E P r a A d + E P r a A d ≤
      cost P (r + r) (a + a) A + (↑(H Y d + H Y d) : EReal) := by
  rw [← H_double (Y := Y) hd]
  apply (E_midpoint P r a A d (r + r) 0 (a + a) 0 0 (d + d)
    (add_zero _) (add_zero _) (zero_add _)).trans
  rw [E_zero P]
  exact add_le_add_right (E_collapsed P A (add_neg hd hd)) _

/-- Extrusion: a shift with negative intercept increases the
cost by the hinge integral times the number of rows. -/
lemma cost_extrude (hreg : Regular r a A) (h : Full r a A)
    {d : PairS} (hd : d.b < 0) :
    cost P r (extrude a d) (Sum.elim A A) =
      cost P r a A +
        (↑(Fintype.card Y * ∫ p, (d p)⁺ ∂bose 0) : EReal) := by
  obtain ⟨b, hb⟩ := exists_cost P hreg
  have hreg' : Regular (r + r) (a + a) A := by
    intro i y hy
    rcases hreg i y hy with he | hlt
    · left
      simp [he]
    · exact .inr (add_lt_add hlt hlt)
  obtain ⟨c, hc⟩ := exists_cost P hreg'
  choose f hf using fun x : {x : PairS // x.b < 0} =>
    show ∃ v : ℝ, E P r a A x = v from exists_cost P (hreg.extrude x.prop)
  change E P r a A d = _ + (↑(H Y d) : EReal)
  rw [hb, ← EReal.coe_add, hf ⟨d, hd⟩, EReal.coe_eq_coe_iff, ← sub_eq_zero]
  refine bounded_doubles (fun x => f x - (b + H Y x)) (-b) (c / 2 - b) ?_ ⟨d, hd⟩
  intro x
  refine ⟨?_, ?_, ?_⟩
  · have lo := H_le P r a A h x.prop
    rw [hf x, EReal.coe_le_coe_iff] at lo
    linarith
  · have hi := E_bound P r a A x.prop
    rw [hf x, hc, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff] at hi
    linarith
  · let y : {y : PairS // y.b < 0} := ⟨x.val + x.val, add_neg x.prop x.prop⟩
    refine ⟨y, ?_⟩
    have he := E_double P r a A h x
    change E P r a A y + _ = _ at he
    rw [hf y, hb, hf x, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_eq_coe_iff] at he
    have he' : H Y y = H Y x + H Y x := H_double (Y := Y) x.prop
    linarith

end OAI.NumberTheory.HeckeWeil.Prism.Insertion
