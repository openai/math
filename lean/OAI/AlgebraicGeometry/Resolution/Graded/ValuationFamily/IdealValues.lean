module

public import OAI.AlgebraicGeometry.Resolution.Graded.MarkedAlgebra.Basic
public import OAI.AlgebraicGeometry.Resolution.Graded.ValuationFamily.Basic
public import OAI.AlgebraicGeometry.Resolution.Simultaneous.CommonMax


open OAI.RingTheory

noncomputable section

namespace OAI.AlgebraicGeometry.Resolution.Graded

universe u

variable {k K : Type u} [Field k] [Field K] [Algebra k K] {s : MarkedAlgebra k K}

namespace ValuationFamily

/-! ## Bounds from list maxima -/

/-- Bounds given by a single generating set and real offset. The two shifted list
values are ordered (`ValuationFamily.value_le`) and both lie between `f` and `f'`. -/
def HasGeneratorBounds (c : ValuationFamily s) (f f' : s.CenteredValuation → ValueField) : Prop :=
  ∃ (a : ℝ) (b : HomogeneousGenerators s),
    (∀ x, f x ≤ algebraMap ℝ ValueField a + b.value x) ∧
    (∀ x, algebraMap ℝ ValueField a + b.max (c.residualValue x) ≤ f' x)

variable {c : ValuationFamily s} {f f' h h' : s.CenteredValuation → ValueField}

namespace HasGeneratorBounds

lemma const (a : ℝ) :
    c.HasGeneratorBounds (fun _ => algebraMap ℝ ValueField a)
      (fun _ => algebraMap ℝ ValueField a) := by
  refine ⟨a, HomogeneousGenerators.single 1 one_ne_zero s.A.one_mem s.weight.homogeneous_one,
    fun x => ?_, fun x => ?_⟩
  · rw [HomogeneousGenerators.value, HomogeneousGenerators.max_single,
      x.valuation.value_one, add_zero]
  · rw [HomogeneousGenerators.max_single, residualValue_one, add_zero]

lemma zero : c.HasGeneratorBounds 0 0 := by
  simpa only [map_zero] using! const (c := c) 0

lemma neg_depth :
    c.HasGeneratorBounds (-MarkedAlgebra.CenteredValuation.depth)
      (-MarkedAlgebra.CenteredValuation.depth) := by
  refine ⟨0, HomogeneousGenerators.boundary s, fun x => ?_, fun x => ?_⟩
  · rw [Pi.neg_apply, map_zero, zero_add, HomogeneousGenerators.value_boundary]
  · rw [map_zero, zero_add, c.mark_shared x, HomogeneousGenerators.value_boundary, Pi.neg_apply]

lemma entry {t : K} (ht : t ∈ s.A) :
    c.HasGeneratorBounds (fun x => (s.tilt x).value t) (fun x => (c.valuation x).value t) := by
  by_cases ht0 : t = 0
  · simp only [ht0, LogValuation.value_zero]
    exact zero
  obtain ⟨a, ha⟩ := s.weight.value_real t
  refine ⟨a, HomogeneousGenerators.single (s.weight.lead t) (s.weight.lead_ne_zero ht0)
    (s.weight.lead_mem ht) (s.weight.homogeneous_lead t), fun x => ?_, fun x => ?_⟩
  · rw [ha, HomogeneousGenerators.value, HomogeneousGenerators.max_single, ← s.tilt_value]
  · rw [ha, HomogeneousGenerators.max_single, residualValue_lead, residualValue, add_sub_cancel]

lemma weaken (hf : c.HasGeneratorBounds f f') (h₁ : h ≤ f) (h₂ : f' ≤ h') :
    c.HasGeneratorBounds h h' := by
  obtain ⟨a, b, l, u⟩ := hf
  exact ⟨a, b, fun x => (h₁ x).trans (l x), fun x => (u x).trans (h₂ x)⟩

lemma add (hf : c.HasGeneratorBounds f f') (hh : c.HasGeneratorBounds h h') :
    c.HasGeneratorBounds (f + h) (f' + h') := by
  obtain ⟨a, b, l, u⟩ := hf
  obtain ⟨e, d, l', u'⟩ := hh
  refine ⟨a + e, b.product d, fun x => ?_, fun x => ?_⟩
  · rw [map_add, HomogeneousGenerators.value,
      HomogeneousGenerators.max_product _ _ x.valuation.value_mul, add_add_add_comm]
    exact add_le_add (l x) (l' x)
  · rw [map_add, HomogeneousGenerators.max_product _ _ (c.residualValue_mul x), add_add_add_comm]
    exact add_le_add (u x) (u' x)

lemma nsmul (hf : c.HasGeneratorBounds f f') (n : ℕ) : c.HasGeneratorBounds (n • f) (n • f') := by
  induction n with
  | zero =>
    rw [zero_smul, zero_smul]
    exact zero
  | succ n ih =>
    rw [succ_nsmul, succ_nsmul]
    exact ih.add hf

lemma sup (hf : c.HasGeneratorBounds f f') (hh : c.HasGeneratorBounds h h') :
    c.HasGeneratorBounds (f ⊔ h) (f' ⊔ h') := by
  obtain ⟨a, b, l, u⟩ := hf
  obtain ⟨e, d, l', u'⟩ := hh
  rcases lt_trichotomy a e with hae | rfl | hea
  · exact ⟨e, d,
      fun x => sup_le ((l x).trans (b.offset_le d hae x)) (l' x),
      fun x => le_sup_of_le_right (u' x)⟩
  · refine ⟨a, b.union d, fun x => ?_, fun x => ?_⟩
    · rw [HomogeneousGenerators.value, HomogeneousGenerators.max_union, add_sup]
      exact sup_le_sup (l x) (l' x)
    · rw [HomogeneousGenerators.max_union, add_sup]
      exact sup_le_sup (u x) (u' x)
  · exact ⟨a, b,
      fun x => sup_le (l x) ((l' x).trans (d.offset_le b hea x)),
      fun x => le_sup_of_le_left (u x)⟩

/-- If both bounds coincide then the list value is shared. The list has value
zero at any basepoint away from the boundary, so this coincident function
minus its value at such a point is *exactly* the list value. -/
lemma exists_sharedMaximum (hf : c.HasGeneratorBounds f f) {x₀ : s.CenteredValuation}
    (hx₀ : x₀.depth = 0) :
    ∃ b, c.HasSharedMaximum b ∧ ∀ x, f x - f x₀ = b.value x := by
  obtain ⟨a, b, l, u⟩ := hf
  have shared : c.HasSharedMaximum b := fun x =>
    le_antisymm ((add_le_add_iff_left _).mp ((u x).trans (l x))) (c.value_le b x)
  refine ⟨b, shared, ?_⟩
  have eqn (x : s.CenteredValuation) : f x = algebraMap ℝ ValueField a + b.value x := by
    refine le_antisymm (l x) ?_
    rw [← shared x]
    exact u x
  intro x
  rw [eqn x, eqn x₀, shared.value_eq_zero x₀ hx₀, add_zero, add_sub_cancel_left]

end HasGeneratorBounds

/-! ## Clearing denominators -/

/-- Clear denominators: bounds bounded after integer scaling and adding
a bounded *diagonal* offset function (itself from a shared list). -/
def HasScaledBounds (c : ValuationFamily s) (f f' : s.CenteredValuation → ValueField) : Prop :=
  ∃ n : ℕ, 0 < n ∧ ∃ d, c.HasGeneratorBounds d d ∧ c.HasGeneratorBounds (n • f + d) (n • f' + d)

lemma HasGeneratorBounds.hasScaledBounds (hf : c.HasGeneratorBounds f f') :
    c.HasScaledBounds f f' :=
  ⟨1, Nat.zero_lt_one, 0, HasGeneratorBounds.zero, by rwa [one_smul, one_smul, add_zero, add_zero]⟩

namespace HasScaledBounds

lemma weaken (hf : c.HasScaledBounds f f') (h₁ : h ≤ f) (h₂ : f' ≤ h') :
    c.HasScaledBounds h h' := by
  obtain ⟨n, hn, d, hd, hf⟩ := hf
  exact ⟨n, hn, d, hd, hf.weaken
    (add_le_add_left (nsmul_le_nsmul_right h₁ n) d)
    (add_le_add_left (nsmul_le_nsmul_right h₂ n) d)⟩

lemma neg (hf : c.HasScaledBounds f f) : c.HasScaledBounds (-f) (-f) := by
  obtain ⟨n, hn, d, hd, hf⟩ := hf
  refine ⟨n, hn, n • f + d, hf, ?_⟩
  rwa [smul_neg, neg_add_cancel_left]

/-- Two pairs of scaled bounds admit common denominators (scale and function). -/
lemma exists_common_scale (hf : c.HasScaledBounds f f') (hh : c.HasScaledBounds h h') :
    ∃ n : ℕ, 0 < n ∧ ∃ d, c.HasGeneratorBounds d d ∧ c.HasGeneratorBounds (n • f + d) (n • f' + d) ∧
      c.HasGeneratorBounds (n • h + d) (n • h' + d) := by
  obtain ⟨n, hn, d, hd, hf⟩ := hf
  obtain ⟨m, hm, e, he, hh⟩ := hh
  refine ⟨m * n, Nat.mul_pos hm hn, m • d + n • e, (hd.nsmul m).add (he.nsmul n), ?_, ?_⟩
  · simpa only [smul_add, add_assoc, mul_smul] using (hf.nsmul m).add (he.nsmul n)
  · rw [Nat.mul_comm, add_comm (m • d)]
    simpa only [smul_add, add_assoc, mul_smul] using (hh.nsmul n).add (hd.nsmul m)

lemma add (hf : c.HasScaledBounds f f') (hh : c.HasScaledBounds h h') :
    c.HasScaledBounds (f + h) (f' + h') := by
  obtain ⟨n, hn, d, hd, hf, hh⟩ := hf.exists_common_scale hh
  refine ⟨n, hn, d + d, hd.add hd, ?_⟩
  rw [smul_add, smul_add,
    add_add_add_comm (n • f), add_add_add_comm (n • f')]
  exact hf.add hh

lemma sup (hf : c.HasScaledBounds f f') (hh : c.HasScaledBounds h h') :
    c.HasScaledBounds (f ⊔ h) (f' ⊔ h') := by
  obtain ⟨n, hn, d, hd, hf, hh⟩ := hf.exists_common_scale hh
  refine ⟨n, hn, d, hd, ?_⟩
  have hm : Monotone (fun x : ValueField => n • x) := fun _ _ le => nsmul_le_nsmul_right le n
  have dist (u v : s.CenteredValuation → ValueField) : n • (u ⊔ v) = n • u ⊔ n • v :=
    funext fun x => hm.map_sup (u x) (v x)
  rw [dist, dist, sup_add, sup_add]
  exact hf.sup hh

lemma smul (hf : c.HasScaledBounds f f') {q : ℚ} (hq : 0 ≤ q) :
    c.HasScaledBounds (q • f) (q • f') := by
  obtain ⟨n, hn, d, hd, hf⟩ := hf
  obtain ⟨m, hm⟩ : ∃ m : ℕ, (q.den : ℚ) * q = m := by
    refine ⟨q.num.toNat, ?_⟩
    rw [q.den_mul_eq_num]
    exact_mod_cast (Int.toNat_of_nonneg (Rat.num_nonneg.mpr hq)).symm
  refine ⟨n * q.den, Nat.mul_pos hn q.den_pos, m • d, hd.nsmul m, ?_⟩
  have scale (u : s.CenteredValuation → ValueField) :
      (n * q.den) • (q • u) + m • d = m • (n • u + d) := by
    rw [mul_smul, ← Nat.cast_smul_eq_nsmul ℚ q.den, ← mul_smul (q.den : ℚ), hm,
      Nat.cast_smul_eq_nsmul, smul_comm n m, smul_add]
  rw [scale, scale]
  exact hf.nsmul m

/-! ## Bounds for tropical expressions -/

lemma param {p : s.CenteredValuation → ValueField} (hp : p ∈ s.parameters) :
    c.HasScaledBounds p p := by
  rcases hp with rfl | ⟨t, rfl⟩
  · simpa only [neg_neg] using (HasGeneratorBounds.neg_depth (c := c)).hasScaledBounds.neg
  · obtain ⟨a, ha⟩ := s.weight.value_real t
    simpa only [ha] using (HasGeneratorBounds.const (c := c) a).hasScaledBounds

lemma of_tropicalBounds (hf : Simultaneous.TropicalBounds Set.univ s.parameters
    (fun (t : s.A) (x : s.CenteredValuation) => (s.tilt x).value (t : K))
    (fun (t : s.A) (x : s.CenteredValuation) => (c.valuation x).value (t : K))
    f f') :
    c.HasScaledBounds f f' := by
  induction hf with
  | zero => exact HasGeneratorBounds.zero.hasScaledBounds
  | param hp => exact param hp
  | entry t => exact (HasGeneratorBounds.entry t.property).hasScaledBounds
  | add _ _ ih jh => exact ih.add jh
  | max _ _ ih jh => exact ih.sup jh
  | smul_of_nonneg _ hq ih => exact ih.smul hq
  | neg _ ih => exact ih.neg
  | weaken _ l u ih =>
    exact ih.weaken (fun x => l x (Set.mem_univ x)) (fun x => u x (Set.mem_univ x))

end HasScaledBounds

/-- From common-maxima formulas to actual shared lists. -/
public theorem hasIdealValues_of_commonMax (c : ValuationFamily s)
    (hc : ∀ {t}, t ∈ s.A →
      Simultaneous.CommonMax Set.univ s.parameters
        (fun (r : s.A) (x : s.CenteredValuation) => (s.tilt x).value (r : K))
        (fun (r : s.A) (x : s.CenteredValuation) => (c.valuation x).value (r : K))
        (fun x => (c.valuation x).value t)) :
    c.HasIdealValues := by
  intro t ht
  obtain ⟨n, hn, d, hd, h⟩ := HasScaledBounds.of_tropicalBounds (hc ht)
  obtain ⟨x₀, hx₀⟩ := s.exists_depth_eq_zero
  obtain ⟨b, shared, hb⟩ := h.exists_sharedMaximum hx₀
  obtain ⟨b', shared', hb'⟩ := hd.exists_sharedMaximum hx₀
  refine ⟨n, by exact_mod_cast hn, b, b', shared, shared', fun x => ?_⟩
  rw [residualValue, ← c.eq_weight_of_depth_zero x₀ hx₀ ht, natCast_zsmul, ← hb x, ← hb' x]
  simp only [Pi.add_apply, Pi.smul_apply]
  rw [add_sub_add_comm, add_sub_cancel_right, smul_sub]

end ValuationFamily

end OAI.AlgebraicGeometry.Resolution.Graded
