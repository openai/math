module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDom
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcLTwo

/-!
# A generic pointwise test for integral bounds

Use along the ultrafilter. The filter `lProbe μ` gives a generic point
`x` and a budget `b ≥ 0`. A generic bound `‖f x‖ ≲ r*b` means precisely
an L² bound `≲ r` for strongly measurable fields (norm squared integrable and
L² norm `≲ r`, allowing absolute value on the target scale).
Likewise `‖f x‖ ≲ r*b²` for L¹. The generic bounds can even be used
for nonmeasurable fields.

The point is to be able to use `filter_upwards` then pointwise bound tactics
for estimates involving multiple fields, dispensing with e.g. decomposing an
error into an exact sum of measurable terms. The gauge can allow subpowers.
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

open MeasureTheory Filter

/-- A point supporting L¹ and L² probes: coordinates for the probe filter. -/
structure LProbe (α : Type*) where
  x : ℋ α
  b : ℋ ℝ

variable {α : Type*} [MeasurableSpace α]

namespace LProbe

/-- Index for a basis set: a bounded-mass density and a conull restriction. -/
@[expose] def Test (μ : ℋ (Measure α)) (u : ℋ (α → ℝ)) (p : ℋ (α → Prop)) : Prop :=
  ∃ C : ℝ, Ev ((∀ x, 0 ≤ u x) ∧ Integrable u μ ∧ (∫ x, u x ∂μ) ≤ C ∧ ∀ᵐ x ∂μ, p x)

private theorem zero_test (μ : ℋ (Measure α)) {p : ℋ (α → Prop)}
    (hp : Ev (∀ᵐ x ∂μ, p x)) : Test μ (fun _ => 0) p := by
  refine ⟨0, ?_⟩
  evt [hp]
  exact ⟨fun _ => le_rfl, integrable_zero _ _ _, le_of_eq (integral_zero _ _), hp⟩

private def Pass (μ : ℋ (Measure α)) (P : LProbe α → Prop) : Prop :=
  ∃ (u : ℋ (α → ℝ)) (p : ℋ (α → Prop)), Test μ u p ∧
    ∀ z : LProbe α, Ev (p z.x ∧ √(u z.x) ≤ z.b) → P z

private theorem Pass.mono {μ : ℋ (Measure α)} {P Q : LProbe α → Prop}
    (h : Pass μ P) (g : ∀ z, P z → Q z) : Pass μ Q :=
  let ⟨_, _, ht, h⟩ := h
  ⟨_, _, ht, fun z hz => g z (h z hz)⟩

private theorem Pass.and {μ : ℋ (Measure α)} {P Q : LProbe α → Prop}
    (h : Pass μ P) (g : Pass μ Q) : Pass μ (fun z => P z ∧ Q z) := by
  obtain ⟨u, p, ⟨C, hu⟩, h⟩ := h
  obtain ⟨v, q, ⟨D, hv⟩, g⟩ := g
  refine ⟨fun x => u x + v x, fun x => p x ∧ q x, ⟨C + D, ?_⟩, ?_⟩
  · evt [hu, hv]
    refine ⟨fun x => add_nonneg (hu.1 x) (hv.1 x), hu.2.1.add hv.2.1,
      ?_, hu.2.2.2.and hv.2.2.2⟩
    rw [integral_add hu.2.1 hv.2.1]
    exact add_le_add hu.2.2.1 hv.2.2.1
  · intro z hz
    refine ⟨h z ?_, g z ?_⟩
    · evt [hz, hv]
      exact ⟨hz.1.1, le_trans (Real.sqrt_le_sqrt (le_add_of_nonneg_right (hv.1 _))) hz.2⟩
    · evt [hz, hu]
      exact ⟨hz.1.2, le_trans (Real.sqrt_le_sqrt (le_add_of_nonneg_left (hu.1 _))) hz.2⟩

end LProbe

/-- Filter of generic `(x,b)`, where `b` is large compared to any L²-bounded density at `x`.
See `eventually_lProbe` for a basis. -/
def lProbe (μ : ℋ (Measure α)) : Filter (LProbe α) where
  sets := {s | LProbe.Pass μ (· ∈ s)}
  univ_sets := ⟨_, fun _ => True,
    LProbe.zero_test μ (Ev.all (Eventually.of_forall fun _ => trivial)),
    fun _ _ => trivial⟩
  sets_of_superset h h' := LProbe.Pass.mono h (fun _ hz => h' hz)
  inter_sets h h' := LProbe.Pass.and h h'

theorem eventually_lProbe {μ : ℋ (Measure α)} {P : LProbe α → Prop} :
    (∀ᶠ z in lProbe μ, P z) ↔
    ∃ (u : ℋ (α → ℝ)) (p : ℋ (α → Prop)), LProbe.Test μ u p ∧
      ∀ z : LProbe α, Ev (p z.x ∧ √(u z.x) ≤ z.b) → P z :=
  .rfl

namespace LProbe
variable {μ : ℋ (Measure α)}

theorem test {u : ℋ (α → ℝ)} {p : ℋ (α → Prop)} (h : Test μ u p) :
    ∀ᶠ z in lProbe μ, Ev (p z.x ∧ √(u z.x) ≤ z.b) :=
  eventually_lProbe.mpr ⟨_, _, h, fun _ => id⟩

theorem ae {p : ℋ (α → Prop)} (h : Ev (∀ᵐ x ∂μ, p x)) :
    ∀ᶠ z in lProbe μ, Ev (p z.x) :=
  (test (zero_test μ h)).mono fun _ h => h.mono fun h => h.1

theorem of_ae {p : ℋ (α → Prop)}
    (h : ∀ᶠ z in lProbe μ, Ev (p z.x)) : Ev (∀ᵐ x ∂μ, p x) := by
  obtain ⟨u, q, ⟨_, hu⟩, h⟩ := eventually_lProbe.mp h
  have hq : Ev (∀ x, q x → p x) := Ev.forall_iff.mpr fun x =>
    Ev.imp_iff.mpr fun hx => h ⟨x, √(u x)⟩ (hx.mono fun hx => ⟨hx, le_rfl⟩)
  evt [hu, hq]
  exact hu.2.2.2.mono hq

theorem nonneg (μ : ℋ (Measure α)) :
    ∀ᶠ z in lProbe μ, Ev (0 ≤ z.b) := by
  have h : Ev (∀ᵐ _ : α ∂μ, True) := Ev.all (Eventually.of_forall fun _ => trivial)
  exact (test (zero_test μ (p := fun _ => True) h)).mono fun _ h =>
    h.mono fun h => le_trans (Real.sqrt_nonneg _) h.2

-- Normalize the density, account separately for zero bound via conull restriction.

/-- Exact budget inequality for an integrable weight. -/
theorem le_budget {u : ℋ (α → ℝ)} {r : ℋ ℝ}
    (h : Ev ((∀ x, 0 ≤ u x) ∧ Integrable u μ ∧ √(∫ x, u x ∂μ) ≤ r)) :
    ∀ᶠ z in lProbe μ, Ev (√(u z.x) ≤ r * z.b) := by
  refine eventually_lProbe.mpr
    ⟨fun x => (r ^ 2)⁻¹ * u x, fun x => r = 0 → u x = 0, ⟨1, ?_⟩, ?_⟩
  · evt [h]
    obtain ⟨hu, hi, h⟩ := h
    refine ⟨fun x => mul_nonneg (inv_nonneg.mpr (sq_nonneg _)) (hu x), hi.const_mul _, ?_, ?_⟩
    · rw [integral_const_mul, ← div_eq_inv_mul]
      exact div_le_one_of_le₀ (Real.sqrt_le_iff.mp h).2 (sq_nonneg _)
    · by_cases hr : r = 0
      · have h := (Real.sqrt_le_iff.mp h).2
        rw [hr, sq, zero_mul] at h
        exact ((integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall hu) hi).mp
          (le_antisymm h (integral_nonneg hu))).mono fun _ h _ => h
      · exact Eventually.of_forall fun _ h0 => (hr h0).elim
  · intro z hz
    evt [h, hz]
    rcases (Real.sqrt_le_iff.mp h.2.2).1.eq_or_lt with hr | hr
    · rw [hz.1 hr.symm, ← hr, Real.sqrt_zero, zero_mul]
    · have hh := hz.2
      rw [← div_eq_inv_mul, Real.sqrt_div (h.1 _), Real.sqrt_sq hr.le,
        div_le_iff₀' hr] at hh
      exact hh

end LProbe

namespace Gauge

variable {E : Type*}

/-- Pointwise encoding of an L¹ estimate (also for nonmeasurable fields,
via an integrable envelope; see `OneProbe.envelope`). -/
@[expose] def OneProbe [Norm E] (G : Gauge) (μ : ℋ (Measure α))
    (f : ℋ (α → E)) (r : ℋ ℝ) : Prop :=
  ∀ᶠ z in lProbe μ, G.Dom (f z.x) (r * z.b ^ 2)

/-- Pointwise encoding of an L² estimate. See `LTwo.norm2`, `LTwo.of_norm2`. -/
@[expose] def LTwo [Norm E] (G : Gauge) (μ : ℋ (Measure α))
    (f : ℋ (α → E)) (r : ℋ ℝ) : Prop :=
  ∀ᶠ z in lProbe μ, G.Dom (f z.x) (r * z.b)

variable {G : Gauge} {μ : ℋ (Measure α)} {f : ℋ (α → E)} {r : ℋ ℝ}

-- From probe to integral: pick a basis weight, use it as budget.

omit [MeasurableSpace α] in
private theorem uniform_fixed [Norm E] {a : ℋ (α → ℝ)} {p : ℋ (α → Prop)}
    (h : ∀ x : ℋ α, Ev (p x) → G.Dom (f x) (a x)) :
    ∃ c : ℋ ℝ, G.Dom c 1 ∧ Ev (1 ≤ c ∧ ∀ x, p x → ‖f x‖ ≤ c * |a x|) := by
  rcases isEmpty_or_nonempty α with hα | hα
  · exact ⟨1, Dom.refl, Ev.all ⟨le_rfl, fun x => isEmptyElim x⟩⟩
  exact Dom.uniform h

theorem OneProbe.envelope [Norm E] (h : G.OneProbe μ f r) :
    ∃ g : ℋ (α → ℝ), G.Dom (∫ x, g x ∂μ) r ∧
      Ev (Integrable g μ ∧ (∀ x, 0 ≤ g x) ∧ ∀ᵐ x ∂μ, ‖f x‖ ≤ g x) := by
  obtain ⟨u, p, ⟨C, hu⟩, h⟩ := eventually_lProbe.mp h
  obtain ⟨c, hc, hc'⟩ := uniform_fixed (G := G) (f := f) (p := p)
    (a := fun x => r * u x) (by
      intro x hx
      apply (h ⟨x, √(u x)⟩ (hx.mono fun h => ⟨h, le_rfl⟩)).congr_right
      evt [hu]
      change r * √(u x) ^ 2 = _
      rw [Real.sq_sqrt (hu.1 _)])
  refine ⟨fun x => (c * |r|) * u x, ?_, ?_⟩
  · have hi : G.Dom (∫ x, u x ∂μ) 1 := by
      apply Dom.of_const (C := C)
      evt [hu]
      rw [Real.norm_of_nonneg (integral_nonneg hu.1), abs_one, mul_one]
      exact hu.2.2.1
    have hr : G.Dom |r| r := Dom.refl.abs_left
    apply (((hc.mul_real hr).mul_real hi).congr_right
      (Ev.all (by intro; rw [one_mul, mul_one]))).congr
    exact Ev.all (integral_const_mul _ _).symm
  evt [hu, hc']
  refine ⟨hu.2.1.const_mul _, fun x => mul_nonneg
      (mul_nonneg (zero_le_one.trans hc'.1) (abs_nonneg _)) (hu.1 _),
    hu.2.2.2.mono (fun x hx => (hc'.2 x hx).trans ?_)⟩
  rw [abs_mul, abs_of_nonneg (hu.1 _), mul_assoc]

theorem OneProbe.integrable [NormedAddCommGroup E] (h : G.OneProbe μ f r)
    (hm : Ev (AEStronglyMeasurable f μ)) : Ev (Integrable f μ) := by
  obtain ⟨_, _, hg⟩ := h.envelope
  evt [hg, hm]
  exact hg.1.mono' hm hg.2.2

theorem OneProbe.integral [NormedAddCommGroup E] [NormedSpace ℝ E]
    (h : G.OneProbe μ f r) : G.Dom (∫ x, f x ∂μ) r := by
  obtain ⟨_, h, hg⟩ := h.envelope
  apply h.mono_left
  evt [hg]
  exact (norm_integral_le_of_norm_le hg.1 hg.2.2).trans (le_abs_self _)

theorem OneProbe.of_integral [SeminormedAddCommGroup E]
    (hi : Ev (Integrable (fun x => ‖f x‖) μ))
    (h : G.Dom (∫ x, ‖f x‖ ∂μ) r) : G.OneProbe μ f r := by
  let u : ℋ (α → ℝ) := fun x => ‖f x‖
  let m : ℋ ℝ := ∫ x, u x ∂μ
  change G.Dom m r at h
  have h0 : Ev (0 ≤ m) := Ev.all (integral_nonneg fun _ => norm_nonneg _)
  refine (LProbe.le_budget (u := u) (r := √m) (μ := μ)
    (hi.mono fun hi => ⟨fun x => norm_nonneg _, hi, le_rfl⟩)).mono fun z hz => ?_
  apply (h.mul_right (z.b ^ 2)).mono_left
  evt [hz, h0]
  have hz := (Real.sqrt_le_iff.mp hz).2
  rw [mul_pow, Real.sq_sqrt h0] at hz
  exact hz.trans (le_abs_self _)

theorem probe_dom_of_sq {x y : ℋ ℝ} (h : G.Dom (x ^ 2) (y ^ 2)) :
    G.Dom x y := by
  obtain ⟨c, hc, hk⟩ := h.factor
  apply hc.apply
  evt [hk]
  rw [Real.norm_eq_abs]
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg x), abs_of_nonneg (sq_nonneg y)] at hk
  refine le_trans ((sq_le_sq (b := c * y)).mp ?_) ?_
  · rw [mul_pow]
    exact hk.2.trans (mul_le_mul_of_nonneg_right (le_self_pow₀ hk.1 (by decide)) (sq_nonneg _))
  · rw [abs_mul, abs_of_nonneg (zero_le_one.trans hk.1)]

theorem lTwo_iff_sq [SeminormedAddCommGroup E] :
    G.LTwo μ f r ↔ G.OneProbe μ (fun x => ‖f x‖ ^ 2) (r ^ 2) := by
  constructor
  · intro h
    exact Eventually.mono h fun _ hz => (hz.norm.pow 2).congr_right (Ev.all (mul_pow _ _ _))
  · intro h
    exact Eventually.mono h fun _ hz => Dom.of_norm (probe_dom_of_sq (hz.congr_right
      (Ev.all (mul_pow _ _ _).symm)))

theorem LTwo.norm2 [SeminormedAddCommGroup E] (h : G.LTwo μ f r) :
    G.Dom (norm2 μ f) r := by
  apply probe_dom_of_sq
  apply (lTwo_iff_sq.mp h).integral.congr
  exact Ev.all (Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)).symm

theorem OneProbe.of_nonneg {g : ℋ (α → ℝ)}
    (h0 : Ev (∀ x, 0 ≤ g x)) (hi : Ev (Integrable g μ))
    (h : G.Dom (∫ x, g x ∂μ) r) : G.OneProbe μ g r := by
  refine .of_integral (hi.mono fun hi => hi.norm) (h.congr ?_)
  evt [h0]
  simp only [Real.norm_of_nonneg (h0 _)]

theorem LTwo.of_norm2 [SeminormedAddCommGroup E]
    (hi : Ev (Integrable (fun x => ‖f x‖ ^ 2) μ))
    (h : G.Dom (StableAttractors.norm2 μ f) r) : G.LTwo μ f r := by
  rw [lTwo_iff_sq]
  exact .of_nonneg (Ev.all (fun _ => sq_nonneg _)) hi ((h.pow 2).congr
    (Ev.all (Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _))))

end Gauge

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
