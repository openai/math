module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.GaugeLp

/-!
# Pointwise reasoning with outer L² bounds

In estimates with many L²-bounded functions it is often convenient to work
pointwise, with a single amplitude `A` absorbing their possible concentrations.
More precisely, `Major μ P` is an "eventually" quantifier on pairs of a hyperpoint
and an amplitude. It allows countable conjunctions. An L² bound is equivalent to:

* eventually, a pointwise bound with the RHS multiplied by `A`.

See `gbound_major_two`, `gbound_major_one`: this works for `≲[b]` and `≺₀[b]`
for every budget; L¹ bounds use `A^2`. `Major.ae` also gives that the hyperpoint
eventually belongs to any given internal set of full measure.

Use `majorize` like `filter_upwards`; `majorize₂` is a shorthand going directly
from L² bounds to L² bounds. For example (also import `SmoothBranching.Ultra.Grow`):
```
open MeasureTheory Ultra Gauge

example {α : Type*} [MeasurableSpace α] (μ : Hy (Measure α)) (b : Budget)
    (f g : Hy (α → ℝ)) (r s : Hy ℝ)
    (hf : f ≲g[b, L2 μ] r) (hg : g ≺₀g[b, L2 μ] s) :
    (fun x => f x * g x) ≺₀g[b, L1 μ] r * s := by
  apply gbound_major_one.mpr
  majorize [hf.major, hg.major] with x A hf hg
  ugrow [hf, hg]
```
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra

set_option autoImplicit false

@[expose] public section

noncomputable section

open scoped FilterAll

open Filter MeasureTheory Gauge

variable {α : Type*} [MeasurableSpace α] {μ : Hy (Measure α)}

/-- A simultaneous pointwise interpretation of L² estimates.
`A` is a bookkeeping variable for the pointwise size of an L² envelope,
making it possible to reason with many estimates at once.
`Major μ P` means: there is a unit-ball L¹ envelope `w`, such that
for hyperpoints in an internal conull set, whenever `w x ≲ A²`
(with `A` nonnegative), `P x A` holds. -/
def Major (μ : Hy (Measure α)) (P : Hy α → Hy ℝ → Prop) : Prop :=
  ∃ s : Hy (α → Prop), ∃ w : Hy (α → ℝ),
    Ev (∀ᵐ x ∂μ, s x) ∧ Ev (L1 μ w 1) ∧
    ∀ (x : Hy α) (A : Hy ℝ), Ev (s x) → Ev (0 ≤ A) → w x ≲ A^2 → P x A

namespace Major

variable {P Q : Hy α → Hy ℝ → Prop}

theorem mono (h : Major μ P) (h' : ∀ x A, P x A → Q x A) : Major μ Q :=
  let ⟨s, w, hs, hw, h⟩ := h
  ⟨s, w, hs, hw, fun x A sx hA wx => h' x A (h x A sx hA wx)⟩

theorem ae {p : Hy (α → Prop)} (h : Ev (∀ᵐ x ∂μ, p x)) :
    Major μ (fun x _ => Ev (p x)) :=
  ⟨p, 0, h, .of_forall (ball.lzero.lmono zero_le_one), fun _ _ h _ _ => h⟩

theorem nonneg : Major μ (fun _ A => Ev (0 ≤ A)) :=
  ⟨fun _ => True, 0, .of_forall (eventually_true _),
    .of_forall (ball.lzero.lmono zero_le_one), fun _ _ _ h _ => h⟩

theorem of_forall (h : ∀ x A, P @x @A) : Major μ P :=
  nonneg.mono fun x A _ => h x A

theorem weight {w : Hy (α → ℝ)} (h : Ev (L1 μ w 1)) :
    Major μ (fun x A => w x ≲ A^2) :=
  ⟨fun _ => True, w, .of_forall (eventually_true _), h, fun _ _ _ _ hw => hw⟩

private theorem envelope (μ : Measure α) (w : ℕ → α → ℝ) (n : ℕ)
    (hw : ∀ k ≤ n, L1 μ (w k) 1) :
    ∃ f : α → ℝ, L1 μ f 1 ∧ ∀ k ≤ n, ∀ x, |w k x| ≤ 2^(k+1) * |f x| := by
  induction n generalizing w with
  | zero =>
    refine ⟨w 0, hw 0 le_rfl, ?_⟩
    rintro k hk x
    obtain rfl := Nat.eq_zero_of_le_zero hk
    exact le_mul_of_one_le_left (abs_nonneg _) (by simp)
  | succ n ih =>
    obtain ⟨f, hf, hr⟩ := ih (fun k => w (k+1)) (fun k hk => hw _ (Nat.succ_le_succ hk))
    let g x := ‖w 0 x‖ + ‖f x‖
    have hg : L1 μ g (1+1) := (hw 0 (Nat.zero_le _)).lnorm.ladd hf.lnorm
    have hg0 (x : α) : 0 ≤ g x := add_nonneg (norm_nonneg _) (norm_nonneg _)
    refine ⟨fun x => g x / 2, ?_, ?_⟩
    · rw [show (1:ℝ) = 2⁻¹ * (1+1) by norm_num]
      exact hg.lscale (by positivity) fun x => by simp [mul_comm, div_eq_mul_inv]
    · intro k hk x
      rw [abs_of_nonneg (div_nonneg (hg0 x) zero_le_two), pow_succ, mul_assoc,
        mul_div_cancel₀ _ two_ne_zero]
      cases k with
      | zero =>
        rw [pow_zero, one_mul]
        exact le_add_of_nonneg_right (norm_nonneg _)
      | succ k =>
        exact (hr k (Nat.le_of_succ_le_succ hk) x).trans
          (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (norm_nonneg _)) (by positivity))

private theorem all_nat {P : ℕ → Hy α → Hy ℝ → Prop} (h : ∀ k, Major μ (P k)) :
    Major μ (fun x A => ∀ k, P k x A) := by
  choose s w hs hw hp using h
  obtain ⟨n, hn, he⟩ := overspill
    (fun n => ∀ k ≤ n, (∀ᵐ x ∂μ, s k x) ∧ L1 μ (w k) 1)
    (fun n => (eventually_all_finite (Set.finite_Iic n)).mpr fun k _ => (hs k).and (hw k))
  obtain ⟨f, hf⟩ := ev_exists.mp (he.mono fun hi =>
    envelope μ (fun k => w k) n fun k hk => (hi k hk).2)
  refine ⟨fun x => ∀ k ≤ n, s k x, f, ?_, hf.left, ?_⟩
  · exact he.mono fun hi => (eventually_all_finite (Set.finite_Iic n)).mpr
      fun k hk => (hi k hk).1
  · intro x A sx hA fx k
    have hk := near_atTop.mp hn k
    exact hp k x A (ev_imp.mp (sx.all k) hk) hA
      ((Bound.of_at (2^(k+1)) (filter_all _ => (¡hf).2 k ¡hk x)).trans fx)

/-- Countable conjunction. -/
theorem all {ι : Sort*} [Countable ι] {P : ι → Hy α → Hy ℝ → Prop}
    (h : ∀ i, Major μ (P i)) : Major μ (fun x A => ∀ i, P i x A) := by
  cases isEmpty_or_nonempty ι with
  | inl _ => exact of_forall fun _ _ => isEmptyElim
  | inr _ =>
    obtain ⟨f, hf⟩ := exists_surjective_nat ι
    apply (all_nat fun n => h (f n)).mono
    intro x A hx i
    obtain ⟨n, rfl⟩ := hf i
    exact hx n

theorem and (hp : Major μ P) (hq : Major μ Q) : Major μ (fun x A => P x A ∧ Q x A) := by
  let r : Bool → Hy α → Hy ℝ → Prop
    | true => P
    | false => Q
  exact (all (P := r) (by rintro (_|_); exact hq; exact hp)).mono fun _ _ h =>
    ⟨h true, h false⟩

theorem mp (hp : Major μ P) (h : Major μ fun x A => P @x @A → Q @x @A) : Major μ Q :=
  (hp.and h).mono fun _ _ h => h.2 h.1

end Major

variable {E : Type*} [NormedAddCommGroup E]

private theorem unit {μ : Measure α} {f : α → E} {s : ℝ} (h : L1 μ f s) :
    ∃ w : α → ℝ, L1 μ w 1 ∧ ∀ᵐ x ∂μ, ‖f x‖ = s * w x := by
  rcases h.lnonneg.eq_or_lt with e | hs
  · subst s
    refine ⟨0, ball.lzero.lmono zero_le_one, ?_⟩
    obtain ⟨_, g, ig, d, l⟩ := h
    have pos : 0 ≤ᵐ[μ] g := d.mono fun x dx => (norm_nonneg _).trans dx
    have z := (integral_eq_zero_iff_of_nonneg_ae pos ig).mp
      (le_antisymm l (integral_nonneg_of_ae pos))
    filter_upwards [d, z] with x dx zx
    rw [zero_mul]
    exact ((norm_nonneg _).antisymm (dx.trans zx.le)).symm
  · refine ⟨fun x => s⁻¹ * ‖f x‖, ?_, .of_forall fun _ => (mul_inv_cancel_left₀ hs.ne' _).symm⟩
    simpa only [inv_mul_cancel₀ hs.ne'] using h.lmul_norm (inv_nonneg.mpr hs.le)

section Bounds

variable {R : Hy ℝ → Hy ℝ → Prop} {b : Budget} [rel : GRel R b]
  {f : Hy (α → E)} {r : Hy ℝ}

include rel

theorem GBound.major1 (h : GBound R (L1 μ) f r) :
    Major μ (fun x A => R ‖f x‖ (r * A^2)) := by
  obtain ⟨s, he, hr⟩ := h
  obtain ⟨w, hw⟩ := ev_exists.mp (he.mono (fun hf => unit hf))
  exact ((Major.weight hw.left).and (.ae hw.right)).mono fun _ _ h =>
    GRel.pre (b.of_bound (.of_ev_eq h.2)) (GRel.mul_left hr (b.of_bound h.1))

theorem gbound_major_one : GBound R (L1 μ) f r ↔
    Major μ (fun x A => R ‖f x‖ (r * A^2)) := by
  refine ⟨GBound.major1, ?_⟩
  intro h
  cases isEmpty_or_nonempty α with
  | inl _ => exact GBound.lzero.congr (Ev.of_forall (funext isEmptyElim))
  | inr _ =>
    obtain ⟨s, w, hs, hw, h⟩ := h
    rw [show @r = (r * 1 : Hy ℝ) by simp only [mul_one]]
    refine (GBound.of_ball hw).lscaleOn_left s hs ?_
    intro x hx
    have sq (a : ℝ) := Real.sq_sqrt (norm_nonneg a)
    simpa only [sq] using h x √‖w x‖ hx (.of_forall (Real.sqrt_nonneg _))
      (by simp only [sq]; exact (abs_same _).2)

theorem GBound.major (h : GBound R (L2 μ) f r) :
    Major μ (fun x A => R ‖f x‖ (r * A)) :=
  h.lsq.major1.mono fun _ _ h => GRel.of_lpow .two (by
    simpa only [OneTwo.pow_two, mul_pow, Real.norm_of_nonneg (sq_nonneg _)] using h)

theorem gbound_major_two : GBound R (L2 μ) f r ↔
    Major μ (fun x A => R ‖f x‖ (r * A)) :=
  ⟨GBound.major, fun h => GBound.lof_sq (gbound_major_one.mpr (h.mono fun _ _ g => by
    simpa only [OneTwo.pow_two, mul_pow, Real.norm_of_nonneg (sq_nonneg _)]
      using GRel.lpow .two g))⟩

end Bounds

/-! ### More constructors -/

namespace Major

private theorem unit_pos (μ : Measure α) [SigmaFinite μ] :
    ∃ w : α → ℝ, L1 μ w 1 ∧ ∀ x, 0 < w x := by
  obtain ⟨f, hf, mf, l⟩ := exists_pos_lintegral_lt_of_sigmaFinite μ one_ne_zero
  refine ⟨fun x => f x, ?_, fun x => hf x⟩
  have pos : 0 ≤ᵐ[μ] (fun x => (f x : ℝ)) := .of_forall fun x => (hf x).le
  have m : AEStronglyMeasurable (fun x => (f x : ℝ)) μ :=
    mf.coe_nnreal_real.aestronglyMeasurable
  refine ⟨zero_le_one, _, ⟨m, (hasFiniteIntegral_iff_ofReal pos).mpr ?_⟩, ?_, ?_⟩
  · simpa using l.trans ENNReal.one_lt_top
  · exact pos.mono fun _ h => (Real.norm_of_nonneg h).le
  · rw [integral_eq_lintegral_of_nonneg_ae pos m]
    simpa using ENNReal.toReal_mono ENNReal.one_ne_top l.le

theorem pos (h : Ev (SigmaFinite μ)) : Major μ (fun _ A => Ev (0 < A)) := by
  obtain ⟨w, hw⟩ := ev_exists.mp (h.mono fun _ => unit_pos μ)
  apply ((weight hw.left).and nonneg).mono
  intro x A hh
  have nz := hh.1.nz ((hw.right.all x).mono fun h => h.ne')
  filter_upwards [nz, hh.2] with i hn hp
  exact lt_of_le_of_ne hp (fun e => hn (by rw [← e, sq, zero_mul]))

end Major

/-! ### Tactic -/

open Lean

/-- To prove a `Major` goal, use other `Major` facts on the same measure.
Similar to `filter_upwards`. -/
scoped syntax "majorize" "[" term,* "]" (" with" (ppSpace colGt term:max)+)? : tactic

macro_rules
| `(tactic| majorize [$hs,*] $[with $[$xs:term]*]?) => do
  let mut proof ← `(Major.of_forall ?_)
  -- Install assumptions in reverse application order so binders occur in forward order.
  for h in hs.getElems do
    proof ← `(Major.mp $h $proof)
  match xs with
  | none => `(tactic| refine $proof)
  | some xs => `(tactic| (refine $proof; intro $[$xs:term]*))

/-- Like `majorize`, with goal and hypotheses all L² bounds. -/
scoped syntax "majorize₂" "[" term,* "]" (" with" (ppSpace colGt term:max)+)? : tactic

macro_rules
| `(tactic| majorize₂ [$hs,*] $[with $[$xs:term]*]?) => do
  let hs ← hs.getElems.mapM fun h => `(GBound.major $h)
  `(tactic| (refine gbound_major_two.mpr ?_; majorize [$[$hs],*] $[with $[$xs:term]*]?))

namespace Major

variable {P : Hy α → Hy ℝ → Prop} {u : Hy (Set α)}

theorem restrict (h : Major μ P) : Major (μ.restrict u) P :=
  let ⟨s, w, hs, hw, h⟩ := h
  ⟨s, w, hs.mono (fun hi => ae_restrict_of_ae hi), hw.mono (fun hi => hi.lrestrict), h⟩

theorem restrict_mem (hm : Ev (MeasurableSet u)) :
    Major (μ.restrict u) (fun x _ => Ev (x ∈ u)) :=
  ae (hm.mono fun hi => ae_restrict_mem hi)

/-- Localization to an internal measurable set. -/
theorem restrict_iff (hm : Ev (MeasurableSet u)) :
    Major (μ.restrict u) P ↔ Major μ (fun x A => Ev (x ∈ u) → P @x @A) := by
  refine ⟨?_, fun h => (restrict_mem hm).mp h.restrict⟩
  rintro ⟨s, w, hs, hw, h⟩
  have hi : Ev (∀ᵐ x ∂μ, x ∈ u → s x) :=
    filter_all _ => (ae_restrict_iff' ¡hm).mp ¡hs
  have hiw : Ev (L1 μ (u.indicator w) 1) :=
    filter_all _ => (¡hw).lindicator ¡hm
  majorize [ae hi, weight hiw, nonneg] with x A hx hw hA hu
  exact h x A (ev_imp.mp hx hu) hA ((Bound.of_ev_eq
    (hu.mono fun h => (Set.indicator_of_mem h w).symm)).trans hw)

end Major

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra
