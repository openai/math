module
public import OAI.NumberTheory.BSD.RADCOM.C14.Ladder.Steps
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Signed step-function integration

`pay f` is an integral with both tail values subtracted (before zero on
the left and after zero on the right). It applies, for example, to any
step function. Thus

* pays zero on constants
* pays `a` on 1{x ≤ a}
* the pay of the survival function of a score distribution on a finite
  set is its mean.

It is convenient to extend arbitrarily, linearly to all functions.
-/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C14
open Set Filter Topology MeasureTheory

variable {f g : ℝ → ℝ} {c d : ℝ}

private def Pays (f : ℝ → ℝ) (c : ℝ) : Prop :=
  ∀ᶠ a in atBot, ∀ᶠ b in atTop, IntervalIntegrable f volume a b ∧
    c = a * f a + (∫ x in a..b, f x) - b * f b

private theorem Pays.unique (h : Pays f c) (h' : Pays f d) : c = d := by
  obtain ⟨_,h,h'⟩ := (Eventually.and h h').exists
  obtain ⟨_,⟨-,h⟩,-,h'⟩ := (h.and h').exists
  exact h.trans h'.symm

private theorem Pays.add (hf : Pays f c) (hg : Pays g d) : Pays (f+g) (c+d) := by
  unfold Pays at *
  filter_upwards [hf,hg] with a hf hg
  filter_upwards [hf,hg] with b hf hg
  refine ⟨hf.1.add hg.1, ?_⟩
  simp only [Pi.add_apply]
  rw [intervalIntegral.integral_add hf.1 hg.1, hf.2, hg.2]
  ring

private theorem Pays.smul (hf : Pays f c) (r : ℝ) : Pays (r • f) (r • c) := by
  unfold Pays at *
  filter_upwards [hf] with a hf
  filter_upwards [hf] with b hf
  refine ⟨hf.1.const_mul _, ?_⟩
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [intervalIntegral.integral_const_mul, hf.2]
  ring

private theorem exists_pay :
    ∃ p : (ℝ → ℝ) →ₗ[ℝ] ℝ, ∀ ⦃f c⦄, Pays f c → p f = c := by
  let S : Submodule ℝ (ℝ → ℝ) :=
    { carrier := {f | ∃ c, Pays f c}
      add_mem' := by
        rintro f g ⟨c,hf⟩ ⟨d,hg⟩
        exact ⟨_, hf.add hg⟩
      smul_mem' := by
        rintro r f ⟨c,hf⟩
        exact ⟨_, hf.smul r⟩
      zero_mem' := by
        refine ⟨0, .of_forall fun _ => .of_forall fun _ => ⟨show IntervalIntegrable
          (fun _ => (0:ℝ)) _ _ _ from intervalIntegrable_const, ?_⟩⟩
        simp }
  choose v hv using show ∀ f : S, ∃ c, Pays f c from fun f => f.property
  let p0 : S →ₗ[ℝ] ℝ :=
    { toFun := v
      map_add' := fun f g => (hv _).unique ((hv f).add (hv g))
      map_smul' := fun r f => (hv _).unique ((hv f).smul r) }
  obtain ⟨p,hp⟩ := p0.exists_extend
  refine ⟨p, fun f c h => ?_⟩
  let x : S := ⟨f, c, h⟩
  change (p.comp S.subtype) x = c
  rw [hp]
  exact (hv x).unique h

public section

def pay (f : ℝ → ℝ) : ℝ := exists_pay.choose f

theorem pay_congr (h : ∀ t, f t = g t) : pay f = pay g := congrArg pay (funext h)

theorem pay_add (f g : ℝ → ℝ) : pay (fun t => f t + g t) = pay f + pay g :=
  map_add exists_pay.choose f g

theorem pay_sub (f g : ℝ → ℝ) : pay (fun t => f t - g t) = pay f - pay g :=
  map_sub exists_pay.choose f g

theorem pay_neg (f : ℝ → ℝ) : pay (fun t => - f t) = - pay f :=
  map_neg exists_pay.choose f

theorem pay_const_mul (c : ℝ) (f : ℝ → ℝ) : pay (fun t => c * f t) = c * pay f :=
  map_smul exists_pay.choose c f

theorem pay_mul_const (f : ℝ → ℝ) (c : ℝ) : pay (fun t => f t * c) = pay f * c := by
  simp only [mul_comm _ c, pay_const_mul]

theorem pay_div (f : ℝ → ℝ) (c : ℝ) : pay (fun t => f t / c) = pay f / c := by
  simp only [div_eq_mul_inv, pay_mul_const]

theorem pay_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ) :
    pay (fun t => ∑ i ∈ s, f i t) = ∑ i ∈ s, pay (f i) :=
  (pay_congr (g := ∑ i ∈ s, f i) fun _ => (Finset.sum_apply _ _ _).symm).trans
    (map_sum exists_pay.choose _ _)

variable {a b : ℝ}

theorem integral_congr_Ioc (hab : a ≤ b) (h : EqOn f g (Ioc a b)) :
    ∫ x in a..b, f x = ∫ x in a..b, g x := by
  simp only [intervalIntegral.integral_of_le hab]
  exact setIntegral_congr_fun measurableSet_Ioc h

theorem integral_flat (hab : a ≤ b) (h : EqOn f (fun _ => c) (Ioc a b)) :
    ∫ x in a..b, f x = (b-a)*c :=
  (integral_congr_Ioc hab h).trans (intervalIntegral.integral_const c)

theorem integrable_flat (hab : a ≤ b) (h : EqOn f (fun _ => c) (Ioc a b)) :
    IntervalIntegrable f volume a b :=
  IntervalIntegrable.congr (by rw [uIoc_of_le hab]; exact h.symm) intervalIntegrable_const

theorem pay_eq (hi : IntervalIntegrable f volume a b)
    (ha : ∀ t ≤ a, f t = c) (hb : ∀ t, b < t → f t = d) :
    pay f = a * c + (∫ t in a..b, f t) - b * d := by
  apply exists_pay.choose_spec
  unfold Pays
  filter_upwards [eventually_le_atBot a] with x hx
  filter_upwards [eventually_gt_atTop b] with y hy
  have h1 : EqOn f (fun _ => c) (Ioc x a) := fun t h => ha t h.2
  have h2 : EqOn f (fun _ => d) (Ioc b y) := fun t h => hb t h.1
  have i1 := integrable_flat hx h1
  have i2 := integrable_flat hy.le h2
  refine ⟨i1.trans (hi.trans i2), ?_⟩
  rw [← intervalIntegral.integral_add_adjacent_intervals i1 (hi.trans i2),
    ← intervalIntegral.integral_add_adjacent_intervals hi i2,
    integral_flat hx h1, integral_flat hy.le h2, ha _ hx, hb _ hy]
  ring

@[simp] theorem pay_const (c : ℝ) : pay (fun _ => c) = 0 := by
  rw [pay_eq (a := 0) (b := 0) intervalIntegrable_const (fun _ _ => rfl) (fun _ _ => rfl)]
  simp

@[simp] theorem pay_le_ite (a c : ℝ) : pay (fun t => if t ≤ a then c else 0) = a * c := by
  rw [pay_eq (a := a) (b := a) (c := c) (d := 0) IntervalIntegrable.refl
    (fun _ h => ite_eq_left h) (fun _ h => ite_eq_right h.not_ge)]
  simp

theorem OnGrid.pay_map {α : Type*} {s : Finset ℝ} {f : ℝ → α} (hf : OnGrid s f)
    (k : α → ℝ) :
    pay (fun t => k (f t)) = ∑ t ∈ s, t * (k (f t) - k (after f t)) := by
  obtain ⟨b,hb⟩ := hf.stepped.has_atTop
  rw [pay_congr (hf.expand hb k), pay_add, pay_const, zero_add, pay_sum]
  simp only [pay_le_ite]

theorem OnGrid.pay_eq {s : Finset ℝ} (hf : OnGrid s f) :
    pay f = ∑ t ∈ s, t * (f t - after f t) := hf.pay_map id

theorem Stepped.ii (hf : Stepped f) : IntervalIntegrable f volume a b := by
  obtain ⟨c,hc⟩ := hf.has_atTop
  let g (t : ℝ) := (Iic t).indicator (fun _ => f t - after f t)
  have h : f = (fun _ => c) + ∑ t ∈ jumps f, g t := by
    funext x
    refine (hf.grid.expand hc id x).trans ?_
    simp only [id_eq, Pi.add_apply, Finset.sum_apply, g]
    refine congrArg (c + ·) (Finset.sum_congr rfl fun t _ => ?_)
    by_cases ht : x ≤ t <;> simp [ht]
  rw [h]
  refine intervalIntegrable_const.add (IntervalIntegrable.sum _ fun t _ => ?_)
  exact intervalIntegrable_iff.mpr (Integrable.indicator
    (intervalIntegrable_iff.mp intervalIntegrable_const) measurableSet_Iic)

theorem pay_compact (hi : ∀ a b, IntervalIntegrable f volume a b)
    (h₁ : ∀ᶠ t in atBot, f t = 0) (h₂ : ∀ᶠ t in atTop, f t = 0) :
    Integrable f ∧ pay f = ∫ t, f t := by
  obtain ⟨x,hx⟩ := eventually_atBot.mp h₁
  obtain ⟨y,hy⟩ := eventually_atTop.mp (h₂.and (eventually_ge_atTop x))
  have hxy := (hy y le_rfl).2
  have h (t : ℝ) (ht : t ∉ Ioc x y) : f t = 0 := by
    rcases le_or_gt t x with h | h
    · exact hx _ h
    · exact (hy t (le_of_not_ge (fun h' => ht ⟨h,h'⟩))).1
  constructor
  · have e : (Ioc x y).indicator f = f := by
      ext t
      by_cases ht : t ∈ Ioc x y <;> simp [ht, h]
    rw [← e]
    exact (integrable_indicator_iff measurableSet_Ioc).mpr (hi x y).1
  · rw [pay_eq (hi x y) hx (fun t ht => (hy t ht.le).1),
      intervalIntegral.integral_of_le hxy, setIntegral_eq_integral_of_forall_compl_eq_zero h]
    ring

theorem pay_nonneg (hi : ∀ a b, IntervalIntegrable f volume a b)
    (h₁ : ∀ᶠ t in atBot, f t = 0) (h₂ : ∀ᶠ t in atTop, f t = 0)
    (h : ∀ t, 0 ≤ f t) : 0 ≤ pay f :=
  (integral_nonneg h).trans_eq (pay_compact hi h₁ h₂).2.symm

theorem pay_le (hf : ∀ a b, IntervalIntegrable f volume a b)
    (hg : ∀ a b, IntervalIntegrable g volume a b)
    (h₁ : ∀ᶠ t in atBot, f t = g t) (h₂ : ∀ᶠ t in atTop, f t = g t)
    (h : ∀ t, f t ≤ g t) : pay f ≤ pay g := by
  rw [← sub_nonneg, ← pay_sub]
  exact pay_nonneg (fun _ _ => (hg _ _).sub (hf _ _))
    (h₁.mono fun _ e => sub_eq_zero.mpr e.symm)
    (h₂.mono fun _ e => sub_eq_zero.mpr e.symm)
    (fun _ => sub_nonneg.mpr (h _))

theorem Stepped.pay_integral (hf : Stepped f)
    (h₁ : ∀ᶠ t in atBot, f t = 0) (h₂ : ∀ᶠ t in atTop, f t = 0) :
    pay f = ∫ t, f t := (pay_compact (fun _ _ => hf.ii) h₁ h₂).2

theorem Stepped.pay_nonneg (hf : Stepped f)
    (h₁ : ∀ᶠ t in atBot, f t = 0) (h₂ : ∀ᶠ t in atTop, f t = 0)
    (h : ∀ t, 0 ≤ f t) : 0 ≤ pay f :=
  OAI.NumberTheory.BSD.RADCOM.C14.pay_nonneg (fun _ _ => hf.ii) h₁ h₂ h

theorem Stepped.pay_le (hf : Stepped f) (hg : Stepped g)
    (h₁ : ∀ᶠ t in atBot, f t = g t) (h₂ : ∀ᶠ t in atTop, f t = g t)
    (h : ∀ t, f t ≤ g t) : pay f ≤ pay g :=
  OAI.NumberTheory.BSD.RADCOM.C14.pay_le (fun _ _ => hf.ii) (fun _ _ => hg.ii) h₁ h₂ h

theorem Stepped.pay_pos (hf : Stepped f)
    (h₁ : ∀ᶠ t in atBot, f t = 0) (h₂ : ∀ᶠ t in atTop, f t = 0)
    (h : ∀ t, 0 ≤ f t) (hb : 0 < f b) : 0 < pay f := by
  obtain ⟨x,hx,h'⟩ := mem_nhdsLE_iff_exists_Ioc_subset.mp (hf.left b)
  change x < b at hx
  let g (y t : ℝ) := if t ≤ y then f b else 0
  have hg y : Stepped (g y) := (Stepped.const _).cases_le (Stepped.const _) y
  have hp : 0 < pay (fun t => g b t - g x t) := by
    unfold g
    rw [pay_sub, pay_le_ite, pay_le_ite, ← sub_mul]
    exact mul_pos (sub_pos.mpr hx) hb
  refine hp.trans_le (((hg b).sub (hg x)).pay_le hf ?_ ?_ ?_)
  · filter_upwards [h₁,eventually_le_atBot x] with _ e h
    simp only [g, ite_eq_left h, ite_eq_left (h.trans hx.le), sub_self, e]
  · filter_upwards [h₂,eventually_gt_atTop b] with _ e h
    simp only [g, ite_eq_right h.not_ge, ite_eq_right (hx.trans h).not_ge, sub_self, e]
  · intro t
    unfold g
    rcases le_or_gt t x with htx | htx
    · rw [ite_eq_left htx, ite_eq_left (htx.trans hx.le), sub_self]; exact h _
    rw [ite_eq_right htx.not_ge, sub_zero]
    split
    · exact (show f t = f b from h' ⟨htx, ‹_›⟩).ge
    · exact h _

theorem Stepped.eq_of_pay_le (hf : Stepped f) (hg : Stepped g)
    (h₁ : ∀ᶠ t in atBot, f t = g t) (h₂ : ∀ᶠ t in atTop, f t = g t)
    (h : ∀ t, f t ≤ g t) (hle : pay g ≤ pay f) (t : ℝ) : f t = g t := by
  by_contra hne
  have hp := (hg.sub hf).pay_pos
    (h₁.mono fun _ e => sub_eq_zero.mpr e.symm)
    (h₂.mono fun _ e => sub_eq_zero.mpr e.symm)
    (fun _ => sub_nonneg.mpr (h _)) (sub_pos.mpr ((h t).lt_of_ne hne))
  rw [pay_sub, sub_pos] at hp
  exact hp.not_ge hle

theorem Stepped.pay_shift (hf : Stepped f)
    (h₁ : ∀ᶠ t in atBot, f t = c) (h₂ : ∀ᶠ t in atTop, f t = d) (r : ℝ) :
    pay (fun t => f (t-r)) = pay f + r*(c-d) := by
  obtain ⟨x,hx⟩ := eventually_atBot.mp h₁
  obtain ⟨y,hy⟩ := eventually_atTop.mp h₂
  rw [pay_eq (a := x+r) (b := y+r) (c := c) (d := d) (hf.shift r).ii
      (fun _ h => hx _ (sub_le_iff_le_add.mpr h))
      (fun _ h => hy _ (le_sub_iff_add_le.mpr h.le)),
    intervalIntegral.integral_comp_sub_right, add_sub_cancel_right, add_sub_cancel_right,
    pay_eq (b := y) hf.ii hx (fun _ h => hy _ h.le)]
  ring

theorem Stepped.dilate {α : Type*} {f : ℝ → α} (hf : Stepped f) (hc : 0 < c) :
    Stepped (fun t => f (t/c)) :=
  hf.comp_adj (· * c) (fun _ _ => div_le_iff₀ hc)

theorem Stepped.pay_dilate (hf : Stepped f) (hr : 0 < c) :
    pay (fun t => f (t/c)) = c * pay f := by
  obtain ⟨u,h₁⟩ := hf.has_atBot
  obtain ⟨v,h₂⟩ := hf.has_atTop
  obtain ⟨x,hx⟩ := eventually_atBot.mp h₁
  obtain ⟨y,hy⟩ := eventually_atTop.mp h₂
  rw [pay_eq (a := x*c) (b := y*c) (c := u) (d := v) (hf.dilate hr).ii
      (fun _ h => hx _ ((div_le_iff₀ hr).mpr h))
      (fun _ h => hy _ ((le_div_iff₀ hr).mpr h.le)),
    intervalIntegral.integral_comp_div _ hr.ne', smul_eq_mul,
    mul_div_cancel_right₀ _ hr.ne', mul_div_cancel_right₀ _ hr.ne',
    pay_eq (b := y) hf.ii hx (fun _ h => hy _ h.le)]
  ring

end
end OAI.NumberTheory.BSD.RADCOM.C14
