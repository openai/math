module

public import OAI.NumberTheory.BSD.Prob.Degree.LawDefs
public import OAI.NumberTheory.BSD.Prob.Degree.Limits
public import OAI.NumberTheory.BSD.Prob.Degree.Deriv
public import OAI.NumberTheory.BSD.Prob.Degree.RegularUSC
public import OAI.NumberTheory.BSD.Prob.Law.Tail

public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.Degree
open HeckeWeil.AR Filter Set

variable {L : Type*} [RankLat L] {D : Degree L} {a b x y : L} {s : ℝ}

lemma lawBetween_eq_of_call {m : Law} (h : m.call = D.callBetween a b) :
    D.lawBetween a b = m := by
  have e : (D.lawBetween a b).call = D.callBetween a b :=
    Classical.epsilon_spec (p := fun n : Law => n.call = D.callBetween a b) ⟨m,h⟩
  exact Law.ext_call (congrFun (e.trans h.symm))

lemma lawOn_eq_of_call {m : Law} (h : m.call = D.callOn b) :
    D.lawOn b = m :=
  lawBetween_eq_of_call h

lemma law_eq_of_call {m : Law} (h : m.call = D.call) : D.law = m :=
  lawOn_eq_of_call h

variable (D)

@[simp] lemma lawBetween_self (ha : D.reg a) : D.lawBetween a a = 0 :=
  lawBetween_eq_of_call (funext fun t => by rw [Law.call_zero, D.callBetween_self ha])

@[simp] lemma lawOn_bot : D.lawOn ⊥ = 0 := D.lawBetween_self D.reg_bot

lemma lawBetween_diamond_eq (hx : D.reg x) (hy : D.reg y)
    (e : D.d x + D.d y = D.d (x ⊓ y) + D.d (x ⊔ y)) :
    D.lawBetween (x ⊓ y) x = D.lawBetween y (x ⊔ y) :=
  D.lawBetween_congr (D.callBetween_diamond_eq hx hy e)

section Interval
variable [Fact (a ≤ b)] (ha : D.reg a) (hb : D.reg b)
  {u v : Icc a b}

lemma lawBetween_interval (hu : D.reg u.val) (huv : u ≤ v) :
    (D.interval ha hb).lawBetween u v = D.lawBetween u.val v.val :=
  (D.interval ha hb).lawBetween_congr (D.callBetween_interval ha hb hu huv)

lemma lawOn_interval (v : Icc a b) :
    (D.interval ha hb).lawOn v = D.lawBetween a v.val :=
  D.lawBetween_interval ha hb (u := ⊥) ha bot_le

lemma law_interval : (D.interval ha hb).law = D.lawBetween a b :=
  D.lawOn_interval ha hb ⊤

end Interval

/-! ## Existence -/

/-- Version for an interval assuming upper semicontinuity at its endpoints. -/
lemma lawBetween_spec_of_usc (ha : D.reg a) (hab : a ≤ b) (hb : D.reg b)
    (hua : UpperSemicontinuousAt D.extd a) (hub : UpperSemicontinuousAt D.extd b) :
    (D.lawBetween a b).call = D.callBetween a b ∧
    (D.lawBetween a b).put = D.putBetween a b ∧
    (D.lawBetween a b).mass = len b - len a ∧
    (D.lawBetween a b).mean = D.d b - D.d a := by
  obtain ⟨m,hc,hm,hd⟩ := Law.exists_call (r := len b - len a) (d := D.d b - D.d a)
    (D.convexOn_callBetween ha hab) (D.tendsto_callBetween_of_usc ha hab hua)
    (D.tendsto_putBetween_of_usc ha hab hb hub)
  rw [lawBetween_eq_of_call hc]
  exact ⟨hc, funext fun t => by rw [Law.put_eq, hc, hm, hd]; rfl, hm, hd⟩

variable {D}

namespace RegularUSC
variable (h : D.RegularUSC)
include h

lemma call_lawBetween (ha : D.reg a) (hab : a ≤ b) (hb : D.reg b) :
    (D.lawBetween a b).call = D.callBetween a b :=
  (D.lawBetween_spec_of_usc ha hab hb (h.extd ha) (h.extd hb)).1

lemma put_lawBetween (ha : D.reg a) (hab : a ≤ b) (hb : D.reg b) :
    (D.lawBetween a b).put = D.putBetween a b :=
  (D.lawBetween_spec_of_usc ha hab hb (h.extd ha) (h.extd hb)).2.1

lemma mass_lawBetween (ha : D.reg a) (hab : a ≤ b) (hb : D.reg b) :
    (D.lawBetween a b).mass = len b - len a :=
  (D.lawBetween_spec_of_usc ha hab hb (h.extd ha) (h.extd hb)).2.2.1

lemma mean_lawBetween (ha : D.reg a) (hab : a ≤ b) (hb : D.reg b) :
    (D.lawBetween a b).mean = D.d b - D.d a :=
  (D.lawBetween_spec_of_usc ha hab hb (h.extd ha) (h.extd hb)).2.2.2

lemma call_lawOn (hb : D.reg b) :
    (D.lawOn b).call = D.callOn b :=
  h.call_lawBetween D.reg_bot bot_le hb

lemma put_lawOn (hb : D.reg b) :
    (D.lawOn b).put = D.putOn b :=
  h.put_lawBetween D.reg_bot bot_le hb

lemma mass_lawOn (hb : D.reg b) :
    (D.lawOn b).mass = len b := by
  simpa using h.mass_lawBetween D.reg_bot bot_le hb

lemma mean_lawOn (hb : D.reg b) :
    (D.lawOn b).mean = D.d b := by
  simpa using h.mean_lawBetween D.reg_bot bot_le hb

lemma call_law :
    D.law.call = D.call :=
  h.call_lawOn D.reg_top

lemma put_law :
    D.law.put = D.put :=
  h.put_lawOn D.reg_top

lemma mass_law :
    D.law.mass = total L :=
  h.mass_lawOn D.reg_top

lemma mean_law :
    D.law.mean = D.d ⊤ :=
  h.mean_lawOn D.reg_top

end RegularUSC

namespace Closed
variable (h : D.Closed)
include h

lemma call_lawBetween (ha : D.reg a) (hab : a ≤ b) (hb : D.reg b) :
    (D.lawBetween a b).call = D.callBetween a b :=
  h.regularUSC.call_lawBetween ha hab hb

lemma put_lawBetween (ha : D.reg a) (hab : a ≤ b) (hb : D.reg b) :
    (D.lawBetween a b).put = D.putBetween a b :=
  h.regularUSC.put_lawBetween ha hab hb

lemma mass_lawBetween (ha : D.reg a) (hab : a ≤ b) (hb : D.reg b) :
    (D.lawBetween a b).mass = len b - len a :=
  h.regularUSC.mass_lawBetween ha hab hb

lemma mean_lawBetween (ha : D.reg a) (hab : a ≤ b) (hb : D.reg b) :
    (D.lawBetween a b).mean = D.d b - D.d a :=
  h.regularUSC.mean_lawBetween ha hab hb

lemma call_lawOn (hb : D.reg b) :
    (D.lawOn b).call = D.callOn b :=
  h.regularUSC.call_lawOn hb

lemma put_lawOn (hb : D.reg b) :
    (D.lawOn b).put = D.putOn b :=
  h.regularUSC.put_lawOn hb

lemma mass_lawOn (hb : D.reg b) :
    (D.lawOn b).mass = len b :=
  h.regularUSC.mass_lawOn hb

lemma mean_lawOn (hb : D.reg b) :
    (D.lawOn b).mean = D.d b :=
  h.regularUSC.mean_lawOn hb

lemma call_law :
    D.law.call = D.call :=
  h.regularUSC.call_law

lemma put_law :
    D.law.put = D.put :=
  h.regularUSC.put_law

lemma mass_law :
    D.law.mass = total L :=
  h.regularUSC.mass_law

lemma mean_law :
    D.law.mean = D.d ⊤ :=
  h.regularUSC.mean_law

/-! ## Tail masses -/

lemma tail_lawBetween (ha : D.reg a) (hab : a ≤ b) (hb : D.reg b) (s : ℝ) :
    (D.lawBetween a b).tail s = len (D.strictBetween a b s) - len a := by
  apply neg_injective
  rw [← h.derivWithin_callBetween_right ha hab, ← h.call_lawBetween ha hab hb]
  exact ((Law.call_deriv_right _ _).derivWithin (uniqueDiffWithinAt_Ioi _)).symm

lemma tail_lawOn (hb : D.reg b) (s : ℝ) :
    (D.lawOn b).tail s = len (D.strictOn b s) := by
  simpa using h.tail_lawBetween D.reg_bot bot_le hb s

lemma tail_law (s : ℝ) :
    D.law.tail s = len (D.strict s) :=
  h.tail_lawOn D.reg_top s

lemma tail'_lawBetween (ha : D.reg a) (hab : a ≤ b) (hb : D.reg b) (s : ℝ) :
    (D.lawBetween a b).tail' s = len (D.weakBetween a b s) - len a := by
  apply neg_injective
  rw [← h.derivWithin_callBetween_left ha hab, ← h.call_lawBetween ha hab hb]
  exact ((Law.call_deriv_left _ _).derivWithin (uniqueDiffWithinAt_Iio _)).symm

lemma tail'_lawOn (hb : D.reg b) (s : ℝ) :
    (D.lawOn b).tail' s = len (D.weakOn b s) := by
  simpa using h.tail'_lawBetween D.reg_bot bot_le hb s

lemma tail'_law (s : ℝ) :
    D.law.tail' s = len (D.weak s) :=
  h.tail'_lawOn D.reg_top s

lemma noAtom_lawBetween (ha : D.reg a) (hab : a ≤ b) (hb : D.reg b) :
    (D.lawBetween a b).μ {s} = 0 ↔ D.weakBetween a b s = D.strictBetween a b s := by
  rw [← Law.noJump_iff, ← Law.call_diff_iff, h.call_lawBetween ha hab hb,
    h.differentiableAt_callBetween_iff ha hab]

lemma noAtom_lawOn (hb : D.reg b) :
    (D.lawOn b).μ {s} = 0 ↔ D.weakOn b s = D.strictOn b s := by
  rw [← Law.noJump_iff, ← Law.call_diff_iff, h.call_lawOn hb,
    h.differentiableAt_callOn_iff]

lemma noAtom_law :
    D.law.μ {s} = 0 ↔ D.weak s = D.strict s := by
  rw [← Law.noJump_iff, ← Law.call_diff_iff, h.call_law,
    h.differentiableAt_call_iff]

end Closed

/-! ## Splitting the law at an optimizer -/

lemma optBetween_lo_iff (D : Degree L) (ha : D.reg a) (hab : a ≤ b) :
    D.OptBetween a b s a ↔ D.callBetween a b s = 0 := by
  constructor
  · intro hx
    rw [← hx.eqBetween]
    simp
  · intro he
    exact ⟨ha, le_rfl, hab, by simp [he]⟩

lemma optBetween_hi_iff (D : Degree L) (hab : a ≤ b) (hb : D.reg b) :
    D.OptBetween a b s b ↔ D.putBetween a b s = 0 := by
  constructor
  · intro hx
    rw [← hx.eq_putBetween]
    simp
  · intro he
    refine ⟨hb, hab, le_rfl, ?_⟩
    rw [putBetween, sub_add, sub_eq_zero] at he
    exact he.symm

lemma optOn_bot_iff (D : Degree L) :
    D.OptOn b s ⊥ ↔ D.callOn b s = 0 :=
  D.optBetween_lo_iff D.reg_bot bot_le

lemma optOn_hi_iff (D : Degree L) (hb : D.reg b) :
    D.OptOn b s b ↔ D.putOn b s = 0 :=
  D.optBetween_hi_iff bot_le hb

lemma opt_bot_iff (D : Degree L) : D.Opt s ⊥ ↔ D.call s = 0 :=
  D.optOn_bot_iff

lemma opt_top_iff (D : Degree L) : D.Opt s ⊤ ↔ D.put s = 0 :=
  D.optOn_hi_iff D.reg_top

namespace RegularUSC
variable (h : D.RegularUSC)
include h

lemma upper_lawBetween_iff (ha : D.reg a) (hab : a ≤ b) (hb : D.reg b) :
    (D.lawBetween a b).Upper s ↔ D.OptBetween a b s a := by
  rw [← Law.call_eq_zero, h.call_lawBetween ha hab hb, D.optBetween_lo_iff ha hab]

lemma lower_lawBetween_iff (ha : D.reg a) (hab : a ≤ b) (hb : D.reg b) :
    (D.lawBetween a b).Lower s ↔ D.OptBetween a b s b := by
  rw [← Law.put_eq_zero, h.put_lawBetween ha hab hb, D.optBetween_hi_iff hab hb]

lemma upper_lawOn_iff (hb : D.reg b) :
    (D.lawOn b).Upper s ↔ D.OptOn b s ⊥ :=
  h.upper_lawBetween_iff D.reg_bot bot_le hb

lemma lower_lawOn_iff (hb : D.reg b) :
    (D.lawOn b).Lower s ↔ D.OptOn b s b :=
  h.lower_lawBetween_iff D.reg_bot bot_le hb

lemma upper_law_iff :
    D.law.Upper s ↔ D.Opt s ⊥ :=
  h.upper_lawBetween_iff D.reg_bot bot_le D.reg_top

lemma lower_law_iff :
    D.law.Lower s ↔ D.Opt s ⊤ :=
  h.lower_lawBetween_iff D.reg_bot bot_le D.reg_top

lemma optBetween_iff_bounds (ha : D.reg a) (hb : D.reg b)
    (hx : D.reg x) (hxa : a ≤ x) (hxb : x ≤ b) :
    D.OptBetween a b s x ↔ (D.lawBetween a x).Lower s ∧ (D.lawBetween x b).Upper s := by
  rw [h.lower_lawBetween_iff ha hxa hx, h.upper_lawBetween_iff hx hxb hb]
  exact ⟨fun h => ⟨h.left,h.right⟩, fun h => h.1.of_left_right h.2⟩

lemma lawBetween_eq_add (ha : D.reg a) (hb : D.reg b) (hx : D.OptBetween a b s x) :
    D.lawBetween a b = D.lawBetween a x + D.lawBetween x b := by
  refine Law.ext_call fun t => ?_
  rw [Law.call_add, h.call_lawBetween ha hx.lo hx.reg, h.call_lawBetween hx.reg hx.hi hb,
    h.call_lawBetween ha (hx.lo.trans hx.hi) hb]
  exact hx.callBetween_eq_add ha t

lemma optOn_iff_bounds (hb : D.reg b) (hx : D.reg x) (hxb : x ≤ b) :
    D.OptOn b s x ↔ (D.lawOn x).Lower s ∧ (D.lawBetween x b).Upper s :=
  h.optBetween_iff_bounds D.reg_bot hb hx bot_le hxb

lemma lawOn_eq_add (hb : D.reg b) (hx : D.OptOn b s x) :
    D.lawOn b = D.lawOn x + D.lawBetween x b :=
  h.lawBetween_eq_add D.reg_bot hb hx

lemma opt_iff_bounds (hx : D.reg x) :
    D.Opt s x ↔ (D.lawOn x).Lower s ∧ (D.lawBetween x ⊤).Upper s :=
  h.optOn_iff_bounds D.reg_top hx le_top

lemma law_eq_add (hx : D.Opt s x) :
    D.law = D.lawOn x + D.lawBetween x ⊤ :=
  h.lawOn_eq_add D.reg_top hx

end RegularUSC

namespace Closed
variable (h : D.Closed)
include h

lemma lawBetween_eq_add (ha : D.reg a) (hb : D.reg b) (hx : D.OptBetween a b s x) :
    D.lawBetween a b = D.lawBetween a x + D.lawBetween x b :=
  h.regularUSC.lawBetween_eq_add ha hb hx

lemma lawOn_eq_add (hb : D.reg b) (hx : D.OptOn b s x) :
    D.lawOn b = D.lawOn x + D.lawBetween x b :=
  h.regularUSC.lawOn_eq_add hb hx

lemma law_eq_add (hx : D.Opt s x) :
    D.law = D.lawOn x + D.lawBetween x ⊤ :=
  h.regularUSC.law_eq_add hx

private lemma split_strictBetween (ha : D.reg a) (hab : a ≤ b) (hb : D.reg b) (s : ℝ) :
    D.lawBetween a (D.strictBetween a b s) = (D.lawBetween a b).restrict (Ioi s) ∧
    D.lawBetween (D.strictBetween a b s) b = (D.lawBetween a b).restrict (Iic s) := by
  have hx := h.opt_strictBetween ha hab s
  have p := (h.regularUSC.optBetween_iff_bounds ha hb hx.reg hx.lo hx.hi).mp hx
  refine Law.split_eq_open (h.lawBetween_eq_add ha hb hx).symm p.1 p.2 ?_
  rw [h.mass_lawBetween ha hx.lo hx.reg, h.tail_lawBetween ha hab hb]

lemma lawBetween_strictBetween (ha : D.reg a) (hab : a ≤ b) (hb : D.reg b) (s : ℝ) :
    D.lawBetween a (D.strictBetween a b s) = (D.lawBetween a b).restrict (Ioi s) :=
  (h.split_strictBetween ha hab hb s).1

lemma lawBetween_strictBetween_right (ha : D.reg a) (hab : a ≤ b) (hb : D.reg b) (s : ℝ) :
    D.lawBetween (D.strictBetween a b s) b = (D.lawBetween a b).restrict (Iic s) :=
  (h.split_strictBetween ha hab hb s).2

lemma lawOn_strictOn (hb : D.reg b) (s : ℝ) :
    D.lawOn (D.strictOn b s) = (D.lawOn b).restrict (Ioi s) :=
  (h.split_strictBetween D.reg_bot bot_le hb s).1

lemma lawBetween_strictOn_right (hb : D.reg b) (s : ℝ) :
    D.lawBetween (D.strictOn b s) b = (D.lawOn b).restrict (Iic s) :=
  (h.split_strictBetween D.reg_bot bot_le hb s).2

lemma lawOn_strict (s : ℝ) :
    D.lawOn (D.strict s) = D.law.restrict (Ioi s) :=
  (h.split_strictBetween D.reg_bot bot_le D.reg_top s).1

lemma lawBetween_strict_right (s : ℝ) :
    D.lawBetween (D.strict s) ⊤ = D.law.restrict (Iic s) :=
  (h.split_strictBetween D.reg_bot bot_le D.reg_top s).2

private lemma split_weakBetween (ha : D.reg a) (hab : a ≤ b) (hb : D.reg b) (s : ℝ) :
    D.lawBetween a (D.weakBetween a b s) = (D.lawBetween a b).restrict (Ici s) ∧
    D.lawBetween (D.weakBetween a b s) b = (D.lawBetween a b).restrict (Iio s) := by
  have hx := h.opt_weakBetween ha hab s
  have p := (h.regularUSC.optBetween_iff_bounds ha hb hx.reg hx.lo hx.hi).mp hx
  refine Law.split_eq_closed (h.lawBetween_eq_add ha hb hx).symm p.1 p.2 ?_
  rw [h.mass_lawBetween ha hx.lo hx.reg, h.tail'_lawBetween ha hab hb]

lemma lawBetween_weakBetween (ha : D.reg a) (hab : a ≤ b) (hb : D.reg b) (s : ℝ) :
    D.lawBetween a (D.weakBetween a b s) = (D.lawBetween a b).restrict (Ici s) :=
  (h.split_weakBetween ha hab hb s).1

lemma lawBetween_weakBetween_right (ha : D.reg a) (hab : a ≤ b) (hb : D.reg b) (s : ℝ) :
    D.lawBetween (D.weakBetween a b s) b = (D.lawBetween a b).restrict (Iio s) :=
  (h.split_weakBetween ha hab hb s).2

lemma lawOn_weakOn (hb : D.reg b) (s : ℝ) :
    D.lawOn (D.weakOn b s) = (D.lawOn b).restrict (Ici s) :=
  (h.split_weakBetween D.reg_bot bot_le hb s).1

lemma lawBetween_weakOn_right (hb : D.reg b) (s : ℝ) :
    D.lawBetween (D.weakOn b s) b = (D.lawOn b).restrict (Iio s) :=
  (h.split_weakBetween D.reg_bot bot_le hb s).2

lemma lawOn_weak (s : ℝ) :
    D.lawOn (D.weak s) = D.law.restrict (Ici s) :=
  (h.split_weakBetween D.reg_bot bot_le D.reg_top s).1

lemma lawBetween_weak_right (s : ℝ) :
    D.lawBetween (D.weak s) ⊤ = D.law.restrict (Iio s) :=
  (h.split_weakBetween D.reg_bot bot_le D.reg_top s).2

/-! ## Law on a band of scores -/

variable {t : ℝ}

lemma lawBetween_strictBetween_strictBetween (ha : D.reg a) (hab : a ≤ b) (hb : D.reg b)
    (hst : s ≤ t) :
    D.lawBetween (D.strictBetween a b t) (D.strictBetween a b s) =
      (D.lawBetween a b).restrict (Ioc s t) := by
  have hx := h.opt_strictBetween ha hab t
  have hy := h.opt_strictBetween ha hab s
  have hxy : D.strictBetween a b t ≤ D.strictBetween a b s :=
    h.antitone_strictBetween ha hab hst
  rw [← h.strictBetween_restrict ha ha le_rfl hy.hi hx.lo hxy,
    h.lawBetween_strictBetween_right ha hy.lo hy.reg, h.lawBetween_strictBetween ha hab hb]
  apply Law.μ_injective
  rw [Law.μ_restrict, Law.μ_restrict, Law.μ_restrict,
    MeasureTheory.Measure.restrict_restrict measurableSet_Iic, Iic_inter_Ioi]

lemma lawBetween_strictOn_strictOn (hb : D.reg b) (hst : s ≤ t) :
    D.lawBetween (D.strictOn b t) (D.strictOn b s) =
      (D.lawOn b).restrict (Ioc s t) :=
  h.lawBetween_strictBetween_strictBetween D.reg_bot bot_le hb hst

lemma lawBetween_strict_strict (hst : s ≤ t) :
    D.lawBetween (D.strict t) (D.strict s) =
      D.law.restrict (Ioc s t) :=
  h.lawBetween_strictBetween_strictBetween D.reg_bot bot_le D.reg_top hst

lemma lawBetween_strictBetween_weakBetween (ha : D.reg a) (hab : a ≤ b) (hb : D.reg b)
    (hst : s ≤ t) :
    D.lawBetween (D.strictBetween a b t) (D.weakBetween a b s) =
      (D.lawBetween a b).restrict (Icc s t) := by
  have hx := h.opt_strictBetween ha hab t
  have hy := h.opt_weakBetween ha hab s
  have hxy : D.strictBetween a b t ≤ D.weakBetween a b s :=
    (h.antitone_strictBetween ha hab hst).trans hy.strictBetween_le
  rw [← h.strictBetween_restrict ha ha le_rfl hy.hi hx.lo hxy,
    h.lawBetween_strictBetween_right ha hy.lo hy.reg, h.lawBetween_weakBetween ha hab hb]
  apply Law.μ_injective
  rw [Law.μ_restrict, Law.μ_restrict, Law.μ_restrict,
    MeasureTheory.Measure.restrict_restrict measurableSet_Iic, Iic_inter_Ici]

lemma lawBetween_strictOn_weakOn (hb : D.reg b) (hst : s ≤ t) :
    D.lawBetween (D.strictOn b t) (D.weakOn b s) =
      (D.lawOn b).restrict (Icc s t) :=
  h.lawBetween_strictBetween_weakBetween D.reg_bot bot_le hb hst

lemma lawBetween_strict_weak (hst : s ≤ t) :
    D.lawBetween (D.strict t) (D.weak s) =
      D.law.restrict (Icc s t) :=
  h.lawBetween_strictBetween_weakBetween D.reg_bot bot_le D.reg_top hst

lemma lawBetween_weakBetween_strictBetween (ha : D.reg a) (hab : a ≤ b) (hb : D.reg b)
    (hst : s < t) :
    D.lawBetween (D.weakBetween a b t) (D.strictBetween a b s) =
      (D.lawBetween a b).restrict (Ioo s t) := by
  have hx := h.opt_weakBetween ha hab t
  have hy := h.opt_strictBetween ha hab s
  have hxy : D.weakBetween a b t ≤ D.strictBetween a b s :=
    hx.le hy hst
  rw [← h.weakBetween_restrict ha ha le_rfl hy.hi hx.lo hxy,
    h.lawBetween_weakBetween_right ha hy.lo hy.reg, h.lawBetween_strictBetween ha hab hb]
  apply Law.μ_injective
  rw [Law.μ_restrict, Law.μ_restrict, Law.μ_restrict,
    MeasureTheory.Measure.restrict_restrict measurableSet_Iio, Iio_inter_Ioi]

lemma lawBetween_weakOn_strictOn (hb : D.reg b) (hst : s < t) :
    D.lawBetween (D.weakOn b t) (D.strictOn b s) =
      (D.lawOn b).restrict (Ioo s t) :=
  h.lawBetween_weakBetween_strictBetween D.reg_bot bot_le hb hst

lemma lawBetween_weak_strict (hst : s < t) :
    D.lawBetween (D.weak t) (D.strict s) =
      D.law.restrict (Ioo s t) :=
  h.lawBetween_weakBetween_strictBetween D.reg_bot bot_le D.reg_top hst

lemma lawBetween_weakBetween_weakBetween (ha : D.reg a) (hab : a ≤ b) (hb : D.reg b)
    (hst : s ≤ t) :
    D.lawBetween (D.weakBetween a b t) (D.weakBetween a b s) =
      (D.lawBetween a b).restrict (Ico s t) := by
  have hx := h.opt_weakBetween ha hab t
  have hy := h.opt_weakBetween ha hab s
  have hxy : D.weakBetween a b t ≤ D.weakBetween a b s :=
    h.antitone_weakBetween ha hab hst
  rw [← h.weakBetween_restrict ha ha le_rfl hy.hi hx.lo hxy,
    h.lawBetween_weakBetween_right ha hy.lo hy.reg, h.lawBetween_weakBetween ha hab hb]
  apply Law.μ_injective
  rw [Law.μ_restrict, Law.μ_restrict, Law.μ_restrict,
    MeasureTheory.Measure.restrict_restrict measurableSet_Iio, Iio_inter_Ici]

lemma lawBetween_weakOn_weakOn (hb : D.reg b) (hst : s ≤ t) :
    D.lawBetween (D.weakOn b t) (D.weakOn b s) =
      (D.lawOn b).restrict (Ico s t) :=
  h.lawBetween_weakBetween_weakBetween D.reg_bot bot_le hb hst

lemma lawBetween_weak_weak (hst : s ≤ t) :
    D.lawBetween (D.weak t) (D.weak s) =
      D.law.restrict (Ico s t) :=
  h.lawBetween_weakBetween_weakBetween D.reg_bot bot_le D.reg_top hst

lemma d_strictBetween (ha : D.reg a) (hab : a ≤ b) (hb : D.reg b) (s : ℝ) :
    D.d (D.strictBetween a b s) - D.d a = ((D.lawBetween a b).restrict (Ioi s)).mean := by
  have hx := h.opt_strictBetween ha hab s
  rw [← h.lawBetween_strictBetween ha hab hb, h.mean_lawBetween ha hx.lo hx.reg]

lemma d_strictOn (hb : D.reg b) (s : ℝ) :
    D.d (D.strictOn b s) = ((D.lawOn b).restrict (Ioi s)).mean := by
  simpa using h.d_strictBetween D.reg_bot bot_le hb s

lemma d_strict (s : ℝ) :
    D.d (D.strict s) = (D.law.restrict (Ioi s)).mean :=
  h.d_strictOn D.reg_top s

lemma d_weakBetween (ha : D.reg a) (hab : a ≤ b) (hb : D.reg b) (s : ℝ) :
    D.d (D.weakBetween a b s) - D.d a = ((D.lawBetween a b).restrict (Ici s)).mean := by
  have hx := h.opt_weakBetween ha hab s
  rw [← h.lawBetween_weakBetween ha hab hb, h.mean_lawBetween ha hx.lo hx.reg]

lemma d_weakOn (hb : D.reg b) (s : ℝ) :
    D.d (D.weakOn b s) = ((D.lawOn b).restrict (Ici s)).mean := by
  simpa using h.d_weakBetween D.reg_bot bot_le hb s

lemma d_weak (s : ℝ) :
    D.d (D.weak s) = (D.law.restrict (Ici s)).mean :=
  h.d_weakOn D.reg_top s

end Closed

end OAI.NumberTheory.BSD.Degree
