module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Grow
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Interval charges

`charge a b` integrates a scalar against Lebesgue measure on the
(unoriented) interval. Some wrappers for estimating charges (primarily
of continuous nonnegative functions), and for using Gronwall's inequality
in this setting.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Billing

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Ultra.Grow

open MeasureTheory Set Filter Real

def charge (a b : ℝ) (f : ℝ → ℝ) : ℝ :=
  ∫ t in uIcc a b, f t

structure Rate (a b : ℝ) (f : ℝ → ℝ) : Prop where
  cont : ContinuousOn f (uIcc a b)
  nn : ∀ t ∈ uIcc a b, 0 ≤ f t

section
variable {a b s t : ℝ} {f g : ℝ → ℝ}

lemma charge_comm (a b : ℝ) (f : ℝ → ℝ) : charge a b f = charge b a f := by
  rw [charge, uIcc_comm, charge]

lemma charge_of_le (h : a ≤ b) (f : ℝ → ℝ) : charge a b f = ∫ t in a..b, f t := by
  rw [charge, uIcc_of_le h, integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le h]

lemma charge_of_ge (h : b ≤ a) (f : ℝ → ℝ) : charge a b f = -(∫ t in a..b, f t) := by
  rw [charge_comm, charge_of_le h, intervalIntegral.integral_symm]

lemma charge_self (a : ℝ) (f : ℝ → ℝ) : charge a a f = 0 := by
  rw [charge_of_le le_rfl, intervalIntegral.integral_same]

lemma charge_const (a b c : ℝ) : charge a b (fun _ => c) = |b-a| * c := by
  rcases le_total a b with h | h
  · rw [charge_of_le h, intervalIntegral.integral_const, smul_eq_mul,
      abs_of_nonneg (by linarith)]
  · rw [charge_of_ge h, intervalIntegral.integral_const, smul_eq_mul,
      abs_of_nonpos (by linarith), neg_mul]

lemma charge_congr (h : ∀ t ∈ uIcc a b, f t = g t) : charge a b f = charge a b g :=
  setIntegral_congr_fun measurableSet_uIcc h

lemma charge_mono (hf : ContinuousOn f (uIcc a b)) (hg : ContinuousOn g (uIcc a b))
    (h : ∀ t ∈ uIcc a b, f t ≤ g t) : charge a b f ≤ charge a b g :=
  setIntegral_mono_on hf.integrableOn_Icc hg.integrableOn_Icc measurableSet_uIcc h

lemma charge_add (hf : ContinuousOn f (uIcc a b)) (hg : ContinuousOn g (uIcc a b)) :
    charge a b (fun t => f t + g t) = charge a b f + charge a b g :=
  integral_add hf.integrableOn_Icc hg.integrableOn_Icc

lemma charge_mul (a b c : ℝ) (f : ℝ → ℝ) :
    charge a b (fun t => c * f t) = c * charge a b f :=
  integral_const_mul ..

lemma charge_split (hf : ContinuousOn f (uIcc a b)) (ht : t ∈ uIcc a b) :
    charge a t f + charge t b f = charge a b f := by
  have h := intervalIntegral.integral_add_adjacent_intervals
    (μ := volume)
    ((hf.mono (uIcc_subset_uIcc_left ht)).intervalIntegrable)
    ((hf.mono (uIcc_subset_uIcc_right ht)).intervalIntegrable)
  rcases mem_uIcc.mp ht with ⟨l,r⟩ | ⟨l,r⟩
  · rw [charge_of_le l, charge_of_le r, charge_of_le (l.trans r), h]
  · rw [charge_of_ge r, charge_of_ge l, charge_of_ge (l.trans r), ← neg_add, h]

namespace Rate

lemma const (a b : ℝ) {c : ℝ} (hc : 0 ≤ c) : Rate a b (fun _ => c) :=
  ⟨continuousOn_const, fun _ _ => hc⟩

lemma flip (hf : Rate a b f) : Rate b a f := by
  constructor
  · rw [uIcc_comm]; exact hf.cont
  · rw [uIcc_comm]; exact hf.nn

lemma part (hf : Rate a b f) (hs : s ∈ uIcc a b) (ht : t ∈ uIcc a b) :
    Rate s t f :=
  ⟨hf.cont.mono (uIcc_subset_uIcc hs ht), fun _ h => hf.nn _ (uIcc_subset_uIcc hs ht h)⟩

lemma add (hf : Rate a b f) (hg : Rate a b g) :
    Rate a b (fun x => f x + g x) :=
  ⟨hf.cont.add hg.cont, fun x hx => add_nonneg (hf.nn x hx) (hg.nn x hx)⟩

lemma mul (hf : Rate a b f) (hg : Rate a b g) :
    Rate a b (fun x => f x * g x) :=
  ⟨hf.cont.mul hg.cont, fun x hx => mul_nonneg (hf.nn x hx) (hg.nn x hx)⟩

lemma norm {E : Type*} [SeminormedAddCommGroup E] {F : ℝ → E}
    (h : ContinuousOn F (uIcc a b)) : Rate a b (fun x => ‖F x‖) :=
  ⟨h.norm, fun _ _ => norm_nonneg _⟩

lemma nonneg (hf : Rate a b f) : 0 ≤ charge a b f :=
  setIntegral_nonneg measurableSet_uIcc hf.nn

lemma part_le (hf : Rate a b f) (hs : s ∈ uIcc a b) (ht : t ∈ uIcc a b) :
    charge s t f ≤ charge a b f :=
  setIntegral_mono_set hf.cont.integrableOn_Icc
    ((ae_restrict_mem measurableSet_uIcc).mono hf.nn)
    (.of_forall (uIcc_subset_uIcc hs ht))

lemma mono (hf : Rate a b f) (hg : Rate a b g)
    (h : ∀ t ∈ uIcc a b, f t ≤ g t) : charge a b f ≤ charge a b g :=
  charge_mono hf.cont hg.cont h

end Rate

lemma norm_integral_le_charge {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a b : ℝ) (F : ℝ → E) :
    ‖∫ t in a..b, F t‖ ≤ charge a b (fun t => ‖F t‖) := by
  rw [charge, uIcc, integral_Icc_eq_integral_Ioc]
  exact intervalIntegral.norm_integral_le_integral_norm_uIoc

lemma norm_sub_le_charge {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {F F' : ℝ → E}
    (hd : ∀ t ∈ uIcc a b, HasDerivAt F (F' t) t) (hc : ContinuousOn F' (uIcc a b)) :
    ‖F b - F a‖ ≤ charge a b (fun t => ‖F' t‖) := by
  rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable]
  exact norm_integral_le_charge ..

def sign (a b : ℝ) : ℝ := if a ≤ b then 1 else -1

lemma charge_sign (ht : t ∈ uIcc a b) (f : ℝ → ℝ) :
    charge a t f = sign a b * ∫ x in a..t, f x := by
  unfold sign
  split
  · rename_i h
    rw [uIcc_of_le h] at ht
    rw [charge_of_le ht.1, one_mul]
  · rename_i h
    rw [uIcc_of_ge (le_of_not_ge h)] at ht
    rw [charge_of_ge ht.2, neg_one_mul]

lemma charge_primitive (hf : ContinuousOn f (uIcc a b)) :
    ∃ F : ℝ → ℝ, (∀ t ∈ uIcc a b, F t = charge a t f) ∧
      ∀ t ∈ uIcc a b, HasDerivAt F (sign a b * f t) t := by
  let F := (uIcc a b).domRestrict f ∘ projIcc _ _ (inf_le_left.trans le_sup_left)
  have hc : Continuous F := hf.domRestrict.comp continuous_projIcc
  have he (t) (ht : t ∈ uIcc a b) : F t = f t := by
    unfold F
    erw [Function.comp_apply, projIcc_of_mem _ ht]; rfl
  refine ⟨fun t => sign a b * ∫ x in a..t, F x, fun t ht => ?_, fun t ht => ?_⟩
  · dsimp only
    rw [← charge_sign ht]
    exact charge_congr fun x hx => he x (uIcc_subset_uIcc_left ht hx)
  · rw [← he t ht]
    exact (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable a t)
      (hc.stronglyMeasurableAtFilter ..) hc.continuousAt).const_mul _

lemma continuousOn_charge (hf : ContinuousOn f (uIcc a b)) :
    ContinuousOn (fun t => charge a t f) (uIcc a b) := by
  obtain ⟨_, h, h'⟩ := charge_primitive hf
  exact ContinuousOn.congr (fun t ht => (h' t ht).continuousAt.continuousWithinAt)
    fun _ ht => (h _ ht).symm

lemma charge_ftc {F : ℝ → ℝ} (hf : ContinuousOn f (uIcc a b))
    (hd : ∀ t ∈ uIcc a b, HasDerivAt F (sign a b * f t) t) :
    charge a b f = F b - F a := by
  rw [charge_sign right_mem_uIcc, ← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (continuousOn_const.mul hf).intervalIntegrable

/-- Integral Gronwall with continuous rates. -/
lemma gronwall {c : ℝ} {h w g : ℝ → ℝ} (hf : ContinuousOn f (uIcc a b))
    (hsol : ∀ t ∈ uIcc a b, h t ≤ c + charge a t f)
    (hw : Rate a b w) (hg : Rate a b g)
    (hb : ∀ t ∈ uIcc a b, f t ≤ w t * h t + g t) :
    h b ≤ exp (charge a b w) * (c + charge a b g) := by
  obtain ⟨F, hF, hF'⟩ := charge_primitive hf
  obtain ⟨W, hW, hW'⟩ := charge_primitive hw.cont
  let v t := exp (-(W t)) * (c + F t)
  let e t := exp (-(W t)) * (f t - w t * (c + F t))
  have hc : ContinuousOn e (uIcc a b) := fun t ht =>
    ((hW' t ht).continuousAt.neg.rexp.continuousWithinAt).mul
      ((hf t ht).sub ((hw.cont t ht).mul (continuousWithinAt_const.add
        (hF' t ht).continuousAt.continuousWithinAt)))
  have hd : ∀ t ∈ uIcc a b, HasDerivAt v (sign a b * e t) t := by
    intro t ht
    convert! (hW' t ht).neg.exp.mul ((hF' t ht).const_add c) using 1
    unfold e
    simp only [Pi.neg_apply]
    ring
  have hm : charge a b e ≤ charge a b g := by
    refine charge_mono hc hg.cont fun t ht => ?_
    unfold e
    rw [hF t ht, hW t ht]
    have : exp (-charge a t w) ≤ 1 := exp_le_one_iff.mpr
      (neg_nonpos.mpr (hw.part left_mem_uIcc ht).nonneg)
    apply (mul_le_of_le_one_left (hg.nn _ ht) this).trans'
    apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
    linarith [hb t ht, mul_le_mul_of_nonneg_left (hsol t ht) (hw.nn t ht)]
  rw [charge_ftc hc hd] at hm
  unfold v at hm
  rw [hF a left_mem_uIcc, hW a left_mem_uIcc, charge_self, charge_self,
    hF b right_mem_uIcc, hW b right_mem_uIcc, neg_zero, add_zero, exp_zero, one_mul,
    exp_neg, sub_le_iff_le_add', inv_mul_le_iff₀ (exp_pos _)] at hm
  exact (hsol b right_mem_uIcc).trans hm

end

/-! ## Charges with budgets -/

open Ultra

abbrev Stop (a b t : Hy ℝ) := Ev (t ∈ uIcc a b)

/-- A nonnegative continuous cost with acceptable integral. -/
structure Bill (β : Budget) (A a b : Hy ℝ) (f : Hy (ℝ → ℝ)) : Prop where
  rate : Ev (Rate a b f)
  bound : charge a b f ≲[β] A

variable {α β : Budget} {A B a b s t : Hy ℝ} {f g : Hy (ℝ → ℝ)}

lemma stop_left : Stop a b a := .of_forall left_mem_uIcc
lemma stop_right : Stop a b b := .of_forall right_mem_uIcc

lemma stop_part {u : Hy ℝ} (hs : Stop a b s) (ht : Stop a b t)
    (hu : Stop s t u) : Stop a b u := by
  filter_upwards [hs,ht,hu] with i hs ht hu using uIcc_subset_uIcc hs ht hu

lemma stop_of_left (ht : Stop a b t) (hs : Stop a t s) : Stop a b s :=
  stop_part stop_left ht hs

lemma stop_of_right (ht : Stop a b t) (hs : Stop t b s) : Stop a b s :=
  stop_part ht stop_right hs

namespace Bill

lemma mono (hf : Bill β A a b f) (h : A ≲[β] B) : Bill β B a b f :=
  ⟨hf.rate, hf.bound.trans h⟩

lemma mono_budget (hf : Bill α A a b f) (h : α ≤ β) : Bill β A a b f :=
  ⟨hf.rate, hf.bound.mono h⟩

lemma nn (hf : Bill β A a b f) (ht : Stop a b t) : Ev (0 ≤ f t) := by
  filter_upwards [hf.rate, ht] with i hf ht using hf.nn t ht

lemma part (hf : Bill β A a b f) (hs : Stop a b s) (ht : Stop a b t) :
    Bill β A s t f := by
  have h : Ev (Rate s t f ∧ 0 ≤ charge s t f ∧ charge s t f ≤ charge a b f) := by
    filter_upwards [hf.rate,hs,ht] with i hf hs ht using
      ⟨hf.part hs ht, (hf.part hs ht).nonneg, hf.part_le hs ht⟩
  exact ⟨h.left, by ugrow [h.right, hf.bound]⟩

lemma first (hf : Bill β A a b f) (ht : Stop a b t) : Bill β A a t f :=
  hf.part stop_left ht

lemma flip (hf : Bill β A a b f) : Bill β A b a f :=
  hf.part stop_right stop_left

lemma const {x : Hy ℝ} (hx : Ev (0 ≤ x)) (hb : (b-a) * x ≲[β] A) :
    Bill β A a b (fun _ => x) :=
  ⟨hx.mono (Rate.const a b),
    by simp only [charge_const]; ugrow [hb]⟩

lemma add (hf : Bill β A a b f) (hg : Bill β A a b g) :
    Bill β A a b (fun t => f t + g t) := by
  have h : Ev (Rate a b (fun t => f t + g t) ∧
      charge a b (fun t => f t + g t) = charge a b f + charge a b g) := by
    filter_upwards [hf.rate,hg.rate] with i hf hg using
      ⟨hf.add hg, charge_add hf.cont hg.cont⟩
  exact ⟨h.left, by ugrow [h.right,hf.bound,hg.bound]⟩

lemma mul {x : Hy ℝ} (hf : Bill β A a b f) (hx : Ev (0 ≤ x)) :
    Bill β (x*A) a b (fun t => x * f t) := by
  constructor
  · filter_upwards [hf.rate,hx] with i hf hx using (Rate.const _ _ hx).mul hf
  · simp only [charge_mul]
    ugrow [hf.bound]

/-- Comparison needs only asymptotic domination pointwise. -/
lemma of_bound (hf : Bill β A a b f) (hg : Ev (Rate a b g))
    (h : ∀ t : Hy ℝ, Stop a b t → g t ≲[β] f t) : Bill β A a b g := by
  obtain ⟨C,hC,hp,hC'⟩ := β.uniform (fun t => t ∈ uIcc a b) g f h
  have e : Ev (0 ≤ charge a b g ∧ charge a b g ≤ C * charge a b f) := by
    filter_upwards [hf.rate,hg,hC',hp] with i hf hg hm hp
    rw [← charge_mul]
    refine ⟨hg.nonneg, hg.mono ((Rate.const _ _ hp.le).mul hf) fun t ht => ?_⟩
    simpa only [abs_of_nonneg (hg.nn t ht), abs_of_nonneg (hf.nn t ht)] using hm t ht
  exact ⟨hg, by ugrow [e, hf.bound, hC]⟩

lemma of_parts (hf : Ev (Rate a b f)) (ht : Stop a b t)
    (hl : Bill β A a t f) (hr : Bill β A t b f) : Bill β A a b f := by
  have h : Ev (charge a t f + charge t b f = charge a b f) := by
    filter_upwards [hf,ht] with i hf ht using charge_split hf.cont ht
  exact ⟨hf, by ugrow [h, hl.bound, hr.bound]⟩

end Bill

/-! ## Gronwall with budgets -/

/-- An acceptable coefficient for Gronwall: it can take pointwise
`α` losses and still cause only `β` losses after exponentiation. -/
structure Coeff (α β : Budget) (a b : Hy ℝ) (w : Hy (ℝ → ℝ)) : Prop where
  rate : Ev (Rate a b w)
  bound (C : Hy ℝ) : Ev (0 < C) → C ≲[α] 1 →
    exp (C * charge a b w) ≲[β] 1

lemma Coeff.part (hw : Coeff α β a b f) (hs : Stop a b s) (ht : Stop a b t) :
    Coeff α β s t f := by
  constructor
  · filter_upwards [hw.rate, hs, ht] with i hw hs ht using hw.part hs ht
  intro C hp hC
  have h : Ev (0 < exp (C * charge s t f) ∧
      exp (C * charge s t f) ≤ exp (C * charge a b f)) := by
    filter_upwards [hw.rate,hs,ht,hp] with i hw hs ht hp
    exact ⟨exp_pos _, exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hw.part_le hs ht) hp.le)⟩
  ugrow [h, hw.bound C hp hC]

private lemma room (h : A ≺[β] B) :
    ∃ M : Hy ℝ, Ev (0 < M) ∧ 1 ≺[β] M ∧ M*A ≺[β] B := by
  by_cases h₀ : Ev (A = 0)
  · obtain ⟨M, hp, hM⟩ := β.proper'
    exact ⟨M, hp, by ugrow [hM], by ugrow [h₀,h]⟩
  · exact ⟨Real.sqrt (|B| / |A|), by ugrow [h,h₀]⟩

variable {w h : Hy (ℝ → ℝ)} {c : Hy ℝ}

/-- An integral inequality with continuous nonnegative quantities. -/
structure Runs (a b : ℝ) (c : ℝ) (h f : ℝ → ℝ) : Prop where
  state : Rate a b h
  source : Rate a b f
  estimate (t : ℝ) : t ∈ uIcc a b → h t ≤ c + charge a t f

lemma Runs.first {a b c t : ℝ} {h f : ℝ → ℝ}
    (hr : Runs a b c h f) (ht : t ∈ uIcc a b) : Runs a t c h f :=
  ⟨hr.state.part left_mem_uIcc ht, hr.source.part left_mem_uIcc ht,
    fun s hs => hr.estimate s (uIcc_subset_uIcc_left ht hs)⟩

lemma Runs.initial {a b c : ℝ} {h f : ℝ → ℝ} (hr : Runs a b c h f) :
    h a ≤ c := by
  simpa only [charge_self, add_zero] using hr.estimate a left_mem_uIcc

private lemma gronwall_last
    (hr : Ev (Runs a b c h f)) (hc : c ≲[β] A)
    (hw : Coeff α β a b w) (hg : Bill β A a b g)
    (hb : ∀ t : Hy ℝ, Stop a b t → f t ≲[α] w t * h t ∨ f t ≲[β] g t) :
    h b ≲[β] A := by
  by_contra bad
  change A ≺[β] h b at bad
  obtain ⟨M, hp, hm, hx⟩ := room bad
  have d (t : Hy ℝ) (ht : Stop a b t) :
      max 0 (f t - M * g t) ≲[α] w t * h t := by
    rcases hb t ht with hf | hf
    · have hle : Ev (0 ≤ max 0 (f t - M * g t) ∧ max 0 (f t - M * g t) ≤ f t) := by
        filter_upwards [hr,ht,hp,hg.nn ht] with i hr ht hp hn using
          ⟨le_max_left .., max_le (hr.source.nn t ht) (sub_le_self _ (mul_nonneg hp.le hn))⟩
      ugrow [hle,hf]
    · have hz : Ev (max 0 (f t - M * g t) = 0) :=
        (show Ev (f t ≤ M * g t) by ugrow [hf,hp,hm,hg.nn ht]).mono
          fun h => max_eq_left (sub_nonpos.mpr h)
      ugrow [hz]
  obtain ⟨C, hC, cp, hC'⟩ := α.uniform (fun t => t ∈ uIcc a b)
    (fun t => max 0 (f t - M * g t)) (fun t => w t * h t) d
  have e : Ev (0 ≤ h b ∧ h b ≤
      exp (C * charge a b w) * (c + M * charge a b g)) := by
    filter_upwards [hr,hw.rate,hg.rate,hp,cp,hC'] with i hr hw hg hp cp hC'
    rw [← charge_mul, ← charge_mul]
    refine ⟨hr.state.nn _ right_mem_uIcc, gronwall hr.source.cont hr.estimate
      ((Rate.const _ _ cp.le).mul hw) ((Rate.const _ _ hp.le).mul hg) ?_⟩
    intro t ht
    specialize hC' t ht
    rw [abs_of_nonneg (mul_nonneg (hw.nn t ht) (hr.state.nn t ht))] at hC'
    rw [mul_assoc]
    exact sub_le_iff_le_add.mp ((le_max_right ..).trans ((le_abs_self _).trans hC'))
  have ew := hw.bound C cp (α.bound_one.mpr hC)
  exact hx (by ugrow [e, ew, hc, hm, hg.bound])

/-- Gronwall estimate. Pay a source from the coefficient times the current
state size, or from a forcing bill. Pointwise asymptotic bounds suffice,
even though the two terms may have **different** budgets. -/
@[elab_without_expected_type]
lemma gronwall_bound
    (hr : Ev (Runs a b c h f)) (hc : c ≲[β] A)
    (hw : Coeff α β a b w) (hg : Bill β A a b g)
    (hb : ∀ t : Hy ℝ, Stop a b t → f t ≲[α] w t * h t ∨ f t ≲[β] g t)
    (ht : Stop a b t) : h t ≲[β] A := by
  refine gronwall_last (h := h) (f := f) ?_ hc (hw.part stop_left ht)
    (hg.first ht) (fun s hs => hb s (stop_of_left ht hs))
  filter_upwards [hr, ht] with i hr ht using hr.first ht

/-- First hit walking from a to b. -/
lemma first_hit {a b M : ℝ} {h : ℝ → ℝ} (hc : ContinuousOn h (uIcc a b))
    (ha : h a ≤ M) (hb : M ≤ h b) :
    ∃ t ∈ uIcc a b, h t = M ∧ ∀ s ∈ uIcc a t, h s ≤ M := by
  have hk : IsCompact (uIcc a b ∩ h ⁻¹' {M}) :=
    isCompact_uIcc.of_isClosed_subset
      (hc.preimage_isClosed_of_isClosed isCompact_uIcc.isClosed isClosed_singleton) inter_subset_left
  obtain ⟨p, hp, hp'⟩ := intermediate_value_uIcc hc (mem_uIcc_of_le ha hb)
  obtain ⟨t, ⟨ht, ht'⟩, hmin⟩ := hk.exists_isMinOn (f := fun x => |x-a|)
    ⟨p,hp,hp'⟩ (by fun_prop)
  refine ⟨t,ht,ht', fun s hs => ?_⟩
  by_contra! bad
  have hs' := uIcc_subset_uIcc_left ht hs
  obtain ⟨q,hq,hq'⟩ := intermediate_value_uIcc (hc.mono (uIcc_subset_uIcc_left hs'))
    (mem_uIcc_of_le ha bad.le)
  have le : |t-a| ≤ |s-a| :=
    (hmin ⟨uIcc_subset_uIcc_left hs' hq, hq'⟩).trans (abs_sub_left_of_mem_uIcc hq)
  have e : s = t := by
    rcases mem_uIcc.mp hs with ⟨l,r⟩|⟨l,r⟩
    · rw [abs_of_nonneg (sub_nonneg.mpr l)] at le
      linarith [le_abs_self (t-a)]
    · rw [abs_of_nonpos (sub_nonpos.mpr r)] at le
      linarith [neg_le_abs (t-a)]
  rw [e] at bad
  exact bad.ne' ht'

lemma bootstrap {M : Hy ℝ}
    (hc : Ev (ContinuousOn h (uIcc a b))) (hi : h a ≲[β] A)
    (hp : Ev (0 < M)) (hm : A ≺[β] M)
    (hb : ∀ s : Hy ℝ, Stop a b s → Ev (∀ u ∈ uIcc a s, h u ≤ M) → h s ≲[β] A)
    (ht : Stop a b t) : h t ≲[β] A := by
  refine hb t ht ?_
  rw [ev_forall]; intro u
  rw [ev_imp]; intro hu'
  have hu := stop_of_left ht hu'
  by_contra bad
  have hu0 : Ev (M ≤ h u) := by ugrow [bad]
  have hi0 : Ev (h a ≤ M) := by ugrow [hi,hp,hm]
  have hit : Ev (∃ p ∈ uIcc a u, h p = M ∧ ∀ v ∈ uIcc a p, h v ≤ M) := by
    filter_upwards [hc,hu,hi0,hu0] with i hc hu hi hb using
      first_hit (hc.mono (uIcc_subset_uIcc_left hu)) hi hb
  obtain ⟨p,h⟩ := ev_exists.mp hit
  exact hm (by ugrow [hb p (stop_of_left hu h.left) h.right.right,h.right.left])

/-- Like `gronwall_bound`, but a bootstrap cap on state is available for
the pointwise estimate. -/
@[elab_without_expected_type]
lemma gronwall_bootstrap {M : Hy ℝ}
    (hr : Ev (Runs a b c h f)) (hc : c ≲[β] A)
    (hw : Coeff α β a b w) (hg : Bill β A a b g)
    (hp : Ev (0 < M)) (hm : A ≺[β] M)
    (hb : ∀ t : Hy ℝ, Stop a b t → Ev (h t ≤ M) →
      f t ≲[α] w t * h t ∨ f t ≲[β] g t)
    (ht : Stop a b t) : h t ≲[β] A := by
  have hi : Ev (0 ≤ h a ∧ h a ≤ c) :=
    hr.mono fun hr => ⟨hr.state.nn _ left_mem_uIcc, hr.initial⟩
  refine bootstrap (hr.mono (fun hr => hr.state.cont))
    (by ugrow [hi,hc]) hp hm ?_ ht
  intro s hs hl
  have hfirst : Ev (Runs a s c h f) := by
    filter_upwards [hr,hs] with i hr hs using hr.first hs
  refine gronwall_last hfirst hc (hw.part stop_left hs) (hg.first hs) ?_
  intro u hu
  refine hb u (stop_of_left hs hu) ?_
  filter_upwards [hl,hu] with i hl hu using hl u hu

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Billing
