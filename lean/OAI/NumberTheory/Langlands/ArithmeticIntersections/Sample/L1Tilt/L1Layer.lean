module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sample.L1Tilt.L1Bid

/-!
Layer-cake flag pairings are uniform limits of bids.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Sample.L1Tilt

open Filter Topology TimeGroup

variable {R : Arith} {P : PrimePlaces R} {G : Type} [Group G] [TopologicalSpace G]
variable {s : Sample P G} {A : R.Bundle} {a b : A.Cut}

open _root_.MeasureTheory

private lemma quadrature (h : TimeGroup G → A.Cut → ℝ → ℝ)
    (hi : ∀ z, ∀ x ∈ dom s a b z, Integrable (h z x))
    {g : ℝ → ℝ} (hm : Measurable g) (hg : Integrable g)
    (hle : ∀ z, ∀ x ∈ dom s a b z, ∀ t, |h z x t| ≤ |g t|)
    (hlip : ∀ z, ∀ x ∈ dom s a b z, ∀ t u, |h z x t - h z x u| ≤ |g t - g u|)
    (hw : ∀ t w, 0 ≤ w → Bid s (fun z x => w * h z x t)) :
    Approx s a b (fun z x => ∫ t, h z x t) := by
  intro ε hε
  obtain ⟨n, hn⟩ :=
    ((tendsto_integral_norm_approxOn_sub hm hg).eventually (gt_mem_nhds hε)).exists
  let Q := SimpleFunc.approxOn g hm (Set.range g ∪ {0}) 0 (by simp) n
  have hQ : Integrable ⇑Q := SimpleFunc.integrable_approxOn_range hm hg n
  let w := fun i => volume.real (Q ⁻¹' {i})
  let k := fun z x i => if i = 0 then 0 else h z x (Function.invFun g i)
  refine ⟨fun z x => ∑ i ∈ Q.range, w i * k z x i, Bid.sum _ ?_, fun z x hx => ?_⟩
  · intro i
    by_cases e : i = 0
    · simp only [k, e, ↓reduceIte, mul_zero]; exact Bid.zero
    · simp only [k, ite_eq_right e]; exact hw _ _ measureReal_nonneg
  · let X := Q.map (k z x)
    have e : k z x 0 = 0 := ite_eq_left rfl
    have hX : Integrable ⇑X :=
      ((SimpleFunc.integrable_iff_finMeasSupp.mp hQ).map e).integrable
    have eq : (∫ t, X t) = _ :=
      (X.integral_eq_integral hX).symm.trans (Q.map_integral _ hQ e)
    change |(∫ t, h z x t) - ∑ i ∈ Q.range, volume.real (Q ⁻¹' {i}) • k z x i| ≤ _
    rw [abs_sub_comm, ← eq, ← integral_sub hX (hi z x hx)]
    refine abs_integral_le_integral_abs.trans ((integral_mono
      (hX.sub (hi z x hx)).abs (hQ.sub hg).norm ?_).trans hn.le)
    intro t
    change |k z x (Q t) - h z x t| ≤ ‖Q t - g t‖
    simp only [k, Real.norm_eq_abs]
    split_ifs with et
    · simpa [et] using hle z x hx t
    have mem : Q t ∈ Set.range g ∪ {0} := SimpleFunc.approxOn_mem ..
    exact (hlip z x hx _ t).trans_eq (by rw [Function.invFun_eq (mem.resolve_right et)])

/-- Single layer contribution to the pairing with indicator of x. -/
def pay (F : ℝ → A.Cut) (x : A.Cut) (t : ℝ) : ℝ :=
  rk (x ⊓ F t) - (if t ≤ 0 then rk x else 0)

/-- Relative version. -/
def layer (F : ℝ → A.Cut) (c x : A.Cut) (t : ℝ) : ℝ :=
  pay F x t - pay F c t

/-- Flag input (extended to arbitrary antitone core families). Relative
to an optional core lower bound c; moment condition on [c, b]. -/
structure Flag (s : Sample P G) (a b : A.Cut) where
  ge : ℝ → A.Cut
  c : A.Cut
  core (t) : s.Core A (ge t)
  core_c : s.Core A c
  lower : c ≤ a
  anti : Antitone ge
  l1 : Integrable (layer ge c b)

/-- Layer after translating. -/
def Flag.slice (F : Flag s a b) (z : TimeGroup G) (x : A.Cut) : ℝ → ℝ :=
  layer (fun t => s.act A z (F.ge t)) (s.act A z F.c) x

/-- (Relative) pairing after translating. -/
def Flag.pair (F : Flag s a b) (z : TimeGroup G) (x : A.Cut) : ℝ :=
  ∫ t, F.slice z x t

section

variable {F : ℝ → A.Cut} {t u : ℝ}

private lemma pay_mono (ht : ¬ t ≤ 0) : Monotone (fun x => pay F x t) :=
  fun _ _ h => by simpa only [pay, ite_eq_right ht, sub_zero] using rk_mono (inf_le_inf_right (F t) h)

private lemma pay_anti (ht : t ≤ 0) : Antitone (fun x => pay F x t) := by
  intro x y h
  have k := gap_mono_left h (F t)
  simp only [pay, ite_eq_left ht]
  unfold gap at k; linarith

private lemma diff_mono (hf : Antitone F) (htu : t ≤ u) (he : t ≤ 0 ↔ u ≤ 0) :
    Monotone (fun x => pay F x t - pay F x u) := by
  have g (x : A.Cut) : pay F x t - pay F x u = gap (x ⊓ F t) (F u) := by
    simp only [pay, gap, he, inf_assoc, inf_eq_right.mpr (hf htu), sub_sub_sub_cancel_right]
  simp_rw [g]
  exact fun _ _ h => gap_mono_left (inf_le_inf_right _ h) _

variable {x c : A.Cut}

private lemma abs_bound (h : c ≤ x) (k : x ≤ b) (f : A.Cut → ℝ)
    (hf : Monotone f ∨ Antitone f) :
    |f x - f c| ≤ |f b - f c| := by
  rcases hf with hm | hm
  · rw [abs_of_nonneg (sub_nonneg.mpr (hm h))]
    exact (sub_le_sub_right (hm k) _).trans (le_abs_self _)
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (hm h)), abs_sub_comm]
    exact (sub_le_sub_left (hm k) _).trans (le_abs_self _)

private lemma abs_layer (h : c ≤ x) (k : x ≤ b) :
    |layer F c x t| ≤ |layer F c b t| :=
  abs_bound h k (fun x => pay F x t)
    (by by_cases ht : t ≤ 0; exact .inr (pay_anti ht); exact .inl (pay_mono ht))

private lemma abs_layer_sub (hf : Antitone F) (h : c ≤ x) (k : x ≤ b) :
    |layer F c x t - layer F c x u| ≤ |layer F c b t - layer F c b u| := by
  wlog ht : t ≤ u generalizing t u
  · rw [abs_sub_comm, abs_sub_comm (layer F c b t)]
    exact this (le_of_not_ge ht)
  unfold layer
  rw [sub_sub_sub_comm, sub_sub_sub_comm (pay F b t)]
  apply abs_bound h k (fun x => pay F x t - pay F x u)
  by_cases e : t ≤ 0 ↔ u ≤ 0
  · exact .inl (diff_mono hf ht e)
  · have ht0 : t ≤ 0 := by grind
    have hu0 : ¬ u ≤ 0 := by grind
    exact .inr fun _ _ hj => sub_le_sub (pay_anti ht0 hj) (pay_mono hu0 hj)

private lemma measurable_layer (hf : Antitone F) : Measurable (layer F c x) := by
  have g (x) : Measurable (pay F x) := by
    have m : Antitone (fun t => rk (x ⊓ F t)) :=
      fun _ _ h => rk_mono (inf_le_inf_left _ (hf h))
    exact m.measurable.sub (measurable_const.ite measurableSet_Iic measurable_const)
  exact (g x).sub (g c)

end

namespace Flag

variable (F : Flag s a b) (hs : s.Action) (ha : s.Core A a) (hb : s.Core A b)

include hs

private lemma mono (z) : Antitone (fun t => s.act A z (F.ge t)) :=
  fun _ _ h => (hs.act_le_act (F.core _) (F.core _) z).mpr (F.anti h)

private lemma pay_act {x} (hx : s.Core A x) (z) (t) :
    pay (fun t => s.act A z (F.ge t)) (s.act A z x) t = pay F.ge x t := by
  rw [pay, pay, ← hs.act_inf hx (F.core t), hs.rk_act (hs.core_inf hx (F.core t)), hs.rk_act hx]

private lemma bid (t w) (hw : 0 ≤ w) :
    Bid s (fun z x => w * F.slice z x t) := by
  refine ⟨if t ≤ 0 then 0 else w, -(w * pay F.ge F.c t), [(⟨w, hw⟩, F.ge t)],
    by simp [F.core], fun z x => ?_⟩
  beta_reduce
  rw [slice, layer, pay_act F hs F.core_c]
  rw [CutTilt.refMap_cons, CutTilt.refMap_nil, CutTilt.charge_cons, CutTilt.charge_nil]
  change _ = _ - (w * gap x _ + 0) + _
  rw [pay, gap]; split_ifs <;> ring

include hb

private lemma slice_top (z) :
    F.slice z (s.act A z b) = layer F.ge F.c b := by
  ext t
  rw [slice, layer, layer, pay_act F hs hb, pay_act F hs F.core_c]

include ha

private lemma bound (z) (x) (hx : x ∈ dom s a b z) (t) :
    |F.slice z x t| ≤ |layer F.ge F.c b t| := by
  rw [← F.slice_top hs hb z]
  exact abs_layer (((hs.act_le_act F.core_c ha z).mpr F.lower).trans hx.1) hx.2

lemma integrable (z) (x) (hx : x ∈ dom s a b z) : Integrable (F.slice z x) := by
  refine F.l1.mono (measurable_layer (F.mono hs z)).aestronglyMeasurable ?_
  filter_upwards with t
  exact F.bound hs ha hb z x hx t

lemma approx : Approx s a b F.pair := by
  apply quadrature _ (F.integrable hs ha hb) (measurable_layer F.anti) F.l1
    (F.bound hs ha hb) _ (F.bid hs)
  intro z x hx t u
  rw [← F.slice_top hs hb z]
  exact abs_layer_sub (F.mono hs z)
    (((hs.act_le_act F.core_c ha z).mpr F.lower).trans hx.1) hx.2

end Flag

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Sample.L1Tilt
