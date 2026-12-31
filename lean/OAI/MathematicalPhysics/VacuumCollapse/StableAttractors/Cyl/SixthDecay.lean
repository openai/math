module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthSegment
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvBounds -- also exports exists_cv_mod, frequently used below us
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSpillover

/-!
# Uniform exponential decay via middle-step contraction

Variants of the semi-uniform subadditive ergodic principle on partial dynamics,
proved directly. The main result `test_rate` applies to a system of multiplicative
bounds q along finite segments, in either time direction d. We only need

* bounded cost on bounded durations;
* pointwise improvement: viewed from the middle of arbitrarily long segments,
  some positive duration has cost strictly below exp(r × duration).

Get uniform exponential estimates at rate strictly better than r.

Working with a hyper-system absorbs most compactness at once:

* At any hyper-state surviving in both directions for all finite time, a fixed
  positive duration must work, with an appreciable gap. This is generally seen
  by passing to a limiting complete trajectory.
* Underspill: one D simultaneously bounds that duration above and away from zero,
  ensures rate improvement to r−1/D, and bounds how far in each direction we
  need to see. This is `Step`.
* Again by underspill, at the improved rate durations ≤ D incur only a bounded
  prefactor. This is `Short`.
* `iterate` concatenates steps, only paying this prefactor at the ends.

See `MarkAPI` (growth of derivatives with given periodic spectrum), `Rate`
(frequency bounds, horizon dynamics, persistence) and `Course` (exit estimate).

First some elementary (mostly hyperreal) helpers used here and in those files.
-/

@[expose] public section

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl

set_option autoImplicit false

open Set Filter Topology Real

section Hyper

theorem underspill (L : ℝ) {p : ℋ (ℝ → Prop)}
    (good : ∀ C : ℋ ℝ, Follows C atTop → Ev (p C)) :
    ∃ C ≥ L, Ev (p C) :=
  ((eventually_ge_atTop L).and (Spillover.standard good)).exists

variable {x y : ℋ ℝ} {a b : ℝ}

theorem top_ge (h : Follows x atTop) (b : ℝ) : Ev (b ≤ x) :=
  tendsto_atTop.mp h b

theorem top_gt (h : Follows x atTop) (b : ℝ) : Ev (b < x) :=
  h.eventually (eventually_gt_atTop b)

theorem top_of_not_cv (hl : Ev (a ≤ x)) (h : ¬ ∃ c, Cv x c) :
    Follows x atTop := by
  apply tendsto_atTop.mpr
  intro b
  change Ev (b ≤ x)
  by_contra he
  have h' : Ev (x ∈ Icc a b) := by
    evt [hl, Ev.not_iff.mpr he] with hl he
    exact ⟨hl, le_of_not_ge he⟩
  obtain ⟨c, _, hc⟩ := exists_cv_mem isCompact_Icc h'
  exact h ⟨c, hc⟩

theorem cv_lt (hx : Cv x a) (h : a < b) : Ev (x < b) :=
  hx.ev (gt_mem_nhds h)

theorem cv_gt (hx : Cv x a) (h : b < a) : Ev (b < x) :=
  hx.ev (lt_mem_nhds h)

theorem cv_lt_top (hx : Cv x a) (hy : Follows y atTop) :
    Ev (x < y) := by
  obtain ⟨b, hb⟩ := exists_gt a
  evt [cv_lt hx hb, top_ge hy b] with h₁ h₂
  exact h₁.trans_le h₂

theorem cv_slide {t u c : ℋ ℝ} {a x : ℝ} (ht : Cv (t-c) a) (hx : Cv (u-t) x) :
    Cv (u-c) (a+x) := by
  rw [add_comm]
  simpa only [sub_add_sub_cancel] using show Cv ((u-t)+(t-c)) (x+a) from hx.add ht

end Hyper

theorem periodic_sub_z {L : ℝ} {α : Type*} {f : ℝ → ℝ → α}
    (p : ∀ s t, f (s+L) (t+L) = f s t) (s t : ℝ) (k : ℤ) :
    f (s-k*L) (t-k*L) = f s t := by
  have h : Function.Periodic (fun a : ℝ => f (s+a) (t+a)) L := by
    intro a
    simp only [← add_assoc, p]
  simpa only [zsmul_eq_mul, sub_eq_add_neg, zero_add, add_zero] using h.sub_zsmul_eq (x := 0) k

theorem tendsto_multiples {L : ℝ} (pos : 0 < L) :
    Tendsto (fun n : ℕ => n*L) atTop atTop :=
  tendsto_natCast_atTop_atTop.atTop_mul_const pos

theorem decay_exp {u : ℝ} (neg : u < 0) :
    Tendsto (fun t => exp (u*t)) atTop (𝓝 0) :=
  tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg neg)

theorem decay_mul_exp {u : ℝ} (neg : u < 0) (B : ℝ) :
    Tendsto (fun t => B * exp (u*t)) atTop (𝓝 0) :=
  mul_zero B ▸ (decay_exp neg).const_mul B

theorem eventually_small_exp {u : ℝ} (neg : u < 0) (B : ℝ) {ε : ℝ} (pos : 0 < ε) :
    ∀ᶠ t in atTop, B * exp (u*t) < ε :=
  (decay_mul_exp neg B).eventually (gt_mem_nhds pos)

/-- Induction via real measure, fixed positive decrement. -/
theorem step_induction {A : Type*} {ε : ℝ} (pos : 0 < ε) (f : A → ℝ) {P : A → Prop} {L : ℝ}
    (step : ∀ a, L ≤ f a → (∀ b, L ≤ f b → f b ≤ f a - ε → P b) → P a) :
    ∀ a, L ≤ f a → P a := by
  intro a h
  obtain ⟨n, hn⟩ := exists_nat_gt ((f a-L)/ε)
  rw [div_lt_iff₀ pos] at hn
  induction n generalizing a with
  | zero => rw [Nat.cast_zero, zero_mul, sub_neg] at hn; exact (hn.not_ge h).elim
  | succ n ih =>
    rw [Nat.cast_succ, add_mul, one_mul, ← sub_lt_iff_lt_add, sub_right_comm] at hn
    exact step a h fun b hb lt => ih b hb ((sub_le_sub_right lt _).trans_lt hn)

/-- System of tests: along segments starting in state z at time a, ending at b,
there's a flow (`move`) and a cost q. Such segments restrict to subintervals (either
orientation); costs are submultiplicative in the direction σ. -/
structure Subtests {A : Type} (σ : ℝ)
    (ok : ℝ → ℝ → A → Prop) (move : ℝ → ℝ → A → A) (q : ℝ → ℝ → A → ℝ) : Prop where
  start : ∀ {a b z}, ok a b z → move a a z = z
  restrict : ∀ {a b z t u}, ok a b z → t ∈ uIcc a b → u ∈ uIcc a b →
    ok t u (move a t z) ∧ move t u (move a t z) = move a u z
  nonneg : ∀ a b z, 0 ≤ σ*(b-a) → ok a b z → 0 ≤ q a b z
  sub : ∀ a b c z, 0 ≤ σ*(b-a) → 0 ≤ σ*(c-b) → ok a c z →
    q a c z ≤ q a b z * q b c (move a b z)

variable {A : Type} (d : Side)

private def Short (ok : ℝ → ℝ → A → Prop) (q : ℝ → ℝ → A → ℝ)
    (D v C : ℝ) : Prop :=
  ∀ a b z, d.sign*(b-a) ∈ Icc 0 D → ok a b z →
    q a b z ≤ C * exp (v * (d.sign*(b-a)))

private def Step (ok : ℝ → ℝ → A → Prop) (q : ℝ → ℝ → A → ℝ)
    (D v : ℝ) : Prop :=
  ∀ a z, (∀ b, d.sign*(b-a) ∈ Icc (-D) D → ok a b z) →
    ∃ b, d.sign*(b-a) ∈ Icc D⁻¹ D ∧ q a b z ≤ exp (v * (d.sign*(b-a)))

private theorem iterate {ok : ℝ → ℝ → A → Prop} {move : ℝ → ℝ → A → A} {q : ℝ → ℝ → A → ℝ}
    (sub : Subtests d.sign ok move q)
    {D v C : ℝ} (hD : 0 < D) (hC : 1 ≤ C)
    (short : Short d ok q D v C) (step : Step d ok q D v)
    (a b z) (ab : 0 ≤ d.sign*(b-a)) (seg : ok a b z) :
    q a b z ≤ (C*C) * exp (v * (d.sign*(b-a))) := by
  let δ (s t : ℝ) := d.sign*(t-s)
  have add (s t u) : δ s t + δ t u = δ s u := by
    unfold δ
    rw [add_comm, ← mul_add, sub_add_sub_cancel]
  have cp := zero_le_one.trans hC
  obtain first | long := le_total (δ a b) D
  · refine (short a b z ⟨ab, first⟩ seg).trans ?_
    exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right cp hC) (exp_pos _).le

  let cost s t := q s t (move a s z)
  have mem {t} (l : 0 ≤ δ a t) (r : 0 ≤ δ t b) := (Side.sign_uIcc ab).mpr ⟨l, r⟩
  have okb {t} (ht : t ∈ uIcc a b) := (sub.restrict seg ht right_mem_uIcc).1
  have join {s t K} (hs : s ∈ uIcc a b) (ht : t ∈ uIcc a b) (st : 0 ≤ δ s t) (pos : 0 ≤ K)
      (first : cost s t ≤ K * exp (v * δ s t)) (rest : cost t b ≤ C * exp (v * δ t b)) :
      cost s b ≤ (K*C) * exp (v * δ s b) := by
    have tb := ((Side.sign_uIcc ab).mp ht).2
    refine (sub.sub _ _ _ _ st tb (okb hs)).trans ?_
    rw [(sub.restrict seg hs ht).2, ← add s t b, mul_add, exp_add, mul_mul_mul_comm K C]
    exact mul_le_mul first rest (sub.nonneg _ _ _ tb (okb ht)) (mul_nonneg pos (exp_pos _).le)

  have rest {s t} (near : δ s t ≤ D) (far : D ≤ δ s b) : 0 ≤ δ t b :=
    nonneg_of_le_add_right ((near.trans far).trans (add s t b).ge)
  have eps : 0 < D⁻¹ := inv_pos.mpr hD
  have tail : ∀ s, 0 ≤ δ s b → D ≤ δ a s →
      cost s b ≤ C * exp (v * δ s b) := by
    refine step_induction eps (fun s => δ s b) ?_
    intro s r ih l
    have hs := mem (hD.le.trans l) r
    obtain last | far := le_total (δ s b) D
    · exact short s b _ ⟨r, last⟩ (okb hs)

    obtain ⟨t, ⟨len, small⟩, qle⟩ := step s (move a s z) (by
      rintro t ⟨lo, hi⟩
      have m : 0 ≤ δ a t := by
        rw [← add a s t]
        exact (add_neg_cancel D).symm.le.trans (add_le_add l lo)
      exact (sub.restrict seg hs (mem m (rest hi far))).1)
    have st := eps.le.trans len
    have l' : D ≤ δ a t := by rw [← add a s t]; exact l.trans (le_add_of_nonneg_right st)
    rw [← one_mul C]
    refine join hs (mem (hD.le.trans l') (rest small far)) st zero_le_one
      (by rwa [one_mul]) (ih t (rest small far) ?_ l')
    rw [← add s t b, le_sub_iff_add_le, add_comm]
    exact add_le_add_left len _

  -- Initial short step to enter the middle
  let s := a + d.sign*D
  have len : δ a s = D := by simp only [δ, s, add_sub_cancel_left, Side.sign_cancel]
  have pos := hD.le.trans len.ge
  have r := rest len.le long
  have ms := mem pos r
  rw [← sub.start seg]
  exact join left_mem_uIcc ms pos cp
    (short _ _ _ ⟨pos, len.le⟩ (sub.restrict seg left_mem_uIcc ms).1) (tail s r len.ge)

variable (ok : ℋ (ℝ → ℝ → A → Prop)) (move : ℋ (ℝ → ℝ → A → A))
    (q : ℋ (ℝ → ℝ → A → ℝ)) (sub : Ev (Subtests d.sign ok move q))
    (short : ∀ t u : ℋ ℝ, ∀ z : ℋ A, Ev (0 ≤ d.sign*(u-t)) → Ev (ok t u z) →
      ∀ x, Cv (u-t) x → ∃ y, Cv (q t u z) y)

include sub short

/-- Uniform rate criterion. `short` tests bounded durations, `step` tests
two-way survivors (both are external conditions on a hyper-system). -/
theorem test_rate (r : ℝ)
    (step : ∀ t : ℋ ℝ, ∀ z : ℋ A, (∀ x : ℝ, Ev (ok t (t+x) z)) →
      ∃ x, 0 < d.sign*x ∧ ∃ y < exp (r * (d.sign*x)), Cv (q t (t+x) z) y) :
    ∃ v < r, ∃ B > 0, Ev (∀ a b z, 0 ≤ d.sign*(b-a) → ok a b z →
      q a b z ≤ B * exp (v * |b-a|)) := by
  obtain ⟨D, hD, st⟩ := underspill 1 (p := fun D => Step d ok q D (r-D⁻¹)) (by
    intro D big
    refine Ev.forall_iff.mpr fun t => Ev.forall_iff.mpr fun z => Ev.imp_iff.mpr fun long => ?_
    obtain ⟨x, pos, y, lt, cv⟩ := step t z (by
      intro x
      evt [long, top_ge big |d.sign*x|] with long ge
      exact long _ (by rw [add_sub_cancel_left]; exact abs_le.mp ge))
    have tiny : Cv D⁻¹ 0 := tendsto_inv_atTop_zero.comp big
    have rate : Cv (r-D⁻¹) r := by simpa only [sub_zero] using tiny.const_sub r
    have hx : Ev (q t (t+x) z < exp ((r-D⁻¹) * (d.sign*x))) :=
      cv.eventually_lt (rate.mul_const _).rexp lt
    evt [cv_lt tiny pos, top_ge big (d.sign*x), hx] with lo hi hx
    refine ⟨t+x, ?_⟩
    rw [add_sub_cancel_left]
    exact ⟨⟨lo.le, hi⟩, hx.le⟩)
  let v := r-D⁻¹
  obtain ⟨C, hC, sh⟩ := underspill 1 (p := fun C => Short d ok q D v C) (by
    intro C big
    simp only [Short, Ev.forall_iff, Ev.imp_iff]
    intro a b z len ok
    obtain ⟨u, _, cu⟩ := exists_cv_mem isCompact_Icc len
    have cv : Cv (b-a) (d.sign*u) :=
      Cv.congr_ev (cu.const_mul _) (.all (d.sign_cancel _))
    obtain ⟨y, hy⟩ := short a b z (len.mono fun h => h.1) ok _ cv
    exact (cv_lt_top hy (big.atTop_mul_pos (exp_pos _) (cu.const_mul v).rexp)).mono le_of_lt)
  have pos := zero_lt_one.trans_le hD
  have cp := zero_lt_one.trans_le hC
  refine ⟨v, sub_lt_self _ (inv_pos.mpr pos), C*C, mul_pos cp cp, ?_⟩
  evt [sub, st, sh]
  intro a b z hab seg
  rw [← Side.sign_mul_of_nonneg hab]
  exact iterate d sub pos hC sh st a b z hab seg

theorem test_decay
    (step : ∀ t : ℋ ℝ, ∀ z : ℋ A, (∀ x : ℝ, Ev (ok t (t+x) z)) →
      ∃ x, 0 < d.sign*x ∧ ∃ y < 1, Cv (q t (t+x) z) y) :
    ∃ δ > 0, ∃ B > 0, Ev (∀ a b z, 0 ≤ d.sign*(b-a) → ok a b z →
      q a b z ≤ B * exp (-δ * |b-a|)) := by
  obtain ⟨v, lt, h⟩ := test_rate d ok move q sub short 0 (by
    simpa only [zero_mul, exp_zero] using step)
  exact ⟨-v, neg_pos.mpr lt, by rwa [neg_neg]⟩

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl
