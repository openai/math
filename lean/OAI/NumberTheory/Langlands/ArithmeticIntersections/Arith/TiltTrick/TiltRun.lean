module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TiltTrick.Road.TiltRoad
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TiltTrick.TiltHeat
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TiltMove
public import OAI.NumberTheory.Langlands.ScoreDegree

/-!
# Iterating local tilt; single-bundle tilt trick
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TiltTrick

open scoped Ac

variable {R : Arith}

open Filter
open scoped Topology NNReal

@[instance_reducible] def frame (A : R.Bundle) : Frame A.gen :=
  ⟨A.obj,A.iso,A.isBundle⟩

namespace Road

variable [Full R] {P : R.G} (r : Road R) {F : Score (Sb P)} {ε : ℝ}

def next (F : Score (Sb P)) (θ : ℝ) (x : Frame P) (i : ℕ) : Frame P :=
  frame (r.light x.bundle F θ i).form.rep

theorem form_next (F : Score (Sb P)) (θ : ℝ) (x : Frame P) (i : ℕ) :
    (r.next F θ x i).bundle.form = (r.light x.bundle F θ i).form :=
  Form.form_rep _

private theorem hot_next [Excess R] {a b : ℝ} {θ : ℝ≥0} (h : F.InRange a b)
    (ha : a ≤ 0) (hb : 0 ≤ b) (hp : 0 < θ) (x : Frame P) (D : Degree (Sb P))
    (y : ℕ → Frame P)
    (hy : ∀ i, (y i).bundle.form = (r.light x.bundle F θ i).form)
    {η : ℝ} (he : 0 < η) :
    ∀ᶠ i in atTop, Hot (x.bundle.degree + D + θ • F.degree)
      ((y i).bundle.degree + D) (θ * (b-a)) η := by
  have pos : 0 < (θ : ℝ) := hp
  refine eventually_hot (mul_nonneg pos.le (sub_nonneg.mpr (ha.trans hb))) he _ _
    (r.error x.bundle F θ a b) ?_ (r.error_lip _ h pos ha hb) (r.error_lim _ h pos ha hb)
  intro i X
  rw [Degree.add_apply, Degree.add_apply, Degree.add_apply, Degree.smul_apply,
    Score.degree_apply h.l2.l1, ← EReal.coe_mul]
  change (y i).bundle.d X + D X = x.bundle.d X + D X + _ + _
  rw [← Bundle.d_form, hy, r.d_light _ h pos ha hb, EReal.coe_add]
  ac_rfl

/-- Realize a single bounded score by changes, in projected state. -/
theorem eventually_single [Excess R] (hF : F.Bounded) {c : ℝ≥0} (hc : 0 < c)
    (he : 0 < ε) {S : Type*} (p : S → Frame P) (D : Degree (Sb P)) :
    ∀ᶠ n : ℕ in atTop, ∀ u : S → ℕ → S,
      (∀ x i, (p (u x i)).bundle.form = (r.light (p x).bundle F (c/n) i).form) →
      ∀ x, ∀ᶠ y in run u n x, Near ((p x).bundle.degree + D + c • F.degree)
        ((p y).bundle.degree + D) ε := by
  obtain ⟨b,bp,h⟩ := hF.exists_inRange
  filter_upwards [eventually_run_near (S := S) (L := Sb P) he (c * (b - -b)),
    eventually_gt_atTop 0] with n hn np
  intro u hu x
  let θ := c / (n : ℝ≥0)
  have tp : 0 < θ := by dsimp [θ]; positivity
  have tr : (θ : ℝ) = c/n := by simp [θ]
  let d (k : ℕ) z := (p z).bundle.degree + D + ((k : ℝ≥0) * θ) • F.degree
  have g k z (η : ℝ) (ep : 0 < η) : ∀ᶠ i in atTop, Hot (d (k+1) z)
      (d k (u z i)) (c * (b - -b) / n) η := by
    have f := r.hot_next h (neg_nonpos.mpr bp) bp tp (p z)
      (D + ((k : ℝ≥0) * θ) • F.degree)
      (fun i => p (u z i)) (fun i => by rw [tr]; exact hu z i) ep
    rw [show (c : ℝ) * (b - -b) / n = θ * (b - -b) by rw [tr]; ring]
    simpa only [d, Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_smul, add_assoc] using f
  have nt : (n : ℝ≥0) * θ = c := mul_div_cancel₀ _ (by positivity)
  simpa [d, nt] using hn u d g x

variable {X : Sb P} {a b : ℝ} {x y z : Frame P}

/-- Step with exact change in total degree too. -/
private structure Sharp (x y : Frame P) (a : ℝ) (X : Sb P) : Prop where
  step : x.bundle.form.Step y.bundle.form a X
  total : y.bundle.degree.total = x.bundle.degree.total + a * rk X

private theorem Sharp.refl (h : x.bundle.form.Rational X) :
    Sharp x x 0 X :=
  ⟨.refl h, by simp⟩

private theorem Sharp.trans (h : Sharp x y a X) (k : Sharp y z b X) :
    Sharp x z (a+b) X :=
  ⟨h.step.trans k.step, by rw [k.total, h.total, add_mul, add_assoc]⟩

private theorem Sharp.rational (h : Sharp x y a X)
    (Y : Sb P) : x.bundle.form.Rational Y → y.bundle.form.Rational Y := by
  obtain ⟨_,_,l,_⟩ := h.step
  exact (Form.rational_iff_of_le l Y).mp

private theorem sharp_next (hx : x.bundle.form.Rational X) (hp : 0 < a) (i : ℕ) :
    Sharp x (r.next (.ind X) a x i) a X := by
  let p := (r.spec i).prism x.bundle
  have k := r.rate_pos hp i
  have e : (r.next (.ind X) a x i).bundle.form = (p.strip 0 (r.rate a i) X).form := by
    rw [form_next, light, (p.sends_scale_ind X k).send_eq]
  have l := p.le_strip 0 (r.rate a i) X
  have u := p.strip_le k.le X
  have d (Y : Sb P) (h : X ≤ Y) :
      (r.next (.ind X) a x i).bundle.form.d Y =
      x.bundle.form.d Y + ↑(a * rk X) := by
    rw [← Place.Lat.scalarLat_eq] at l u
    rw [e, (r.spec i).d_lat k.le x.bundle Y _ l u,
      ← (r.spec i).strip_prism x.bundle k.le, Bundle.d_form]
    rw [inf_eq_right.mpr (p.strip_mono _ _ h), p.rk_strip k.le,
      rk_shift, Place.Lat.rank_zero]
    simp [← mul_assoc, weight_rate]
  constructor
  · refine ⟨(r.v i).twist (r.rate a i), ?_, ?_, ?_, hx, d X le_rfl⟩
    · rw [Place.deg_twist, weight_rate]
    · rw [e]
      rw [shift_zero] at l
      exact l
    · rw [e]
      exact u
  · specialize d ⊤ le_top
    rw [Bundle.d_form, Bundle.d_form] at d
    rw [← EReal.coe_eq_coe_iff, EReal.coe_add, Degree.coe_total, Degree.coe_total]
    exact d
private theorem sharp_run (hx : x.bundle.form.Rational X) (hp : 0 < a) (n : ℕ) :
    ∀ᶠ y in run (r.next (.ind X) a) n x, Sharp x y (n*a) X := by
  induction n generalizing x with
  | zero =>
    rw [run, eventually_pure, Nat.cast_zero, zero_mul]
    exact .refl hx
  | succ n ih =>
    rw [run, eventually_bind, Nat.cast_succ, add_mul, one_mul, add_comm]
    refine Eventually.of_forall fun i => ?_
    have k := r.sharp_next hx hp i
    filter_upwards [ih (k.rational X hx)] with y hy
    exact k.trans hy

variable [Excess R]
include r

private theorem sharp_heat (hx : x.bundle.form.Rational X) (c : ℝ≥0)
    (he : 0 < ε) (D : Degree (Sb P)) :
    ∃ y : Frame P, Sharp x y c X ∧
      Near (x.bundle.degree + D + c • Degree.cut X) (y.bundle.degree + D) ε := by
  rcases eq_zero_or_pos c with rfl|hc
  · exact ⟨_,Sharp.refl hx, by rw [zero_smul, add_zero]; exact .refl _ he.le⟩
  obtain ⟨n,h,np⟩ := ((r.eventually_single (Score.bounded_ind X) hc he id D).and
    (eventually_gt_atTop 0)).exists
  have h1 := h _ (r.form_next _ _) x
  rw [Score.degree_ind] at h1
  have h2 := r.sharp_run hx (show 0 < (c : ℝ) / n by positivity) n
  rw [mul_div_cancel₀ _ (by positivity)] at h2
  exact (h2.and h1).exists

theorem walk_heat (x : Frame P) (J : CutTilt (Sb P)) (h : J.Uses x.bundle.form.Rational)
    (he : 0 < ε) :
    ∃ y : Frame P, x.bundle.form.Walk y.bundle.form J ∧
      y.bundle.degree.total = (x.bundle.degree + J.degree).total ∧
      Near (x.bundle.degree + J.degree) y.bundle.degree ε := by
  induction J generalizing x ε with
  | nil =>
    rw [CutTilt.degree_nil, add_zero]
    exact ⟨_,.nil,rfl,.refl _ he.le⟩
  | cons k J ih =>
    obtain ⟨c,X⟩ := k
    rw [CutTilt.uses_cons] at h
    obtain ⟨y,s,h1⟩ := r.sharp_heat h.1 c (half_pos he) (CutTilt.degree J)
    obtain ⟨z,w,t,h2⟩ := ih y (h.2.mono s.rational) (half_pos he)
    rw [CutTilt.degree_cons, add_comm _ (CutTilt.degree J), ← add_assoc]
    refine ⟨z,w.cons s.step, ?_, h1.trans h2⟩
    rw [t]
    simp only [Degree.total_add, Degree.total_smul, Degree.total_cut, s.total]
    ring

theorem walk_seq (A : R.Bundle) (J : CutTilt A.Cut) (h : J.Uses A.Rational) :
    ∃ Q : ℕ → Form A.gen,
      (∀ t, Tendsto (fun n => (Q n).rep.degree.profit t)
        atTop (𝓝 ((A.degree + J.degree).profit t))) ∧
      (∀ n, (Q n).rep.degree.total = (A.degree + J.degree).total) ∧
      (∀ n, A.form.Walk (Q n) J) := by
  obtain ⟨u,-,pos,lim⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  choose y walk total near using fun n => r.walk_heat (frame A) J
    (h.mono fun _ => (A.rational_form _).mpr) (pos n)
  have e (B : R.Bundle) : B.form.rep.degree = B.degree := Degree.ext (Bundle.d_form B)
  refine ⟨fun n => (y n).bundle.form, ?_, fun n => ?_, walk⟩
  · intro t
    simp only [e]
    rw [Metric.tendsto_nhds]
    intro δ hp
    filter_upwards [lim.eventually (gt_mem_nhds hp)] with n hn
    rw [dist_comm,Real.dist_eq]
    exact lt_of_le_of_lt (near n t) hn
  · rw [e]
    exact total n

end Road
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TiltTrick
