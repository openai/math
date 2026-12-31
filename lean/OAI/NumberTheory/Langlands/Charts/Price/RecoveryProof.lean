module

public import OAI.NumberTheory.Langlands.Charts.Price.Cube
public import OAI.ArithmeticGeometry.Langlands.Seam.Moment
public import OAI.NumberTheory.Langlands.Charts.Volume.Chart
public import OAI.NumberTheory.Langlands.SeamRecovery

/-!
# Lower bound and seam recovery

Using the surrounding theory of displacement and extremality, we
finish the proof of metric recovery. Distance determination is also used
via `Volume.Chart`. See P1 realization Q:recover.
-/

@[expose] public section
noncomputable section

universe u

namespace OAI.NumberTheory.Langlands.Charts.Price
open scoped Ac
open Filter Topology MeasureTheory ArithmeticGeometry.Langlands.Seam

variable {C : Ac.{u}} [Tensor C] [Rows C] {H : Charts C}
  {P : H.Price} {A B : Row C} {S T U : LMS C}

/-- The facts about the displacement law we'll use. -/
structure Law (x y : S A) : Prop where
  prob : IsProbabilityMeasure (displacement y x)
  int : Integrable (fun t => t) (displacement y x)
  int_sq : Integrable (fun t => t^2) (displacement y x)
  call (r) : ∫ t, max (t-r) 0 ∂(displacement y x) = gap x (BT.shift y r)
  mean : ∫ t, t ∂(displacement y x) = rk x - rk y
  second : ∫ t, t^2 ∂(displacement y x) = dist x y ^ 2

def Extreme (S : LMS C) : Prop :=
  ∀ {T U : LMS C} (f : S.Hom T) (g : S.Hom U),
    (∀ {A : Row C} (x : S A), rk (f x) + rk (g x) = 2 * rk x) →
    (∀ {A : Row C} (x y : S A),
      dist (f x) (f y) ^ 2 + dist (g x) (g y) ^ 2 = 2 * dist x y ^ 2) →
    (∀ A, Continuous (f.toFun : S A → T A)) →
    ∀ {A : Row C} (x : S A), rk (f x) = rk x

/-- Bridge to LMS results. The second rule will follow from dyadic
Krein–Milman, using `clipped_conv`. -/
class Bridge : Prop where
  law {C : Ac.{u}} [Tensor C] [Rows C] {S : LMS C} {A : Row C} (x y : S A) : Law x y
  square {C : Ac.{u}} [Tensor C] [Rows C] {S : LMS C} {A : Row C} (x y : S A)
      (J : ℝ) {q : ℝ} (hq : 0 < q) (n : ℕ) :
    clipped J q n (displacement y x) ^ 2 ≤
      clipped J (q*q) (n+n) (displacement (S.mul y y) (S.mul x x))
  convolution {C : Ac.{u}} [Tensor C] [Rows C] {S : LMS C} (h : Extreme S)
      {A B : Row C} (x x' : S A) (y y' : S B) :
    displacement (S.mul x y) (S.mul x' y') = displacement x x' ∗ displacement y y'

namespace Good

variable (p : P.Good)

/-- Testing on images of chart points, including constituents of weight 1/2. -/
structure Test (p : P.Good) (T : LMS C) where
  val {A : Row C} : H A → T A
  val_mul {A B : Row C} (x : H A) (y : H B) : val (H.mul x y) = T.mul (val x) (val y)
  val_shift {A : Row C} (x : H A) (r) : val (H.shift x r) = BT.shift (val x) r
  le {A : Row C} (x y : H A) : gap (val x) (val y) ≤ 2 * p.volume.gap x y

include p in
theorem Q_pos (x y : H A) {J} (hJ : 0 < J) : 0 < P.Q x y J :=
  (Real.exp_pos _).trans_le (p.lower_exp x y hJ)

def test (L : p.volume.Output) : p.Test L.S where
  val := L.pt
  val_mul := L.pt_mul
  val_shift := L.pt_shift
  le x y := by linarith [gap_nonneg (L.pt x) (L.pt y), L.gap_pt x y]

def splitTest (L : p.volume.Output) (f : L.S.Hom T) (g : L.S.Hom U)
    (rk_add : ∀ {A : Row C} (x : L.S A), rk (f x) + rk (g x) = 2 * rk x) : p.Test T where
  val x := f (L.pt x)
  val_mul x y := by rw [L.pt_mul, f.map_mul]
  val_shift x r := by rw [L.pt_shift, f.map_shift]
  le x y := by
    suffices h : gap (f (L.pt x)) (f (L.pt y)) + gap (g (L.pt x)) (g (L.pt y)) =
        2 * gap (L.pt x) (L.pt y) by
      linarith only [h, L.gap_pt x y, gap_nonneg (g (L.pt x)) (g (L.pt y))]
    rw [gap, gap, gap, ← f.map_inf, ← g.map_inf, sub_add_sub_comm, rk_add, rk_add, mul_sub]

variable [Bridge.{u}] {J : ℝ}

namespace Test

variable {p} (t : p.Test T)

theorem exp_bound (x y : H A) (hJ : 0 < J) :
    ExpBound (displacement (t.val y) (t.val x)) J (P.Q x y J) := by
  have := (Bridge.law (t.val x) (t.val y)).prob
  apply expBound_of_clipped (p.Q_pos _ _ hJ)
  let m : (Σ A, H A × H A) → ℕ → ℝ :=
    fun ⟨_, x, y⟩ n => clipped J (P.Q x y J) n (displacement (t.val y) (t.val x))
  refine growth m (fun ⟨_, x, y⟩ => ⟨_, H.mul x x, H.mul y y⟩)
    (2 * Real.exp 2) ?_ ?_ ⟨_, x, y⟩
  · rintro ⟨B,u,v⟩ n
    have l := Bridge.law (t.val u) (t.val v)
    have := l.prob
    refine clipped_le hJ (p.Q_pos u v hJ) l.int (fun r => ?_) n
    rw [l.call, ← t.val_shift]
    exact (t.le ..).trans (mul_le_mul_of_nonneg_left (p.tail u v r hJ) zero_le_two)
  · rintro ⟨B,u,v⟩ n
    dsimp only [m]
    rw [t.val_mul, t.val_mul, p.Q_mul _ _ _ _ hJ]
    exact Bridge.square (t.val u) (t.val v) J (p.Q_pos _ _ hJ) n

/-- One second-order term, evaluated using ranks in the test. -/
def term (x y : H A) (J : ℝ) :=
  J ^ 2 * (P.Q x y J - 1 - (rk (t.val x) - rk (t.val y)) / J)

def fee (x y : H A) : ℝ → ℝ := half (displacement (t.val y) (t.val x))

omit [Bridge.{u}] in
theorem term_add (x y : H A) (J : ℝ) :
    t.term x y J + t.term y x J = P.pair x y J := by
  unfold term pair
  ring

theorem fee_tendsto (x y : H A) :
    Tendsto (t.fee x y) atTop (𝓝 (dist (t.val x) (t.val y) ^ 2 / 2)) := by
  have l := Bridge.law (t.val x) (t.val y)
  rw [← l.second]
  exact tendsto_half l.int_sq

theorem fee_le (x y : H A) (hJ : 0 < J) : t.fee x y J ≤ t.term x y J := by
  have l := Bridge.law (t.val x) (t.val y)
  have := l.prob
  rw [term, ← l.mean]
  exact (t.exp_bound x y hJ).half_le hJ l.int l.int_sq

theorem sq_le (x y : H A) {a} (h : UB (P.pair x y) a) :
    dist (t.val x) (t.val y) ^ 2 ≤ a := by
  have k := t.fee_tendsto y x
  rw [dist_comm] at k
  rw [← add_halves (dist _ _ ^ 2)]
  apply h.ge ((t.fee_tendsto x y).add k)
  filter_upwards [eventually_gt_atTop 0] with J hJ
  rw [← t.term_add]
  exact add_le_add (t.fee_le _ _ hJ) (t.fee_le _ _ hJ)

theorem tendsto (x y : H A) (h : UB (P.pair x y) (dist (t.val x) (t.val y) ^ 2)) :
    Tendsto (t.term x y) atTop (𝓝 (dist (t.val x) (t.val y) ^ 2 / 2)) := by
  rw [tendsto_order]
  constructor
  · intro b hb
    filter_upwards [eventually_gt_atTop 0, (t.fee_tendsto x y).eventually_const_lt hb]
      with J hJ hb
    exact hb.trans_le (t.fee_le x y hJ)
  · intro b hb
    have k := t.fee_tendsto y x
    rw [dist_comm] at k
    obtain ⟨c, cl, cu⟩ := exists_between
      (show dist (t.val x) (t.val y)^2 - b < dist (t.val x) (t.val y)^2 / 2 by linarith)
    filter_upwards [eventually_gt_atTop 0, h (b+c) (by linarith), k.eventually_const_lt cu]
      with J hJ hbc hc
    linarith only [hc, hbc, t.term_add x y J, t.fee_le y x hJ]

end Test

variable [Volume.Quad.{u}] (L : p.volume.Output) (R : p.op.volume.Output)
include R

theorem pair_left (x y : H A) : UB (P.pair x y) (dist (L.pt x) (L.pt y) ^ 2) := by
  have h := p.pair_final L R x y
  apply h.mono
  rw [← op_pair] at h
  have k := (p.op.test R).sq_le _ _ h
  dsimp only [test] at k
  linarith

theorem extreme [LMS.RelTheory.{u}] : Extreme L.S := by
  intro T U f g hr hd cf A x
  have hr' (A : Row C) (x : L.S A) :
      rk (g x) + rk (f x) = 2 * rk x := (add_comm ..).trans (hr x)
  refine L.rk_hom f (cf _) ?_ x
  intro B y z
  have h := p.pair_left L R y z
  have hf := (p.splitTest L f g hr).sq_le y z h
  have hg := (p.splitTest L g f (hr' _)).sq_le y z h
  dsimp only [splitTest] at hf hg
  apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
  linarith only [hf, hg, hd (L.pt y) (L.pt z)]

omit R [Volume.Quad.{u}] [Bridge.{u}] in
theorem term_nonneg (x y : H A) (hJ : 0 < J) :
    0 ≤ (p.test L).term x y J := by
  simp only [Test.term, test, L.rk_pt]
  refine mul_nonneg (sq_nonneg _) (sub_nonneg.mpr ?_)
  rw [div_le_iff₀ hJ, mul_comm]
  exact p.bound_first x y hJ

omit R [Volume.Quad.{u}] [Bridge.{u}] in
theorem term_upper (x y : H A) (hJ : 2 ≤ J) :
    (p.test L).term x y J ≤ 100 * (1 + P.Q x y 1 + P.Q y x 1) := by
  linarith only [p.pair_uniform x y hJ,
    p.term_nonneg L y x (zero_lt_two.trans_le hJ),
    (p.test L).term_add x y J, p.Q_pos x y zero_lt_one, p.Q_pos y x zero_lt_one]

omit R [Volume.Quad.{u}] [Bridge.{u}] in
theorem ordered (x y : H A) (h : ∀ J, 0 < J → P.Q x y J ≤ 1) :
    L.pt x ≤ L.pt y := by
  suffices e : gap (L.pt x) (L.pt y) ≤ 0 from
    gap_eq_zero.mp (le_antisymm e (gap_nonneg ..))
  apply le_of_forall_pos_le_add
  intro J hJ
  have k := (L.gap_pt x _).trans (p.tail x y 0 hJ)
  rw [L.pt_shift, shift_zero, neg_zero, zero_div, Real.exp_zero, one_mul] at k
  rw [zero_add]
  exact k.trans (mul_le_of_le_one_right hJ.le (h J hJ))

def recover [LMS.RelTheory.{u}] (L : p.volume.Output) (R : p.op.volume.Output) :
    P.Recovery where
  S := L.S
  map := L.pt
  map_origin := L.pt_origin
  map_act := L.pt_act
  map_shift := L.pt_shift
  map_sum := L.pt_sum
  map_mul := L.pt_mul
  convolution := Bridge.convolution (p.extreme L R)
  exp_bound x y _ hJ := (p.test L).exp_bound x y hJ
  expansion x y := (p.test L).tendsto x y (p.pair_left L R x y)
  lower x y _ hJ := by rw [L.rk_pt, L.rk_pt]; exact p.lower_exp x y hJ
  upper x y _ hJ := p.term_upper L x y hJ
  order := p.ordered L

end Good

theorem recoveryAPI [Bridge.{u}] [Volume.Quad.{u}] [LMS.RelTheory.{u}]
    [LMS.CompletionTheory.{u}] : RecoveryAPI.{u} where
  recovery P p := by
    obtain ⟨L⟩ := Volume.exists_output p.tails
    obtain ⟨R⟩ := Volume.exists_output p.op.tails
    exact ⟨p.recover L R⟩

end OAI.NumberTheory.Langlands.Charts.Price
