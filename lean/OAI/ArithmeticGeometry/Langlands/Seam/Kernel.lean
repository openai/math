module

public import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Scalar first-order analysis of a seam

We isolate the rectangle calculus in P1 realization:Q:recover from the row algebra.
The inputs have joins and translations but not yet any metric structure.
We use the first-order error `p = J * (Q - 1)` throughout, avoiding log.
-/

@[expose] public section
noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.Seam
open Real Set Topology
open Filter hiding join

/-- Inputs on one side. Only preorder structure; `join` is lub up to equivalence. -/
class Side (X : Type*) extends Preorder X where
  join : X → X → X
  sh : X → ℝ → X
  inl (a b : X) : a ≤ join a b
  inr (a b : X) : b ≤ join a b
  join_le {a b c : X} : a ≤ c → b ≤ c → join a b ≤ c
  sh_zero (a : X) : sh a 0 ≤ a ∧ a ≤ sh a 0
  sh_mono {a b : X} {s t} : a ≤ b → s ≤ t → sh a s ≤ sh b t
  sh_add (a : X) (s t) : sh a (s + t) ≤ sh (sh a s) t

open Side

variable {X Y : Type*} [Side X] [Side Y]

/-- Half-path decreasing towards `a`. -/
def arc (a b : X) (t : ℝ) : X := join a (sh b (-t))

theorem le_arc (a b : X) (t) : a ≤ arc a b t := inl ..

theorem arc_anti (a b : X) : Antitone (arc a b) :=
  fun _ _ h => join_le (inl ..) ((sh_mono le_rfl (neg_le_neg h)).trans (inr ..))

theorem arc_sh (a b : X) {h : ℝ} (t : ℝ) (h0 : 0 ≤ h) :
    arc a b t ≤ sh (arc a b (t + h)) h := by
  refine join_le ((sh_zero a).2.trans (sh_mono (le_arc ..) h0)) ?_
  rw [show -t = -(t + h) + h by ring]
  exact (sh_add ..).trans (sh_mono (inr ..) le_rfl)

theorem le_arc_zero (a b : X) : b ≤ arc a b 0 := by
  unfold arc
  rw [neg_zero]
  exact (sh_zero b).2.trans (inr ..)

theorem arc_zero_le (a b : X) {c} (ha : a ≤ c) (hb : b ≤ c) : arc a b 0 ≤ c := by
  unfold arc
  rw [neg_zero]
  exact join_le ha ((sh_zero b).1.trans hb)

/-- Comparison kernel in a given row. -/
structure Kernel (X Y : Type*) [Side X] [Side Y] where
  Q : ℝ → X → Y → ℝ
  nonneg {J} (hJ : 0 < J) (x y) : 0 ≤ Q J x y
  mono {J} (hJ : 0 < J) {x x' y y'} : x ≤ x' → y ≤ y' → Q J x y ≤ Q J x' y'
  rect {J} (hJ : 0 < J) {x x' y y'} : x ≤ x' → y ≤ y' →
    Q J x' y + Q J x y' ≤ Q J x' y' + Q J x y
  sh_left {J} (hJ : 0 < J) (x y t) : Q J (sh x t) y = exp (t / J) * Q J x y
  sh_right {J} (hJ : 0 < J) (x y t) : Q J x (sh y t) = exp (t / J) * Q J x y
  subadd_left {J} (hJ : 0 < J) (x x' y) : Q J (join x x') y ≤ Q J x y + Q J x' y
  subadd_right {J} (hJ : 0 < J) (x y y') : Q J x (join y y') ≤ Q J x y + Q J x y'
  anti {J L} (hJ : 0 < J) (h : J ≤ L) (x y) :
    L * (Q L x y - 1) ≤ J * (Q J x y - 1)

namespace Kernel

variable (K : Kernel X Y) {a : X} {b : Y} {J : ℝ}

/-- First-order term. -/
def p (J : ℝ) (x : X) (y : Y) : ℝ := J * (K.Q J x y - 1)

def v (x : X) (y : Y) : ℝ := limUnder atTop fun J => K.p J x y

def Pair (x : X) (y : Y) := ∀ ⦃J⦄, 0 < J → K.Q J x y = 1

def Root (a : X) := ∃ b, K.Pair a b

def Anch (x : X) := ∃ a ≤ x, K.Root a

def op : Kernel Y X where
  Q J y x := K.Q J x y
  nonneg h y x := K.nonneg h x y
  mono h _ _ _ _ hy hx := K.mono h hx hy
  rect h _ _ _ _ hy hx := (add_comm ..).trans_le (K.rect h hx hy)
  sh_left h y x := K.sh_right h x y
  sh_right h y x := K.sh_left h x y
  subadd_left h y y' x := K.subadd_right h x y y'
  subadd_right h y x x' := K.subadd_left h x x' y
  anti h k y x := K.anti h k x y

@[simp] theorem op_Q (J y x) : K.op.Q J y x = K.Q J x y := rfl
@[simp] theorem op_p (J y x) : K.op.p J y x = K.p J x y := rfl
@[simp] theorem op_v (y x) : K.op.v y x = K.v x y := rfl

variable {K} in
theorem Pair.p_eq (h : K.Pair a b) (hJ : 0 < J) : K.p J a b = 0 := by simp [p, h hJ]

variable {K} in
theorem Pair.rev (h : K.Pair a b) : K.op.Pair b a := h

variable {K} in
theorem Pair.root (h : K.Pair a b) : K.Root a := ⟨_, h⟩

variable {K} in
theorem Root.anch (h : K.Root a) : K.Anch a := ⟨_, le_rfl, h⟩

variable {K} in
theorem Anch.up (h : K.Anch a) {a'} (l : a ≤ a') : K.Anch a' := by
  obtain ⟨x, hx, x0⟩ := h
  exact ⟨_, hx.trans l, x0⟩

theorem p_mono (hJ : 0 < J) {x x' y y'} (hx : x ≤ x') (hy : y ≤ y') :
    K.p J x y ≤ K.p J x' y' :=
  mul_le_mul_of_nonneg_left (sub_le_sub (K.mono hJ hx hy) le_rfl) hJ.le

theorem p_diff_mono (hJ : 0 < J) {x x' y y'} (hx : x ≤ x') (hy : y ≤ y') :
    K.p J x' y - K.p J x y ≤ K.p J x' y' - K.p J x y' := by
  unfold p
  rw [← mul_sub, ← mul_sub]
  apply mul_le_mul_of_nonneg_left _ hJ.le
  linarith only [K.rect hJ hx hy]

theorem p_diff_sh (hJ : 0 < J) (x x' y) (t : ℝ) :
    K.p J x' (sh y t) - K.p J x (sh y t) = exp (t / J) * (K.p J x' y - K.p J x y) := by
  unfold p
  rw [sh_right _ hJ, sh_right _ hJ]
  ring

theorem Q_arc (hJ : 0 < J) (x z y t) :
    K.Q J (arc x z t) y ≤ K.Q J x y + exp (-t / J) * K.Q J z y := by
  refine (K.subadd_left hJ ..).trans ?_
  rw [sh_left _ hJ]

/-- Price bound after simultaneously enlarging partnered roots. -/
private theorem Q_arc₂ (h : K.Pair a b) (x y) {t : ℝ} (ht : 0 ≤ t) :
    K.Q 1 (arc a x t) (arc b y t) ≤
      1 + exp (-t) * (K.Q 1 x b + K.Q 1 a y + K.Q 1 x y) := by
  apply (K.op.Q_arc zero_lt_one b y (arc a x t) t).trans
  simp only [op_Q, div_one]
  apply (add_le_add (K.Q_arc zero_lt_one a x b t)
    (mul_le_mul_of_nonneg_left (K.Q_arc zero_lt_one a x y t) (exp_pos _).le)).trans
  rw [h zero_lt_one, div_one]
  have h₁ : exp (-t) * K.Q 1 x y ≤ K.Q 1 x y :=
    mul_le_of_le_one_left (K.nonneg zero_lt_one ..) (exp_le_one_iff.mpr (neg_nonpos.mpr ht))
  apply (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl h₁) (exp_pos _).le)).trans
  exact le_of_eq (by ring)

/-- Increment along a half-path is uniformly exponentially small at first order. -/
theorem p_arc (h : K.Pair a b) (x y) {t : ℝ} (ht : 0 ≤ t) (hJ : 2 ≤ J) :
    K.p J (arc a x t) y - K.p J a y ≤
      exp (-t / 2) * (K.Q 1 x b + K.Q 1 a y + K.Q 1 x y) := by
  have h0 : 0 < J := lt_of_lt_of_le zero_lt_two hJ
  apply le_of_mul_le_mul_left _ (exp_pos (-t / J))
  rw [← p_diff_sh _ h0, ← mul_assoc, ← exp_add]
  apply (K.p_diff_mono h0 (le_arc ..) (show sh y (-t) ≤ arc b y t from inr ..)).trans
  apply (sub_le_self _ ((h.p_eq h0).ge.trans (K.p_mono h0 le_rfl (le_arc ..)))).trans
  apply (K.anti zero_lt_one (one_le_two.trans hJ) _ _).trans
  rw [one_mul]
  apply (sub_le_iff_le_add'.mpr (K.Q_arc₂ h x y ht)).trans
  apply mul_le_mul_of_nonneg_right _ (add_nonneg
    (add_nonneg (K.nonneg zero_lt_one ..) (K.nonneg zero_lt_one ..)) (K.nonneg zero_lt_one ..))
  have : t / J ≤ t / 2 := div_le_div_of_nonneg_left ht zero_lt_two hJ
  rw [exp_le_exp, neg_div]
  linarith

/-- Convergence as soon as there is a lower bound. -/
theorem tendsto_p_of_lb (x y) (c : ℝ) (h : ∀ᶠ J in atTop, c ≤ K.p J x y) :
    Tendsto (fun J => K.p J x y) atTop (𝓝 (K.v x y)) := by
  let f (J : ℝ) := K.p (max 1 J) x y
  have hf : Antitone f := fun _ _ l =>
    K.anti (zero_lt_one.trans_le (le_max_left ..)) (max_le_max le_rfl l) x y
  have hb : BddBelow (range f) := by
    refine ⟨c, ?_⟩
    rintro _ ⟨J, rfl⟩
    obtain ⟨t, ht, ht'⟩ := (h.and (eventually_ge_atTop (max 1 J))).exists
    exact ht.trans (K.anti (zero_lt_one.trans_le (le_max_left ..)) ht' x y)
  have ht : Tendsto (fun J => K.p J x y) atTop (𝓝 (⨅ j, f j)) :=
    (tendsto_atTop_ciInf hf hb).congr'
      ((eventually_ge_atTop (1 : ℝ)).mono (by intro j hj; simp [f, max_eq_right hj]))
  rw [v, ht.limUnder_eq]
  exact ht

variable {x : X} {y : Y}

theorem tendsto_p (hx : K.Anch x) (hy : K.op.Anch y) :
    Tendsto (fun J => K.p J x y) atTop (𝓝 (K.v x y)) := by
  obtain ⟨a, ha, b, hab⟩ := hx
  obtain ⟨d, hd, c, hdc⟩ := hy
  apply K.tendsto_p_of_lb x y (-(exp (-0 / 2) * (K.Q 1 c b + K.Q 1 a y + K.Q 1 c y)))
  filter_upwards [eventually_ge_atTop 2] with J hJ
  have hp := zero_lt_two.trans_le hJ
  have h₁ : K.p J c d = 0 := hdc.rev.p_eq hp
  refine le_trans ?_ (K.p_mono hp ha le_rfl)
  linarith only [h₁, K.p_arc hab c y (le_refl 0) hJ, K.p_mono hp (le_arc_zero a c) hd]

theorem v_le (hx : K.Anch x) (hy : K.op.Anch y) (hJ : 0 < J) :
    K.v x y ≤ K.p J x y :=
  le_of_tendsto (K.tendsto_p hx hy) <| (eventually_ge_atTop J).mono fun _ h => K.anti hJ h x y

variable {K} in
theorem Pair.v_eq (h : K.Pair a b) : K.v a b = 0 :=
  (tendsto_const_nhds.congr' <|
    (eventually_gt_atTop 0).mono fun _ hJ => (h.p_eq hJ).symm).limUnder_eq

private theorem v_diff_bound (hx : K.Root x) {z} (hz : x ≤ z)
    (hy : K.op.Anch y) {y'} (hy' : y ≤ y') :
    K.v z y' - K.v z y = K.v x y' - K.v x y := by
  have anchor := hx.anch
  have t_z := anchor.up hz
  have t_y := hy.up hy'
  have tz := (K.tendsto_p t_z t_y).sub (K.tendsto_p t_z hy)
  have tx := (K.tendsto_p anchor t_y).sub (K.tendsto_p anchor hy)
  refine le_antisymm ?_ (le_of_tendsto_of_tendsto tx tz <|
    (eventually_gt_atTop 0).mono fun _ h => K.op.p_diff_mono h hy' hz)
  obtain ⟨b, xb⟩ := hx
  let c := K.Q 1 z b + K.Q 1 x y' + K.Q 1 z y'
  -- compare price differences at z to differences at an enlargement
  -- of the half-path arc x z t.
  have ht : Tendsto (fun t : ℝ => exp (-t / 2) * c) atTop (𝓝 0) := by
    simpa using ((tendsto_exp_atBot.comp
      (tendsto_neg_atTop_atBot.atBot_div_const zero_lt_two)).mul_const c)
  rw [← add_zero (K.v x y' - K.v x y)]
  apply ge_of_tendsto (ht.const_add _)
  filter_upwards [eventually_ge_atTop 0] with t ht0
  have he : Tendsto (fun J => exp (t / J)) atTop (𝓝 1) := by
    simpa using ((tendsto_const_nhds (x := t)).div_atTop tendsto_id).rexp
  rw [← one_mul (_ + _)]
  apply le_of_tendsto_of_tendsto tz (he.mul (tx.add_const _))
  filter_upwards [eventually_ge_atTop 2] with J hJ
  have h0 := zero_lt_two.trans_le hJ
  have l : z ≤ sh (arc x z t) t := by
    simpa only [zero_add] using (le_arc_zero x z).trans (arc_sh x z 0 ht0)
  apply (K.op.p_diff_mono h0 hy' l).trans
  rw [p_diff_sh _ h0]
  simp only [op_p]
  apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
  unfold c
  linarith only [K.p_arc xb z y' ht0 hJ,
    K.p_mono h0 (le_arc x z t) (le_refl y)]

private theorem v_diff_order (hx : K.Anch x) {z} (hz : K.Anch z)
    (hy : K.op.Anch y) {y'} (hy' : y ≤ y') :
    K.v z y' - K.v z y = K.v x y' - K.v x y := by
  obtain ⟨a, ha, ha'⟩ := hx
  obtain ⟨b, hb, hb'⟩ := hz
  rw [K.v_diff_bound hb' hb hy hy', K.v_diff_bound ha' ha hy hy',
    ← K.v_diff_bound hb' (inr a b) hy hy', K.v_diff_bound ha' (inl a b) hy hy']

/-- The first-order term splits into one-ended terms. -/
theorem split (hx : K.Anch x) {z} (hz : K.Anch z)
    (hy : K.op.Anch y) {y'} (hy' : K.op.Anch y') :
    K.v z y' - K.v z y = K.v x y' - K.v x y := by
  linarith only [K.v_diff_order hx hz hy (inl y y'), K.v_diff_order hx hz hy' (inr y y')]

end Kernel
end OAI.ArithmeticGeometry.Langlands.Seam
