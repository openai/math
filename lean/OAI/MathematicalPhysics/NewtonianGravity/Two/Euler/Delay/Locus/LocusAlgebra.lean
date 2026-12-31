module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.Euler.Delay.Locus.Expansion
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import OAI.MathematicalPhysics.NewtonianGravity.Est
import OAI.MathematicalPhysics.NewtonianGravity.VectorTactic.Vector

@[expose] public section
noncomputable section

open Set
open scoped Real OAI.MathematicalPhysics.NewtonianGravity.FastNormed

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Euler.Delay.Locus

section

variable {α : Type*}

/-- Congruence modulo a scale, in the ring of bounded Lipschitz functions. -/
structure Close (d : α → α → ℝ) (ε f g : α → ℝ) : Prop where
  lhs : Stable d f
  rhs : Stable d g
  error : ∃ r, Stable d r ∧ ∀ x, f x = g x + ε x * r x

variable {d : α → α → ℝ} {ε f g h k : α → ℝ}

lemma Stable.close (hf : Stable d f) : Close d ε f f :=
  ⟨hf, hf, _, .const 0, fun _ => by rw [mul_zero, add_zero]⟩

namespace Close

lemma const (c : ℝ) : Close d ε (fun _ => c) (fun _ => c) := (Stable.const c).close

lemma of (hε : Stable d ε) (hg : Stable d g)
    (hh : Stable d h) (e : ∀ x, f x = g x + ε x * h x) : Close d ε f g :=
  ⟨(hg.add (hε.mul hh)).congr e, hg, _, hh, e⟩

lemma congr (p : Close d ε f g) (e : ∀ x, h x = f x) (e' : ∀ x, k x = g x) :
    Close d ε h k := by rw [funext e, funext e']; exact p

lemma symm (p : Close d ε f g) : Close d ε g f :=
  let ⟨_, a, e⟩ := p.error
  ⟨p.rhs, p.lhs, _, a.neg, fun x => by rw [e, mul_neg, add_neg_cancel_right]⟩

lemma trans (p : Close d ε f g) (q : Close d ε g h) : Close d ε f h :=
  let ⟨_, a, e⟩ := p.error
  let ⟨_, b, e'⟩ := q.error
  ⟨p.lhs, q.rhs, _, b.add a, fun x => by rw [e, e', mul_add, add_assoc]⟩

lemma weaken (p : Close d ε f g) (hk : Stable d k) (eq : ∀ x, ε x = h x * k x) :
    Close d h f g :=
  let ⟨_, a, e⟩ := p.error
  ⟨p.lhs, p.rhs, _, hk.mul a, fun x => by rw [e, eq, mul_assoc]⟩

lemma add (p : Close d ε f g) (q : Close d ε h k) :
    Close d ε (fun x => f x + h x) (fun x => g x + k x) :=
  let ⟨_, a, e⟩ := p.error
  let ⟨_, b, e'⟩ := q.error
  ⟨p.lhs.add q.lhs, p.rhs.add q.rhs, _, a.add b, fun x => by est [e x, e' x]⟩

lemma sub (p : Close d ε f g) (q : Close d ε h k) :
    Close d ε (fun x => f x - h x) (fun x => g x - k x) :=
  let ⟨_, a, e⟩ := p.error
  let ⟨_, b, e'⟩ := q.error
  ⟨p.lhs.sub q.lhs, p.rhs.sub q.rhs, _, a.sub b, fun x => by est [e x, e' x]⟩

lemma mul (p : Close d ε f g) (q : Close d ε h k) :
    Close d ε (fun x => f x * h x) (fun x => g x * k x) :=
  let ⟨_, a, e⟩ := p.error
  let ⟨_, b, e'⟩ := q.error
  ⟨p.lhs.mul q.lhs, p.rhs.mul q.rhs, _, (a.mul q.rhs).add (p.lhs.mul b),
    fun x => by rw [e, e']; est⟩

lemma pow (p : Close d ε f g) (n : ℕ) :
    Close d ε (fun x => f x ^ n) (fun x => g x ^ n) := by
  induction n with
  | zero => exact (const 1).congr (fun _ => pow_zero _) (fun _ => pow_zero _)
  | succ n ih => exact (ih.mul p).congr (fun _ => pow_succ ..) (fun _ => pow_succ ..)

/-- Convenient also when g is a Taylor approximation to f/h. -/
lemma div_to (p : Close d ε f (fun x => g x * h x))
    (hg : Stable d g) (hh : Stable d h) (ah : Away h) :
    Close d ε (fun x => f x / h x) g :=
  let ⟨_, a, e⟩ := p.error
  ⟨p.lhs.div hh ah, hg, _, a.div hh ah,
    fun x => by rw [e, add_div, mul_div_cancel_right₀ _ (ah.ne x), mul_div_assoc]⟩

lemma div (p : Close d ε f g) (q : Close d ε h k) (ah : Away h) (ak : Away k) :
    Close d ε (fun x => f x / h x) (fun x => g x / k x) := by
  have t := p.rhs.div q.rhs ak
  apply div_to _ t q.lhs ah
  exact p.trans <| (t.close.mul q.symm).congr
    (fun x => (div_mul_cancel₀ _ (ak.ne x)).symm) (fun _ => rfl)

lemma sqrt_to (p : Close d ε f (fun x => (g x)^2))
    (af : Away f) (hg : Stable d g) (pos : ∀ x, 0 ≤ g x) :
    Close d ε (fun x => √(f x)) g := by
  obtain ⟨r, a, e⟩ := p.error
  have s := p.lhs.sqrt af
  have away : Away (fun x => √(f x) + g x) :=
    af.sqrt.mono fun x => le_add_of_nonneg_right (pos x)
  refine ⟨s, hg, _, a.div (s.add hg) away, fun x => ?_⟩
  rw [← mul_div_assoc, ← sub_eq_iff_eq_add', eq_div_iff (away.ne x),
    mul_comm, ← sq_sub_sq, Real.sq_sqrt (af.pos x).le, e, add_sub_cancel_left]

lemma sqrt (p : Close d ε f g) (af : Away f) (ag : Away g) :
    Close d ε (fun x => √(f x)) (fun x => √(g x)) :=
  sqrt_to (p.congr (fun _ => rfl) fun x => Real.sq_sqrt (ag.pos x).le)
    af (p.rhs.sqrt ag) fun _ => Real.sqrt_nonneg _

end Close
end

namespace Point

def linear (p : Point) := p.b - p.a - p.a*p.b*p.δ
def second (p : Point) := p.δ^2

lemma linear_stable : Stable gap linear :=
  (b_stable.sub a_stable).sub ((a_stable.mul b_stable).mul δ_stable)

lemma second_stable : Stable gap second := δ_stable.pow 2

lemma b_range (p : Point) : p.b ∈ Icc (1/2) (65/128) := by
  unfold Param.b; constructor <;> est [p.ha.1, p.ha.2]

lemma base_close : Close gap second (fun p : Point => v0 p.wed) linear := by
  let U (p : Point) := 1 - p.δ
  let G (p : Point) := p.a + p.b*(1-p.δ)^2
  let R p := √(√(G p))
  have ua : Away U := ⟨1/2, by est, fun p => by unfold U; est [p.δ_le]⟩
  have ga : Away G := ⟨1/4, by est, fun p => by unfold G; est [p.ha.1, p.b_range.1]⟩
  have one : Stable gap (fun _ : Point => 1) := .const _
  have d := δ_stable
  have bd := b_stable.mul d
  have u : Close gap second (fun p => √(U p)) (fun p => 1-p.δ/2) := by
    have lin := one.sub (d.div_const 2)
    apply Close.sqrt_to _ ua lin (fun p => by est [p.δ_le])
    exact Close.of second_stable (lin.pow 2) (.const (-1/4)) fun _ => by
      unfold second U; est
  have g : Close gap second (fun p => √(G p)) (fun p => 1-p.b*p.δ) := by
    have lin := one.sub bd
    apply Close.sqrt_to _ ga lin
      (fun p => by est [p.δ_le, p.b_range.1, p.b_range.2])
    exact Close.of second_stable (lin.pow 2) (a_stable.mul b_stable) fun _ => by
      unfold second G Param.b; est
  have r : Close gap second R (fun p => 1-p.b*p.δ/2) := by
    have lin := one.sub (bd.div_const 2)
    apply Close.sqrt_to _ ga.sqrt lin
      (fun p => by est [p.δ_le, p.b_range.1, p.b_range.2])
    exact g.trans (Close.of second_stable (lin.pow 2) ((b_stable.pow 2).div_const (-4))
      fun _ => by unfold second; est)
  have num : Close gap second (fun p => p.b * √(U p) - p.a) (fun p => linear p * R p) := by
    refine ((b_stable.close.mul u).sub a_stable.close).trans ?_
    refine Close.trans ?_ (linear_stable.close.mul r.symm)
    exact Close.of second_stable (linear_stable.mul r.rhs)
      ((a_stable.mul (b_stable.pow 2)).div_const (-2)) fun _ => by
        unfold second linear Param.b; est
  refine (num.div_to linear_stable r.lhs ga.sqrt.sqrt).congr ?_ (fun _ => rfl)
  intro p
  rw [v0, p.a_m, p.b_m, neg_sub]
  rw [← show p.δ = delta p.wed from p.δ_eq]

def eps (p : Point) := p.x^20
def firstA (p : Point) := speedUnit p.wed * p.wed.first .A
def secondA (p : Point) := speedUnit p.wed * p.wed.second .A
def secondB (p : Point) := speedUnit p.wed * p.wed.second .B

lemma eps_stable : Stable gap eps := x_stable.pow 20

lemma eps_pos (p : Point) : 0 < eps p := pow_pos p.x_pos _

lemma eps_eq (p : Point) : eps p = p.δ ^ (5/3 : ℝ) := by
  rw [eps, x, ← Real.rpow_mul_natCast p.δ_pos.le]; norm_num

lemma second_eq (p : Point) : second p = eps p * p.x^4 := by
  rw [second, ← p.x_pow, eps, ← pow_add, ← pow_mul]

lemma at_eps {f g : Point → ℝ} (h : Close gap second f g) : Close gap eps f g :=
  h.weaken (x_stable.pow 4) second_eq

end Point

open Point

/-- Outputs through A on both branches. -/
structure FarOut : Prop where
  first : Close Point.gap Point.eps firstA linear
  second : Close Point.gap Point.eps secondB linear

def Step : Prop :=
  ∃ L E : Point → ℝ, Stable gap L ∧ Bd E ∧
    (∀ p, secondA p = firstA p + p.δ * L p) ∧
    (∀ p, L p = 2*(p.a*p.b) + p.δ * E p)

-- Combining the two far outputs identifies `coeff`.
lemma far_sum (p : Point) :
    firstA p + secondB p = 2*v0 p.wed + eps p * coeff p.wed := by
  unfold firstA secondB coeff
  rw [show delta p.wed ^ (5/3 : ℝ) = eps p from
      (congrArg (· ^ (5/3 : ℝ)) p.δ_eq.symm).trans p.eps_eq.symm,
    mul_div_cancel₀ _ p.eps_pos.ne']
  est

lemma coeff_stable (h : FarOut) : Stable gap (fun p : Point => coeff p.wed) := by
  have base := (at_eps base_close).symm
  obtain ⟨R, hR, eq⟩ := ((h.first.trans base).add (h.second.trans base)).error
  refine hR.congr fun p => mul_left_cancel₀ p.eps_pos.ne' ?_
  est [far_sum p, eq p]

lemma cancellation (h : FarOut) (last : Step) : Expansion := by
  obtain ⟨L, E, hL, hE, inc, err⟩ := last
  have s_eq (p : Point) : s p.wed = (firstA p + secondB p) + p.δ * L p := by
    rw [s, mul_add]
    change secondA p + secondB p = _
    rw [inc, add_right_comm]
  refine ⟨coeff_stable h, ?_, ?_⟩
  · obtain ⟨R, hR, eq⟩ := base_close.error
    refine ⟨_, ((Bd.const 2).mul hR.bd).add hE, fun p => ?_⟩
    change s p.wed = _ + eps p * _
    rw [s_eq, far_sum, eq, err, mul_add (eps p), ← mul_assoc (eps p) (p.x^4), ← second_eq]
    unfold second linear Param.b
    est
  · obtain ⟨R, hR, eq⟩ := (h.first.add h.second).error
    refine ⟨_, ((x_stable.pow 19).mul hR).add
      ((x_stable.pow 11).mul (hL.sub ((Stable.const 2).mul (a_stable.mul b_stable)))), fun p => ?_⟩
    rw [s_eq, eq, mul_add p.x, ← mul_assoc p.x, ← pow_succ' p.x,
      ← mul_assoc p.x, ← pow_succ' p.x, p.x_pow]
    rw [show (19:ℕ)+1 = 20 from rfl]
    unfold eps linear Param.b
    est

section

/-!
## Scalar stability on passage arcs

We use one-sided Gronwall; estimates are needed only on pairs of solutions.
-/


private lemma stop {a b : ℝ} (hab : a ≤ b) {f : ℝ → ℝ} {B : ℝ}
    (c : ContinuousOn f (Icc a b)) (ha : f a ≤ B)
    (D : ∀ t ∈ Ioo a b, B < f t → ∃ v ≤ 0, HasDerivAt f v t) :
    f b ≤ B := by
  have cp : IsCompact (Icc a b ∩ f ⁻¹' Iic B) := isCompact_Icc.of_isClosed_subset
    (c.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic) inter_subset_left
  obtain ⟨t, ht, max⟩ := cp.exists_isMaxOn ⟨a, ⟨le_rfl, hab⟩, ha⟩ continuousOn_id
  rcases ht.1.2.eq_or_lt with rfl|lt
  · exact ht.2
  have h (s : ℝ) (hs : s ∈ Ioo t b) : ∃ v ≤ 0, HasDerivAt f v s := by
    have hs' : s ∈ Ioo a b := ⟨ht.1.1.trans_lt hs.1, hs.2⟩
    exact D s hs' (lt_of_not_ge fun le =>
      hs.1.not_ge (max ⟨⟨hs'.1.le, hs.2.le⟩, le⟩))
  choose! g hg dg using h
  obtain ⟨s, hs, e⟩ := exists_hasDerivAt_eq_slope _ _ lt
    (c.mono (Icc_subset_Icc_left ht.1.1)) dg
  exact le_trans (show f b ≤ f t by est [hg s hs, lt, e]) ht.2

lemma gron {a b : ℝ} (hab : a ≤ b) {u F : Point → ℝ → ℝ}
    (c : ∀ p, ContinuousOn (u p) (Icc a b))
    (D : ∀ p, ∀ t ∈ Ioo a b, HasDerivAt (u p) (F p t) t)
    (init : Stable gap (fun p => u p a))
    (final : Bd (fun p => u p b))
    {K : ℝ} (hK : 0 < K)
    (lip : ∀ p q, ∀ t ∈ Ioo a b, u q t < u p t →
      F p t - F q t ≤ K * (|gap p q| + (u p t - u q t))) :
    Stable gap (fun p => u p b) := by
  let E t := Real.exp (-K*(t-a))
  have ep (t) : 0 < E t := Real.exp_pos _
  have e (t : ℝ) : HasDerivAt E (E t * (-K * 1)) t :=
    (((hasDerivAt_id' t).sub_const a).const_mul (-K)).exp
  have cE : Continuous E := continuous_iff_continuousAt.mpr fun t => (e t).continuousAt
  obtain ⟨C, hC, k⟩ := init.lip
  have step (p q) : u p b - u q b ≤ (1+C)/E b * |gap p q| := by
    have h : (|gap p q| + (u p b - u q b)) * E b ≤ (1+C)*|gap p q| := by
      refine stop hab ((continuousOn_const.add ((c p).sub (c q))).mul cE.continuousOn) ?_ ?_
      · change (|gap p q| + (u p a - u q a)) * E a ≤ _
        rw [show E a = 1 by simp [E]]
        est [k p q]
      intro t ht gt
      refine ⟨_, ?_, (((D p t ht).sub (D q t ht)).const_add _).mul (e t)⟩
      change _ < (|gap p q| + (u p t - u q t)) * E t at gt
      have le : E t ≤ 1 := Real.exp_le_one_iff.mpr (by est [hK, ht.1])
      have lt : u q t < u p t := by est [gt, le, ep t, hC]
      change (F p t - F q t) * E t + (|gap p q| + (u p t - u q t)) * _ ≤ 0
      est [lip p q _ ht lt, ep t]
    est [h, ep b]
  apply Stable.of final ((1+C)/E b)
  intro p q
  have sym : gap q p = gap p q := by unfold gap; rw [abs_sub_comm q.a, abs_sub_comm q.x]
  est [step p q, sym ▸ step q p]

/-- Domain for estimates on one arc. Can take the actual graph via `good`. -/
structure Tube where
  l : ℝ
  r : ℝ
  lo : ℝ
  hi : ℝ
  good : Point → ℝ → ℝ → Prop

structure Stage (T : Tube) where
  p : Point
  t : ℝ
  v : ℝ
  ht : t ∈ Icc T.l T.r
  hv : v ∈ Icc T.lo T.hi
  good : T.good p t v

def stageGap (T : Tube) (i j : Stage T) :=
  |gap i.p j.p| + |i.t - j.t| + |i.v - j.v|

variable {T : Tube}

lemma Stable.stage {f} (hf : Stable gap f) :
    Stable (stageGap T) (fun i => f i.p) :=
  hf.pull Stage.p fun _ _ => by unfold stageGap; est

lemma Away.stage {f} (hf : Away f) :
    Away (fun i : Stage T => f i.p) := hf.pull Stage.p

lemma Close.stage {ε f g} (h : Close gap ε f g) :
    Close (stageGap T) (fun i => ε i.p) (fun i => f i.p) (fun i => g i.p) :=
  let ⟨_, a, e⟩ := h.error
  ⟨h.lhs.stage, h.rhs.stage, _, a.stage, fun _ => e _⟩

lemma Bd.of_interval {α : Type*} {f : α → ℝ} {l r : ℝ}
    (h : ∀ x, f x ∈ Icc l r) : Bd f :=
  Bd.mk (|l| + |r|) fun x => by est [(h x).1, (h x).2]

lemma time : Stable (stageGap T) Stage.t :=
  .of (.of_interval Stage.ht) 1 fun _ _ => by unfold stageGap; est

lemma state : Stable (stageGap T) Stage.v :=
  .of (.of_interval Stage.hv) 1 fun _ _ => by unfold stageGap; est

lemma regular {u F : Point → ℝ → ℝ}
    (lr : T.l ≤ T.r)
    (bd : ∀ p, ∀ t ∈ Icc T.l T.r, u p t ∈ Icc T.lo T.hi)
    (good : ∀ p, ∀ t ∈ Icc T.l T.r, T.good p t (u p t))
    (c : ∀ p, ContinuousOn (u p) (Icc T.l T.r))
    (D : ∀ p, ∀ t ∈ Ioo T.l T.r, HasDerivAt (u p) (F p t) t)
    (init : Stable gap (fun p => u p T.l))
    (field : Stable (stageGap T) (fun i => F i.p i.t)) :
    Stable gap (fun p => u p T.r) := by
  obtain ⟨K, hK, k⟩ := field.lip
  refine gron lr c D init (.of_interval fun p => bd p _ ⟨lr, le_rfl⟩) hK ?_
  intro p q t ht lt
  have h := Ioo_subset_Icc_self ht
  have le : |F p t - F q t| ≤ K*abs (|gap p q| + |t-t| + |u p t - u q t|) :=
    k ⟨p, t, _, h, bd p t h, good p t h⟩ ⟨q, t, _, h, bd q t h, good q t h⟩
  est [le, lt]

/-! ## More algebra -/

section
variable {α : Type*} {d : α → α → ℝ} {f g : α → ℝ}

def hypot (x y : ℝ) := √(x^2 + y^2)

lemma hypot_sub (a b c d) : |hypot a b - hypot c d| ≤ |a-c| + |b-d| := by
  have eq (x y : ℝ) : hypot x y = ‖(⟨x, y⟩ : ℂ)‖ := by
    rw [Complex.norm_def, Complex.normSq_mk, hypot, pow_two, pow_two]
  rw [eq, eq]
  exact (abs_norm_sub_norm_le ..).trans (Complex.norm_le_abs_re_add_abs_im _)

lemma Stable.hypot (hf : Stable d f) (hg : Stable d g) :
    Stable d (fun x => hypot (f x) (g x)) := by
  obtain ⟨M, _, m⟩ := hf.bd
  obtain ⟨N, _, n⟩ := hg.bd
  obtain ⟨K, _, k⟩ := hf.lip
  obtain ⟨L, _, l⟩ := hg.lip
  refine of (.mk (M+N) fun x => ?_) (K+L) ?_
  · have le := hypot_sub (f x) (g x) 0 0
    rw [show Locus.hypot 0 0 = 0 by simp [Locus.hypot], sub_zero, sub_zero, sub_zero] at le
    exact le.trans (add_le_add (m x) (n x))
  · intro x y
    rw [add_mul]
    exact (hypot_sub ..).trans (add_le_add (k x y) (l x y))

lemma Close.hypot_error {ε h k : α → ℝ}
    (p : Close d ε f h) (q : Close d ε g k) :
    ∃ M : ℝ, ∀ x, |hypot (f x) (g x) - hypot (h x) (k x)| ≤ |ε x| * M := by
  obtain ⟨r, a, e⟩ := p.error
  obtain ⟨s, b, e'⟩ := q.error
  obtain ⟨M, _, m⟩ := a.bd
  obtain ⟨N, _, n⟩ := b.bd
  refine ⟨M+N, fun x => (hypot_sub ..).trans ?_⟩
  rw [e, e', add_sub_cancel_left, add_sub_cancel_left, abs_mul, abs_mul, ← mul_add]
  exact mul_le_mul_of_nonneg_left (add_le_add (m x) (n x)) (abs_nonneg _)

lemma one_away : Away (fun _ : α => (1 : ℝ)) := .const zero_lt_one

lemma Away.one_add (h : ∀ x, 0 ≤ f x) : Away (fun x => 1 + f x) :=
  one_away.mono fun x => le_add_of_nonneg_right (h x)

lemma Away.add (p : Away f) (q : Away g) : Away (fun x => f x + g x) :=
  p.mono fun x => le_add_of_nonneg_right (q.pos x).le

lemma cbrt_eq {x : ℝ} (h : 0 ≤ x) : cbrt x = x ^ (1/3 : ℝ) :=
  cube_strictMono.injective (by rw [cube_cbrt, ← Real.rpow_mul_natCast h]; norm_num)

lemma Stable.cube_root (hf : Stable d f) (a : Away f) :
    Stable d (fun x => cbrt (f x)) :=
  (hf.rpow a _).congr fun x => cbrt_eq (a.pos x).le

lemma Close.replace {ε h : α → ℝ} (p : Close d ε f g) (e : ∀ x, h x = g x) :
    Close d ε f h := p.congr (fun _ => rfl) e

end

end

namespace Point
variable (p : Point)

/-! ## Parameters and effective parameters -/

lemma one : Stable gap (fun _ => 1) := .const 1

lemma compact_upper : p.compact ≤ 1 := by
  unfold compact cDelta
  est [p.ha.1, p.ha.2, p.δ_pos, p.δ_le]

lemma D_eq : p.D = p.compact⁻¹ := by
  simp only [Param.D, Param.den, Param.num, compact, cDelta, Param.b,
    show 1 + (1-p.δ) = 2-p.δ by vector, inv_div]

lemma D_range : 1 ≤ p.D ∧ p.D ≤ 4 := by
  rw [p.D_eq]
  constructor <;> est [p.compact_lower, p.compact_upper]

lemma D_stable : Stable gap (fun p => p.D) :=
  (compact_stable.inv ⟨1/4, by est, compact_lower⟩).congr D_eq

lemma ci_close : Close gap second (fun p => p.ci) (fun _ => 0) :=
  Close.of second_stable (.const 0) (δ_stable.mul D_stable) fun _ => by
    unfold second Param.ci; vector

lemma σ_close : Close gap second (fun p => p.σ) (fun _ => 0) :=
  (b_stable.close.mul ci_close).replace fun _ => (mul_zero _).symm

lemma σ_range : 0 < p.σ ∧ p.σ ≤ 1/1000 := by
  refine ⟨p.real.σ_pos, ?_⟩
  unfold Param.σ Param.ci
  est [p.δ_pos, p.δ_le, p.b_range.2, p.D_range]

lemma A_range : 49/100 ≤ p.A ∧ p.A ≤ 1/2 := by
  unfold Param.A
  constructor <;> est [p.ha.1, p.ha.2, p.σ_range]

lemma B_range : 1/2 ≤ p.B ∧ p.B ≤ 51/100 := by
  unfold Param.B
  constructor <;> est [p.A_range]

lemma A_away : Away (fun p : Point => p.A) := ⟨_, by est, fun p => p.A_range.1⟩
lemma B_away : Away (fun p : Point => p.B) := ⟨_, by est, fun p => p.B_range.1⟩

lemma A_close : Close gap second (fun p => p.A) (fun p => p.a) := by
  have bot := (one.close.add σ_close).replace (fun _ => (add_zero _).symm)
  exact (a_stable.close.div bot (.one_add fun p => p.real.σ_pos.le) one_away).replace
    fun _ => (div_one _).symm

lemma B_close : Close gap second (fun p => p.B) (fun p => p.b) :=
  one.close.sub A_close

lemma AB_close : Close gap second (fun p => p.AB) (fun p => p.a*p.b) :=
  (A_close.mul B_close).congr (fun p => p.AB_eq) (fun _ => rfl)

def q := √(p.a*p.b)

lemma ab_away : Away (fun p : Point => p.a*p.b) :=
  ⟨1/8, by est, fun p => by est [p.ha.1, p.b_range.1]⟩

lemma q_sq : p.q^2 = p.a*p.b := Real.sq_sqrt (ab_away.pos p).le
lemma q_pos : 0 < p.q := Real.sqrt_pos.mpr (ab_away.pos p)

lemma Q_close : Close gap second (fun p => p.Q) q :=
  AB_close.sqrt ((A_away.mul B_away).mono fun p => p.AB_eq.ge) ab_away

lemma Q_range : 0 < p.Q ∧ p.Q ≤ 1 := by
  refine ⟨p.real.Q_pos, ?_⟩
  est [p.real.Q_sq, p.AB_eq, p.A_range, p.B_range]

lemma σδ_away : Away (fun p : Point => 1+p.σ*p.δ) :=
  .one_add fun p => mul_nonneg p.real.σ_pos.le p.δ_pos.le

lemma ρ_range : 1 ≤ p.rho ∧ p.rho ≤ 2 := by
  unfold Param.rho
  constructor <;> est [p.σ_range, p.δ_pos, p.δ_le]

lemma ρ_away : Away (fun p : Point => p.rho) := ⟨_, by est, fun p => p.ρ_range.1⟩

lemma ρ_close : Close gap second (fun p => p.rho) (fun _ => 1) := by
  have top := σ_close.mul (one.sub δ_stable).close
  have bot := (one.add (σ_close.lhs.mul δ_stable)).close (ε := second)
  exact (one.close.add (top.div bot σδ_away σδ_away)).replace fun _ => by simp

lemma α_range : 0 < p.α ∧ p.α ≤ 2/10000 := by
  refine ⟨p.real.α_pos, ?_⟩
  unfold Param.α; est [p.δ_pos, p.δ_le, p.ρ_range]

lemma α_close : Close gap second (fun p => p.α) (fun p => p.δ) :=
  (δ_stable.close.mul ρ_close).replace fun _ => (mul_one _).symm

lemma s0_close : Close gap second (fun p => p.s0) (fun p => 1-p.δ) :=
  one.close.sub α_close

lemma s0_range : 99/100 ≤ p.s0 ∧ p.s0 < 1 := by
  unfold Param.s0; constructor <;> est [p.α_range]

lemma s0_away : Away (fun p : Point => p.s0) := ⟨_, by est, fun p => p.s0_range.1⟩

lemma g_range : 99/100 ≤ p.g ∧ p.g ≤ 1 := by
  unfold Param.g; constructor <;> est [p.B_range, p.α_range]

lemma g_away : Away (fun p : Point => p.g) := ⟨_, by est, fun p => p.g_range.1⟩

-- Modulo δ instead of modulo δ².
lemma coarse {f g} (p : Close gap second f g) : Close gap (fun p => p.δ) f g :=
  p.weaken δ_stable fun _ => pow_two _

lemma g_close : Close gap (fun p => p.δ) (fun p => p.g) (fun _ => 1) :=
  Close.of δ_stable one (B_close.lhs.mul ρ_close.lhs).neg
    fun _ => by unfold Param.g Param.α; vector

def tanScale := p.Q*p.rho/p.g

lemma tan_close : Close gap (fun p => p.δ) tanScale q :=
  (((coarse Q_close).mul (coarse ρ_close)).div g_close g_away one_away).replace
    fun _ => by rw [mul_one, div_one]

lemma β_eq : p.β = p.δ * tanScale p := by
  unfold Param.β Param.α tanScale; vector

lemma β_close : Close gap (fun p => p.δ) (fun p => p.β) (fun _ => 0) :=
  Close.of δ_stable (.const 0) tan_close.lhs fun p => by rw [zero_add, p.β_eq]

lemma β_range : 0 < p.β ∧ p.β ≤ 1/1000 := by
  refine ⟨p.real.β_pos, ?_⟩
  unfold Param.β; est [p.Q_range, p.α_range, p.g_range]

/-! ## Velocity units -/

lemma L_lower (s) : 49/100 ≤ p.L s := by rw [p.L_eq]; est [p.A_range, p.B_range]

def fref := √(p.a+p.b*(1-p.δ)^2)

lemma L0_away : Away (fun p : Point => p.L p.s0) :=
  ⟨_, by est, fun p => p.L_lower _⟩

lemma ref_away : Away (fun p : Point => p.a+p.b*(1-p.δ)^2) :=
  ⟨1/4, by est, fun p => by est [p.ha.1, p.b_range.1]⟩

lemma f0_close : Close gap second (fun p => p.f0) fref :=
  ((A_close.add (B_close.mul (s0_close.pow 2))).congr (fun p => p.L_eq _) (fun _ => rfl)).sqrt
    L0_away ref_away

lemma f0_away : Away (fun p : Point => p.f0) := L0_away.sqrt

lemma σδ_stable : Stable gap (fun p => 1+p.σ*p.δ) :=
  one.add (σ_close.lhs.mul δ_stable)

lemma D_away : Away (fun p : Point => p.D) := ⟨_, by est, fun p => p.D_range.1⟩

lemma H_stable : Stable gap (fun p => p.H) :=
  (D_stable.div ρ_close.lhs ρ_away).mul (σδ_stable.pow 2)

lemma H_away : Away (fun p : Point => p.H) :=
  (D_away.div ρ_close.lhs.bd ρ_away.pos).mul (σδ_away.pow 2)

lemma C_stable : Stable gap (fun p => p.C) :=
  (D_stable.div (ρ_close.lhs.pow 3) (ρ_away.pow 3)).div B_close.lhs B_away

lemma σs_away : Away (fun p : Point => 1+p.σ*p.s0) :=
  .one_add fun p => mul_nonneg p.real.σ_pos.le p.real.s0_pos.le

lemma σs_stable : Stable gap (fun p => 1+p.σ*p.s0) :=
  one.add (σ_close.lhs.mul s0_close.lhs)

lemma pressure0_stable : Stable gap (fun p => p.pressure0) := by
  have j := (one.add σ_close.lhs).add (b_stable.mul (one.sub s0_close.lhs))
  exact (H_stable.mul one).add (((α_close.lhs.mul C_stable).mul j).div σs_stable σs_away)

lemma gTerm_stable : Stable gap (fun p => p.gTerm) := by
  have j := one.add ((B_close.lhs.mul α_close.lhs).div s0_close.lhs s0_away)
  have k := j.div (g_close.lhs.add f0_close.lhs) (g_away.add f0_away)
  exact ((one.div s0_close.lhs s0_away).add k).add (f0_close.lhs.mul pressure0_stable)

lemma γarg_lower : 1 ≤ 1 + p.AB * p.α^2 * p.gTerm := by
  est [p.real.AB_pos, p.real.gTerm_pos]

lemma γ_lower : 1 ≤ p.γ := by est [p.real.γ_pos, p.real.γ_sq, p.γarg_lower]

lemma γ_away : Away (fun p : Point => p.γ) := ⟨_, by est, γ_lower⟩

lemma γ_close : Close gap second (fun p => p.γ) (fun _ => 1) := by
  apply Close.sqrt_to _ ⟨1, zero_lt_one, γarg_lower⟩ one (fun _ => zero_le_one)
  have h := (AB_close.lhs.mul (ρ_close.lhs.pow 2)).mul gTerm_stable
  exact Close.of second_stable (one.pow 2) h fun _ => by
    unfold second Param.α; vector

lemma Γ_stable : Stable gap (fun p => p.Γ) :=
  gTerm_stable.div (one.add γ_close.lhs) (one_away.add γ_away)

lemma lamarg_away : Away (fun p : Point => 1 - p.a*p.ci/(1+p.ci)) :=
  ⟨1/2, by est, fun p => by est [p.real.ci_pos, p.ha.2]⟩

lemma lambda_close : Close gap second (fun p => p.lambda) (fun _ => 1) := by
  apply Close.sqrt_to _ lamarg_away one (fun _ => zero_le_one)
  have away : Away (fun p : Point => 1+p.ci) := .one_add fun p => p.real.ci_pos.le
  have h := (a_stable.close.mul ci_close).div (one.add ci_close.lhs).close away away
  exact (one.close.sub h).replace fun _ => by simp

def speedScale := p.lambda * p.γ

lemma speed_close : Close gap second speedScale (fun _ => 1) :=
  (lambda_close.mul γ_close).replace fun _ => (one_mul _).symm

lemma unit_eq : speedUnit p.wed = speedScale p := p.speed

/-! ## The potential in the local chart -/

lemma rProj_stable : Stable gap (fun p => p.rProj) := by
  have h := (σ_close.lhs.mul A_close.lhs).div B_close.lhs B_away
  exact (s0_close.lhs.sub h).div σs_stable σs_away

lemma rProj_range : 1/2 ≤ p.rProj ∧ p.rProj ≤ 1 := by
  unfold Param.rProj
  constructor <;> est [p.s0_range, p.σ_range, p.A_range, p.B_range]

lemma uA_stable : Stable gap (fun p => p.uA) :=
  (A_close.lhs.mul α_close.lhs).div (g_close.lhs.mul s0_close.lhs) (g_away.mul s0_away)

lemma uC_stable : Stable gap (fun p => p.uC) :=
  ((α_close.lhs.div g_close.lhs g_away).mul B_close.lhs).mul rProj_stable

lemma uA_range : 0 ≤ p.uA ∧ p.uA ≤ 1/100 := by
  unfold Param.uA
  constructor <;> est [p.α_range, p.A_range, p.s0_range, p.g_range]

lemma uC_range : 0 ≤ p.uC ∧ p.uC ≤ 1/100 := by
  unfold Param.uC
  constructor <;> est [p.α_range, p.B_range, p.g_range, p.rProj_range]

lemma w0_stable : Stable gap (fun p => p.w0) :=
  f0_close.lhs.div (γ_close.lhs.pow 2) (γ_away.pow 2)

lemma w0_away : Away (fun p : Point => p.w0) :=
  f0_away.div (γ_close.lhs.bd.pow 2) (γ_away.pow 2).pos

lemma wA_stable : Stable gap (fun p => p.wA) :=
  (w0_stable.mul A_close.lhs).div (s0_close.lhs.pow 3) (s0_away.pow 3)

lemma wA_pos : 0 < p.wA :=
  div_pos (mul_pos (w0_away.pos p) p.real.A_pos) (pow_pos p.real.s0_pos _)

lemma wB_stable : Stable gap (fun p => p.wB) :=
  (w0_stable.mul (g_close.lhs.pow 2)).mul H_stable

lemma wB_away : Away (fun p : Point => p.wB) :=
  (w0_away.mul (g_away.pow 2)).mul H_away

lemma wC_stable : Stable gap (fun p => p.wC) :=
  (((w0_stable.mul (rProj_stable.pow 2)).mul B_close.lhs).mul σδ_stable).mul
    (one.add ci_close.lhs)

lemma wC_nonneg : 0 ≤ p.wC :=
  mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (w0_away.pos p).le
    (sq_nonneg _)) p.real.B_pos.le) (σδ_away.pos p).le) (add_pos one_pos p.real.ci_pos).le

lemma dist_lower (q) : 1 ≤ p.distSq q := by unfold Param.distSq; est

lemma dist_pos (q) : 0 < p.distSq q := one_pos.trans_le (p.dist_lower q)

lemma projA_lower {z} (hz : |z| ≤ 3/2) : 1/2 ≤ 1 - p.uA*(z^2-1) := by
  est [hz, p.uA_range]

lemma projC_lower (z) : 1/2 ≤ 1 + p.uC*(z^2-1) := by
  est [p.uC_range]

lemma J_lower {z} (hz : |z| ≤ 3/2) : p.wB ≤ p.J z := by
  have a : 0 ≤ p.wA/(1 - p.uA*(z^2-1)) :=
    div_nonneg p.wA_pos.le (by est [p.projA_lower hz])
  have c : 0 ≤ p.wC/(1 + p.uC*(z^2-1)) :=
    div_nonneg p.wC_nonneg (by est [p.projC_lower z])
  let d := root (p.distSq (z^2-1))
  have h : 1 ≤ d := by unfold d; rw [root_eq]; est [p.dist_lower (z^2-1)]
  refine le_add_of_nonneg_of_le (div_nonneg (sq_nonneg z) (show 0 ≤ 1+d by est [h])) ?_
  exact (le_mul_of_one_le_left (wB_away.pos p).le h).trans
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right
      (mul_nonneg (sq_nonneg z) (add_nonneg a c))) (by est [h]))

variable {T : Tube}

lemma dist_away {j : Stage T → ℝ} : Away (fun i : Stage T => i.p.distSq (j i)) :=
  ⟨_, one_pos, fun i => i.p.dist_lower _⟩

lemma dist_close {j} (hj : Stable (stageGap T) j) :
    Close (stageGap T) (fun i => i.p.δ) (fun i => i.p.distSq (j i)) (fun _ => 1) :=
  ((Close.const 1).add ((β_close.stage.mul hj.close).pow 2)).replace fun _ => by simp

lemma J_away {z : Stage T → ℝ} (hz : ∀ i, |z i| ≤ 3/2) :
    Away (fun i : Stage T => i.p.J (z i)) :=
  wB_away.stage.mono fun i => i.p.J_lower (hz i)

lemma J_stable {z} (s : Stable (stageGap T) z) (hz : ∀ i, |z i| ≤ 3/2) :
    Stable (stageGap T) (fun i => i.p.J (z i)) := by
  have j := (s.pow 2).sub (.const 1)
  have d := (dist_close j).lhs.sqrt dist_away
  have a := wA_stable.stage.div (one.stage.sub (uA_stable.stage.mul j))
    ⟨_, by est, fun i => i.p.projA_lower (hz i)⟩
  have c := wC_stable.stage.div (one.stage.add (uC_stable.stage.mul j))
    ⟨_, by est, fun i => i.p.projC_lower _⟩
  have l := (s.pow 2).div (one.stage.add d) (one_away.add dist_away.sqrt)
  exact l.add (d.mul (wB_stable.stage.add ((s.pow 2).mul (a.add c))))

/-! ## Entry into far chart -/

lemma tE_range : 2 ≤ p.tE ∧ p.tE ≤ 9/4 := by
  unfold Param.tE
  constructor <;> est [p.B_range, p.s0_range, p.α_range, p.g_range]

lemma tE_stable : Stable gap (fun p => p.tE) := by
  have j := ((B_close.lhs.mul s0_close.lhs).mul α_close.lhs).div g_close.lhs g_away
  refine (Stable.const _).div (one.add (j.mul (.const _))) (.one_add fun p => ?_)
  exact mul_nonneg (div_nonneg (mul_nonneg (mul_nonneg p.real.B_pos.le
    p.real.s0_pos.le) p.real.α_pos.le) p.real.g_pos.le) (by est)

lemma sE_range : 99/100 ≤ p.sE ∧ p.sE ≤ 1 := by
  unfold Param.sE; constructor <;> est [p.α_range, p.tE_range]

lemma sE_stable : Stable gap (fun p => p.sE) :=
  one.sub (α_close.lhs.mul tE_stable)

lemma uE_range : 99/100 ≤ p.uE ∧ p.uE ≤ 1 := by
  rw [Param.uE, root_eq]; constructor <;> est [p.sE_range]

lemma uE_stable : Stable gap (fun p => p.uE) :=
  sE_stable.sqrt ⟨_, by est, fun p => p.sE_range.1⟩

lemma eE_lower : 1 ≤ p.eE := by unfold Param.eE; est [p.tE_range, p.uE_range]

lemma eE_away : Away (fun p : Point => p.eE) := ⟨_, one_pos, eE_lower⟩

lemma eE_stable : Stable gap (fun p => p.eE) :=
  tE_stable.div (one.add uE_stable) (.one_add fun p => p.ready.uE_pos.le)

lemma kE_stable : Stable gap (fun p => p.kE) :=
  eE_stable.add (uE_stable.mul tE_stable)

lemma kE_lower : 29/10 ≤ p.kE := by
  unfold Param.kE; est [p.uE_range, p.tE_range, p.eE_lower]

lemma yE_bound : p.yE ≤ 3/4 := by est [p.yE_cube, p.kE_lower]

lemma yE_stable : Stable gap (fun p => p.yE) := by
  have away : Away (fun p : Point => p.kE) := ⟨_, by est, kE_lower⟩
  exact (one.div kE_stable away).cube_root (one_away.div kE_stable.bd away.pos)

/-- The denominator in the velocity field has a uniform positive lower
bound on the trajectories (using the separate lower bound for d). -/
lemma d0_nonneg {y ξ} (hy : y ∈ Icc p.yF p.yE) (hx : |ξ| ≤ 3) : 0 ≤ p.d0 y ξ := by
  have yp := p.real.yF_pos.trans_le hy.1
  have yu := hy.2.trans p.yE_bound
  have u : p.u y ^ 2 ≤ 1 := (p.real.u_sq_le p.ready hy).trans p.real.s0_lt.le
  have m : |p.m (p.u y)| ≤ 1 := by unfold Param.m; est [u, p.B_range]
  simp only [Param.d0]
  est [yp, yu, u, m, hx]

lemma LE_away : Away (fun p : Point => p.L p.sE) :=
  ⟨_, by est, fun p => p.L_lower _⟩

lemma fE_stable : Stable gap (fun p => p.fE) :=
  (one.sub (B_close.lhs.mul (one.sub (sE_stable.pow 2)))).sqrt LE_away

lemma fE_away : Away (fun p : Point => p.fE) := LE_away.sqrt

lemma m_stable {z} (s : Stable gap z) : Stable gap (fun p => p.m (z p)) :=
  one.sub (B_close.lhs.mul (one.sub s))

lemma m_away {z : Point → ℝ} (h : ∀ p, 0 ≤ z p) : Away (fun p : Point => p.m (z p)) :=
  ⟨1/4, by est, fun p => by unfold Param.m; est [h p, p.B_range]⟩

lemma Zv_stable : Stable gap (fun p => p.Zv) := by
  have l := (tE_stable.pow 2).div (fE_stable.add (m_stable sE_stable))
    (fE_away.add (m_away fun p => p.ready.1.le))
  exact ((eE_stable.pow 2).add l).div ((m_stable uE_stable).add (fE_stable.sqrt fE_away))
    ((m_away fun p => p.ready.uE_pos.le).add fE_away.sqrt)

lemma entry_stable (D : Wall)
    (h : Stable gap (fun p => (p.tour.early D (xe D)).1)) :
    Stable gap (fun p => (p.tour.far D p.yE).1) := by
  have l := ((γ_close.lhs.mul (.const ((xe D)^2))).mul h).div (g_close.lhs.pow 2)
    (g_away.pow 2)
  have r := (fE_stable.sqrt fE_away).mul (l.sub Γ_stable)
  refine (yE_stable.mul (r.sub Zv_stable)).congr fun p => ?_
  rw [p.valid.far_init]
  rfl

/-! ## Return -/

lemma uF_range : -1 ≤ p.uF ∧ p.uF ≤ -(99/100) := by
  rw [Param.uF, root_eq]; constructor <;> est [p.s0_range]

lemma kF_range : 1 ≤ p.kF ∧ p.kF ≤ 2 := by
  unfold Param.kF; constructor <;> est [p.uF_range, p.s0_range]

lemma kF_away : Away (fun p : Point => p.kF) := ⟨_, one_pos, fun p => p.kF_range.1⟩

lemma uF_close : Close gap second (fun p => p.uF) (fun p => -√(1-p.δ)) := by
  have l := s0_close.sqrt s0_away ⟨1/2, by est, fun p => by est [p.δ_le]⟩
  exact ((Close.const 0).sub l).congr (fun _ => (zero_sub _).symm) (fun _ => (zero_sub _).symm)

lemma kF_stable : Stable gap (fun p => p.kF) :=
  one.sub (s0_close.lhs.mul uF_close.lhs)

def yScale := cbrt (p.rho/p.kF)

lemma yF_eq : p.yF = p.x^4 * yScale p := by
  apply cube_strictMono.injective
  dsimp only
  rw [p.yF_cube, mul_pow, ← pow_mul, yScale, cube_cbrt,
    show 4*3 = 12 from rfl, p.x_pow, ← mul_div_assoc]
  rfl

lemma yScale_stable : Stable gap yScale :=
  (ρ_close.lhs.div kF_stable kF_away).cube_root (ρ_away.div kF_stable.bd kF_away.pos)

lemma vDen_close : Close gap second (fun p => p.vDen) (fun p => √(p.fref)) :=
  (γ_close.mul (f0_close.sqrt f0_away ref_away.sqrt)).replace fun _ => (one_mul _).symm

lemma vDen_lower : 1/2 ≤ p.vDen := by
  have h : 7/10 ≤ p.f0 := by rw [Param.f0, Param.f, root_eq]; est [p.L_lower p.s0]
  rw [Param.vDen, root_eq]; est [p.γ_lower, h]

lemma vDen_away : Away (fun p : Point => p.vDen) := ⟨_, by est, vDen_lower⟩

lemma vBase_close : Close gap second (fun p => p.vBase) linear := by
  have h := (B_close.mul (one.close.sub uF_close)).sub one.close
  refine Close.trans ?_ base_close
  refine (h.div vDen_close vDen_away ref_away.sqrt.sqrt).congr ?_ ?_
  · intro p
    rw [Param.vBase, Param.m, neg_sub]
  · intro p
    rw [v0, p.a_m, p.b_m, ← show p.δ = delta p.wed from p.δ_eq, fref]
    congr 1
    unfold Param.b; vector

lemma far_close {ξ} (h : Stable gap ξ) :
    Close gap eps (fun p => p.farV (ξ p)) linear := by
  refine Close.trans ?_ (at_eps vBase_close)
  have scale := (((kF_stable.mul Q_close.lhs).mul g_close.lhs).mul
    (yScale_stable.pow 2)).div vDen_close.lhs vDen_away
  refine Close.of eps_stable vBase_close.lhs ((tan_close.lhs.mul scale).mul h) ?_
  intro p
  rw [Param.farV, Param.vTerm, p.yF_eq, p.β_eq, ← p.x_pow, eps]
  vector

theorem farOut (h : ∀ D, Stable gap (fun p => p.tour.ξ D)) : FarOut := by
  have close (D) := (at_eps speed_close).mul (far_close (h D))
  constructor
  · refine (close .A).congr ?_ fun _ => (one_mul _).symm
    intro p
    rw [firstA, p.unit_eq]
    exact congrArg _ p.tracks.vA.symm
  · refine (close .B).congr ?_ fun _ => (one_mul _).symm
    intro p
    rw [secondB, p.unit_eq]
    exact congrArg _ p.tracks.vBA.symm

lemma vA_close (h : Stable gap (fun p => p.tour.ξ .A)) :
    Close gap (fun p => p.δ) (fun p => p.tour.vA) (fun p => p.b - p.a) := by
  refine Close.trans ((far_close h).weaken (x_stable.pow 8) ?_) ?_
  · intro p
    rw [eps, ← p.x_pow, ← pow_add]
  · exact Close.of δ_stable (b_stable.sub a_stable) (a_stable.mul b_stable).neg
      fun _ => by unfold linear; vector

lemma vA_bound : |p.tour.vA| ≤ 1/4 := by
  have m : |p.m p.uF| ≤ 1/20 := by unfold Param.m; est [p.B_range, p.uF_range]
  have a : |p.vBase| ≤ 1/10 := by unfold Param.vBase; est [m, p.vDen_lower]
  have y := p.ready.2.le.trans p.yE_bound
  have b : |p.vTerm| ≤ 4 := by
    unfold Param.vTerm
    est [p.kF_range, p.Q_range, p.g_range, y, p.real.yF_pos, p.vDen_lower]
  have x : |p.tour.ξ .A| ≤ 5/2 := (p.bounds.far .A ⟨le_rfl, p.ready.2.le⟩).1
  unfold Tour.vA Param.farV
  est [p.β_range, a, b, x]

end Point

end OAI.MathematicalPhysics.NewtonianGravity.Two.Euler.Delay.Locus
