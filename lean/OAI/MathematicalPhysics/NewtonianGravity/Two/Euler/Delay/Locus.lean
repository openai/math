module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.Euler.Delay.ChartSpec
import OAI.MathematicalPhysics.NewtonianGravity.Two.Euler.Delay.Locus.LocusAlgebra
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import OAI.MathematicalPhysics.NewtonianGravity.Est
import OAI.MathematicalPhysics.NewtonianGravity.VectorTactic.Vector

noncomputable section

open Set
open scoped Real OAI.MathematicalPhysics.NewtonianGravity.FastNormed

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Euler.Delay.Locus

open Point

lemma fst_deriv {f : ℝ → Plane} {x f'} (d : HasDerivAt f f' x) :
    HasDerivAt (fun t => (f t).1) f'.1 x :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt x d

namespace Early

variable (D : Wall)

private def M (p : Point) (t : ℝ) := (p.tour.early D t).1
private def u (p : Point) (t : ℝ) := √(t^2 * M D p t)

private def box : Tube := ⟨0, xe D, 1/2, 4, fun _ _ _ => True⟩

private def z (t : ℝ) := D.sgn + t
private def q (t : ℝ) := z D t ^ 2 - 1

private def radicand (p : Point) (t v : ℝ) :=
  (z D t + D.sgn)^2 * p.J (z D t) / v + z D t ^ 2 * (1 - p.earlyV t v)

private def field (p : Point) (t v : ℝ) :=
  √(radicand D p t v) / (2*p.distSq (q D t))

private lemma len : 0 < xe D ∧ xe D ≤ 5/2 := by
  cases D <;> norm_num [xe, Wall.sgn]

private lemma z_bound {t} (ht : t ∈ Icc 0 (xe D)) : |z D t| ≤ 3/2 := by
  unfold z; unfold xe at ht
  have h : -1 ≤ D.sgn := by cases D <;> norm_num [Wall.sgn]
  est [ht.1, ht.2, h]

private lemma deriv (p) (t) (ht : t ∈ Ioo 0 (xe D)) :
    HasDerivAt (u D p) (field D p t (M D p t)) t := by
  have pos : 0 < M D p t := lt_of_lt_of_le (by est)
    (p.bounds.early D (Ioo_subset_Icc_self ht)).1
  have d : HasDerivAt (fun x => x^2 * M D p x)
      (2*t * (p.earlyW D.sgn t (M D p t) / (2*p.distSq (q D t)))) t :=
    fst_deriv (p.valid.early_deriv D ht)
  have w : √(radicand D p t (M D p t)) =
      p.earlyW D.sgn t (M D p t) / √(M D p t) := by
    simp only [Param.earlyW, z, radicand, root_eq]
    rw [← Real.sqrt_div' _ pos.le, add_div, mul_div_cancel_right₀ _ pos.ne']
  apply (d.sqrt (mul_pos (pow_pos ht.1 2) pos).ne').congr_deriv
  rw [field, w, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq ht.1.le]
  vector [ht.1]

private lemma anti (p : Point) {t v w} (ht : t ∈ Icc 0 (xe D))
    (pos : 0 < v) (le : v ≤ w) : field D p t w ≤ field D p t v := by
  have j := (wB_away.pos p).trans_le (p.J_lower (z_bound D ht))
  have e : p.earlyV t v ≤ p.earlyV t w := by unfold Param.earlyV; est [le]
  refine div_le_div_of_nonneg_right (Real.sqrt_le_sqrt ?_)
    (mul_pos zero_lt_two (p.dist_pos _)).le
  exact add_le_add (div_le_div_of_nonneg_left (mul_nonneg (sq_nonneg _) j.le) pos le)
    (mul_le_mul_of_nonneg_left (sub_le_sub_left e _) (sq_nonneg _))

private lemma stable_field :
    Stable (stageGap (box D)) (fun i => field D i.p i.t i.v) := by
  have zz : Stable (stageGap (box D)) (fun i => z D i.t) :=
    (Stable.const D.sgn).add time
  have h (i : Stage (box D)) := z_bound D i.ht
  have v : Away (@Stage.v (box D)) := ⟨1/2, by est, fun i => i.hv.1⟩
  have a := J_stable zz h |>.div state v
  have ja := (J_away h).div state.bd v.pos
  have ev : Stable (stageGap (box D)) (fun i => 1-i.p.earlyV i.t i.v) :=
    one.stage.sub ((((β_close.lhs.stage.mul time).pow 2).mul state).sub one.stage)
  have ea : Away (fun i : Stage (box D) => 1-i.p.earlyV i.t i.v) := by
    refine ⟨1, one_pos, fun i => ?_⟩
    have t : i.t ∈ Icc 0 (5/2) := ⟨i.ht.1, i.ht.2.trans (len D).2⟩
    unfold Param.earlyV
    est [t.1, t.2, i.p.β_range, show i.v ≤ 4 from i.hv.2]
  have dst := dist_close ((zz.pow 2).sub one.stage)
  refine Stable.div ?_ ((Stable.const 2).mul dst.lhs)
    ((Away.const zero_lt_two).mul dist_away)
  have l := ((zz.add (.const D.sgn)).mul (a.sqrt ja)).hypot (zz.mul (ev.sqrt ea))
  refine l.congr fun i => ?_
  rw [hypot, mul_pow, mul_pow, Real.sq_sqrt (ja.pos i).le, Real.sq_sqrt (ea.pos i).le,
      ← mul_div_assoc]
  rfl

private lemma stable_u : Stable gap (fun p => u D p (xe D)) := by
  obtain ⟨K, hK, k⟩ := (stable_field D).lip
  have len := len D
  refine gron len.1.le ?_ (deriv D) ((Stable.const 0).congr ?_) ?_ hK ?_
  · exact fun p => ((continuousOn_id.pow 2).mul (p.valid.early_cont D).fst).sqrt
  · intro p; simp [u]
  · refine Bd.mk 5 fun p => ?_
    unfold u M
    est [len, (p.bounds.early D ⟨len.1.le, le_rfl⟩).2]
  intro p r t ht lt
  have h : t ∈ Icc 0 (xe D) := Ioo_subset_Icc_self ht
  have m : M D r t ≤ M D p t :=
    le_of_not_gt fun g => lt.not_ge
      (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left g.le (sq_nonneg _)))
  have b := r.bounds.early D h
  refine le_trans (sub_le_sub_right (anti D p h (lt_of_lt_of_le (by est) b.1) m) _) ?_
  have le : |field D p t (M D r t) - field D r t (M D r t)| ≤
      K * abs (|gap p r| + |t-t| + |M D r t - M D r t|) :=
    k ⟨p, t, _, h, b, trivial⟩ ⟨r, t, _, h, b, trivial⟩
  apply ((le_abs_self _).trans le).trans
  simpa using mul_le_mul_of_nonneg_left
    (show |gap p r| ≤ |gap p r| + (u D p t-u D r t) from
      le_add_of_nonneg_right (sub_nonneg.mpr lt.le)) hK.le

theorem entry : Stable gap (fun p => (p.tour.far D p.yE).1) := by
  apply entry_stable
  refine (((stable_u D).pow 2).div_const (xe D ^ 2)).congr fun p => ?_
  have l := (len D).1
  have pos : 0 ≤ M D p (xe D) :=
    le_trans (by est) (p.bounds.early D ⟨l.le, le_rfl⟩).1
  rw [u, Real.sq_sqrt (mul_nonneg (sq_nonneg _) pos), mul_div_cancel_left₀ _ (pow_pos l 2).ne']
  rfl

end Early

namespace Last

/-- Integrate against the model |t| by MVT on the symmetric difference. -/
private lemma integrate {f f' : ℝ → ℝ} {C a : ℝ}
    (c : ContinuousOn f (Icc (-1) 1)) (init : f (-1) = 0)
    (D : ∀ t ∈ Ioo (-1) 1, HasDerivAt f (f' t) t)
    (e : ∀ t ∈ Ioo (-1) 1, |f' t - |t| * a| ≤ C) :
    |f 1 - a| ≤ 2*C := by
  let g t := f t - f (-t) - t^2 * a
  have cg : ContinuousOn g (Icc 0 1) :=
    ((c.mono (Icc_subset_Icc_left (by est))).sub
      (c.comp continuousOn_id.neg fun t h => by
        change -t ∈ Icc (-1) 1
        constructor <;> est [h.1, h.2])).sub
      ((continuousOn_id.pow 2).mul continuousOn_const)
  have i {t : ℝ} (h : t ∈ Ioo 0 1) : t ∈ Ioo (-1) 1 := ⟨by est [h.1], h.2⟩
  have j {t : ℝ} (h : t ∈ Ioo 0 1) : -t ∈ Ioo (-1) 1 :=
    ⟨by est [h.2], by est [h.1]⟩
  have d (t) (ht : t ∈ Ioo 0 1) :
      HasDerivAt g (f' t + f' (-t) - 2*t*a) t := by
    have s := hasDerivAt_id' t
    apply (((D _ (i ht)).sub ((D _ (j ht)).comp t s.neg)).sub
      ((s.pow 2).mul_const a)).congr_deriv
    simp
  obtain ⟨t, ht, k⟩ := exists_hasDerivAt_eq_slope _ _ zero_lt_one cg d
  simpa [g, init] using (show |(g 1 - g 0)/(1-0)| ≤ 2*C by
    rw [← k]
    est [e _ (i ht), e _ (j ht), ht.1])

private def adv (p : Point) (t) := (p.tour.last t).1
private def v (p : Point) (t) := p.lastV p.tour.vA (adv p t)
private def field (p : Point) (t) := p.lastW t (v p t) / p.distSq (t^2-1)
private def box : Tube := ⟨-1, 1, -2, 2, fun p t x => adv p t = x⟩

private lemma cont (p) : ContinuousOn (adv p) (Icc (-1) 1) := p.valid.last_cont.fst

private lemma init (p) : adv p (-1) = 0 := by rw [adv, p.valid.last_init]

private lemma deriv (p) (t) (ht : t ∈ Ioo (-1) 1) :
    HasDerivAt (adv p) (field p t) t :=
  fst_deriv (p.valid.last_deriv ht)

private lemma bound (p) (t) (ht : t ∈ Icc (-1) 1) : adv p t ∈ Icc (-2) 2 :=
  abs_le.mp (p.bounds.last ht)

private lemma away : Away (fun i : Stage box => 1-v i.p i.t ^ 2) := by
  refine ⟨1/2, by est, fun i => ?_⟩
  have b : |adv i.p i.t| ≤ 2 := i.p.bounds.last i.ht
  unfold v Param.lastV; est [i.p.vA_bound, i.p.β_range, b]

variable (h : Stable gap (fun p => p.tour.ξ .A))
include h

private lemma sqrt_close :
    Close (stageGap box) (fun i => i.p.δ)
      (fun i => √(1-v i.p i.t ^ 2)) (fun i => 2*i.p.q) := by
  have ad : Stable (stageGap box) (fun i => adv i.p i.t) :=
    state.congr fun i => i.good
  have vel : Close (stageGap box) (fun i => i.p.δ)
      (fun i => v i.p i.t) (fun i => i.p.b-i.p.a) :=
    ((vA_close h).stage.add (β_close.stage.mul ad.close)).replace fun _ => by simp
  refine Close.sqrt_to ?_ away ((Stable.const 2).mul Q_close.rhs.stage)
    (fun i => mul_nonneg (by est) i.p.q_pos.le)
  exact ((Close.const 1).sub (vel.pow 2)).replace fun i => by
    rw [mul_pow, i.p.q_sq]
    unfold Param.b; vector

private lemma field_est :
    Stable (stageGap box) (fun i => field i.p i.t) ∧
      ∃ M : ℝ, ∀ i : Stage box,
        |field i.p i.t - |i.t| * (2*i.p.q)| ≤ i.p.δ * M := by
  have t (i : Stage box) : |i.t| ≤ 3/2 :=
    (show |i.t| ≤ 1 from abs_le.mpr i.ht).trans (by est)
  have j := (J_stable time t).sqrt (J_away t)
  have k := (time (T := box) |>.pow 2).sub (.const 1)
  have d := dist_close k
  have a := (time.close.mul (sqrt_close h)).div d dist_away one_away
  have b := ((β_close.stage.mul k.close).mul j.close).div d dist_away one_away
  have eq (i : Stage box) : field i.p i.t = hypot
      (i.t * √(1 - v i.p i.t ^ 2) / i.p.distSq (i.t^2-1))
      (i.p.β * (i.t^2-1) * √(i.p.J i.t) / i.p.distSq (i.t^2-1)) := by
    rw [hypot, div_pow, div_pow, ← add_div, Real.sqrt_div' _ (sq_nonneg _),
      Real.sqrt_sq (i.p.dist_pos _).le, mul_pow, mul_pow,
      Real.sq_sqrt (away.pos i).le, Real.sq_sqrt ((J_away t).pos i).le]
    rfl
  obtain ⟨M, m⟩ := a.hypot_error b
  refine ⟨(a.lhs.hypot b.lhs).congr eq, M, fun i => ?_⟩
  specialize m i
  have base : hypot (i.t*(2*i.p.q)) 0 = |i.t| * (2*i.p.q) := by
    rw [hypot, zero_pow (by decide), add_zero, Real.sqrt_sq_eq_abs, abs_mul,
      abs_of_pos (mul_pos zero_lt_two i.p.q_pos)]
  rwa [← eq, div_one, div_one, zero_mul, zero_mul, base, abs_of_pos i.p.δ_pos] at m

private lemma increment :
    ∃ R : Point → ℝ, Bd R ∧ ∀ p, adv p 1 = 2*p.q + p.δ * R p := by
  obtain ⟨M, m⟩ := (field_est h).2
  refine ⟨fun p => (adv p 1 - 2*p.q)/p.δ, .mk (2*M) fun p => ?_, fun p => ?_⟩
  · rw [abs_div, abs_of_pos p.δ_pos, div_le_iff₀ p.δ_pos, mul_assoc, mul_comm M]
    refine integrate (cont p) (init p) (deriv p) ?_
    intro t ht
    have ht' := Ioo_subset_Icc_self ht
    exact m ⟨p, t, _, ht', bound p _ ht', rfl⟩
  · rw [mul_div_cancel₀ _ p.δ_pos.ne', add_sub_cancel]

lemma step : Step := by
  have ad : Stable gap (fun p => adv p 1) :=
    regular (show (-1:ℝ) ≤ 1 by est) bound (fun _ _ _ => rfl) cont deriv
      ((Stable.const 0).congr init) (field_est h).1
  have scale := (coarse speed_close).mul tan_close
  obtain ⟨r, a, e⟩ := scale.error
  obtain ⟨s, b, f⟩ := increment h
  refine ⟨_, _, scale.lhs.mul ad, (a.bd.mul ad.bd).add (Q_close.rhs.bd.mul b),
    fun p => ?_, fun p => ?_⟩
  · rw [secondA, firstA, p.unit_eq,
      show p.wed.first .A = p.tour.vA from p.tracks.vA.symm,
      show p.wed.second .A = p.tour.vAB from p.tracks.vAB.symm,
      Tour.vAB, Param.lastV, p.β_eq]
    change speedScale p * (p.tour.vA + p.δ * tanScale p * adv p 1) = _
    vector
  · rw [e, f, ← p.q_sq]; vector

end Last

namespace Far

inductive Side
| plus | minus

def sign : Side → ℝ
  | .plus => 1
  | .minus => -1

variable (S : Side) (p : Point)

/-- α^(1/12), Lipschitz. -/
def h := p.x * p.rho ^ (1/12 : ℝ)

lemma h_pos : 0 < h p := mul_pos p.x_pos (Real.rpow_pos_of_pos p.real.rho_pos _)

lemma h_pow : h p ^ 12 = p.α := by
  rw [h, mul_pow, p.x_pow, ← Real.rpow_mul_natCast p.real.rho_pos.le]
  norm_num
  rfl

lemma h_stable : Stable gap h :=
  x_stable.mul (ρ_close.lhs.rpow ρ_away _)

/-! ## Endpoint z

At entry or return z⁶/α has a smooth positive formula (`factor`).
-/

def factor : ℝ :=
  match S with
  | .plus => p.eE
  | .minus => 1/(1-p.uF)

def scale := factor S p ^ (1/6 : ℝ)
def endZ := h p ^ 2 * scale S p

lemma one_minus_away : Away (fun p : Point => 1-p.uF) :=
  one_away.mono fun p => by est [p.real.uF_neg]

lemma factor_stable : Stable gap (factor S) := by
  cases S
  · exact eE_stable
  · exact one.div (one.sub uF_close.lhs) one_minus_away

lemma factor_away : Away (factor S) := by
  cases S
  · exact eE_away
  · exact one_away.div (one.sub uF_close.lhs).bd one_minus_away.pos

lemma scale_away : Away (scale S) := (factor_away S).rpow (by est)
lemma scale_stable : Stable gap (scale S) := (factor_stable S).rpow (factor_away S) _

lemma end_pos : 0 < endZ S p :=
  mul_pos (pow_pos (h_pos p) _) ((scale_away S).pos p)

lemma end_pow : endZ S p ^ 6 = p.α * factor S p := by
  rw [endZ, mul_pow, ← pow_mul, show 2*6 = 12 from rfl, h_pow, scale,
    ← Real.rpow_mul_natCast ((factor_away S).pos p).le]
  norm_num

lemma end_plus : 1 - endZ .plus p ^ 6 = p.uE := by
  have eq : p.uE^2 = 1-p.α*p.tE := p.ready.uE_sq
  rw [end_pow, factor, Param.eE]
  vector [eq, add_pos one_pos p.ready.uE_pos]

lemma end_minus : 1 - endZ .minus p ^ 6 = -p.uF := by
  have eq : p.uF^2 = 1-p.α := p.real.uF_sq
  rw [end_pow, factor]
  vector [eq, one_minus_away.pos p]

lemma end_lt : endZ S p < 1 := by
  refine lt_of_not_ge fun ge => ?_
  have le := one_le_pow₀ (n := 6) ge
  cases S
  · est [le, end_plus p, p.ready.uE_pos]
  · est [le, end_minus p, p.real.uF_neg]

/-! ## Clock and signed coordinate -/

def outer := endZ S p - 1/scale S p
def inner := 1 - h p ^ 2
def len := inner p - outer S p
def start : ℝ :=
  match S with
  | .plus => outer S p
  | .minus => inner p

def τ (t : ℝ) := start S p + sign S * len S p * t
def r (t) := hypot (τ S p t) (2*h p)
def z (t) := (r S p t + τ S p t)/2
def w (t) := (r S p t - τ S p t)/2
def u (t) := sign S * (1-z S p t^6)

lemma len_pos : 0 < len S p := by
  have le : h p^2 < 1/scale S p :=
    (lt_div_iff₀ ((scale_away S).pos p)).mpr (end_lt S p)
  unfold len outer inner
  est [le, end_lt S p]

lemma rad_pos (t) : 0 < τ S p t ^ 2 + (2*h p)^2 := by est [h_pos p]

lemma r_pos (t) : 0 < r S p t := Real.sqrt_pos.mpr (rad_pos S p t)
lemma r_sq (t) : r S p t ^ 2 = τ S p t ^ 2 + (2*h p)^2 :=
  Real.sq_sqrt (rad_pos S p t).le

lemma z_pos (t) : 0 < z S p t := by
  unfold z; est [r_pos S p t, r_sq S p t, h_pos p]

lemma w_pos (t) : 0 < w S p t := by
  unfold w; est [r_pos S p t, r_sq S p t, h_pos p]

lemma zw (t) : z S p t * w S p t = h p ^ 2 := by
  unfold z w; vector [r_sq S p t]

lemma product (t) : z S p t ^ 6 * w S p t ^ 6 = p.α := by
  rw [← mul_pow, zw, ← pow_mul]; exact h_pow p

lemma dz (t) : HasDerivAt (z S p) (z S p t / r S p t * (sign S * len S p)) t := by
  have d : HasDerivAt (τ S p) ((sign S * len S p)*1) t :=
    ((hasDerivAt_id' t).const_mul _).const_add _
  apply (((((d.pow 2).add_const _).sqrt (rad_pos S p t).ne').add d).div_const 2).congr_deriv
  norm_num
  unfold z r hypot
  have h := r_pos S p t
  unfold r hypot at h
  vector [h]

lemma sign_sq : sign S ^ 2 = 1 := by cases S <;> norm_num [sign]

lemma du (t) : HasDerivAt (u S p) (-6*z S p t ^ 6 * len S p / r S p t) t := by
  apply ((((dz S p t).pow 6).const_sub 1).const_mul (sign S)).congr_deriv
  norm_num
  vector [sign_sq S]

lemma anti : StrictAnti (u S p) := by
  apply strictAnti_of_hasDerivAt_neg (du S p)
  intro t
  exact div_neg_of_neg_of_pos
    (mul_neg_of_neg_of_pos
      (mul_neg_of_neg_of_pos (by est) (pow_pos (z_pos S p t) _)) (len_pos S p))
    (r_pos S p t)

lemma z_eq {t a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (eq : a*b = h p ^ 2) (clock : τ S p t = a-b) : z S p t = a := by
  have sq : r S p t ^ 2 = (a+b)^2 := by rw [r_sq, clock]; vector [eq]
  have e := (sq_eq_sq₀ (r_pos S p t).le (add_pos ha hb).le).mp sq
  rw [z, e, clock]; vector

lemma z_outer {t} (clock : τ S p t = outer S p) : z S p t = endZ S p := by
  refine z_eq S p (end_pos S p) (one_div_pos.mpr ((scale_away S).pos p)) ?_ clock
  unfold endZ; vector [(scale_away S).pos p]

lemma u_inner {t} (clock : τ S p t = inner p) : u S p t = 0 := by
  rw [u, z_eq S p one_pos (pow_pos (h_pos p) 2) (one_mul _) clock, one_pow, sub_self, mul_zero]

lemma plus_zero : u .plus p 0 = p.uE := by
  rw [u, z_outer, end_plus, sign, one_mul]
  simp [τ, start]

lemma plus_one : u .plus p 1 = 0 :=
  u_inner _ _ (by simp [τ, start, sign, len])

lemma minus_zero : u .minus p 0 = 0 :=
  u_inner _ _ (by simp [τ, start])

lemma minus_one : u .minus p 1 = p.uF := by
  rw [u, z_outer, end_minus, sign, neg_one_mul, neg_neg]
  simp [τ, start, sign, len]

lemma end_range : p.uF ≤ u S p 1 ∧ u S p 0 ≤ p.uE := by
  cases S
  · rw [plus_one, plus_zero]; exact ⟨p.real.uF_neg.le, le_rfl⟩
  · rw [minus_one, minus_zero]; exact ⟨le_rfl, p.ready.uE_pos.le⟩

variable {t : ℝ}

lemma range (ht : t ∈ Icc 0 1) : u S p t ∈ Icc p.uF p.uE :=
  ⟨(end_range S p).1.trans ((anti S p).antitone ht.2),
    ((anti S p).antitone ht.1).trans (end_range S p).2⟩

lemma range' (ht : t ∈ Ioo 0 1) : u S p t ∈ Ioo p.uF p.uE :=
  ⟨(end_range S p).1.trans_lt (anti S p ht.2),
    (anti S p ht.1).trans_le (end_range S p).2⟩

lemma z_bound (ht : t ∈ Icc 0 1) : z S p t ^ 6 ≤ 1 := by
  cases S
  · have h := (anti .plus p).antitone ht.2
    rw [plus_one, u, sign] at h; est [h]
  · have h := (anti .minus p).antitone ht.1
    rw [minus_zero, u, sign] at h; est [h]

/-! ## Matching the tour -/

def k (t) := 1 - u S p t ^ 3
def y (t) := cbrt (p.α / k S p t)

lemma k_pos (ht : t ∈ Icc 0 1) : 0 < k S p t := by
  have less := (range S p ht).2.trans_lt (p.real.uE_lt p.ready)
  unfold k
  exact sub_pos.mpr ((cube_strictMono less).trans_eq (one_pow _))

lemma y_eq {v} (hv : v ∈ Icc p.yF p.yE)
    (eq : u S p t = p.u v) : y S p t = v := by
  rw [y, k, eq, p.real.u_cube p.ready hv, sub_sub_cancel, div_div_cancel₀ p.real.α_pos.ne',
    cbrt_cube]

lemma y_start : y .plus p 0 = p.yE :=
  y_eq _ _ ⟨p.ready.2.le, le_rfl⟩ (by rw [plus_zero, p.real.u_yE p.ready])

lemma y_middle : y .minus p 0 = y .plus p 1 := by unfold y k; rw [minus_zero, plus_one]

lemma y_end : y .minus p 1 = p.yF :=
  y_eq _ _ ⟨le_rfl, p.ready.2.le⟩ (by rw [minus_one, p.real.u_yF p.ready])

lemma matches_y (ht : t ∈ Icc 0 1) :
    y S p t ∈ Icc p.yF p.yE ∧ p.u (y S p t) = u S p t := by
  have mem : u S p t ∈ Icc (p.u p.yF) (p.u p.yE) := by
    rw [p.real.u_yF p.ready, p.real.u_yE p.ready]
    exact range S p ht
  obtain ⟨v, hv, e⟩ := intermediate_value_Icc p.ready.2.le (p.real.continuous_u p.ready) mem
  rw [y_eq S p hv e.symm]
  exact ⟨hv, e⟩

lemma y_interior (ht : t ∈ Ioo 0 1) : y S p t ∈ Ioo p.yF p.yE := by
  have mem : u S p t ∈ Ioo (p.u p.yF) (p.u p.yE) := by
    rw [p.real.u_yF p.ready, p.real.u_yE p.ready]
    exact range' S p ht
  obtain ⟨v, hv, e⟩ := intermediate_value_Ioo p.ready.2.le (p.real.continuous_u p.ready) mem
  rw [y_eq S p (Ioo_subset_Icc_self hv) e.symm]
  exact hv

lemma ratio (ht : t ∈ Icc 0 1) :
    p.ratio (y S p t) = w S p t ^ 6 / (2-z S p t ^ 6) := by
  obtain ⟨mem, eq⟩ := matches_y S p ht
  rw [p.real.ratio_eq p.ready mem, eq, u, mul_pow, sign_sq, one_mul,
      show 1-(1-z S p t^6)^2 = z S p t^6*(2-z S p t^6) by vector,
      ← product S p t, mul_div_mul_left _ _ (pow_pos (z_pos S p t) 6).ne']

/-! ## Speed -/

def B (t) := cbrt (z S p t ^ 6 / k S p t)

lemma y_formula (t) : y S p t = w S p t ^ 2 * B S p t :=
  cube_strictMono.injective (by
    rw [y, cube_cbrt, mul_pow, B, cube_cbrt, ← pow_mul, ← mul_div_assoc,
      mul_comm _ (z S p t ^ 6), show 2*3=6 from rfl, product])

def speed (t) := -6 * u S p t ^ 2 * B S p t ^ 4 * len S p * (w S p t ^ 2/r S p t)

lemma cbrt_deriv {x : ℝ} (hx : 0 < x) :
    HasDerivAt cbrt (3 * cbrt x ^ 2)⁻¹ x := by
  have d := (hasDerivAt_id' (cbrt x)).pow 3
  norm_num at d
  exact d.of_local_left_inverse continuous_cbrt.continuousAt
    (mul_pos (by est) (pow_pos (cbrt_pos hx) 2)).ne' (.of_forall cube_cbrt)

lemma param_deriv (α) (ha : 0 < α) {u : ℝ → ℝ} {v} (d : HasDerivAt u v t)
    (hk : 0 < 1-u t^3) :
    HasDerivAt (fun x => cbrt (α/(1-u x^3)))
      (cbrt (α/(1-u t^3)) * u t ^ 2 * v / (1-u t^3)) t := by
  have j := (hasDerivAt_const t α).div ((d.pow 3).const_sub 1) hk.ne'
  apply ((cbrt_deriv (div_pos ha hk)).comp t j).congr_deriv
  norm_num
  vector [hk, cube_cbrt (α/(1-u t^3)), cbrt_pos (div_pos ha hk)]

lemma dy (ht : t ∈ Icc 0 1) : HasDerivAt (y S p) (speed S p t) t := by
  apply (param_deriv _ p.real.α_pos (du S p t) (k_pos S p ht)).congr_deriv
  change y S p t * _ * _ / k S p t = _
  rw [y_formula, speed, show B S p t ^ 4 = B S p t * (z S p t ^ 6/k S p t) by
    rw [B, pow_succ', cube_cbrt]]
  vector

/-! ## Lipschitz estimates in this parametrization -/

def trajectory (D : Wall) (p : Point) (t) := (p.tour.far D (y S p t)).1

def box (D : Wall) : Tube :=
  ⟨0, 1, -(5/2), 5/2, fun p t x => trajectory S D p t = x⟩

lemma outer_stable : Stable gap (outer S) :=
  ((h_stable.pow 2).mul (scale_stable S)).sub
    (one.div (scale_stable S) (scale_away S))

lemma inner_stable : Stable gap inner := one.sub (h_stable.pow 2)
lemma len_stable : Stable gap (len S) := inner_stable.sub (outer_stable S)

lemma start_stable : Stable gap (start S) := by
  cases S
  · exact outer_stable .plus
  · exact inner_stable

-- Gap includes state difference; its presence here is only for
-- convenience when going on to evaluate the field.
abbrev Regular (D : Wall) (f : Point → ℝ → ℝ) :=
  Stable (stageGap (box S D)) (fun i => f i.p i.t)

variable (D : Wall)

lemma clock_stable : Regular S D (τ S) :=
  (start_stable S).stage.add (((Stable.const _).mul (len_stable S).stage).mul time)

lemma r_stable : Regular S D (r S) :=
  (clock_stable S D).hypot ((Stable.const 2).mul h_stable.stage)

lemma z_stable : Regular S D (z S) :=
  ((r_stable S D).add (clock_stable S D)).div_const 2

lemma w_stable : Regular S D (w S) :=
  ((r_stable S D).sub (clock_stable S D)).div_const 2

lemma u_stable : Regular S D (u S) :=
  (Stable.const _).mul (one.stage.sub ((z_stable S D).pow 6))

lemma B_plus (t) : B .plus p t = cbrt (1 / (1 + u .plus p t + u .plus p t ^ 2)) := by
  rw [B, k, show 1-u .plus p t^3 = z .plus p t^6*(1+u .plus p t+u .plus p t^2) by
    rw [u, sign]; vector,
    ← div_div, div_self (pow_pos (z_pos .plus p t) 6).ne']

lemma B_minus (t) : B .minus p t = z .minus p t ^ 2 * cbrt (1/k .minus p t) :=
  cube_strictMono.injective (by
    rw [B, cube_cbrt, mul_pow, cube_cbrt, ← pow_mul, ← mul_div_assoc, mul_one])

lemma k_minus (ht : t ∈ Icc 0 1) : 1 ≤ k .minus p t := by
  have le := (anti .minus p).antitone ht.1
  rw [minus_zero] at le
  unfold k; est [le]

lemma cbrt_inv_stable {α : Type} {d : α → α → ℝ} {f}
    (s : Stable d f) (a : Away f) : Stable d (fun i => cbrt (1/f i)) :=
  ((Stable.const 1).div s a).cube_root (one_away.div s.bd a.pos)

lemma B_stable : Regular S D (B S) := by
  cases S
  · have v := u_stable .plus D
    exact (cbrt_inv_stable ((one.stage.add v).add (v.pow 2))
      ⟨3/4, by est, fun i => by est [sq_nonneg (u .plus i.p i.t+1/2)]⟩).congr
      fun i => B_plus i.p i.t
  · have g : Regular .minus D (k .minus) := one.stage.sub ((u_stable .minus D).pow 3)
    exact (((z_stable .minus D).pow 2).mul (cbrt_inv_stable g
      ⟨1, one_pos, fun i => k_minus i.p i.ht⟩)).congr fun i => B_minus i.p i.t

lemma y_stable : Regular S D (y S) :=
  (((w_stable S D).pow 2).mul (B_stable S D)).congr fun _ => y_formula ..

lemma weight_stable : Regular S D (fun p t => w S p t ^ 2 / r S p t) := by
  have small (p) (t) : |w S p t / r S p t| ≤ 1 := by
    have e : z S p t + w S p t = r S p t := by unfold z w; vector
    est [e, z_pos S p t, w_pos S p t]
  have b : Bd (fun i : Stage (box S D) => w S i.p i.t / r S i.p i.t) :=
    .mk 1 fun _ => small ..
  exact ((w_stable S D).ratio_mul (w_stable S D) (r_stable S D)
    (fun _ => (r_pos ..).ne') b b).congr fun _ => by vector

lemma speed_stable : Regular S D (speed S) :=
  ((((Stable.const (-6)).mul ((u_stable S D).pow 2)).mul ((B_stable S D).pow 4)).mul
    (len_stable S).stage).mul (weight_stable S D)

lemma ratio_stable : Regular S D (fun p t => p.ratio (y S p t)) :=
  (((w_stable S D).pow 6).div ((Stable.const 2).sub ((z_stable S D).pow 6))
    ⟨1, one_pos, fun i => by est [z_bound S i.p i.ht]⟩).congr fun i => ratio S i.p i.ht

/-! ## The field on the graph -/

lemma state_stable : Regular S D (trajectory S D) :=
  state.congr fun i => i.good

lemma u_coord : Regular S D (fun p t => p.u (y S p t)) :=
  (u_stable S D).congr fun i => (matches_y S i.p i.ht).2

lemma d0_stable :
    Regular S D (fun p t => p.d0 (y S p t) (trajectory S D p t)) := by
  have u := u_coord S D
  have m := one.stage.sub (B_close.lhs.stage.mul (one.stage.sub u))
  have j := ((y_stable S D).pow 2).mul (state_stable S D)
  exact one.stage.add (((((y_stable S D).pow 3).mul m).mul (u.pow 2)).mul j)

lemma F_stable :
    Regular S D (fun p t => p.F (y S p t) (trajectory S D p t)) := by
  have s := (u_coord S D).pow 2
  have l := one.stage.sub s
  have j := (one.stage.add σ_close.lhs.stage).add (b_stable.stage.mul l)
  have k := one.stage.add (σ_close.lhs.stage.mul s)
  have press := (H_stable.stage.mul (ratio_stable S D)).add
    (((α_close.lhs.mul C_stable).stage.mul j).div k
      (.one_add fun i => mul_nonneg i.p.real.σ_pos.le (sq_nonneg _)))
  have n := one.stage.sub (A_close.lhs.stage.mul l)
  exact press.sub (n.mul ((((y_stable S D).pow 2).mul (state_stable S D)).pow 2))

lemma d_away : Away (fun i : Stage (box S D) =>
    i.p.d (y S i.p i.t) (trajectory S D i.p i.t)) :=
  ⟨2/3, by est, fun i => (i.p.bounds.far D (matches_y S i.p i.ht).1).2.2.1⟩

lemma away_arg {α : Type} {f : α → ℝ} (a : Away (fun i => √(f i))) : Away f :=
  let ⟨c, h, k⟩ := a
  ⟨c^2, pow_pos h _, fun i => by est [h, k i]⟩

lemma d_stable :
    Regular S D (fun p t => p.d (y S p t) (trajectory S D p t)) := by
  have s := (u_coord S D).pow 2
  have l := one.stage.sub (B_close.lhs.stage.mul (one.stage.sub (s.pow 2)))
  have r := ((s.mul l).mul (((y_stable S D).pow 3).pow 2)).mul (F_stable S D)
  exact (((d0_stable S D).pow 2).add r).sqrt (away_arg (d_away S D))

lemma G_stable :
    Regular S D (fun p t => p.G (y S p t) (trajectory S D p t)) := by
  apply (F_stable S D).div ((d0_stable S D).add (d_stable S D))
  refine (d_away S D).mono fun i => le_add_of_nonneg_left ?_
  have hy := (matches_y S i.p i.ht).1
  exact i.p.d0_nonneg hy ((i.p.bounds.far D hy).1.trans (by est))

lemma endpoint (init : Stable gap (fun p => trajectory S D p 0)) :
    Stable gap (fun p => trajectory S D p 1) := by
  refine regular (T := box S D) (u := trajectory S D)
    (F := fun p t => -p.G (y S p t) (trajectory S D p t) * speed S p t)
    zero_le_one ?_ (fun _ _ _ => rfl) ?_ ?_ init
    ((G_stable S D).neg.mul (speed_stable S D))
  · intro p t ht
    exact abs_le.mp (p.bounds.far D (matches_y S p ht).1).1
  · intro p
    have c : ContinuousOn (y S p) (Icc 0 1) :=
      fun _ ht => (dy S p ht).continuousAt.continuousWithinAt
    exact (p.valid.far_cont D).fst.comp c fun _ ht => (matches_y S p ht).1
  · intro p t ht
    have hy := y_interior S p ht
    have safe := (p.bounds.far D (Ioo_subset_Icc_self hy)).2.1
    exact (fst_deriv (p.valid.far_deriv D hy safe)).comp t
      (dy S p (Ioo_subset_Icc_self ht))

lemma residual : Stable gap (fun p => p.tour.ξ D) := by
  have a := endpoint .plus D ((Early.entry D).congr fun p => by rw [trajectory, y_start])
  have b := endpoint .minus D (a.congr fun p => by unfold trajectory; rw [y_middle])
  exact b.congr fun p => by rw [trajectory, y_end]; rfl

end Far

theorem expansion : Expansion :=
  cancellation (Point.farOut Far.residual) (Last.step (Far.residual .A))

end OAI.MathematicalPhysics.NewtonianGravity.Two.Euler.Delay.Locus

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Euler.Delay

public theorem locus_result (p : PassageSpec) (g : GateSpec) (v : VFiniteSpec)
    (s : SmallSpec) : LocusSpec :=
  Locus.ofExpansion Locus.expansion s p v g

end OAI.MathematicalPhysics.NewtonianGravity.Two.Euler.Delay
