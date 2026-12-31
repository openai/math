module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Price.EmberTheory.Ember
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Dub.SpinAPI
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Dub.SweepAPI
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Dub.Harvest
import OAI.NumberTheory.Langlands.StepInduction
import OAI.NumberTheory.Langlands.Profile.Translate

/-!
# Gain curves, saturation and zero-arbitrage
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse

namespace Dub
open ArithmeticIntersections Arith Real Filter Topology
open scoped Ac

variable {B : Base} {E : GField}

namespace Floors
open Set Multiplicative _root_.MeasureTheory

variable {n S : ℝ} {R : ℝ → ℝ} {g : Profile E.G → Profile E.G → ℝ → Prop}
  (P : Floors E n S R g)

structure Ride (_P : Floors E n S R g) (h : Profile E.G) (T : ℝ) : Prop where
  step : h.Step
  drive (b : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∃ d > 0, ∀ δ : NNReal, 0 < (δ : ℝ) → (δ : ℝ) < d →
      ∀ {f}, fee f ≤ b * (δ : ℝ)^2 → Cap n S f → Cap n S (f + δ • h) →
        g f (f + δ • h) (δ * (T - ε))

variable {P} {h h' : Profile E.G} {T T' : ℝ}

lemma Ride.mono (o : P.Ride h T) (le : T' ≤ T) : P.Ride h T' := by
  refine ⟨o.step, fun b ε he => ?_⟩
  obtain ⟨d,hd,s⟩ := o.drive b he
  refine ⟨d,hd,fun δ dp ds f k a j => P.mono (s δ dp ds k a j) ?_⟩
  gcongr

lemma cap_down (j : Cap n S h') (le : h ≤ h') (step : h.Step) : Cap n S h :=
  ⟨step,(Profile.mass_le_mass le).trans j.mass,(Profile.moment_le_moment le).trans j.moment⟩

lemma Ride.add (o : P.Ride h T) (p : P.Ride h' T') : P.Ride (h+h') (T+T') := by
  refine ⟨o.step.add p.step, fun b ε he => ?_⟩
  obtain ⟨d,hd,s⟩ := o.drive b (half_pos he)
  obtain ⟨d',hd',t⟩ := p.drive (2*(b+fee h)) (half_pos he)
  refine ⟨min d d',lt_min hd hd',fun δ dp ds f k a j => ?_⟩
  rw [smul_add, ← add_assoc] at j ⊢
  have c : Cap n S (f+δ • h) :=
    cap_down j (le_self_add) (a.step.add (o.step.smul δ))
  have k' := P.fees.add a.step (o.step.smul δ)
  rw [P.fees.smul δ o.step] at k'
  apply P.mono (P.trans (s δ dp (lt_min_iff.mp ds).1 k a c)
    (t δ dp (lt_min_iff.mp ds).2 (by linarith only [k,k']) c j))
  exact le_of_eq (by ring)

lemma tiny (b : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∃ d > 0, ∀ x : ℝ, 0 < x → x < d → b*x^2 ≤ x*ε := by
  refine ⟨ε/(|b|+1),by positivity,fun x xp xs => ?_⟩
  have h : x*b ≤ ε :=
    (mul_le_mul_of_nonneg_left (by linarith [le_abs_self b]) xp.le).trans
      (((lt_div_iff₀ (by positivity)).mp xs).le)
  nlinarith

lemma ride_zero (P : Floors E n S R g) : P.Ride 0 0 := by
  refine ⟨.zero, fun b ε he => ?_⟩
  obtain ⟨d,hd,s⟩ := tiny b he
  refine ⟨d,hd,fun δ dp ds f k a j => ?_⟩
  rw [smul_zero, add_zero]
  apply P.mono (P.skip a a le_rfl)
  linarith [s δ dp ds]

lemma ride_bars (P : Floors E n S R g) :
    ∃ d > 0, ∀ (b : Bar), b.len < d → ∀ (j : E.G) (x : ℝ),
      P.Ride (b.tile (log S+x) j) (b.mass E * bid n S R j x) := by
  obtain ⟨d,hd,l⟩ := P.tile
  refine ⟨d,hd,fun b s j x => ⟨b.step .., fun B ε he => ?_⟩⟩
  obtain ⟨A,hA,t⟩ := l b.len b.span s j x
  obtain ⟨r,hr,u⟩ := tiny (3*B) he
  refine ⟨min (A / b.age) r, lt_min (div_pos hA b.thick) hr,fun δ dp ds f k a c => ?_⟩
  let z : Bar := ⟨b.len, δ*b.age, b.span, mul_pos dp b.thick⟩
  have fml : δ • b.tile (log S+x) j = z.tile (log S+x) j := by
    ext w
    rw [Profile.smul_apply]
    by_cases co : w ∈ TimeGroup.rect (log S+x) (log S+x+b.len) {j}
    · rw [b.inside _ _ co, z.inside _ _ co]
    rw [not_ne_iff.mp (mt (b.locate _ _) co),
        not_ne_iff.mp (mt (z.locate _ _) co), mul_zero]
  rw [fml] at c ⊢
  apply P.mono (t z rfl ((lt_div_iff₀ b.thick).mp (lt_min_iff.mp ds).1) a c)
  have : z.mass E = δ * b.mass E := by dsimp [Bar.mass,z]; ring
  rw [this]
  linarith only [u δ dp (lt_min_iff.mp ds).2,k]

lemma Ride.close (o : P.Ride h T)
    (fill : ∀ η > 0, ∃ p ≥ h, p.Step ∧ p.mass = 1 ∧
      (n-1)*p.moment ≤ n*S ∧ fee p ≤ η) :
    T ≤ ceiling n S := by
  have sp := P.pos
  have np : 0 < n-1 := by linarith [P.big]
  refine le_of_forall_pos_le_add fun ε he => ?_
  obtain ⟨d,hd,r⟩ := o.drive 1 (half_pos he)
  obtain ⟨d',hd',r'⟩ := tiny (2 * (1 + fee h)) (half_pos he)
  obtain ⟨k,hk⟩ := exists_nat_gt ((n-1)/(min d d'))
  have kp : 0 < (k:ℝ) := lt_trans (by positivity) hk
  let δ : NNReal := ⟨(n-1)/k,by positivity⟩
  have dp : 0 < (δ : ℝ) := div_pos np kp
  have ds : (δ : ℝ) < min d d' := by
    exact (div_lt_iff₀ kp).mpr (by linarith [(div_lt_iff₀ (lt_min hd hd')).mp hk])
  obtain ⟨p,ph,p0,p1,p2,p3⟩ := fill ((min S ((δ:ℝ)^2))/(n-1)^2) (by positivity)
  let f (j : ℕ) : Profile E.G := (j * δ : NNReal) • p
  have kd : k * (δ:ℝ) = n-1 := by change (k:ℝ) * ((n-1)/k) = _; field_simp
  have jd (j) (le : j ≤ k) : (j : ℝ) * δ ≤ n-1 := by
    rw [← kd]
    gcongr
  have mv (j) : (f j).mass = (j : ℝ) * δ := by simp [f,p1]
  have small (j) (le : j ≤ k) : fee (f j) ≤ min S ((δ:ℝ)^2) := by
    rw [P.fees.smul _ p0, NNReal.coe_mul, NNReal.coe_natCast]
    refine le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (jd _ le) 2)
      (fee_nn _)) ?_
    rwa [mul_comm, ← le_div_iff₀ (by positivity)]
  have cap (j) (le : j ≤ k) : Cap n S (f j) := by
    refine ⟨p0.smul _, (mv j).trans_le (jd _ le), ?_⟩
    rw [Profile.moment_smul, NNReal.coe_mul, NNReal.coe_natCast]
    exact (mul_le_mul_of_nonneg_right (jd _ le) p.moment_nonneg).trans p2
  have grow (j) (le : j ≤ k) : g 0 (f j) (j * (δ:ℝ) * (T - ε)) := by
    induction j with
    | zero => simpa [f] using P.refl
    | succ j ih =>
      have kj : j ≤ k := by omega
      have add : f j + δ • h ≤ f (j+1) := by
        dsimp only [f]
        rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_smul]
        apply add_le_add le_rfl
        intro z
        simp only [Profile.smul_apply]
        exact mul_le_mul_of_nonneg_left (ph z) dp.le
      have ha := cap_down (cap _ le) add ((cap _ kj).step.add (o.step.smul δ))
      have fi := (le_min_iff.mp (small _ kj)).2
      have rr := r δ dp (lt_min_iff.mp ds).1 (by rwa [one_mul]) (cap _ kj) ha
      apply P.mono (P.trans (P.trans (ih kj) rr) (P.skip ha (cap _ le) add))
      have hfee := P.fees.add (cap _ kj).step (o.step.smul δ)
      rw [P.fees.smul δ o.step] at hfee
      push_cast
      linarith only [fi,hfee,r' δ dp (lt_min_iff.mp ds).2]
  have hfin := P.reach (cap k le_rfl) ((mv k).trans kd)
    ((le_min_iff.mp (small k le_rfl)).1) (grow k le_rfl)
  rw [kd] at hfin
  linarith only [(mul_le_mul_iff_right₀ np).mp hfin]

def coord (S x : ℝ) (j : E.G) : TimeGroup E.G := (ofAdd (log S + x),j)

lemma Ride.close_wick (o : P.Ride h T) (W : Wick E)
    (c : Set ℝ) (hc : IsCompact c) {d : ℝ} (hd : 0 < d)
    (under : ∀ x j, h (coord S x j) ≠ 0 →
      x ∈ c ∧ h (coord S x j) ≤ W.base x - d) :
    T ≤ ceiling n S := by
  have sp := P.pos
  have np : 0 < n-1 := by linarith [P.big]
  refine o.close (fun η he => ?_)
  let ε := min (min d (1/(n-1))) (η/S)
  obtain ⟨f,step,m,mom,fe,up⟩ := W.approx c hc ε (by unfold ε; positivity)
  let a : TimeGroup E.G := (ofAdd (log S),1)
  have aa : exp a.1.toAdd = S := exp_log sp
  refine ⟨f.left a, ?_, step.left a, (Profile.mass_left ..).trans m, ?_, ?_⟩
  · intro z
    obtain ⟨x,j,rfl⟩ : ∃ x j, z = coord S x j :=
      ⟨z.1.toAdd - log S, z.2, by simp [coord]⟩
    by_cases eq : h (coord S x j) = 0
    · rw [eq]; apply Profile.nonneg
    obtain ⟨xc,v⟩ := under x j eq
    have : a⁻¹ * coord S x j = (ofAdd x,j) := by simp [coord,a]
    rw [Profile.left_apply, this]
    have : ε ≤ d := min_le_of_left_le (min_le_left ..)
    linarith only [this,up x xc j,v]
  · rw [Profile.moment_left, aa, mul_comm S, ← mul_assoc]
    gcongr
    have : ε ≤ 1/(n-1) := min_le_of_left_le (min_le_right ..)
    linarith only [(le_div_iff₀ np).mp this,mul_le_mul_of_nonneg_left mom np.le]
  · rw [W.shift, aa, mul_comm]
    exact (le_div_iff₀ sp).mp (fe.trans (min_le_right ..))

end Floors

end Dub
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse

/-!
## Sweep over intervals
-/

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse

namespace Dub
open ArithmeticIntersections Arith Real Filter Topology
open scoped Ac

variable {B : Base} {E : GField}

namespace Floors
open Set Multiplicative _root_.MeasureTheory

variable {n S : ℝ} {R : ℝ → ℝ} {g : Profile E.G → Profile E.G → ℝ → Prop}
  (P : Floors E n S R g)

def pool (_P : Floors E n S R g) (x : ℝ) :=
  (2*n-256)*S + ((n/2-256)*S)*exp x + R x / voices E

lemma local_ride :
    ∃ d > 0, ∀ b : Bar, b.len < d → ∀ x : ℝ, ∃ h,
      P.Ride h (b.len * (b.age * P.pool x)) ∧
      ∀ y j, h (coord S y j) ≠ 0 →
        y ∈ Ioc x (x+b.len) ∧ h (coord S y j) = b.age := by
  classical
  obtain ⟨d,hd,r⟩ := P.ride_bars
  refine ⟨d,hd,fun b s x => ?_⟩
  let f (j : E.G) := b.tile (log S+x) j
  have rides (u : Finset E.G) :
      P.Ride (∑ j ∈ u, f j) (∑ j ∈ u, b.mass E * bid n S R j x) := by
    induction u using Finset.induction_on with
    | empty => simpa using P.ride_zero
    | insert k t notin ih =>
      rw [Finset.sum_insert notin,Finset.sum_insert notin]
      exact (r b s k x).add ih
  refine ⟨∑ j, f j,(rides _).mono (le_of_eq ?_), ?_⟩
  · rw [← Finset.mul_sum]
    simp [bid, Finset.sum_add_distrib, exp_add, exp_log P.pos, pool, Bar.mass]
    rw [← voices]
    have := voices_pos (E := E)
    field_simp
  · intro y j
    rw [Profile.sum_apply, Finset.sum_eq_single j]
    · intro nz
      have h := b.locate _ _ nz
      refine ⟨?_,b.inside _ _ h⟩
      simpa [TimeGroup.rect,coord,add_assoc] using h
    · intro k _ ne
      by_contra nz
      have h := b.locate _ _ nz
      simp [TimeGroup.rect,coord,Ne.symm ne] at h
    · simp

lemma pool_cont : Continuous P.pool := by
  have := P.cont
  unfold pool
  fun_prop

lemma wick_lower (W : Wick E) (a b : ℝ) (ab : a < b) :
    ∃ δ > 0, ∀ x ∈ Icc a b, δ ≤ W.base x := by
  obtain ⟨x,_,m⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr ab.le) W.cont.continuousOn
  exact ⟨_,W.pos x,fun _ hx => m hx⟩

lemma conservative (W : Wick E) (a b : ℝ) (ab : a < b)
    (ε : ℝ) (he : 0 < ε) (small : ∀ x ∈ Icc a b, ε < W.base x) :
    ∫ x in a..b, ((W.base x - ε)*P.pool x - ε) ≤ ceiling n S := by
  let v (x : ℝ) := (W.base x - ε)*P.pool x - ε
  have c : Continuous v :=
    ((W.cont.sub continuous_const).mul P.pool_cont).sub continuous_const
  have compact : IsCompact (Icc a b) := isCompact_Icc
  obtain ⟨d,hd,r⟩ := P.local_ride
  obtain ⟨D,hD,sv⟩ := Metric.uniformContinuousOn_iff.mp
    (compact.uniformContinuousOn_of_continuous c.continuousOn) ε he
  obtain ⟨d',hd',sw⟩ := Metric.uniformContinuousOn_iff.mp
    (compact.uniformContinuousOn_of_continuous W.cont.continuousOn) _ (half_pos he)
  let J (x y : ℝ) := a ≤ x → y ≤ b → ∃ h, P.Ride h (∫ z in x..y, v z) ∧
    ∀ z j, h (coord S z j) ≠ 0 → z ∈ Ioc x y ∧ h (coord S z j) ≤ W.base z - ε/2
  suffices want : J a b by
    obtain ⟨h,o,l⟩ := want le_rfl le_rfl
    exact o.close_wick W _ compact (half_pos he) fun z j nz =>
      ⟨Ioc_subset_Icc_self (l z j nz).1,(l z j nz).2⟩
  refine concat_short (P := J) finite_empty (lt_min hd (lt_min hD hd')) ?_ ?_ a b ab
  · intro x y z xy yz l r ax zb
    obtain ⟨f,o,s⟩ := l ax (yz.le.trans zb)
    obtain ⟨h,p,t⟩ := r (ax.trans xy.le) zb
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (c.intervalIntegrable x y) (c.intervalIntegrable y z)]
    refine ⟨f+h,o.add p,fun u j => ?_⟩
    rw [Profile.add_apply]
    by_cases le : u ≤ y
    · have : h (coord S u j) = 0 := by
        by_contra nz; exact (t u j nz).1.1.not_ge le
      rw [this, add_zero]
      exact fun nz => ⟨⟨(s u j nz).1.1,le.trans yz.le⟩,(s u j nz).2⟩
    · have : f (coord S u j) = 0 := by
        by_contra nz; exact le (s u j nz).1.2
      rw [this, zero_add]
      exact fun nz => ⟨⟨xy.trans (not_le.mp le),(t u j nz).1.2⟩,(t u j nz).2⟩
  · intro x y xy sh _ ax yb
    simp only [lt_min_iff] at sh
    have mem : x ∈ Icc a b := ⟨ax,xy.le.trans yb⟩
    let w : Bar := ⟨y-x, W.base x-ε, sub_pos.mpr xy, sub_pos.mpr (small x mem)⟩
    obtain ⟨h,o,l⟩ := r w sh.1 x
    have near {z} (hz : z ∈ Icc x y) : z ∈ Icc a b ∧ dist z x ≤ y-x := by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hz.1)]
      exact ⟨⟨ax.trans hz.1,hz.2.trans yb⟩,sub_le_sub_right hz.2 x⟩
    refine ⟨h,o.mono ?_,fun z j nz => ?_⟩
    · have hh : w.len * (w.age * P.pool x) = ∫ _ in x..y, w.age * P.pool x := by
        rw [intervalIntegral.integral_const]
        rfl
      rw [hh]
      apply intervalIntegral.integral_mono_on xy.le (c.intervalIntegrable ..)
        intervalIntegrable_const
      intro z hz
      have hv := sv z (near hz).1 x mem (lt_of_le_of_lt (near hz).2 sh.2.1)
      rw [Real.dist_eq,abs_lt] at hv
      change v z ≤ (W.base x - ε) * P.pool x
      unfold v at hv ⊢
      linarith only [hv]
    · obtain ⟨hz,eq⟩ := l z j nz
      rw [show x + w.len = y by dsimp [w]; ring] at hz
      obtain ⟨hz',p⟩ := near (Ioc_subset_Icc_self hz)
      rw [eq]
      have hw := sw z hz' x mem (p.trans_lt sh.2.2)
      rw [Real.dist_eq,abs_lt] at hw
      refine ⟨hz,?_⟩
      dsimp [w]
      linarith only [hw]

lemma interval (W : Wick E) (a b : ℝ) (ab : a < b) :
    ∫ x in a..b, W.base x * P.pool x ≤ ceiling n S := by
  have c : Continuous (fun ε => ∫ x in a..b, ((W.base x - ε)*P.pool x - ε)) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      ((((W.cont.comp continuous_snd).sub continuous_fst).mul
      (P.pool_cont.comp continuous_snd)).sub continuous_fst) a b
  obtain ⟨d,hd,lo⟩ := wick_lower W a b ab
  have t := c.continuousWithinAt (x := 0) (s := Ioi 0)
  unfold ContinuousWithinAt at t
  simp only [sub_zero] at t
  apply le_of_tendsto t
  filter_upwards [Ioo_mem_nhdsGT hd] with ε he
  exact P.conservative W a b ab ε he.1 fun x hx => he.2.trans_le (lo x hx)

include P in
lemma margin (W : Wick E) :
    ∫ x in (0:ℝ)..1, W.base x * (R x / voices E) ≤ 4608 * S := by
  let A := (2*n-256)*S
  let D := (n/2-256)*S
  let b x := A * W.base x + D * (exp x * W.base x)
  let m x := W.base x * (R x / voices E)
  have mc : Continuous m := W.cont.mul (P.cont.div_const _)
  have ib : Integrable W.base := by
    by_contra h; exact one_ne_zero (W.mass.symm.trans (integral_undef h))
  have im : Integrable (fun x => exp x * W.base x) := by
    by_contra h; exact one_ne_zero (W.moment.symm.trans (integral_undef h))
  have rb : Integrable b := (ib.const_mul _).add (im.const_mul _)
  suffices (∫ x, b x) + (∫ x in (0:ℝ)..1, m x) ≤ ceiling n S by
    unfold b ceiling at this
    rw [integral_add (ib.const_mul _) (im.const_mul _),integral_const_mul,
      integral_const_mul,W.mass,W.moment] at this
    change (∫ x in (0:ℝ)..1, m x) ≤ _
    unfold A D at this
    linarith only [this]
  apply le_of_tendsto ((intervalIntegral_tendsto_integral rb tendsto_neg_atTop_atBot
    tendsto_id).add_const _)
  filter_upwards [eventually_ge_atTop 1] with x hx
  have eq : (fun y => W.base y * P.pool y) = (fun y => b y + m y) := by
    ext; unfold pool b A D m; ring
  have h := P.interval W (-x) x (by linarith)
  rw [eq, intervalIntegral.integral_add (rb.intervalIntegrable)
    (mc.intervalIntegrable ..)] at h
  apply le_trans (add_le_add le_rfl _) h
  exact intervalIntegral.integral_mono_interval (by linarith) zero_le_one hx
    (Eventually.of_forall fun y =>
      mul_nonneg (W.pos y).le (div_nonneg (P.nn y) voices_pos.le))
    (mc.intervalIntegrable ..)

theorem sweep (W : Wick E) : SweepAPI E := by
  obtain ⟨d,hd,m⟩ := wick_lower W 0 1 zero_lt_one
  have vp := voices_pos (E := E)
  refine ⟨4608 * voices E / d, by positivity, ?_⟩
  intro n S R g P
  have lo : d * ∫ x in (0:ℝ)..1, R x / voices E ≤ 4608 * S := by
    apply le_trans _ (P.margin W)
    rw [← intervalIntegral.integral_const_mul]
    have c := P.cont.div_const (voices E)
    exact intervalIntegral.integral_mono_on zero_le_one
      ((continuous_const.mul c).intervalIntegrable ..)
      ((W.cont.mul c).intervalIntegrable ..)
      fun x hx => mul_le_mul_of_nonneg_right (m x hx) (div_nonneg (P.nn x) vp.le)
  have eq : (∫ x : unitInterval, R x) = ∫ x in (0:ℝ)..1, R x := by
    rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc]
    exact integral_subtype measurableSet_Icc R
  rw [eq]
  rw [intervalIntegral.integral_div] at lo
  field_simp at lo ⊢
  linarith only [lo]

end Floors

theorem sweep_of_spun [Price.EmberTheory] {s : Mixed.Spindle B.R}
    (h : Spun B s E) : SweepAPI E := by
  obtain ⟨f,c,p,m,w,u⟩ := Price.EmberTheory.unit
  refine Floors.sweep ⟨f,c,p,m,w,?_,h.shift_fee⟩
  intro t ct ε hp
  obtain ⟨g,g0,g1,g2,g3,g4⟩ := u E h.spectrum t ct ε hp
  refine ⟨g,g0,g1,g2,?_,g3⟩
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top g4).trans
    (ENNReal.toReal_ofReal hp.le).le

end Dub
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse
