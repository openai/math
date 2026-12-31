module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.AFEdgeCLog
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseElementary
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Jensen

/-!
# Proof of CLogTheory

For the price lemma on clipped logs, we exploit both *uniform* convergence
to deal with liftability, and an *L¹* convergence bound to get the sharp
price (by monotonicity, this L¹ estimate is just the error on mode zero).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.CLogProof

set_option autoImplicit false

noncomputable section

section

open ZoomCalc

-- For speed (inferring additive monoids).

attribute [local instance 1001] AddCommGroup.toAddCommMonoid

variable [Zoom] {p q : ℝ}

/-! ## Geometry -/

def vec (a b : Bowl) : KC := KC.mk (a.β + b.β) (a.τ - b.τ)

theorem span_eq (a b : Bowl) : a.span b = (vec a b).abs := by
  rw [KC.abs, KC.normSq_apply, vec, KC.mk_re, KC.mk_im, Bowl.span]

theorem span_nonneg (a b : Bowl) : 0 ≤ a.span b := K.sqrt_nonneg _

theorem span_eq_zero (a b : Bowl) : a.span b = 0 ↔ a.Opp b := by
  rw [span_eq, KC.abs_eq_zero, vec, KC.ext_iff, KC.mk_re, KC.mk_im,
    KC.zero_re, KC.zero_im, sub_eq_zero, eq_neg_iff_add_eq_zero.symm,
    Bowl.Opp, and_comm]

theorem phase_iff (a b : Bowl) (t : K) :
    KC.ofK (a.span b) * KC.phase t = vec a b ↔
    K.cos t * a.span b = a.β + b.β ∧ K.sin t * a.span b = a.τ - b.τ := by
  rw [KC.ext_iff, ← KC.smul_def, KC.smul_re, KC.smul_im, KC.phase_re, KC.phase_im,
    vec, KC.mk_re, KC.mk_im, mul_comm (K.cos t), mul_comm (K.sin t)]

theorem root_spec (a b : Bowl) :
    |a.root b| ≤ 2*K.pi ∧
    K.cos (a.root b/2) * a.span b = a.β + b.β ∧
    K.sin (a.root b/2) * a.span b = a.τ - b.τ := by
  obtain ⟨x,⟨xl,xh⟩,xe⟩ := (vec a b).exists_phase_Ico
  refine Classical.epsilon_spec (p := fun t =>
    |t| ≤ 2*K.pi ∧ K.cos (t/2) * a.span b = a.β + b.β ∧
    K.sin (t/2) * a.span b = a.τ - b.τ) ⟨2*x, ?_, ?_⟩
  · rw [abs_mul, abs_of_pos zero_lt_two]
    exact mul_le_mul_of_nonneg_left (abs_le.mpr ⟨xl,xh.le⟩) zero_le_two
  · rwa [mul_div_cancel_left₀ _ two_ne_zero, ← phase_iff, span_eq]

theorem root_phase (a b : Bowl) :
    KC.ofK (vec a b).abs * KC.phase (a.root b/2) = vec a b := by
  rw [← span_eq]
  exact (phase_iff ..).mpr (root_spec a b).2

theorem sep_eq (a b : Bowl) (t : K) :
    a.sep b t = a.span b * K.sin ((t-a.root b)/2) := by
  rw [Bowl.sep, sub_div, sub_eq_add_neg (t/2), K.sin_add, K.sin_neg, K.cos_neg,
    ← (root_spec a b).2.1, ← (root_spec a b).2.2]
  ring

theorem periodic_eq {A : Type} {f : K → A} (hp : PeriodicAngle f)
    {x y : K} (h : KC.phase x = KC.phase y) : f x = f y := by
  obtain ⟨k,hk,rfl⟩ := KC.exists_turn h
  exact hp y hk

theorem root_lifts_post {X R A S : Type} [Reps X R] [Reps A S]
    {a b : X → Bowl} {U : Set X}
    (ht : LiftsOn (fun x => (a x).τ - (b x).τ) U)
    (hb : LiftsOn (fun x => (a x).β + (b x).β) U)
    (hs : ∀ x ∈ U, ¬ (a x).Opp (b x))
    {f : X → K → A} (hf : LiftsOn (Function.uncurry f) (Prod.fst ⁻¹' U))
    (hp : ∀ x ∈ U, PeriodicAngle (f x)) :
    LiftsOn (fun x => f x ((a x).root (b x))) U := by
  have hz : LiftsOn (fun x => vec (a x) (b x)) U := hb.mk ht
  refine ⟨fun u => hf.model (u, (hz.model u).arg + (hz.model u).arg),
    fun x hx u hu => ?_⟩
  obtain ⟨t,rt,_,et⟩ := (hz.models hx hu).arg_exists
  have e : KC.phase ((a x).root (b x)/2) = KC.phase t := by
    apply mul_left_cancel₀ _ ((root_phase (a x) (b x)).trans et.symm)
    rw [Ne, KC.ofK_eq_zero, ← span_eq, span_eq_zero]
    exact hs x hx
  have ef : f x ((a x).root (b x)) = f x (t+t) := by
    rw [← add_halves ((a x).root (b x))]
    exact periodic_eq (hp x hx) (by rw [KC.phase_add, KC.phase_add, e])
  dsimp only
  rw [ef]
  exact hf.models hx (hu.pair (rt.add rt))

/-! ### Inverting the phase on arcs

On an arc with high-priced values, one can test the arc property just
on the phase. We use a pointwise iteration (convergence need not be
uniform on the open disc). -/

omit [Zoom] in
theorem real_sin_sub_le (x : ℝ) : |x-Real.sin x| ≤ |x| * |x| := by
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun t => t-Real.sin t) (f' := fun t => 1-Real.cos t)
    (C := |x|) (x := 0) (y := x)
    (fun t _ => ((hasDerivAt_id t).sub (Real.hasDerivAt_sin t)).hasDerivWithinAt)
    (fun t ht => ?_) (convex_Icc (-|x|) |x|)
    ⟨neg_nonpos.mpr (abs_nonneg _),abs_nonneg _⟩
    (abs_le.mp le_rfl)
  · simpa only [Real.sin_zero, sub_zero, Real.norm_eq_abs] using h
  · have g := Real.abs_cos_sub_cos_le 0 t
    rw [Real.cos_zero, zero_sub, abs_neg] at g
    rw [Real.norm_eq_abs]
    exact g.trans (abs_le.mpr ht)

theorem price_sin_sub {x : K} (h : Price p x) : Price (p+p) (x-K.sin x) := by
  refine (h.mul h).of_abs_le ?_
  rw [abs_mul]
  obtain ⟨_,r⟩ := exists_reads x
  exact (r.sub r.sin).abs.le (r.abs.mul r.abs) (.of_forall (real_sin_sub_le _))

def improve (f a : K) : K :=
  a + (KC.phase f * KC.phase (-a)).im

def Picard (f : K) (n : ℕ) : K := (improve f)^[n] 0

theorem Picard_succ (f : K) (n : ℕ) :
    Picard f (n+1) = improve f (Picard f n) :=
  Function.iterate_succ_apply' _ _ _

theorem Picard_error {f : K} (h : Price p f) (n : ℕ) :
    Price (2^n*p) (f - Picard f n) := by
  induction n with
  | zero => simpa only [Picard, Function.iterate_zero_apply, sub_zero,
      pow_zero, one_mul]
  | succ n ih =>
    rw [Picard_succ, improve, ← KC.phase_add, KC.phase_im, ← sub_eq_add_neg,
      ← sub_sub, pow_succ', mul_assoc, two_mul]
    exact price_sin_sub ih

theorem Picard_price {f : K} (h : Price 0 f) (n : ℕ) : Price 0 (Picard f n) := by
  have e := Picard_error h n
  rw [mul_zero] at e
  simpa only [sub_sub_cancel] using h.sub e

section

variable [ElemTheory] [ArcTheory]

theorem arc_of_phase {f : K → K} (hp : ∀ t ∈ delta, High 0 (f t))
    (h : Arc (fun t => KC.phase (f t))) : Arc f := by
  refine arc_of_convs (g := fun n t => Picard (f t) n) ?_ ?_
  · intro n
    induction n with
    | zero => exact Arc.const 0
    | succ n ih =>
      have ha := ih.neg.phase (fun t ht =>
        (Picard_price (hp _ ht).price n).neg.sub (Picard_price (hp _ zero_mem_delta).price n).neg)
      simp only [Picard_succ]
      exact ih.add (h.mul ha).im
  · intro t ht q
    obtain ⟨p,pp,rp⟩ := hp t ht
    filter_upwards [(tendsto_pow_atTop_atTop_of_one_lt one_lt_two).eventually
      (Filter.eventually_ge_atTop (q/p))] with n hn
    exact (Picard_error rp n).sub_symm.mono ((div_le_iff₀ pp).mp hn)

end

theorem abs_norm_sub (x y : KC) : |x.abs-y.abs| ≤ |(x-y).abs| := by
  refine le_trans ?_ (le_abs_self _)
  obtain ⟨_,a⟩ := exists_reads x
  obtain ⟨_,b⟩ := exists_reads y
  exact (a.norm.sub b.norm).abs.le (a.sub b).norm (.of_forall (abs_norm_sub_norm_le ..))

section

theorem high_phase_diff {z w : KC} {x y : K}
    (ex : KC.ofK z.abs * KC.phase x = z) (ey : KC.ofK w.abs * KC.phase y = w)
    (hp : High (p+q) (z-w)) (hl : Low p w.abs) :
    High q (KC.phase x - KC.phase y) := by
  have h := (hp.norm.of_abs_le (abs_norm_sub z w)).ofK.mul_price (Price.phase x)
  rw [add_zero, KC.ofK_sub, sub_mul, ex] at h
  have e : High (p+q) (KC.ofK w.abs * (KC.phase x - KC.phase y)) := by
    rw [mul_sub, ey]
    exact h.sub_symm.sub_trans hp
  have g := e.div hl.ofK
  rwa [mul_div_cancel_left₀ _ hl.ofK.ne_zero, add_sub_cancel_left] at g

variable [ElemTheory] [ArcTheory]

theorem polar_arc {z : K → KC} {x : K → K}
    (ex : ∀ t, KC.ofK (z t).abs * KC.phase (x t) = z t)
    (az : Arc z) (hl : Low p (z 0).abs)
    (hd : ∀ t ∈ delta, High p (z t - z 0)) :
    Arc (fun t => (z t).abs) ∧ Arc (fun t => wrapAngle (x t - x 0)) := by
  have an := az.norm (low_norm_iff.mp hl) (fun t ht => (hd t ht).price)
  have hn t ht := (hd t ht).norm.of_abs_le (abs_norm_sub (z t) (z 0))
  refine ⟨an, arc_of_phase (fun t ht => high_wrapAngle_sub_iff.mpr
    (high_phase_diff (ex t) (ex _) (by rw [add_zero]; exact hd t ht) hl)) ?_⟩
  have ax : Arc (fun t => KC.phase (x t)) := by
    refine ((an.inv_of_price_sub (fun t ht => (hn t ht).price) hl).ofK.mul az).congr ?_
    intro t ht
    have ht' := hl.add (hn t ht)
    rw [add_sub_cancel] at ht'
    dsimp only
    rw [KC.ofK_inv, inv_mul_eq_iff_eq_mul₀ ht'.ofK.ne_zero]
    exact (ex t).symm
  refine (ax.mul (.const (KC.phase (-x 0)))).congr (fun t _ => ?_)
  dsimp only
  rw [phase_wrapAngle, ← KC.phase_add, sub_eq_add_neg]

theorem root_arc {a b : K → Bowl} {s p : ℝ}
      (ht : Arc (fun u => (a u).τ - (b u).τ))
      (hb : Arc (fun u => (a u).β + (b u).β))
      (hs : Low s ((a 0).span (b 0))) (hp : 0 ≤ p)
      (hdt : ∀ u ∈ delta, High (s+p) (((a u).τ - (b u).τ) - ((a 0).τ - (b 0).τ)))
      (hdb : ∀ u ∈ delta, High (s+p) (((a u).β + (b u).β) - ((a 0).β + (b 0).β))) :
    Arc (fun u => (a u).span (b u)) ∧
      ∃ r : K → K, Arc r ∧ r 0 = (a 0).root (b 0) ∧
        ∀ u ∈ delta, High p (r u - r 0) ∧
          KC.phase (r u / 2) = KC.phase ((a u).root (b u)/2) := by
  simp only [span_eq] at hs ⊢
  let x u := (a u).root (b u)/2
  let z u := vec (a u) (b u)
  let d u := wrapAngle (x u - x 0)
  have e u : KC.ofK (z u).abs * KC.phase (x u) = z u := root_phase ..
  have hz u (hu : u ∈ delta) : High (s+p) (z u - z 0) := by
    simp only [z, vec, high_kc_iff, KC.sub_re, KC.sub_im, KC.mk_re, KC.mk_im]
    exact ⟨hdb u hu,hdt u hu⟩
  obtain ⟨ha, hd⟩ := polar_arc e (hb.mk ht) hs (fun u hu =>
    (hz u hu).mono (le_add_of_nonneg_right hp))
  let r u := (a 0).root (b 0) + (d u + d u)
  have r0 : r 0 = (a 0).root (b 0) := by simp [r,d]
  refine ⟨ha,r,.add (.const _) (hd.add hd),r0,fun u hu => ?_⟩
  rw [r0]
  constructor
  · have i : High p (d u) := high_wrapAngle_sub_iff.mpr (high_phase_diff (e u) (e _) (hz u hu) hs)
    simpa only [r,add_sub_cancel_left] using i.add i
  · have i : r u / 2 = x 0 + d u := by dsimp only [r,x]; ring
    rw [i, KC.phase_add, show KC.phase (d u) = KC.phase (x u - x 0) from phase_wrapAngle _,
      ← KC.phase_add, add_sub_cancel]

end

/-! ## Clipped logs

Although log is unbounded, all log values have price zero (meaning
`Price 0`, as usual not necessarily exact). Its difference *times
distance to the origin* preserves full price. -/

section
variable {x y ε d : K}

theorem price_log_sub_of_le (hx : 0 ≤ x) (hl : x ≤ y) (hp : Price p (x-y)) :
    Price p (x*(K.log x - K.log y)) := by
  rcases hx.eq_or_lt with h | h
  · rw [← h, zero_mul]; exact .zero
  have hy := h.trans_le hl
  have e := K.add_one_le_exp (.log (y/x))
  rw [K.exp_log (div_pos hy h), K.log_div hy.ne' h.ne', le_div_iff₀' h,
    mul_add, mul_one, ← le_sub_iff_add_le] at e
  apply hp.of_abs_le
  rw [abs_mul, abs_of_nonneg hx, abs_sub_comm,
      abs_of_nonneg (sub_nonneg.mpr (K.log_le_log h hl)), abs_sub_comm]
  exact e.trans (le_abs_self _)

theorem price_log_sub (hx : 0 ≤ x) (hy : 0 ≤ y) (hp : Price p (x-y)) :
    Price p (x*(K.log x - K.log y)) := by
  rcases le_total x y with h | h
  · exact price_log_sub_of_le hx h hp
  · have e := (price_log_sub_of_le hy h hp.sub_symm).neg
    rw [← mul_neg, neg_sub] at e
    have g := hp.mul ((Price.log x).sub (.log y))
    rw [add_zero] at g
    have a := g.add e
    rwa [← add_mul, sub_add_cancel] at a

def pair (ε x : K) : KC := KC.mk ε x

def rad (ε x : K) : K := (pair ε x).abs

theorem le_rad : |x| ≤ rad ε x :=
  by
    have h := (KC.mk ε x).abs_im_le_abs
    rw [KC.mk_im] at h
    exact h

theorem le_rad' : ε ≤ rad ε x := by
  have h := (KC.mk ε x).abs_re_le_abs
  rw [KC.mk_re] at h
  exact (le_abs_self ε).trans h

theorem rad_nonneg : 0 ≤ rad ε x := (pair ε x).abs_nonneg

theorem clipL_log (ε x : K) : clipL ε x = (rad ε x).log := by
  have e := (KC.mk ε x).sq_abs
  rw [KC.normSq_apply, KC.mk_re, KC.mk_im] at e
  change rad ε x ^ 2 = _ at e
  rw [clipL, ← e, K.log_pow, Nat.cast_ofNat, mul_div_cancel_left₀ _ two_ne_zero]

theorem price_clipL (ε x : K) : Price 0 (clipL ε x) := (clipL_log ε x).symm ▸ Price.log _

theorem price_clipAbs (he : Price p (ε-d)) (hx : Price p (x-y)) :
    Price p (|x| * (clipL ε x - clipL d y)) := by
  have s : Price p (pair ε x - pair d y) := by
    rw [price_kc_iff, KC.sub_re, KC.sub_im]
    simp only [pair, KC.mk_re, KC.mk_im]
    exact ⟨he,hx⟩
  have r : Price p (rad ε x - rad d y) := s.norm.of_abs_le (abs_norm_sub ..)
  rw [clipL_log, clipL_log]
  apply (price_log_sub rad_nonneg rad_nonneg r).of_abs_le
  rw [abs_mul, abs_mul (rad ε x), abs_abs, abs_of_nonneg rad_nonneg]
  exact mul_le_mul_of_nonneg_right le_rad (abs_nonneg _)

theorem price_clipL_sub {p : ℝ} {ε d x y : K} (_he : 0 < ε)
      (hd : Price p d) (hxy : Price p (x-y)) :
    Price p ((|d| + |x|) * (clipL ε x - clipL ε y)) := by
  rw [add_mul]
  have h := hd.abs.mul ((price_clipL ε x).sub (price_clipL ε y))
  rw [add_zero] at h
  exact h.add (price_clipAbs (by rw [sub_self]; exact .zero) hxy)

theorem arc_clipL [ElemTheory] {ε : K} (he : 0 < ε) {x : K → K} (hx : Arc x)
      (hi : ∀ u ∈ delta, High 0 ((x u - x 0)/(ε+|x 0|))) :
    Arc (fun u => clipL ε (x u)) := by
  obtain ⟨s, hs⟩ := exists_exact (he.trans_le (le_rad' (x := x 0))).ne'
  have hmin : 0 < ε+|x 0| := add_pos_of_pos_of_nonneg he (abs_nonneg _)
  have hp : Price s (ε+|x 0|) := by
    have hr := price_norm_iff.mp hs.price
    have hr' := price_kc_iff.mp hr
    simp only [pair, KC.mk_re, KC.mk_im] at hr'
    exact hr'.1.add hr'.2.abs
  have hz : Arc (fun u => pair ε (x u)) := .mk (.const _) hx
  have hd u (hu : u ∈ delta) : Price s (pair ε (x u) - pair ε (x 0)) := by
    simp only [price_kc_iff, pair, KC.sub_re, KC.mk_re, KC.sub_im, KC.mk_im, sub_self]
    have g := (hi u hu).price.mul hp
    rw [zero_add, div_mul_cancel₀ _ hmin.ne'] at g
    exact ⟨.zero,g⟩
  have ha := hz.norm (low_norm_iff.mp hs.low) hd
  simp only [clipL_log]
  exact ha.log hs.low (fun u hu => (hd u hu).norm.of_abs_le (abs_norm_sub ..))

theorem lifts_clipL {ε : K} (he : 0 < ε) : Lifts (clipL ε) := by
  rw [show clipL ε = fun x => (rad ε x).log from funext (clipL_log ε)]
  exact ((LiftsOn.const ε).mk .id).norm.log (fun x _ => (he.trans_le (le_rad' (x := x))).ne')

theorem lifts_roundSin (he : 0 < ε) : Lifts (roundSin ε) :=
  ((LiftsOn.const 2).mul (LiftsOn.id.div (.const 2) (fun _ _ => two_ne_zero)).sin).post
    (lifts_clipL he)

theorem sin_sq (t : K) : K.sin (t/2) ^ 2 = (1-K.cos t)/2 := by
  have e := K.cos_add (t/2) (t/2)
  rw [add_halves] at e
  rw [e, ← K.sin_sq_add_cos_sq (t/2)]
  ring

theorem periodic_roundSin (ε : K) : PeriodicAngle (roundSin ε) := by
  intro t k hk
  simp only [roundSin, clipL, mul_pow, sin_sq, PeriodicAngle.cos t hk]

theorem periodic_sep (ε : K) (a b : Bowl) :
    PeriodicAngle (fun t => clipL ε (a.sep b t)) := by
  intro t k hk
  simp only [sep_eq, clipL, mul_pow, sin_sq]
  rw [add_sub_right_comm, PeriodicAngle.cos _ hk]

theorem periodic_flatReg (ε ℓ : K) (a b : Bowl) : PeriodicAngle (flatReg ε ℓ a b) := by
  intro t k hk
  rw [flatReg, flatReg, PeriodicAngle.cos _ hk, periodic_roundSin _ _ hk]
  have h := periodic_sep ε a b t hk
  dsimp only at h
  rw [h]

theorem periodic_thruReg (ε : K) : PeriodicAngle (thruReg ε) := by
  intro t k hk
  rw [thruReg, thruReg, PeriodicAngle.cos _ hk, periodic_roundSin _ _ hk,
    add_sub_right_comm, periodic_roundSin _ _ hk]

end

/-! ## A liftable kernel for the circular logarithm

Put $H(v)=1-\cos v$ and $X(v)=2\sin(g(v)/2)$ where $g(v)=v-\sin v$.
The estimate $H^2 \lesssim |X|$ suffices for uniform convergence,
in the price topology, of regularizations pulled back by $g$. -/

section

omit [Zoom]

open Real

theorem real_H_sq_core {x : ℝ} (hx : 0 ≤ x) :
    (1-cos x)^2 ≤ 2*(x-sin x) := by
  let f (t : ℝ) := 2*(t-sin t) - (1-cos t)^2
  have d (t : ℝ) : HasDerivAt f (2*(1-cos t)*(1-sin t)) t := by
    have d₁ := ((hasDerivAt_id' t).fun_sub (hasDerivAt_sin t)).const_mul 2
    have d₂ := ((hasDerivAt_cos t).const_sub 1).fun_pow 2
    simp only [Nat.reduceSub, pow_one, Nat.cast_ofNat, neg_neg] at d₂
    rw [mul_one_sub]
    exact d₁.fun_sub d₂
  have m : Monotone f := monotone_of_deriv_nonneg (fun t => (d t).differentiableAt)
    (fun t => by
      rw [(d t).deriv]
      exact mul_nonneg (mul_nonneg zero_le_two (sub_nonneg.mpr (cos_le_one t)))
        (sub_nonneg.mpr (sin_le_one t)))
  have h := m hx
  rw [show f 0 = 0 by simp [f]] at h
  exact sub_nonneg.mp h

theorem real_H_sq_I {x : ℝ} (hx : 0 ≤ x) (hπ : x ≤ π) :
    (1-cos x)^2 ≤ π * |2*sin ((x-sin x)/2)| := by
  refine (real_H_sq_core hx).trans ?_
  have h0 : 0 ≤ (x-sin x)/2 :=
    div_nonneg (sub_nonneg.mpr (sin_le hx)) zero_le_two
  have h : |(x-sin x)/2| ≤ π/2 := by
    rw [abs_of_nonneg h0]
    exact div_le_div_of_nonneg_right
      ((sub_le_self _ (sin_nonneg_of_nonneg_of_le_pi hx hπ)).trans hπ) zero_le_two
  have m := mul_abs_le_abs_sin h
  rw [abs_of_nonneg h0, div_mul_eq_mul_div, mul_div_cancel₀ _ two_ne_zero,
    div_le_iff₀' pi_pos] at m
  rw [abs_mul, abs_of_pos zero_lt_two, mul_left_comm π 2]
  exact mul_le_mul_of_nonneg_left m zero_le_two

theorem real_H_sq (x : ℝ) : (1-cos x)^2 ≤ π * |2*sin ((x-sin x)/2)| := by
  have P : Function.Periodic (fun y => (1-cos y)^2 ≤ π * |2*sin ((y-sin y)/2)|) (2*π) := by
    intro y
    dsimp only
    rw [sin_add_two_pi, cos_add_two_pi, add_sub_right_comm,
      add_div, mul_div_cancel_left₀ _ two_ne_zero, sin_add_pi, mul_neg, abs_neg]
  obtain ⟨n,⟨yl,yr⟩,_⟩ := existsUnique_add_zsmul_mem_Ico (mul_pos zero_lt_two pi_pos) x (-π)
  apply (P.zsmul n x).mp
  set y := x + n • (2*π)
  rcases le_total 0 y with h | h
  · rw [show -π+2*π = π by ring] at yr
    exact real_H_sq_I h yr.le
  · have e := real_H_sq_I (neg_nonneg.mpr h) (neg_le.mp yl)
    rwa [cos_neg, sin_neg, ← neg_sub' y, neg_div, sin_neg, mul_neg, abs_neg] at e

end

def H (v : K) : K := 1-K.cos v
def g (v : K) : K := v-K.sin v
def X (v : K) : K := 2*K.sin (g v / 2)

def W (ε v : K) : K := H v * roundSin ε (g v)

theorem H_nonneg (v : K) : 0 ≤ H v :=
  sub_nonneg.mpr (le_of_abs_le v.abs_cos_le_one)

theorem H_le (v : K) : H v ≤ 2 := by
  have h := (abs_le.mp v.abs_cos_le_one).1
  rw [H]
  exact (sub_le_sub_left h 1).trans_eq (by ring)

theorem H_sq (v : K) : H v ^ 2 ≤ K.pi * |X v| := by
  have r := Reads.rep v
  exact ((Reads.one.sub r.cos).pow 2).le (.mul .pi_const
    (((Reads.ofNat 2).mul ((r.sub r.sin).div (.ofNat 2) two_ne_zero).sin).abs))
    (.of_forall (real_H_sq _))

theorem clip_zero (x : K) : clipL 0 x = K.log |x| := by
  rw [clipL, zero_pow two_ne_zero, zero_add, K.log_pow, K.log_abs,
    Nat.cast_ofNat, mul_div_cancel_left₀ _ two_ne_zero]

theorem weight_eq (v : K) :
    clogWeight v = H v * clipL 0 (X v) := by rw [clip_zero]; rfl

theorem mul_sq_price {u d x : K} (hu : u^2 ≤ K.pi * |x|)
    (hx : Price p (|x| * d)) (hd : Price 0 d) : Price (p/2) (u*d) := by
  rw [← price_abs_iff, ← K.sqrt_sq_eq_abs]
  apply Price.sqrt
  have e := (Price.pi_const.mul hx).mul hd
  rw [zero_add, add_zero, ← mul_assoc K.pi, mul_assoc (K.pi*_), ← sq] at e
  apply e.of_abs_le
  rw [abs_of_nonneg (sq_nonneg _), mul_pow]
  exact (mul_le_mul_of_nonneg_right hu (sq_nonneg d)).trans (le_abs_self _)

theorem W_price {ε : K} (he : Price p ε) (v : K) :
    Price (p/2) (W ε v - clogWeight v) := by
  rw [weight_eq, W, ← mul_sub]
  exact mul_sq_price (H_sq v)
    (price_clipAbs (by rw [sub_zero]; exact he) (by rw [sub_self]; exact .zero))
    ((price_clipL ε _).sub (price_clipL 0 _))

theorem weight_le_W (ε v : K) : clogWeight v ≤ W ε v := by
  rw [weight_eq, W]
  rcases (H_nonneg v).eq_or_lt with h | h
  · rw [← h, zero_mul, zero_mul]
  apply mul_le_mul_of_nonneg_left _ h.le
  have hx := (pow_pos h 2).trans_le (H_sq v)
  change clipL 0 (X v) ≤ clipL ε (X v)
  rw [clip_zero, clipL_log]
  exact K.log_le_log (pos_of_mul_pos_right hx K.pi_pos.le) le_rad

theorem lifts_H : Lifts H := (LiftsOn.const 1).sub LiftsOn.id.cos

theorem lifts_g : Lifts g := LiftsOn.id.sub LiftsOn.id.sin

theorem lifts_W {ε : K} (he : 0 < ε) : Lifts (W ε) :=
  lifts_H.mul (lifts_g.post (lifts_roundSin he))

theorem lifts_clogWeight : Lifts clogWeight := by
  refine LiftsOn.limit (fun p => ⟨_, lifts_W (mon_pos (p*2)), fun v _ => ?_⟩)
  simpa only [mul_div_cancel_right₀ p two_ne_zero] using W_price (.mon (p*2)) v

/-! ## The substitution -/

section

variable {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]

theorem chain {u : K → K} {f : K → A} {x y : K} {a : A}
    (hu : HasDifZ u x 1 y) (hf : HasDifZ f (u x) 1 a) :
    HasDifZ (fun t => f (u t)) x 1 (y • a) := by
  have h := hu.limZ_value.sub (.const (u x))
  rw [sub_self] at h
  refine hasDifZ_iff_limZ.mpr
    ((hu.limZ.smul (hf.limZ_slopeZ.comp h.tendsto)).congr
      (Filter.Eventually.of_forall (fun t => ?_)))
  dsimp only
  rw [smul_assoc, smul_slopeZ, smul_eq_mul (u _ - _), mul_one, add_sub_cancel]

variable [ElemTheory]

theorem g_hasDifZ (x : K) : HasDifZ g x 1 (H x) :=
  HasDifZ.id.sub (HasDifZ.id.sin.congr_value (by rw [mul_one]))

variable {S : Type} [Reps A S] [AddCommGroup S] [Module ℝ S] [RepsCart A S]

variable [IntegrationTheory]

theorem subst_g {f : K → A} (hf : Lifts f) :
    ∫ᶻ v, H v • f (g v) ∂circleZ = integralZ circleZ f := by
  let F x := integralZ (boxZ 0 x) f
  have hF : Lifts F := liftsOn_boxZ (.const 0) .id (LiftsOn.id.snd.post hf)
  have d x : HasDifZ F x 1 (f x) :=
    hasDifZ_primitive hf (Set.subset_univ _) .univ
  rw [circleZ_eq_boxZ, circleZ_eq_boxZ,
    integralZ_eq_sub (hF.restrict _) (hf.restrict _) (fun x _ => d x),
    integralZ_eq_sub ((lifts_g.post hF).restrict _)
      ((lifts_H.smul (lifts_g.post hf)).restrict _)
      (fun x _ => chain (g_hasDifZ x) (d _))]
  have e := PeriodicAngle.sin.step 0
  rw [zero_add, K.sin_zero] at e
  rw [g, g, e, K.sin_zero, sub_zero, sub_zero]

theorem mean_W {ε : K} (he : 0 < ε) :
    integralZ circleZ (W ε) = integralZ circleZ (roundSin ε) :=
  subst_g (lifts_roundSin he)

theorem subst_W {ε : K} (he : 0 < ε) {m : K → A}
    (hp : PeriodicAngle m) (hm : Lifts m) (a : K) :
    ∫ᶻ t, roundSin ε (t-a) • m t ∂circleZ =
    ∫ᶻ v, W ε v • m (a + g v) ∂circleZ := by
  let f t := roundSin ε t • m (a+t)
  have hf : Lifts f :=
    (lifts_roundSin he).smul (((LiftsOn.const a).add .id).post hm)
  have ep : PeriodicAngle f :=
    (periodic_roundSin ε).smul (hp.translate' a)
  calc
    _ = ∫ᶻ t, f (t + -a) ∂circleZ :=
      integralZ_congr fun t _ => by rw [← sub_eq_add_neg]; dsimp only [f]; rw [add_sub_cancel]
    _ = integralZ circleZ f := circleZ_translate _ ep hf
    _ = _ := by
      rw [← subst_g hf]
      exact integralZ_congr fun v _ => by rw [W, mul_smul]

end

/-! ## Liftability and price -/

section

variable {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
variable {S : Type} [Reps A S] [AddCommGroup S] [Module ℝ S] [RepsCart A S]

variable [IntegrationTheory] [GenericTheory]
variable {X₀ R : Type} [Reps X₀ R] {U : Set X₀} {f : X₀ → K → A} {a ψ : X₀ → K}

theorem lifts_clog
    (hf : LiftsOn (Function.uncurry f) (Prod.fst ⁻¹' U)) (ha : LiftsOn a U) :
    LiftsOn (fun x => clog (a x) (f x)) U :=
  LiftsOn.integralZ_finite ((LiftsOn.id.snd.post lifts_clogWeight).smul
    (hf.comp (LiftsOn.id.fst.pair ((ha.comp LiftsOn.id.fst (fun _ h => h.1)).add
      (LiftsOn.id.snd.post lifts_g))) (fun _ h => h.1)))

theorem lifts_hitLog
    (hf : LiftsOn (Function.uncurry f) (Prod.fst ⁻¹' U))
    (ha : LiftsOn a U) (hψ : LiftsOn ψ U) :
    LiftsOn (fun x => hitLog (a x) (f x) (ψ x)) U :=
  lifts_clog ((LiftsOn.id.snd.post lifts_H).smul
    (hf.comp (LiftsOn.id.fst.pair ((hψ.comp LiftsOn.id.fst (fun _ h => h)).sub
      LiftsOn.id.snd)) (fun _ h => h))) ha

theorem price_clog {m : K → A} (hm : Lifts m) (hp : Price p m) (b : K) :
    Price p (clog b m) := by
  refine price_circleZ ((lifts_clogWeight.smul
    (((LiftsOn.const b).add lifts_g).post hm)).restrict _) (fun v _ => ?_)
  change Price p (clogWeight v • m (b+g v))
  rw [weight_eq]
  have : Price 0 (H v) := Price.one.sub (.cos _)
  simpa only [zero_add] using (this.mul (price_clipL 0 (X v))).smul (hp.apply (b+g v))

theorem price_weighted {w : K → K} (hw : Lifts w) (hw' : ∀ v, 0 ≤ w v)
    (hp : Price p (integralZ circleZ w))
    {m : K → A} (hm : Lifts m) (hq : Price q m) :
    Price (p+q) (∫ᶻ v, w v • m v ∂circleZ) := by
  have hc : CompactZ circleZ.set := MeasureZ.Finite.compact_set
  have hn : circleZ.set.Nonempty := by
    rw [circleZ_set]
    exact ⟨0,le_rfl,K.two_pi_pos.le⟩
  obtain ⟨x,_,h⟩ := hc.exists_isMaxOn hn ((hm.post Cart.lifts_size).restrict _)
  have hL := (hw.smul hm).restrict circleZ.set
  apply Cart.price_size.mp
  apply (hp.mul (Cart.price_size.mpr (hq.apply x))).of_abs_le
  rw [abs_of_nonneg (Cart.size_nonneg _), ← integralZ_mul_const]
  refine (size_integralZ_le_integralZ_size hL.integrableZ).trans (le_trans ?_ (le_abs_self _))
  refine integralZ_mono (hL.post Cart.lifts_size).integrableZ
    ((hw.restrict _).mul (.const _)).integrableZ (fun v hv => ?_)
  rw [Cart.size_smul, abs_of_nonneg (hw' v)]
  exact mul_le_mul_of_nonneg_left (h hv) (hw' v)

end

/-- The input needed from Jensen's formula. -/
def Estimate : Prop :=
  ∀ {p : ℝ} {ε k : K}, IntK k → 0 < ε → Price p ε →
    Price p ((∫ᶻ t, roundSin ε t • KC.phase (-(k*t)) ∂circleZ) - coefClog 0 k)

theorem mean_clip (hj : Estimate) {ε : K} (he : 0 < ε) (hp : Price p ε) :
    Price p (integralZ circleZ (roundSin ε)) := by
  have h := hj .zero he hp
  have e : coefClog 0 0 = 0 := by simp [coefClog]
  simp only [zero_mul, neg_zero, KC.phase_zero, e, sub_zero] at h
  rwa [integralZ_smul_const, KC.smul_def, mul_one, price_ofK_iff] at h

section

variable [ElemTheory] [IntegrationTheory] [GenericTheory]

theorem mean_weight (hj : Estimate) : integralZ circleZ clogWeight = 0 := by
  refine eq_of_price (fun p => ?_)
  let q := max p (p+p)
  have pq : p ≤ q := le_max_left ..
  have pq' : p ≤ q/2 :=
    (le_div_iff₀ zero_lt_two).mpr (by rw [mul_two]; exact le_max_right ..)
  have h := price_circleZ (((lifts_W (mon_pos q)).sub lifts_clogWeight).restrict _)
    (fun v _ => (W_price (.mon q) v).mono pq')
  rw [integralZ_sub, mean_W (mon_pos q)] at h
  rw [sub_zero, ← sub_sub_cancel (integralZ circleZ (roundSin (mon q))) (integralZ circleZ _)]
  exact ((mean_clip hj (mon_pos q) (.mon q)).mono pq).sub h

variable {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
variable {S : Type} [Reps A S] [AddCommGroup S] [Module ℝ S] [RepsCart A S]

theorem clog_approx (hj : Estimate) {m : K → A} {ε : K}
    (hpm : PeriodicAngle m) (hm : Lifts m) (hq : Price q m)
    (he : 0 < ε) (hp : Price p ε) (a : K) :
    Price (p+q) (clog a m - ∫ᶻ t, roundSin ε (t-a) • m t ∂circleZ) := by
  rw [subst_W he hpm hm a]
  apply Price.sub_symm
  change Price _ (_ - ∫ᶻ v, clogWeight v • m (a+g v) ∂circleZ)
  rw [← integralZ_sub]
  simp only [← sub_smul]
  refine price_weighted ((lifts_W he).sub lifts_clogWeight)
    (fun v => sub_nonneg.mpr (weight_le_W ε v)) ?_
    (((LiftsOn.const a).add lifts_g).post hm) (fun v => hq.apply _)
  rw [integralZ_sub, mean_weight hj, sub_zero, mean_W he]
  exact mean_clip hj he hp

end

/-! ### Approximation of the delays -/

section

variable {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]

def test (m : K → A) (ψ t : K) : A := H t • m (ψ-t)

omit [Prices A] [Arcs A] [Cart A] in
theorem periodic_test {m : K → A} (h : PeriodicAngle m) (ψ : K) :
    PeriodicAngle (test m ψ) :=
  ((PeriodicAngle.const 1).sub .cos).smul (fun x _ hk => by
    rw [sub_add_eq_sub_sub]
    exact h.sub_period _ hk)

def ModelsDelay (p : ℝ) (m : K → A) (ψ : K) (u : A) (f : K → K) : Prop :=
  Price p (u - ∫ᶻ t, f t • test m ψ t ∂circleZ)

variable {m : K → A} {ψ : K} {u v : A} {f g₁ : K → K}

theorem ModelsDelay.to_kernel (h : ModelsDelay p m ψ u f) {g : K → K}
    (e : ∀ t, g t = H t * f t) :
    Price p (u - ∫ᶻ t, g t • m (ψ-t) ∂circleZ) := by
  have i t : g t • m (ψ-t) = f t • test m ψ t := by
    rw [e, mul_comm, mul_smul, test]
  simp only [i]
  exact h

theorem ModelsDelay.sub (h : ModelsDelay p m ψ u f) (h' : ModelsDelay p m ψ v g₁) :
    ModelsDelay p m ψ (u-v) (fun t => f t - g₁ t) := by
  simp only [ModelsDelay, sub_smul, integralZ_sub]
  rw [sub_sub_sub_comm]
  exact Price.sub h h'

theorem ModelsDelay.add (h : ModelsDelay p m ψ u f) (h' : ModelsDelay p m ψ v g₁) :
    ModelsDelay p m ψ (u+v) (fun t => f t + g₁ t) := by
  simp only [ModelsDelay, add_smul, integralZ_add]
  rw [add_sub_add_comm]
  exact Price.add h h'

theorem model_const (x : K) : ModelsDelay p m ψ (x • hit m ψ) (fun _ => x) := by
  rw [ModelsDelay, integralZ_smul]
  change Price _ (x • hit m ψ - x • hit m ψ)
  rw [sub_self]; exact .zero

theorem model_hit : ModelsDelay p m ψ (hit m ψ) (fun _ => 1) := by
  rw [← one_smul K (hit m ψ)]
  exact model_const 1

end

theorem clip_scale {s ε : K} (hs : 0 < s) (he : 0 < ε) (x : K) :
    clipL ε (s*x) = clipL (ε/s) x + K.log s := by
  have h : ε^2 + (s*x)^2 = ((ε/s)^2 + x^2) * s^2 := by
    rw [add_mul, ← mul_pow, div_mul_cancel₀ _ hs.ne', mul_comm s x, mul_pow]
  have h₁ := add_pos_of_pos_of_nonneg (pow_pos (div_pos he hs) 2) (sq_nonneg x)
  rw [clipL, h, K.log_mul h₁.ne' (pow_ne_zero _ hs.ne'), K.log_pow, Nat.cast_ofNat,
    add_div, mul_div_cancel_left₀ _ two_ne_zero, clipL]

section

variable {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
variable {S : Type} [Reps A S] [AddCommGroup S] [Module ℝ S] [RepsCart A S]
variable [ElemTheory] [IntegrationTheory] [GenericTheory]

variable {m : K → A} {ε ψ : K}

theorem model_log (hj : Estimate) (hpm : PeriodicAngle m) (hm : Lifts m) (hq : Price q m)
    (he : 0 < ε) (hp : Price p ε) (a : K) :
    ModelsDelay (p+q) m ψ (hitLog a m ψ) (fun t => roundSin ε (t-a)) := by
  refine clog_approx hj (periodic_test hpm ψ)
    (lifts_H.smul (((LiftsOn.const ψ).sub .id).post hm)) ?_ he hp a
  intro t
  rw [test, H]
  simpa only [zero_add] using (Price.one.sub (.cos t)).smul (hq.apply (ψ-t))

theorem thruDelay_approx (hj : Estimate) (hpm : PeriodicAngle m) (hm : Lifts m)
    (hq : Price q m) (he : 0 < ε) (hp : Price p ε) (ψ : K) :
    Price (p+q) (thruDelay m ψ - ∫ᶻ t, thruReg ε t • m (ψ-t) ∂circleZ) := by
  let h := model_log (ψ := ψ) hj hpm hm hq he hp
  refine (((h 0).sub (h K.pi)).sub (model_const _)).to_kernel (fun t => ?_)
  rw [thruReg, sub_zero, one_div, H]

theorem flatDelay_approx (hj : Estimate) {s : ℝ} {a b : Bowl}
    (hpm : PeriodicAngle m) (hm : Lifts m) (hq : Price q m) (he : 0 < ε) (hp : Price p ε)
    (hs : 0 ≤ s) (hsp : a.Opp b ∨ Low s (a.span b)) (ℓ ψ : K) :
    Price (p-s+q) (flatDelay ℓ a b m ψ - ∫ᶻ t, flatReg ε ℓ a b t • m (ψ-t) ∂circleZ) := by
  have h := (model_log (ψ := ψ) hj hpm hm hq he (hp.mono (sub_le_self p hs)) 0).sub model_hit
  by_cases hab : a.Opp b
  · rw [flatDelay, ite_eq_left hab]
    apply (h.sub (model_const _)).to_kernel
    intro t
    rw [flatReg, ite_eq_left hab, sub_zero, H]
  · have hl : Low s (a.span b/2) := by
      simpa only [sub_zero] using (hsp.resolve_left hab).div (.ofNat 2) two_ne_zero
    have hpos := (div_nonneg (span_nonneg a b) zero_le_two).lt_of_ne hl.ne_zero.symm
    have h' := model_log (ψ := ψ) hj hpm hm hq (div_pos he hpos) (hp.div hl) (a.root b)
    rw [flatDelay, ite_eq_right hab]
    refine (h.sub (h'.add (model_const _))).to_kernel (fun t => ?_)
    have e : a.sep b t = (a.span b/2)*(2*K.sin ((t-a.root b)/2)) := by
      rw [sep_eq, ← mul_assoc, div_mul_cancel₀ _ two_ne_zero]
    rw [flatReg, ite_eq_right hab, sub_zero, H, e, clip_scale hpos he]
    rfl

end

/-! ## Fourier formulas

The approximation error gives `clog` on characters; all formulas for
the angular kernels then use liftable Fubini and the usual convolution
algebra. -/

section

variable {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]

theorem clog_def (a : K) (m : K → A) :
    clog a m = ∫ᶻ v, clogWeight v • m (a+g v) ∂circleZ := rfl

theorem hitLog_congr {a b : K} (h : KC.phase a = KC.phase b) {m : K → A}
    (hp : PeriodicAngle m) : hitLog a m = hitLog b m := by
  funext ψ
  change clog a (test m ψ) = clog b (test m ψ)
  rw [clog_def, clog_def]
  apply integralZ_congr
  intro v _
  have e : KC.phase (a+g v) = KC.phase (b+g v) := by
    rw [KC.phase_add, KC.phase_add, h]
  dsimp only
  rw [periodic_eq (periodic_test hp ψ) e]

end

theorem circle_mul (m : K → KC) (c : KC) :
    ∫ᶻ t, m t * c ∂circleZ = integralZ circleZ m * c := by
  simp only [mul_comm _ c]
  exact circleZ_smul c m

theorem clog_mul (a : K) (m : K → KC) (c : KC) :
    clog a (fun t => m t * c) = clog a m * c := by
  rw [clog_def, clog_def, ← circle_mul]
  exact integralZ_congr (fun _ _ => (smul_mul_assoc ..).symm)

def char (k t : K) := KC.phase (-(k*t))

theorem char_add (k t u : K) : char k (t+u) = char k t * char k u := by
  rw [char, mul_add, neg_add, KC.phase_add]
  rfl

theorem cosine (t : K) :
    KC.phase t + KC.phase (-t) = KC.ofK (K.cos t) * 2 := by
  rw [mul_two]
  apply KC.ext
  · simp only [KC.add_re, KC.ofK_re, KC.phase_re, K.cos_neg]
  · simp only [KC.add_im, KC.ofK_im, KC.phase_im, K.sin_neg, add_neg_cancel, add_zero]

theorem H_char (k t : K) :
    H t • char k t = char k t - (char (k-1) t + char (k+1) t) * 2⁻¹ := by
  have e : char (k-1) t + char (k+1) t =
      (KC.phase t + KC.phase (-t)) * char k t := by
    simp only [char]
    rw [add_mul (KC.phase t), ← KC.phase_add, ← KC.phase_add,
      sub_mul, add_mul, one_mul, neg_sub, sub_eq_add_neg,
      neg_add, add_comm (-(k*t)) (-t)]
  rw [e, cosine, mul_right_comm _ (2:KC), mul_inv_cancel_right₀ two_ne_zero,
    H, sub_smul, one_smul, KC.smul_def]

theorem clog_H_char (k a : K) :
    clog a (fun t => H t • char k t) =
    clog a (char k) - (clog a (char (k-1)) + clog a (char (k+1))) / 2 := by
  simp only [clog_def, H_char, smul_sub, ← smul_mul_assoc, smul_add,
    integralZ_sub, circle_mul, integralZ_add, div_eq_mul_inv]

theorem lifts_char (k : K) : Lifts (char k) :=
  ((LiftsOn.const k).mul .id).neg.phase

section

variable [ElemTheory] [IntegrationTheory] [GenericTheory]

theorem clog_char_zero (hj : Estimate) {k : K} (hk : IntK k) :
    clog 0 (char k) = coefClog 0 k := by
  refine eq_of_price (fun p => ?_)
  have hp : PeriodicAngle (char k) := PeriodicAngle.phase.comp_neg.comp_mul hk
  have h := clog_approx hj hp (lifts_char k)
    (show Price 0 (char k) from fun _ => .phase _) (mon_pos p) (.mon p) 0
  simp only [add_zero, sub_zero] at h
  exact h.sub_trans (hj hk (mon_pos p) (.mon p))

theorem clog_mode (hj : Estimate) {k : K} (hk : IntK k) (a : K) :
    clog a (char k) = coefClog a k := by
  have e : clog a (char k) = clog 0 (fun t => char k t * char k a) := by
    rw [clog_def, clog_def]
    exact integralZ_congr fun v _ => by rw [zero_add, add_comm, char_add]
  rw [e, clog_mul, clog_char_zero hj hk, coefClog, mul_zero, neg_zero, KC.phase_zero,
    smul_mul_assoc, one_mul]
  rfl

theorem clog_H_mode (hj : Estimate) {k : K} (hk : IntK k) (a : K) :
    clog a (fun t => H t • char k t) = coefHitLog a k := by
  rw [clog_H_char, clog_mode hj hk, clog_mode hj (hk.sub .one), clog_mode hj (hk.add .one)]
  rfl

theorem hitLog_mode (hj : Estimate) {k : K} (hk : IntK k) (a ψ : K) :
    hitLog a (fun t => KC.phase (k*t)) ψ = coefHitLog a k * KC.phase (k*ψ) := by
  rw [hitLog, ← clog_H_mode hj hk, ← clog_mul]
  refine congrArg (clog a) (funext fun t => ?_)
  rw [smul_mul_assoc, char, ← KC.phase_add, mul_sub, neg_add_eq_sub, H]

end

theorem clog_swap [IntegrationTheory] [GenericTheory]
    {f : K → K → KC} (hf : Lifts (Function.uncurry f)) (a : K) :
    ∫ᶻ x, clog a (f x) ∂circleZ = clog a (fun t => ∫ᶻ x, f x t ∂circleZ) := by
  simp only [clog_def, ← integralZ_smul]
  exact integralZ_swap_finite ((LiftsOn.id.snd.post lifts_clogWeight).smul
    ((LiftsOn.id.fst.pair ((LiftsOn.const a).add (LiftsOn.id.snd.post lifts_g))).post hf))

theorem clog_mode_swap [IntegrationTheory] [GenericTheory]
    {f : K → K → KC} (hf : Lifts (Function.uncurry f)) (a k : K) :
    modeZ (fun x => clog a (f x)) k =
      clog a (fun t => modeZ (fun x => f x t) k) := by
  have e : Lifts (Function.uncurry (fun x t => f x t * char k x)) :=
    hf.mul (LiftsOn.id.fst.post (lifts_char k))
  have h (m : K → KC) : modeZ m k = ∫ᶻ x, m x * char k x ∂circleZ :=
    integralZ_congr fun x _ => mul_comm (char k x) (m x)
  simp only [h, ← clog_mul]
  exact clog_swap e a

theorem mode_smul (m : K → KC) (k c : K) :
    modeZ (fun x => c • m x) k = c • modeZ m k := by
  rw [modeZ, modeZ, ← integralZ_smul]
  exact integralZ_congr (fun _ _ => smul_comm ..)

section

variable [ElemTheory] [IntegrationTheory] [GenericTheory]

theorem modeZ_hitLog (hj : Estimate) {k : K} (hk : IntK k)
    {m : K → KC} (hp : PeriodicAngle m) (hm : Lifts m) (a : K) :
    modeZ (hitLog a m) k = coefHitLog a k * modeZ m k := by
  have hf : Lifts (Function.uncurry (test m)) :=
    (LiftsOn.id.snd.post lifts_H).smul ((LiftsOn.id.fst.sub LiftsOn.id.snd).post hm)
  change modeZ (fun x => clog a (test m x)) k = _
  rw [clog_mode_swap hf, ← clog_H_mode hj hk, ← clog_mul]
  refine congrArg (clog a) (funext fun t => ?_)
  change modeZ (fun x => H t • m (x-t)) k = _
  rw [mode_smul, smul_mul_assoc]
  simp only [sub_eq_add_neg]
  rw [modeZ_translate hp hm (-t) hk, mul_neg, char]

end

/-! ### The constant mode -/

theorem coefHitLog_const (a : K) : coefHitLog a 0 = KC.ofK (K.cos a / 2) := by
  simp only [coefHitLog, coefClog, zero_sub, zero_add, abs_neg, abs_one, zero_mul,
    neg_mul, neg_neg, one_mul, abs_zero, mul_zero, inv_zero, neg_zero, zero_smul, mul_one]
  rw [← smul_add, cosine, KC.smul_def]
  push_cast
  ring

def Hmean (a : K) :=
  ∫ᶻ v, clogWeight v * H (a+g v) ∂circleZ

section
variable {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]

theorem hitLog_const_aux (a : K) (x : A) (ψ : K) :
    hitLog a (fun _ => x) ψ = Hmean a • x := by
  rw [hitLog, clog_def, Hmean, ← integralZ_smul_const]
  exact integralZ_congr fun v _ => (mul_smul ..).symm
end

section

variable [ElemTheory] [IntegrationTheory]

theorem H_integral : integralZ circleZ H = 1 := by
  have e := subst_g (LiftsOn.const (1:K))
  simpa only [smul_eq_mul, mul_one, circleZ_const] using e

theorem Hmean_eq [GenericTheory] (hj : Estimate) (a : K) : Hmean a = K.cos a / 2 := by
  have e := hitLog_mode hj .zero a 0
  simpa only [zero_mul, KC.phase_zero, hitLog_const_aux, coefHitLog_const, KC.smul_def,
    mul_one, KC.ofK_inj] using e

variable {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]

theorem hit_const (x : A) (ψ : K) :
    hit (fun _ => x) ψ = x := by
  change (∫ᶻ t, H t • x ∂circleZ) = x
  rw [integralZ_smul_const, H_integral, one_smul]

variable [GenericTheory]

theorem hitLog_const (hj : Estimate) (a : K) (x : A) (ψ : K) :
    hitLog a (fun _ => x) ψ = (K.cos a / 2) • x := by
  rw [hitLog_const_aux, Hmean_eq hj]

theorem thruDelay_const (hj : Estimate) (x : A) (ψ : K) :
    thruDelay (fun _ => x) ψ = (1/2:K) • x := by
  rw [thruDelay, hitLog_const hj, hitLog_const hj, hit_const, K.cos_zero, K.cos_pi,
    ← sub_smul, ← sub_smul]
  exact congrArg (· • x) (by ring)

theorem flatDelay_const (hj : Estimate) (ℓ : K) (a b : Bowl) (x : A) (ψ : K) :
    flatDelay ℓ a b (fun _ => x) ψ = flatMean ℓ a b • x := by
  have e : (1/2:K) • x - x = (-1/2:K) • x := by
    rw [show (-1/2:K) = 1/2-1 by ring, sub_smul, one_smul]
  rw [flatDelay, hit_const, hitLog_const hj, K.cos_zero, e, flatMean]
  split
  · rw [sub_smul]
  · rename_i hab
    rw [hitLog_const hj, ← add_smul, ← sub_smul]
    have hn : a.span b ≠ 0 := mt (span_eq_zero ..).mp hab
    refine congrArg (· • x) ?_
    rw [K.log_div hn two_ne_zero, ← (root_spec a b).2.2,
      mul_div_cancel_right₀ _ hn, sin_sq]
    ring

end

/-! ### The hit-log multiplier when the roots coincide -/

theorem coefClog_zero (k : K) :
    coefClog 0 k = KC.ofK (-(2*|k|)⁻¹) := by
  rw [coefClog, mul_zero, neg_zero, KC.phase_zero, KC.smul_def, mul_one]

theorem coefClog_neg (k : K) : coefClog 0 (-k) = coefClog 0 k := by
  rw [coefClog_zero, coefClog_zero, abs_neg]

theorem coefHitLog_neg (k : K) : coefHitLog 0 (-k) = coefHitLog 0 k := by
  rw [coefHitLog, coefHitLog, ← neg_add' k, show -k + 1 = -(k-1) by rw [neg_sub, neg_add_eq_sub],
    coefClog_neg, coefClog_neg, coefClog_neg, add_comm]

theorem coefHitLog_pos {k : K} (hk : 1 < k) :
    coefHitLog 0 k = KC.ofK (1/(2 * k * (k^2-1))) := by
  have h0 := zero_lt_one.trans hk
  have hm := sub_pos.mpr hk
  have hp := add_pos h0 zero_lt_one
  rw [coefHitLog, coefClog_zero, coefClog_zero, coefClog_zero,
    abs_of_pos h0, abs_of_pos hm, abs_of_pos hp,
    ← KC.ofK_add, ← KC.ofK_ofNat, ← KC.ofK_div, ← KC.ofK_sub]
  apply congrArg
  rw [show k^2-1 = (k-1)*(k+1) by ring]
  field_simp
  ring

theorem coefHitLog_zero {k : K} (hk : 2 ≤ |k|) :
    coefHitLog 0 k = KC.ofK (1/(2 * |k| * (k^2-1))) := by
  have e : coefHitLog 0 k = coefHitLog 0 |k| := by
    rcases le_total 0 k with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h, coefHitLog_neg]
  rw [e, coefHitLog_pos (one_lt_two.trans_le hk), sq_abs]

/-! ## Norm bounds

Use that the kernel is bounded above, and has mean zero. -/

theorem log_X_le (v : K) : K.log |X v| ≤ 1 := by
  have hX : |X v| ≤ 2 := by
    rw [X, abs_mul, abs_of_pos zero_lt_two]
    exact mul_le_of_le_one_right zero_le_two (K.abs_sin_le_one _)
  rcases (abs_nonneg (X v)).eq_or_lt with h | h
  · rw [← h, K.log_zero]
    exact zero_le_one
  have e := K.add_one_le_exp (.log |X v|)
  rw [K.exp_log h] at e
  exact le_of_add_le_add_right ((e.trans hX).trans_eq one_add_one_eq_two.symm)

theorem weight_upper (v : K) : clogWeight v ≤ 2 :=
  (mul_le_of_le_one_right (H_nonneg v) (log_X_le v)).trans (H_le v)

theorem abs_weight (v : K) : |clogWeight v| ≤ 4-clogWeight v :=
  abs_le.mpr ⟨by rw [neg_sub]; exact sub_le_self _ (by norm_num),
    le_sub_iff_add_le.mpr ((add_le_add (weight_upper v) (weight_upper v)).trans_eq (by ring))⟩

section

variable [ElemTheory] [IntegrationTheory] [GenericTheory]

theorem env_integral (hj : Estimate) (B : K) :
    (∫ᶻ v, (4-clogWeight v) * (2*B) ∂circleZ) = 8*B := by
  rw [integralZ_mul_const, integralZ_sub, circleZ_const, mean_weight hj, sub_zero]
  ring

theorem norm_hitLog_le (hj : Estimate) {m : K → KC} {B : K}
    (hm : Lifts m) (h : ∀ x, (m x).abs ≤ B) (a ψ : K) :
    (hitLog a m ψ).abs ≤ 8*B := by
  let w t := H t • m (ψ-t)
  have hw : Lifts w := lifts_H.smul (((LiftsOn.const ψ).sub .id).post hm)
  have hb t : (w t).abs ≤ 2*B := by
    dsimp only [w]
    rw [KC.smul_def, KC.abs_mul, KC.abs_ofK, abs_of_nonneg (H_nonneg _)]
    exact mul_le_mul (H_le _) (h _) (KC.abs_nonneg _) zero_le_two
  have hf := (lifts_clogWeight.smul
    (((LiftsOn.const a).add lifts_g).post hw)).restrict circleZ.set
  rw [← env_integral hj]
  change (clog a w).abs ≤ _
  rw [clog_def]
  refine (norm_integralZ_le_integralZ_norm hf.integrableZ).trans ?_
  refine integralZ_mono hf.norm.integrableZ
    (((LiftsOn.const _).sub (lifts_clogWeight.restrict _)).mul (.const _)).integrableZ
    (fun v _ => ?_)
  rw [KC.smul_def, KC.abs_mul, KC.abs_ofK]
  exact mul_le_mul (abs_weight v) (hb _) (KC.abs_nonneg _)
    ((abs_nonneg _).trans (abs_weight v))

theorem abs_hitLog_le (hj : Estimate) {m : K → K} {B : K}
    (hm : Lifts m) (h : ∀ x, |m x| ≤ B) (a ψ : K) :
    |hitLog a m ψ| ≤ 8*B := by
  have hc := norm_hitLog_le hj hm.ofK (B := B) (fun x => by rw [KC.abs_ofK]; exact h x) a ψ
  have e : hitLog a m ψ • (1:KC) = hitLog a (fun t => KC.ofK (m t)) ψ := by
    rw [hitLog, hitLog, clog_def, clog_def, ← integralZ_smul_const]
    refine integralZ_congr fun _ _ => ?_
    rw [smul_eq_mul, smul_eq_mul, mul_smul, mul_smul, KC.smul_def (m _), mul_one]
  rwa [← e, KC.smul_def, mul_one, KC.abs_ofK] at hc

end

omit [Zoom] in
theorem of_estimate [ElemTheory] [ArcTheory] [IntegrationTheory] [GenericTheory]
    (hj : ∀ [Zoom], Estimate) : CLogTheory where
  span_nonneg := span_nonneg
  span_eq_zero := span_eq_zero
  root_spec := root_spec
  sep_eq := sep_eq
  root_arc := root_arc
  root_lifts_post := root_lifts_post
  price_clipL := price_clipL
  arc_clipL := arc_clipL
  price_clipL_sub := price_clipL_sub
  lifts_clipL := lifts_clipL
  periodic_roundSin := periodic_roundSin
  periodic_flatReg := periodic_flatReg
  periodic_thruReg := periodic_thruReg
  lifts_clogWeight := lifts_clogWeight
  lifts_clog := lifts_clog
  lifts_hitLog := lifts_hitLog
  price_clog := price_clog
  clog_approx := clog_approx hj
  flatDelay_approx := flatDelay_approx hj
  thruDelay_approx := thruDelay_approx hj
  hitLog_congr := hitLog_congr
  clog_mode := clog_mode hj
  hitLog_mode := hitLog_mode hj
  modeZ_hitLog := modeZ_hitLog hj
  hit_const := hit_const
  hitLog_const := hitLog_const hj
  coefHitLog_zero := coefHitLog_zero
  flatDelay_const := flatDelay_const hj
  thruDelay_const := thruDelay_const hj
  abs_hitLog_le := abs_hitLog_le hj
  norm_hitLog_le := norm_hitLog_le hj

/-! ## Input from Jensen -/

open WGeo

theorem round_eq (ε t : K) : roundSin ε t = logRing 1 (-1) ε t := by
  have e : (1 - KC.phase t).normSq = (2*K.sin (t/2))^2 := by
    rw [KC.normSq_apply, KC.sub_re, KC.sub_im, KC.one_re, KC.one_im,
      KC.phase_re, KC.phase_im, mul_pow, sin_sq]
    linear_combination K.sin_sq_add_cos_sq t
  rw [logRing, mul_neg, mul_one, ← sub_eq_add_neg, e]
  rfl

theorem ring_eq [Jensen] {k : K} (hk : IntK k) :
    ringCoef 1 (-1) 0 k = coefClog 0 k := by
  have hr : ringRadius 1 (-1) 0 = 1 := by rw [Jensen.ringRadius_zero]; simp
  have hp : ringPoint 1 (-1) 0 = 1 := by rw [ringPoint, hr]; simp
  have hd : discMode 1 k = 1 := by
    simpa using Jensen.discMode_phase zero_lt_one le_rfl hk 0
  rw [ringCoef, hr, K.log_one, hp, hd, coefClog, mul_zero, neg_zero, KC.phase_zero]
  split
  · rename_i h; simp [h]
  · rfl

theorem estimate [Jensen] : Estimate := by
  intro p ε k hk he hp
  have e :
      ∫ᶻ t, roundSin ε t • KC.phase (-(k*t)) ∂circleZ =
      modeZ (fun t => KC.ofK (logRing 1 (-1) ε t)) k :=
    integralZ_congr fun _ _ => by rw [round_eq, KC.smul_def, smul_eq_mul, mul_comm]
  rw [e, Jensen.modeZ_logRing _ _ he hk, ← ring_eq hk]
  have h := Jensen.ringCoef_error 1 (-1) ε hk
  rw [KC.abs_neg, max_self, KC.abs_one, one_mul] at h
  exact price_norm_iff.mp (hp.abs.of_le (KC.abs_nonneg _) h)

omit [Zoom] in
public theorem makeCLogTheory
    [ElemTheory] [ArcTheory] [IntegrationTheory] [GenericTheory] [Jensen] : CLogTheory :=
  of_estimate estimate

end

public section

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Wave.Mem.CLogProof.makeCLogTheory

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.CLogProof
