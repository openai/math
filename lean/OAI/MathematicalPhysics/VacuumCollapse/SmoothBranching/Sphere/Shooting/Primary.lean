module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Shooting.Turn

/-!
# Interior estimates and primary shooting to the first horizon

For a successful incoming primary run (first horizon reached, k strictly
negative up to and including the horizon), derive estimates depending only
on the final rate κ, for packets in the primary energy band. In particular,
if it is at least half the scale of our shot family (squared energies between
3 and 3 plus scale squared),

* |k| ≳ κ+|q| through the run;
* length comparable to log(1/κ) up to additive constants.

V C5, SB Xb1. Here we derive these estimates using moment inequalities, the
constraints and mass monotonicity to control G and N, and an identity for k'
which gives both the upper and lower length estimates.

Then assemble the interior solver in the `Launch` namespace, joining the
turn to a horizon-reaching wave. Prove:
* Success is open. Smooth dependence on parameters (low regularity of
  profiles at large-rate horizons, but still smooth peak states).
* Success on the bottom of the parameter strip (empty solution). The top
  has no successes of rate above the target.
* Successes with rate at least the target form a closed set. This uses the
  estimates and continuation criteria for both stages of the shot.

The path crossing consequence comes later.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Shooting

set_option autoImplicit false

@[expose] public section

noncomputable section

open Set Filter Topology MeasureTheory
open scoped ContDiff unitInterval FastInstances FastInstances.Normed Normed

open scoped RealArith

namespace Point

variable {s : Point}

/-- A linear moment inequality in terms of D, C, J, by checking it on
monodirectional densities. -/
lemma Good.linear (h : s.Good) (d c j : ℝ)
    (hp : ∀ z, s.f z ≠ 0 → 0 ≤ d + c*z^2 + j*(z^4/4)) :
    0 ≤ d*s.D + c*s.C + j*s.J := by
  rw [h.D_eq,h.C_eq,h.J_eq,← box.int_smul,← box.int_smul,← box.int_smul,
    ← map_add,← map_add]
  apply box.int_nn
  intro z
  simp only [ContinuousMap.add_apply, ContinuousMap.smul_apply, ContinuousMap.mul_apply,
    ContinuousMap.pow_apply, h.eval,smul_eq_mul, show box.arg z = z from rfl]
  by_cases hz : s.f z = 0
  · simp [s.den_zero hz]
  rarith [(hp _ hz) * (s.den_nonneg (z := z) z.prop.1)]

def V (s : Point) := -2*s.q

open Radial Primary

variable (s)

lemma N_eq : s.N = s.J - s.V^2/4*s.D := by unfold N V; rarith
lemma W_eq : s.W = s.C - s.V*s.D := by unfold W V; rarith
lemma G_eq' : s.G = 2*s.l + s.V*s.l^2 := by unfold G p V; rarith

lemma label (z : ℝ) (hz : z ≠ 0) : energy s.q z * z = (z^2 + s.V)/2 := by
  rw [energy_mul _ hz,V]
  rarith

variable {s} {p : Plane}

lemma Lock.k_eq (h : s.Lock) : s.k = -1 - s.V*s.l + s.N := by
  rw [h.stride,x_eq,V]
  rarith

/-- A useful identity, especially with energies close to √3. -/
lemma Lock.curvature (h : s.Lock) :
    (1+s.N)*s.dk = (1-s.N)^2 + 3*s.V*s.D + 3*s.V*s.N*s.l^2 + s.N*(3*s.C-s.N) := by
  unfold dk
  rarith [h.balance,s.G_eq' * s.N,s.W_eq]

structure Incoming (s : Point) (p : Plane) : Prop where
  good : s.Good
  lock : s.Lock
  k : s.k < 0
  q : s.q ≤ 0
  prim : ∀ z, s.f z ≠ 0 → energy s.q z ∈ prim p

/-! ### Moment inequalities -/

namespace Incoming

lemma V (h : s.Incoming p) : 0 ≤ s.V := by rw [Point.V]; rarith [h.q]

lemma C (h : s.Incoming p) : s.C ≤ 16*s.D := by
  suffices 0 ≤ 16*s.D + -1*s.C + 0*s.J by rarith [this]
  apply h.good.linear

  intro z hn
  have hz := (h.good.support z hn).1
  have he := (prim_lo p (h.prim _ hn)).2
  have hl : z ≤ 4 := by rarith [he*hz,s.label _ hz.ne',h.V,sq_nonneg (z-4)]
  rarith [hl,hz*hl]

private lemma sign_weight {z e v : ℝ} (he : 0 ≤ e) (hz : 0 < z) (he' : 3 < e^2)
    (hw : e*z = (z^2 + v)/2) :
    max 3 v * (z^2-v) ≤ 2*(z^4/4 - v^2/4) := by
  rcases le_total (z^2) v with h|h
  · rarith [h * le_max_right 3 v, sq_nonneg (z^2-v)]
  have hz' : e ≤ z := (mul_le_mul_iff_of_pos_right hz).mp (by rarith [h,hw])
  have : max 3 v ≤ (z^2+v)/2 := max_le (by rarith [hw,he*hz',he']) (by rarith [h])
  rarith [this*h]

lemma sign (h : s.Incoming p) : max 3 s.V * s.W ≤ 2*s.N := by
  rw [W_eq,N_eq]
  let m := max 3 s.V
  change m * _ ≤ _
  suffices 0 ≤ (m*s.V - s.V^2/2)*s.D + -m*s.C + 2*s.J by rarith [this]
  apply h.good.linear
  intro z hn
  have hz := (h.good.support z hn).1
  have he := h.prim _ hn
  unfold m
  rarith [sign_weight (prim_pos p he).le hz (prim_sq p he).1 (s.label _ hz.ne')]

lemma N_upper (h : s.Incoming p) : s.N ≤ (3 + scale p ^ 2)*s.C := by
  rw [N_eq]
  suffices 0 ≤ s.V^2/4*s.D + (3 + scale p ^ 2)*s.C + -1*s.J by rarith [this]
  apply h.good.linear
  intro z hn
  have hz := (h.good.support z hn).1
  have he := (prim_sq p (h.prim _ hn)).2
  rarith [congrArg (·^2) (s.label _ hz.ne'),he * sq_nonneg z,h.V * sq_nonneg z,sq_nonneg s.V]

lemma N_upper' (h : s.Incoming p) : s.N ≤ 4*s.C := by
  have h1 : scale p ^ 2 ≤ 1 := by
    rarith [pow_le_pow_left₀ (scale_pos p).le (scale_lt p).le 2]
  rarith [h.N_upper,h1*s.C_nn]

lemma N_lower (h : s.Incoming p) :
    3*s.C - s.N ≤ s.V/2*s.C + s.V^2/2*s.D := by
  rw [N_eq]
  suffices 0 ≤ s.V^2/4*s.D + (s.V/2-3)*s.C + 1*s.J by rarith [this]
  apply h.good.linear
  intro z hn
  have hz := (h.good.support z hn).1
  have he := (prim_sq p (h.prim _ hn)).1
  rarith [congrArg (·^2) (s.label _ hz.ne'),he * sq_nonneg z]

lemma l_ne (h : s.Incoming p) : s.l ≠ 0 := by
  intro he
  have hg : s.G = 0 := by rw [G,he]; rarith
  have hw : s.W = 1 := by rarith [hg,h.lock.balance,he*s.N]
  have hs := h.sign
  rw [hw] at hs
  rarith [hs,le_max_left 3 s.V,h.k,h.lock.k_eq,he*s.V]

end Incoming

/-! ### With positive expansion and nonnegative mass -/

structure Interior (s : Point) (p : Plane) : Prop extends s.Incoming p where
  q_lower : -4 ≤ s.q
  l : 0 < s.l
  G : s.G ≤ 1

namespace Interior

lemma positive (h : s.Interior p) : s.Positive := ⟨h.l,by rw [Point.p]; rarith [h.q*h.l]⟩

lemma V_upper (h : s.Interior p) : s.V ≤ 8 := by rw [V]; rarith [h.q_lower]

lemma l_upper (h : s.Interior p) : s.l ≤ 1/2 := by
  rarith [h.G,s.G_eq',h.toIncoming.V * sq_nonneg s.l]

lemma Vl (h : s.Interior p) : s.V*s.l ≤ 4 := by
  rarith [h.toIncoming.V * h.l_upper,h.V_upper]

lemma N_nn (h : s.Interior p) : 0 ≤ s.N := by
  by_contra! hn
  have hw : 0 ≤ s.W := by rarith [h.lock.balance,h.G,h.l*hn]
  rarith [h.toIncoming.sign,hn,hw,hw * le_max_left 3 s.V]

lemma N_lt (h : s.Interior p) : s.N < 5 := by rarith [h.lock.k_eq,h.k,h.Vl]

lemma k_lower (h : s.Interior p) : -5 ≤ s.k := by rarith [h.lock.k_eq,h.N_nn,h.Vl]

/-- Tightening at a horizon. -/
lemma root (h : s.Interior p) (he : s.q = 0) : -1 ≤ s.k ∧ 1/6 < s.l := by
  have hv : s.V = 0 := by rw [V,he,mul_zero]
  have hb := h.lock.balance
  have hn := h.toIncoming.N_lower
  have hk := h.lock.k_eq
  rw [W_eq,G_eq'] at hb
  rw [hv] at hb hn hk
  constructor
  · rarith [hk,h.N_nn]
  · have h1 : s.N < 1 := by rarith [hk,h.k]
    rarith [hb,hn,h1,h1*h.l]

lemma dk_lower (h : s.Interior p) : s.V/1000 - 10*scale p ^ 2 ≤ s.dk := by
  -- Curvature identity. If N is small use the first square; otherwise use
  -- the VD term.
  have hv := h.toIncoming.V
  have hd : s.V/100 ≤ (1-s.N)^2 + 3*s.V*s.D := by
    rcases le_total s.N (1/2) with hn|hn
    · rarith [h.V_upper, sq_nonneg (1/2-s.N),hn,hv*s.D_nn]
    · have hl : 1/128 ≤ s.D := by rarith [hn,h.toIncoming.N_upper',h.toIncoming.C]
      rarith [hv*hl,hv,sq_nonneg (1-s.N)]
  have he : -(2*scale p ^ 2) ≤ 3*s.C-s.N := by
    rcases le_total s.C 2 with hc|hc
    · rarith [h.toIncoming.N_upper,hc * sq_nonneg (scale p)]
    · rarith [h.N_lt,hc,sq_nonneg (scale p)]
  have hp : 0 < 1+s.N := by rarith [h.N_nn]
  apply (mul_le_mul_iff_of_pos_left hp).mp
  rarith [h.lock.curvature,hv*h.N_lt,hv,hd,he*h.N_nn,
    (mul_nonneg hv h.N_nn) * sq_nonneg s.l,h.N_nn * sq_nonneg (scale p),sq_nonneg (scale p)]

lemma dk_upper (h : s.Interior p) : s.dk ≤ (s.V-s.k)*(20+100*s.D) := by
  have hv := h.toIncoming.V
  have hs : 0 ≤ s.V-s.k := by rarith [hv,h.k]
  have hsq : (1-s.N)^2 ≤ 4*(s.V-s.k) := by
    rcases le_total s.N 1 with hn|hn
    · rarith [hn*h.N_nn,hn,h.lock.k_eq,hv,hv*h.l]
    · rarith [hn*h.N_lt,h.lock.k_eq,hv,hv*h.l_upper,h.k]
  have he : 3*s.C-s.N ≤ 12*s.V*s.D := by
    rarith [h.toIncoming.N_lower,hv*h.toIncoming.C,(mul_nonneg hv s.D_nn)*h.V_upper]
  have hl : s.N*s.l^2 ≤ 2 := by
    rarith [h.N_lt*sq_nonneg s.l,h.l*h.l_upper,h.l_upper]
  have hd : (1+s.N)*s.dk ≤ (s.V-s.k)*(20+100*s.D) := by
    rarith [h.lock.curvature,hsq,hv*hl,he*h.N_nn,(mul_nonneg hv s.D_nn)*h.N_lt,
      h.k,hv,h.k*s.D_nn,hv*s.D_nn]
  rcases le_total 0 s.dk with hk|hk
  · rarith [hd,hk*h.N_nn]
  · rarith [hk,hs,hs*s.D_nn]

end Interior
end Point

/-! ### Endpoint estimates -/

section

variable {a b : ℝ}

lemma mean_value (f : ℝ → ℝ) (P : ℝ → Prop) (hab : a < b)
    (cf : ContinuousOn f (Icc a b))
    (h : ∀ x ∈ Ioo a b, ∃ v, HasDerivAt f v x ∧ P v) :
    ∃ v, f b - f a = v * (b-a) ∧ P v := by
  choose! v hv hp using h
  obtain ⟨x,hx,he⟩ := exists_hasDerivAt_eq_slope f v hab cf hv
  exact ⟨_, (eq_div_iff (sub_pos.mpr hab).ne').mp he |>.symm,hp x hx⟩

lemma lower_bound (f : ℝ → ℝ) (d : ℝ) (hab : a ≤ b)
    (cf : ContinuousOn f (Icc a b))
    (h : ∀ x ∈ Ioo a b, ∃ v, HasDerivAt f v x ∧ d ≤ v) :
    d * (b-a) ≤ f b - f a := by
  rcases hab.eq_or_lt with rfl|hlt
  · simp
  · obtain ⟨v,he,hv⟩ := mean_value f (d ≤ ·) hlt cf h
    rarith [he,hv*hab]

lemma upper_bound (f : ℝ → ℝ) (d : ℝ) (hab : a ≤ b)
    (cf : ContinuousOn f (Icc a b))
    (h : ∀ x ∈ Ioo a b, ∃ v, HasDerivAt f v x ∧ v ≤ d) :
    f b - f a ≤ d * (b-a) := by
  rcases hab.eq_or_lt with rfl|hlt
  · simp
  · obtain ⟨v,he,hv⟩ := mean_value f (· ≤ d) hlt cf h
    rarith [he,hv*hab]

lemma lower_slope (f : ℝ → ℝ) (d : ℝ) (hab : a ≤ b)
    (h : ∀ x ∈ Icc a b, ∃ v, HasDerivAt f v x ∧ d ≤ v) :
    d * (b-a) ≤ f b - f a :=
  lower_bound f d hab (fun x hx =>
    (h x hx).choose_spec.1.continuousAt.continuousWithinAt)
    (fun x hx => h x (Ioo_subset_Icc_self hx))

lemma upper_slope (f : ℝ → ℝ) (d : ℝ) (hab : a ≤ b)
    (h : ∀ x ∈ Icc a b, ∃ v, HasDerivAt f v x ∧ v ≤ d) :
    f b - f a ≤ d * (b-a) :=
  upper_bound f d hab (fun x hx =>
    (h x hx).choose_spec.1.continuousAt.continuousWithinAt)
    (fun x hx => h x (Ioo_subset_Icc_self hx))

lemma grow_pos (f : ℝ → ℝ) (hab : a < b)
    (h : ∀ x ∈ Icc a b, ∃ v, HasDerivAt f v x ∧ 0 < v) :
    f a < f b := by
  obtain ⟨v,he,hv⟩ := mean_value f (0 < ·) hab
    (fun x hx => (h x hx).choose_spec.1.continuousAt.continuousWithinAt)
    (fun x hx => h x (Ioo_subset_Icc_self hx))
  rarith [he,hv*hab]

end

/-! ### Mass -/

namespace Point

def hawking (s : Point) := (1-s.G) * Real.exp (-s.r)

variable {g : ℝ → Point} {y : ℝ}

lemma Rates.cont_mass (h : Rates g y) : ContinuousAt (fun t => (g t).hawking) y :=
  (continuousAt_const.sub ((continuousAt_const.mul h.cl).mul h.dp.continuousAt)).mul
    h.dr.continuousAt.neg.rexp

lemma Rates.d_mass (h : Rates g y) (hl : (g y).Lock) (hn : (g y).q ≠ 0) :
    HasDerivAt (fun t => (g t).hawking)
      (((g y).l*(g y).C + 2*(g y).p*(g y).D)*Real.exp (-(g y).r)) y := by
  convert! ((((h.dl_off hn).const_mul (2:ℝ)).mul h.dp).const_sub 1).mul
    h.dr.neg.exp using 1
  dsimp
  rw [hl.dp,dl,G]
  rarith

lemma Rates.dV (h : Rates g y) :
    HasDerivAt (fun t => (g t).V) (2*(g y).k) y := by
  convert! h.dq.const_mul (-2) using 1
  rarith

end Point

/-! ## Estimates along a successful run -/

open Primary

structure Inbound (p : Plane) (g : ℝ → Point) (c : ℝ) : Prop where
  lt : -4 < c
  core : (g (-4)).Core (-4)
  point {y : ℝ} : y ∈ Icc (-4) c → (g y).Incoming p
  run {y : ℝ} : y ∈ Icc (-4) c → Point.Run g y
  root : (g c).q = 0

namespace Inbound

variable {p : Plane} {g : ℝ → Point} {c y : ℝ}

lemma sub (hy : y ∈ Icc (-4) c) : Icc (-4) y ⊆ Icc (-4) c :=
  Icc_subset_Icc_right hy.2

lemma mid (hy : y ∈ Icc (-4) c) : Ioo (-4) y ⊆ Ico (-4) c :=
  fun _ h => ⟨h.1.le,h.2.trans_le hy.2⟩

lemma V_start (h : Inbound p g c) : (g (-4)).V = 8 := by rw [Point.V,h.core.q]; rarith
lemma V_end (h : Inbound p g c) : (g c).V = 0 := by rw [Point.V,h.root,mul_zero]

lemma q_mono (h : Inbound p g c) : StrictMonoOn (fun y => (g y).q) (Icc (-4) c) :=
  fun _ ha _ hb hab => grow_pos _ hab (fun _ hx =>
    let hx' := Icc_subset_Icc ha.1 hb.2 hx
    ⟨_,(h.run hx').dq,neg_pos.mpr (h.point hx').k⟩)

lemma q_neg (h : Inbound p g c) (hy : y ∈ Ico (-4) c) : (g y).q < 0 :=
  (h.q_mono (Ico_subset_Icc_self hy) (right_mem_Icc.mpr h.lt.le) hy.2).trans_eq h.root

lemma positive (h : Inbound p g c) (hy : y ∈ Icc (-4) c) : (g y).Positive := by
  have hl : 0 < (g y).l := by
    by_contra! hn
    obtain ⟨_,hx,he⟩ := intermediate_value_Icc' (f := fun x => (g x).l) hy.1
      (fun _ hz => (h.run (sub hy hz)).cl.continuousWithinAt)
      (show (0:ℝ) ∈ Icc _ _ from ⟨hn,h.core.positive.l.le⟩)
    exact (h.point (sub hy hx)).l_ne he
  exact ⟨hl,by rw [Point.p]; rarith [hl*(h.point hy).q]⟩

lemma G (h : Inbound p g c) (hy : y ∈ Icc (-4) c) : (g y).G ≤ 1 := by
  have hs := lower_bound (fun x => (g x).hawking) 0 hy.1
    (fun _ hx => (h.run (sub hy hx)).toRates.cont_mass.continuousWithinAt)
    (fun x hx => by
      have hx' := sub hy (Ioo_subset_Icc_self hx)
      refine ⟨_,(h.run hx').toRates.d_mass (h.point hx').lock (h.q_neg (mid hy hx)).ne,
        mul_nonneg ?_ (Real.exp_pos _).le⟩
      rarith [(h.positive hx').l * (g x).C_nn,(h.positive hx').p * (g x).D_nn])
  dsimp only [Point.hawking] at hs
  rw [h.core.G] at hs
  by_contra! hn
  rarith [hs,hn * Real.exp_pos (-(g y).r)]

lemma interior (h : Inbound p g c) (hy : y ∈ Icc (-4) c) : (g y).Interior p :=
  ⟨h.point hy,by
    have hs := h.q_mono.monotoneOn (left_mem_Icc.mpr h.lt.le) hy hy.1
    rarith [hs,h.core.q], (h.positive hy).l,h.G hy⟩

lemma r_upper (h : Inbound p g c) (hy : y ∈ Icc (-4) c) : (g y).r ≤ Real.log 4 := by
  have hs := upper_slope (fun x => (g x).r) 0 hy.1
    (fun _ hx => ⟨_,(h.run (sub hy hx)).dr, neg_nonpos.mpr (h.positive (sub hy hx)).l.le⟩)
  rw [h.core.r,neg_neg] at hs
  rarith [hs]

lemma r_lower (h : Inbound p g c) (hy : y ∈ Icc (-4) c) : -(y+4) ≤ (g y).r := by
  have hs := lower_slope (fun x => (g x).r) (-1) hy.1
    (fun _ hx => ⟨_,(h.run (sub hy hx)).dr,by rarith [(h.interior (sub hy hx)).l_upper]⟩)
  rw [h.core.r,neg_neg] at hs
  rarith [hs, Real.log_nonneg (show (1:ℝ) ≤ 4 by rarith)]

/-! ### Speed and length -/

lemma energy_mono (h : Inbound p g c) :
    AntitoneOn (fun y => (g y).k^2 - (g y).V^2/2000 + 10*scale p ^ 2*(g y).V) (Icc (-4) c) := by
  apply anti (convex_Icc ..)
  intro y hy
  have d := (h.run hy).toRates.dV
  refine ⟨_, (((h.run hy).dk.pow 2).sub ((d.pow 2).div_const 2000)).add (d.const_mul _), ?_⟩
  norm_num
  rarith [(h.point hy).k * (h.interior hy).dk_lower]

lemma speed (h : Inbound p g c) (hh : scale p ≤ -2*(g c).k)
    (hy : y ∈ Icc (-4) c) : (g y).k ≤ -((g y).V-(g c).k)/100 := by
  have hm := h.energy_mono hy (right_mem_Icc.mpr h.lt.le) hy.2
  dsimp at hm
  rw [h.V_end] at hm
  have hd : 10*scale p ^ 2 ≤ -(g c).k/10000 := by
    rarith [hh,scale_pos p,scale_pos p * scale_lt p]

  have he : (((g y).V-(g c).k)/100)^2 ≤ (-(g y).k)^2 := by
    rarith [hm, hd * (h.point hy).V,sq_nonneg ((g y).V+(g c).k),
      sq_nonneg (g y).V,sq_nonneg (g c).k]
  rarith [le_of_sq_le_sq he (neg_nonneg.mpr (h.point hy).k.le)]

lemma speed_scale (h : Inbound p g c) (hh : scale p ≤ -2*(g c).k)
    (hy : y ∈ Icc (-4) c) : (g y).k ≤ -(scale p/200) := by
  rarith [hh,h.speed hh hy,(h.point hy).V]

lemma length_scale (h : Inbound p g c) (hh : scale p ≤ -2*(g c).k) :
    (c+4)*scale p ≤ 800 := by
  have hs := upper_slope (fun x => (g x).V) (-(scale p/100)) h.lt.le
    (fun _ hx => ⟨_,(h.run hx).toRates.dV,by rarith [h.speed_scale hh hx]⟩)
  rw [h.V_end,h.V_start] at hs
  rarith [hs]

lemma finish (h : Inbound p g c) : (g c).Interior p := h.interior (right_mem_Icc.mpr h.lt.le)

lemma length_upper (h : Inbound p g c) (hh : scale p ≤ -2*(g c).k) :
    c ≤ 50*(10 - Real.log (-(g c).k)) := by
  have hs := upper_slope (fun x => Real.log ((g x).V - (g c).k)) (-1/50) h.lt.le
    (fun x hx => by
      have hp : 0 < (g x).V - (g c).k := by rarith [(h.point hx).V,h.finish.k]
      refine ⟨_, ((h.run hx).toRates.dV.sub_const _).log hp.ne', (div_le_iff₀ hp).mpr ?_⟩
      rarith [h.speed hh hx])
  rw [h.V_end,h.V_start,zero_sub] at hs
  rarith [hs,(h.finish.root h.root).1,
    Real.log_le_sub_one_of_pos (show 0 < 8 - (g c).k by rarith [h.finish.k])]

lemma size_pos (h : Inbound p g c) (hy : y ∈ Icc (-4) c) :
    0 < (g y).V - (g y).k := by rarith [(h.point hy).V,(h.point hy).k]

lemma length_lower (h : Inbound p g c) :
    -Real.log (-(g c).k) ≤ 100*(c+5) := by
  have hs := lower_bound (fun y => Real.log ((g y).V - (g y).k) - 100*(g y).l) (-100) h.lt.le
    (fun y hy => ((((h.run hy).toRates.dV.sub (h.run hy).dk).log
      (h.size_pos hy).ne').continuousAt.sub
      (continuousAt_const.mul (h.run hy).cl)).continuousWithinAt)
    (fun y hy => by
      have g' := h.run (Ioo_subset_Icc_self hy)
      have hp := h.size_pos (Ioo_subset_Icc_self hy)
      have qn := h.q_neg (Ioo_subset_Ico_self hy)
      refine ⟨_,((g'.toRates.dV.sub g'.dk).log hp.ne').sub
        ((g'.dl_off qn.ne).const_mul _),?_⟩
      dsimp
      rw [le_sub_iff_add_le,le_div_iff₀ hp,Point.dl]
      have hi := h.interior (Ioo_subset_Icc_self hy)
      have hl : (g y).l ^ 2 ≤ 1/4 := by rarith [hi.l*hi.l_upper,hi.l_upper]
      rarith [hi.dk_upper,hl*hp,hp,hi.toIncoming.V])
  rw [h.V_end,h.V_start,zero_sub,h.core.k,h.core.l] at hs
  rarith [hs,h.finish.l,Real.log_nonneg (show (1:ℝ) ≤ 8-(-4+1) by rarith)]

end Inbound

/-! ## The primary shooting family -/

section
variable {X : Type} [TopologicalSpace X] {a b : X → ℝ} {x : X} {P : X → ℝ → Prop}

lemma ev_seg (ha : ContinuousAt a x) (hb : ContinuousAt b x)
    (h : ∀ s ∈ uIcc (a x) (b x), ∀ᶠ z in 𝓝 (x,s), P z.1 z.2) :
    ∀ᶠ y in 𝓝 x, ∀ s ∈ uIcc (a y) (b y), P y s := by
  simp only [← segment_eq_uIcc,segment_eq_image,forall_mem_image] at *
  refine ev_compact isCompact_Icc (fun t ht => ?_)
  exact (continuousAt_fst.prodMk
    (((continuousAt_const.sub continuousAt_snd).smul (ha.comp (x := (x,t)) continuousAt_fst)).add
      (continuousAt_snd.smul (hb.comp (x := (x,t)) continuousAt_fst)))).eventually (h ht)

lemma ev_Icc (ha : ContinuousAt a x) (hb : ContinuousAt b x) (hab : a x ≤ b x)
    (h : ∀ s ∈ Icc (a x) (b x), ∀ᶠ z in 𝓝 (x,s), P z.1 z.2) :
    ∀ᶠ y in 𝓝 x, ∀ s ∈ Icc (a y) (b y), P y s :=
  (ev_seg (P := P) ha hb (by rwa [uIcc_of_le hab])).mono fun _ hy s hs => hy s (Icc_subset_uIcc hs)

end

lemma ev_stitch {X Y : Type} [TopologicalSpace X] {a b : X → ℝ} {x : X} {f g : X → Y}
    (ha : ContinuousAt a x) (hb : ContinuousAt b x)
    (he : a x = b x → f =ᶠ[𝓝 x] g) :
    let k := fun y => if a y ≤ b y then f y else g y
    (a x ≤ b x → k =ᶠ[𝓝 x] f) ∧ (b x ≤ a x → k =ᶠ[𝓝 x] g) := by
  intro k
  rcases lt_trichotomy (a x) (b x) with h|h|h
  · exact ⟨fun _ => (ha.eventually_lt hb h).mono fun _ hy => ite_eq_left hy.le,
      fun hn => (h.not_ge hn).elim⟩
  · have hk : k =ᶠ[𝓝 x] f :=
      (he h).mono fun y hy => by unfold k; split; rfl; exact hy.symm
    exact ⟨fun _ => hk,fun _ => hk.trans (he h)⟩
  · exact ⟨fun hn => (h.not_ge hn).elim, fun _ =>
      (hb.eventually_lt ha h).mono fun _ hy => ite_eq_right hy.not_ge⟩

lemma ev_fst_snd {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {x : X} {z : Z} {p : X × Z → Prop} (y : Y)
    (h : ∀ᶠ r in 𝓝 (x,z), p r) :
    ∀ᶠ r in 𝓝 ((x,y),z), p (r.1.1,r.2) := by
  have c : ContinuousAt (fun r => (r.1.1,r.2)) ((x,y),z) :=
    continuousAt_fst.fst.prodMk continuousAt_snd
  exact c.eventually h

lemma section_eq {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] {f g : X → Y → Z}
    {x : X} {y : Y} (he : Function.uncurry f =ᶠ[𝓝 (x,y)] Function.uncurry g) :
    f x =ᶠ[𝓝 y] g x :=
  (continuousAt_const.prodMk continuousAt_id).eventually he

namespace Launch

variable (L : Launch)

def base (p : Plane) := L.y p 3
def Ready (p : Plane) := L.Reach p 3

def tip : Wave L.n where
  s := 1
  sq := one_mul _
  base := L.base
  seed p := L.state p (L.base p)
  order := L.order

variable {L} {p : Plane} {y a t : ℝ}

lemma Ready.reach (h : L.Ready p) : L.Reach p 3 := h

lemma Ready.ev (h : L.Ready p) : ∀ᶠ r in 𝓝 p, L.Ready r :=
  (continuousAt_id.prodMk continuousAt_const).eventually h.reach.eventually

lemma Ready.cd (h : L.Ready p) : ContDiffAt ℝ L.n L.base p :=
  h.reach.cdY.comp (f := fun u => (u,(3:ℝ))) p (contDiffAt_id.prodMk contDiffAt_const)

lemma Ready.lt (h : L.Ready p) : -4 < L.base p := by
  rw [← L.y_zero p]
  exact L.clock.mono (L.zero p) h.reach (by rarith)

lemma Ready.here (h : L.Ready p) : L.Here p (L.base p) := h.reach.here

lemma Ready.q (h : L.Ready p) : (L.front p (L.base p)).q = -1 := by
  rw [base,h.reach.front]
  change (3:ℝ)-4 = _
  rarith

lemma Ready.overlap (h : L.Ready p) : L.Overlap p (L.base p) :=
  ⟨h.here, by rw [h.q]; constructor <;> rarith⟩

lemma Ready.good (h : L.Ready p) : L.tip.Good p where
  base := h.cd
  seed := h.overlap.high.comp (f := fun u => (u,L.base u)) (contDiffAt_id.prodMk h.cd)
  lock := h.ev.mono (fun _ hr => hr.overlap.lock)
  sign := mul_pos_of_neg_of_neg (show -(1:ℝ) < 0 by rarith) h.here.q_neg

lemma Ready.start (h : L.Ready p) : L.tip.Here p (L.base p) := h.good.here

lemma Ready.start_eq (h : L.Ready p) :
    L.tip.front p (L.base p) = L.state p (L.base p) := h.good.front

def after (L : Launch) (p : Plane) (y : ℝ) := (L.tip.front p y).o

lemma Ready.initial (h : L.Ready p) : L.after p (L.base p) = L.front p (L.base p) := by
  rw [after,h.start_eq,h.overlap.point]

lemma Ready.initial_q (h : L.Ready p) : (L.after p (L.base p)).q = -1 :=
  h.initial.symm ▸ h.q

lemma Ready.cont (h : L.Ready p) : ContinuousAt L.base p := h.cd.continuousAt

lemma Ready.fst (h : L.Ready p) (y : ℝ) :
    ContinuousAt (fun r => L.base r.1) (p,y) :=
  h.cont.comp (x := (p,y)) (f := Prod.fst) continuousAt_fst

lemma Ready.agree (h : L.Ready p) :
    Function.uncurry L.front =ᶠ[𝓝 (p,L.base p)] Function.uncurry L.after := by
  have g : ∀ᶠ r in 𝓝 (p,L.base p), ∀ s ∈ uIcc (L.base r.1) r.2,
      L.Overlap r.1 s ∧ L.tip.Here r.1 s := by
    refine ev_seg (h.fst _) continuousAt_snd ?_
    intro s hs
    have hs' : s = L.base p := by simpa using hs
    subst s
    exact ev_fst_snd _ (h.overlap.ev.and h.start.eventually)
  filter_upwards [g,continuousAt_fst.eventually h.ev] with r g hr
  have he := State.unique (fun s hs => (g s hs).1.run)
    (fun s hs => (g s hs).2.run_pos rfl) hr.start_eq.symm
    (fun s hs _ => (g s hs).1.here.q_neg.ne)
  rw [Function.uncurry, Function.uncurry,← (g _ right_mem_uIcc).1.point,he]
  rfl

/-- The incoming primary profile. -/
def incoming (L : Launch) (p : Plane) (y : ℝ) :=
  if y ≤ L.base p then L.front p y else L.after p y

lemma Ready.in_left (h : L.Ready p) (hy : y ≤ L.base p) :
    Function.uncurry L.incoming =ᶠ[𝓝 (p,y)] Function.uncurry L.front :=
  (ev_stitch (f := Function.uncurry L.front) (g := Function.uncurry L.after)
    continuousAt_snd (h.fst y) (fun (he : y = L.base p) => he.symm ▸ h.agree)).1 hy

lemma Ready.in_right (h : L.Ready p) (hy : L.base p ≤ y) :
    Function.uncurry L.incoming =ᶠ[𝓝 (p,y)] Function.uncurry L.after :=
  (ev_stitch (f := Function.uncurry L.front) (g := Function.uncurry L.after)
    continuousAt_snd (h.fst y) (fun (he : y = L.base p) => he.symm ▸ h.agree)).2 hy

/-! ### Successful shots

The rate κ of a successful shot is smooth in parameters, including at
large rates (where the profile through the root need not be smooth).
-/

structure Hit (L : Launch) (p : Plane) (y : ℝ) : Prop where
  ready : L.Ready p
  lt : L.base p < y
  here : L.tip.Here p y
  root : (L.after p y).q = 0
  negative : ∀ a ∈ Icc (L.base p) y, (L.after p a).k < 0

def Success (L : Launch) (p : Plane) := ∃ y, L.Hit p y
def c (L : Launch) (p : Plane) := Classical.epsilon (L.Hit p)
def peak (L : Launch) (p : Plane) := L.tip.front p (L.c p)
def κ (L : Launch) (p : Plane) := -(L.peak p).o.k

lemma Success.hit (h : L.Success p) : L.Hit p (L.c p) := Classical.epsilon_spec h
lemma Hit.success (h : L.Hit p y) : L.Success p := ⟨_,h⟩

lemma tip_seg (h : L.tip.Here p y) (ha : a ∈ Icc (L.base p) y) :
    L.tip.Here p a := h.seg (Icc_subset_uIcc ha)

lemma tip_run (h : L.tip.Here p y) : Point.Run (L.after p) y := (h.run_pos rfl).point

lemma tip_k (h : L.tip.Here p y) :
    ContinuousAt (fun r => (L.after r.1 r.2).k) (p,y) := State.cK h.cont

lemma Hit.k (h : L.Hit p y) : (L.after p y).k < 0 := h.negative _ ⟨h.lt.le,le_rfl⟩

lemma Hit.before (h : L.Hit p y) (ha : a ∈ Ico (L.base p) y) :
    (L.after p a).q < 0 := by
  rw [← h.root]
  refine grow_pos (fun x => (L.after p x).q) ha.2 (fun x hx => ?_)
  have ht := Icc_subset_Icc_left ha.1 hx
  exact ⟨_, (tip_run (tip_seg h.here ht)).dq,neg_pos.mpr (h.negative _ ht)⟩

lemma Hit.unique (h : L.Hit p y) (g : L.Hit p a) : y = a := by
  rcases lt_trichotomy y a with e|e|e
  · exact ((g.before ⟨h.lt.le,e⟩).ne h.root).elim
  · exact e
  · exact ((h.before ⟨g.lt.le,e⟩).ne g.root).elim

lemma Hit.eq (h : L.Hit p y) : L.c p = y := h.success.hit.unique h

namespace Success

lemma ready (h : L.Success p) : L.Ready p := h.hit.ready
lemma lt (h : L.Success p) : L.base p < L.c p := h.hit.lt

lemma persistence (h : L.Success p) :
    (∀ᶠ u in 𝓝 p, L.Success u) ∧ ContDiffAt ℝ L.n L.c p ∧ State.High L.n L.peak p := by
  obtain ⟨g,hg⟩ := h.hit.here.root h.hit.root h.hit.k.ne
  have hl : L.base p < g p := hg.eq.symm ▸ h.lt
  have hd : ∀ᶠ u in 𝓝 p, ∀ x ∈ Icc (L.base u) (g u), (L.after u x).k < 0 := by
    refine ev_Icc h.ready.cont hg.cd.continuousAt hl.le ?_
    rw [hg.eq]
    exact fun x hx => (tip_k (tip_seg h.hit.here hx)).eventually
      (gt_mem_nhds (h.hit.negative x hx))
  have ev : ∀ᶠ u in 𝓝 p, L.Hit u (g u) := by
    filter_upwards [h.ready.ev,h.ready.cont.eventually_lt hg.cd.continuousAt hl,hg.root,hd]
      with u r l e n
    exact ⟨r,l,e.1,e.2,n⟩
  exact ⟨ev.mono (fun _ e => e.success),
    hg.cd.congr_of_eventuallyEq (ev.mono fun _ e => e.eq),
    hg.high.congr (ev.mono fun u e => congrArg (L.tip.front u) e.eq)⟩

lemma ev (h : L.Success p) : ∀ᶠ u in 𝓝 p, L.Success u := h.persistence.1
lemma cd (h : L.Success p) : ContDiffAt ℝ L.n L.c p := h.persistence.2.1
lemma peak_high (h : L.Success p) : State.High L.n L.peak p := h.persistence.2.2
lemma κ_cd (h : L.Success p) : ContDiffAt ℝ L.n L.κ p := (State.cdK h.peak_high.cd).neg
lemma κ_pos (h : L.Success p) : 0 < L.κ p := neg_pos.mpr h.hit.k

/-! ### Up to the horizon -/

lemma point_eq (h : L.Success p) (hy : L.base p ≤ y) :
    L.incoming p y = L.after p y := (h.ready.in_right hy).self_of_nhds

lemma peak_eq (h : L.Success p) : L.incoming p (L.c p) = (L.peak p).o := h.point_eq h.lt.le
lemma root (h : L.Success p) : (L.peak p).o.q = 0 := h.hit.root
lemma peak_lock (h : L.Success p) : (L.peak p).o.Lock := h.hit.here.lock
lemma peak_b (h : L.Success p) : (L.peak p).b = 0 := h.hit.here.ok.zero h.root
lemma peak_occ (h : L.Success p) : occ (L.peak p).a = prim p :=
  h.hit.here.occ_a.trans h.ready.overlap.occ_a

lemma core (h : L.Success p) (hy : y ≤ -4) : (L.incoming p y).Core y := by
  rw [incoming,ite_eq_left (hy.trans h.ready.lt.le)]
  exact (L.core p hy).2

lemma q_neg (h : L.Success p) (hy : y < L.c p) : (L.incoming p y).q < 0 := by
  rcases le_total y (L.base p) with g|g
  · rw [incoming,ite_eq_left g]
    exact (h.ready.here.le g).q_neg
  rw [h.point_eq g]
  exact h.hit.before ⟨g,hy⟩

lemma q (h : L.Success p) (hy : y ≤ L.c p) : (L.incoming p y).q ≤ 0 := by
  rcases hy.eq_or_lt with rfl|g
  · rw [h.peak_eq,h.root]
  · exact (h.q_neg g).le

lemma low (h : L.Success p) (hy : y ≤ L.c p) :
    Point.Low L.n (Function.uncurry L.incoming) (p,y) := by
  rcases le_total y (L.base p) with g|g
  · exact ((h.ready.here.le g).high.low L.order).congr (h.ready.in_left g)
  · exact (tip_seg h.hit.here ⟨g,hy⟩).low.point.congr (h.ready.in_right g)

lemma run (h : L.Success p) (hy : y ≤ L.c p) : Point.Run (L.incoming p) y := by
  rcases le_total y (L.base p) with g|g
  · exact (h.ready.here.le g).run.congr (section_eq (h.ready.in_left g))
  · exact (tip_run (tip_seg h.hit.here ⟨g,hy⟩)).congr (section_eq (h.ready.in_right g))

lemma sign (h : L.Success p) : ∀ y ∈ Ico (L.tip.base p) (L.c p),
    0 < -L.tip.s * (L.tip.front p y).o.q :=
  fun _ hy => mul_pos_of_neg_of_neg (show -(1:ℝ) < 0 by rarith) (h.hit.before hy)

lemma tip_high (h : L.Success p) (hk : L.κ p < Wave.tiny L.n) :
    State.High L.n (Function.uncurry L.tip.front) (p,L.c p) :=
  h.hit.here.high_first h.lt h.sign (neg_lt.mp hk)

lemma high (h : L.Success p) (hy : y ≤ L.c p)
    (hk : y = L.c p → L.κ p < Wave.tiny L.n) :
    Point.High L.n (Function.uncurry L.incoming) (p,y) := by
  rcases hy.eq_or_lt with rfl|g
  · exact (h.tip_high (hk rfl)).point.congr (h.ready.in_right h.lt.le)
  · exact (h.low hy).high (h.q_neg g).ne

lemma gas (h : L.Success p) (hy : y ≤ L.c p) {z : ℝ} (hz : 0 < z) :
    0 < (L.incoming p y).f z ↔ Radial.energy (L.incoming p y).q z ∈ prim p := by
  rcases le_total y (L.base p) with g|g
  · rw [lt_iff_le_and_ne, and_iff_right ((h.run hy).good.nonneg z), ne_comm,
      incoming,ite_eq_left g,L.front_ne,and_iff_right hz]
  · have hn := h.q hy
    rw [h.point_eq g,after] at hn ⊢
    have w := tip_seg h.hit.here ⟨g,hy⟩
    have ha := w.occ_a.trans h.ready.overlap.occ_a
    rw [w.ok.gas_in hn _ hz,ha]
    intro hm
    have hl : y < L.c p := hy.lt_of_ne (by rintro rfl; exact hm.ne h.root)
    rw [ha,w.occ_b]
    · exact h.ready.overlap.occ_b
    rw [uIcc_of_le (show L.tip.base p ≤ _ from g)]
    exact fun _ hx => h.sign _ ⟨hx.1,hx.2.trans_lt hl⟩

lemma point (h : L.Success p) (hy : y ≤ L.c p) : (L.incoming p y).Incoming p := by
  have hr := h.run hy
  suffices (L.incoming p y).Lock ∧ (L.incoming p y).k < 0 from
    ⟨hr.good,this.1,this.2,h.q hy,fun z hz =>
      (h.gas hy (hr.good.support z hz).1).mp ((hr.good.nonneg z).lt_of_ne (Ne.symm hz))⟩
  rcases le_total y (L.base p) with g|g
  · rw [incoming,ite_eq_left g]
    exact ⟨(h.ready.here.le g).lock,(h.ready.here.le g).k_neg⟩
  rw [h.point_eq g]
  exact ⟨(tip_seg h.hit.here ⟨g,hy⟩).lock, h.hit.negative _ ⟨g,hy⟩⟩

lemma inbound (h : L.Success p) : Inbound p (L.incoming p) (L.c p) where
  lt := h.ready.lt.trans h.lt
  core := h.core le_rfl
  point hy := h.point hy.2
  run hy := h.run hy.2
  root := by rw [h.peak_eq,h.root]

lemma positive (h : L.Success p) (hy : y ≤ L.c p) : (L.incoming p y).Positive := by
  rcases le_total y (-4) with g|g
  · exact (h.core g).positive
  · exact (h.inbound.interior ⟨g,hy⟩).positive

lemma peak_interior (h : L.Success p) : (L.peak p).o.Interior p :=
  h.peak_eq ▸ h.inbound.finish

lemma peak_l (h : L.Success p) : 1/6 < (L.peak p).o.l :=
  (h.peak_interior.root h.root).2

lemma κ_le (h : L.Success p) : L.κ p ≤ 1 := neg_le.mp (h.peak_interior.root h.root).1

lemma peak_A (h : L.Success p) : (L.peak p).A = 1 - L.κ p := by
  have hg := h.peak_high.ok.stride h.peak_lock
  rw [Point.x_eq,h.root,State.B_zero h.peak_b] at hg
  rw [κ]
  rarith [hg]

lemma active (h : L.Success p) : (prim p).Nonempty ↔ L.κ p < 1 := by
  rw [← h.peak_occ,occ_nonempty,← State.A_pos,h.peak_A,sub_pos]

lemma size (h : L.Success p) (hs : scale p ≤ 2 * L.κ p) :
    scale p ≤ -2*(L.incoming p (L.c p)).k := by
  rw [h.peak_eq]
  rw [κ] at hs
  rarith [hs]

lemma length (h : L.Success p) (hs : scale p ≤ 2 * L.κ p) :
    -Real.log (L.κ p) ≤ 100*(L.c p+5) ∧ L.c p ≤ 50*(10 - Real.log (L.κ p)) := by
  rw [κ,← h.peak_eq]
  exact ⟨h.inbound.length_lower,h.inbound.length_upper (h.size hs)⟩

/-! ### Amplitude -/

lemma pulse_le (h : L.Success p) (e : band.S) : pulse p e ≤ (L.peak p).a e := by
  have g := lower_slope (fun y => (L.tip.front p y).a e) 0 h.lt.le
    (fun y hy => by
      have w := tip_seg h.hit.here hy
      refine ⟨_, band.eval_deriv (w.run_pos rfl).da e,?_⟩
      rw [State.da,ContinuousMap.mul_apply, μ_eval w.ok.zone,mult]
      exact mul_nonneg (inv_nonneg.mpr (mul_pos (disc_b w.ok.zone e.prop) (plus_b _ e.prop)).le)
        (w.ok.a.nn e))
  rw [h.ready.start_eq,zero_mul,sub_nonneg] at g
  exact (h.ready.overlap.bound e).trans g

lemma charge (h : L.Success p) :
    Real.exp (L.peak p).o.r ^ 2 * mass 0 (pulse p) < 1 := by
  refine lt_of_le_of_lt (b := (L.peak p).A) ?_ (by rw [h.peak_A]; rarith [h.κ_pos])
  rw [mass,State.A,State.ρ,← band.int_smul]
  apply band.int_mono
  intro e
  rw [ContinuousMap.smul_apply,smul_eq_mul,dens_eval,dens_eval,
    Real.exp_zero,one_pow,mul_one,← mul_assoc,mul_comm (_ ^ _) (e:ℝ)]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ ((pulse_nice p).nn e) (h.pulse_le e) _)
    (mul_nonneg (band_pos e.prop).le (sq_nonneg _))

lemma ceiling (h : L.Success p) (hs : scale p ≤ 2 * L.κ p) : p.2 ≠ 1 := by
  intro he
  have hg := h.charge
  have hl := h.inbound.r_lower (right_mem_Icc.mpr h.inbound.lt.le)
  rw [h.peak_eq] at hl
  have lp : L.c p + 4 ≤ 10^12 / scale p :=
    (le_div_iff₀ (scale_pos p)).mpr ((h.inbound.length_scale (h.size hs)).trans (by rarith))
  rw [pulse_mass p he,← mul_pow,← Real.exp_add] at hg
  exact hg.not_ge (one_le_pow₀ (Real.one_le_exp_iff.mpr (by rarith [hl,lp])))

end Success

/-! ### Finding the horizon by continuation -/

/-- The tip solver is here, before a first zero. -/
structure Before (L : Launch) (p : Plane) (y : ℝ) : Prop where
  here : L.tip.Here p y
  q_neg : ∀ x ∈ uIcc (L.base p) y, (L.after p x).q < 0

lemma Before.q (h : L.Before p y) : (L.after p y).q < 0 := h.q_neg _ right_mem_uIcc

lemma Ready.before (h : L.Ready p) : L.Before p (L.base p) where
  here := h.start
  q_neg := by
    intro x hx
    simp only [uIcc_self,mem_singleton_iff] at hx
    rw [hx,h.initial_q]; rarith

lemma Before.seg (h : L.Before p y) (ha : a ∈ Icc (L.base p) y) : L.Before p a where
  here := tip_seg h.here ha
  q_neg := by
    rw [uIcc_of_le ha.1]
    exact fun x hx => h.q_neg x (Icc_subset_uIcc (Icc_subset_Icc_right ha.2 hx))

lemma Before.ev (h : L.Before p y) (hr : L.Ready p) :
    ∀ᶠ r in 𝓝 (p,y), L.Before r.1 r.2 := by
  have g : ∀ᶠ r in 𝓝 (p,y), ∀ x ∈ uIcc (L.base r.1) r.2, (L.after r.1 x).q < 0 :=
    ev_seg (hr.fst y) continuousAt_snd (fun x hx => ev_fst_snd y
      ((State.cQ (h.here.seg hx).cont).eventually (gt_mem_nhds (h.q_neg x hx))))
  exact (h.here.eventually.and g).mono fun _ a => ⟨a.1,a.2⟩

lemma Before.lt (h : L.Before p y) (hs : L.Success p) : y < L.c p := by
  by_contra! g
  exact (h.q_neg _ (Icc_subset_uIcc ⟨hs.lt.le,g⟩)).ne hs.root

lemma finish (hr : L.Ready p) {d : ℝ} (hd : 0 < d)
    (hb : ∀ x, L.base p ≤ x → L.Before p x →
      (L.after p x).k ∈ Icc (-5) (-d) ∧ (L.after p x).l ∈ Icc 0 1) :
    L.Success p := by
  have speed (x : ℝ) (hx : L.base p ≤ x) (h : L.Before p x) :
      d * (x - L.base p) ≤ (L.after p x).q + 1 := by
    rw [← neg_neg (1:ℝ), ← hr.initial_q,← sub_eq_add_neg]
    refine lower_slope (fun t => (L.after p t).q) d hx (fun t ht =>
      ⟨_, (tip_run (h.seg ht).here).dq, ?_⟩)
    rarith [(hb _ ht.1 (h.seg ht)).1.2]
  let z := L.base p + d⁻¹
  have hz : L.base p ≤ z := by unfold z; rarith [inv_pos.mpr hd]
  have hn : ¬ L.Before p z := by
    intro h
    have hg : d * (z-L.base p) = 1 := by rw [show z-L.base p = d⁻¹ by unfold z; rarith,
      mul_inv_cancel₀ hd.ne']
    rarith [speed _ hz h,hg,h.q]
  obtain ⟨Y,hY,hY',hp⟩ := first_failure hz hr.before hn (fun _ _ h =>
    ((continuousAt_const.prodMk continuousAt_id).eventually (h.ev hr)).mono (fun _ hy _ => hy))
  have ev : ∀ᶠ x in 𝓝[<] Y, x ∈ Ico (L.base p) Y := Ico_mem_nhdsLT hY.1
  have hy : L.tip.Here p Y := by
    refine Wave.advance hY.1 (fun x hx => (hp x hx).here)
      (fun x hx => mul_pos_of_neg_of_neg (show -(1:ℝ) < 0 by rarith) (hp x hx).q)
      (show (0:ℝ) ≤ 5 by rarith) ?_
    filter_upwards [ev] with x hx
    change (L.after p x).q ∈ _ ∧ |(L.after p x).k| ≤ 5 ∧ |(L.after p x).l| ≤ 5
    obtain ⟨⟨k₁,k₂⟩,l₁,l₂⟩ := hb _ hx.1 (hp _ hx)
    have dx : 0 ≤ x - L.base p := sub_nonneg.mpr hx.1
    exact ⟨⟨by rarith [speed _ hx.1 (hp _ hx),hd*dx],
        by rarith [(hp _ hx).q]⟩,
      abs_le.mpr ⟨k₁,by rarith [k₂,hd]⟩,
      abs_le.mpr ⟨by rarith [l₁],by rarith [l₂]⟩⟩
  have hq : (L.after p Y).q = 0 := by
    have hle : (L.after p Y).q ≤ 0 :=
      le_of_tendsto ((tip_run hy).dq.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
        (ev.mono fun x hx => (hp x hx).q.le)
    by_contra hne
    apply hY'
    refine ⟨hy,?_⟩
    rw [uIcc_of_le hY.1.le]
    intro x hx
    rcases hx.2.eq_or_lt with rfl|g
    · exact hle.lt_of_ne hne
    · exact (hp x ⟨hx.1,g⟩).q
  refine ⟨Y,hr,hY.1,hy,hq,?_⟩
  intro x hx
  refine lt_of_le_of_lt ?_ (neg_neg_of_pos hd)
  rcases hx.2.eq_or_lt with rfl|g
  · exact le_of_tendsto ((tip_run hy).dk.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      (ev.mono fun _ hu => (hb _ hu.1 (hp _ hu)).1.2)
  · exact (hb _ hx.1 (hp x ⟨hx.1,g⟩)).1.2

/-! ### Bottom and boundary -/

lemma Before.vacuum (h : L.Before p y) (hr : L.Ready p) (he : p.2 = 0) :
    (L.after p y).G = 1 ∧ (L.after p y).k = (L.after p y).x := by
  have ha : occ (L.tip.front p y).a = ∅ :=
    (h.here.occ_a.trans hr.overlap.occ_a).trans (prim_empty p he)
  have hb : occ (L.tip.front p y).b = ∅ :=
    ((h.here.occ_b (fun x hx => mul_pos_of_neg_of_neg (show -(1:ℝ) < 0 by rarith)
      (h.q_neg x hx))).trans hr.overlap.occ_b).trans (prim_empty p he)
  have hf : (L.after p y).f = 0 := by
    ext z
    by_contra hn
    have g := h.here.ok.gas
    have hz := g.support _ hn
    have hx := (h.here.ok.gas_in h.q.le (fun _ => hb.trans ha.symm) hz.1).mp
      ((g.nonneg z).lt_of_ne (Ne.symm hn))
    rw [ha] at hx
    exact hx
  obtain ⟨_,_,hn,hw⟩ := Point.vacuum hf
  have hl : (L.after p y).Lock := h.here.lock
  rw [Point.lock_iff,hn,hw] at hl
  simpa using hl.symm

lemma bottom (L : Launch) (he : p.2 = 0) : L.Success p := by
  have hr : L.Ready p := L.empty_reach ⟨by rarith,.inr he⟩
  have hsq (x : ℝ) (h : L.Before p x) :
      (L.after p x).k ^ 2 = 1 - 2*(L.after p x).q := by
    obtain ⟨hg,hk⟩ := h.vacuum hr he
    rw [hk]
    rarith [(L.after p x).G_eq,hg*(L.after p x).q]
  refine finish hr zero_lt_one (fun y hy h => ?_)
  have hk0 : (L.after p y).k < 0 := by
    by_contra! hn
    obtain ⟨x,hx,hz⟩ := intermediate_value_Icc (f := fun x => (L.after p x).k) hy
      (fun _ ht => (tip_run (h.seg ht).here).dk.continuousAt.continuousWithinAt)
      (show (0:ℝ) ∈ Icc (L.after p (L.base p)).k (L.after p y).k from
        ⟨by rw [hr.initial]; exact hr.here.k_neg.le,hn⟩)
    have g := hsq _ (h.seg hx)
    dsimp at hz
    rw [hz] at g
    rarith [g,(h.seg hx).q]
  have hq : -11/10 < (L.after p y).q := h.here.ok.zone.1
  have hlo : -5 ≤ (L.after p y).k := by
    rarith [sq_nonneg ((L.after p y).k+2),hsq y h,hq]
  have hhi : (L.after p y).k ≤ -1 := by
    by_contra! hn
    rarith [hk0*hn,hn,h.q,hsq y h]
  obtain ⟨hg,hk⟩ := h.vacuum hr he
  have hp : 1 ≤ (L.after p y).p := by
    rw [Point.x] at hk
    rarith [hk,hhi]
  rw [Point.G] at hg
  have hl : 0 ≤ (L.after p y).l := by
    by_contra! hn
    rarith [hg,hp*hn,hn]
  exact ⟨⟨hlo,hhi⟩,hl,by rarith [hg,hp*hl]⟩

lemma κ_bottom (L : Launch) (he : p.2 = 0) : L.κ p = 1 := by
  have hs := L.bottom he
  apply le_antisymm hs.κ_le
  rw [← not_lt,← hs.active,prim_empty p he]
  exact not_nonempty_empty

/-- A closed subset of the success region. -/
def closedRegion (L : Launch) : Set Plane := {p | L.Success p ∧ scale p ≤ L.κ p}

private def Bound (p : Plane) (s : Point) :=
  s.k ∈ Icc (-5) (-(scale p / 200)) ∧ s.l ∈ Icc 0 1 ∧ s.r ≤ Real.log 4

private lemma bound_lim (g : Plane → Point)
    (ck : ContinuousAt (fun u => (g u).k) p)
    (cl : ContinuousAt (fun u => (g u).l) p)
    (cr : ContinuousAt (fun u => (g u).r) p)
    (h : ∃ᶠ u in 𝓝 p, Bound u (g u)) : Bound p (g p) :=
  ⟨⟨le_of_tendsto_of_tendsto_of_frequently tendsto_const_nhds ck (h.mono fun _ e => e.1.1),
    le_of_tendsto_of_tendsto_of_frequently ck ((scale_cont p).div_const 200).neg
      (h.mono fun _ e => e.1.2)⟩,
    isClosed_Icc.mem_of_frequently_of_tendsto (h.mono fun _ e => e.2.1) cl,
    le_of_tendsto_of_tendsto_of_frequently cr tendsto_const_nhds (h.mono fun _ e => e.2.2)⟩

private lemma bound (hp : p ∈ L.closedRegion) (hy : y ∈ Icc (-4) (L.c p)) :
    Bound p (L.incoming p y) := by
  obtain ⟨h,hk⟩ := hp
  have g := h.inbound.interior hy
  exact ⟨⟨g.k_lower,h.inbound.speed_scale (h.size (by rarith [hk,h.κ_pos])) hy⟩,
    ⟨g.l.le,by rarith [g.l_upper]⟩,h.inbound.r_upper hy⟩

lemma Reach.y_lower (h : L.Reach p t) (ht : 0 ≤ t) : -4 ≤ L.y p t := by
  rw [← y_zero L p]
  exact L.clock.mono.monotoneOn (L.zero p) h ht

private lemma slice_bound (hp : ∃ᶠ u in 𝓝 p, u ∈ L.closedRegion)
    (h : L.Reach p t) (ht : t ∈ Icc 0 3) : Bound p (L.slice p t) := by
  have hh := h.high.comp (f := fun u => (u,t)) (y := p) (contDiffAt_id.prodMk contDiffAt_const)
  refine bound_lim (fun u => L.slice u t) hh.k.continuousAt hh.l.continuousAt hh.r.continuousAt
    (hp.mono (fun u hu => ?_))
  have r := hu.1.ready.reach
  have g := r.le ht.2
  have hl : L.y u t ≤ L.base u := L.clock.mono.monotoneOn g r ht.2
  have hb := bound hu ⟨g.y_lower ht.1,hl.trans hu.1.lt.le⟩
  rwa [incoming,ite_eq_left hl,g.front] at hb

private lemma after_bound (hp : ∃ᶠ u in 𝓝 p, u ∈ L.closedRegion)
    (hr : L.Ready p) (hy : L.base p ≤ y) (h : L.Before p y) : Bound p (L.after p y) := by
  let z := fun u => L.base u - L.base p + y
  have e : z p = y := by simp [z]
  rw [← e] at h ⊢
  have cz : ContinuousAt z p := (hr.cont.sub continuousAt_const).add continuousAt_const
  have t := continuousAt_id.prodMk cz
  have ct := h.here.cont.comp (x := p) (f := fun u => (u,z u)) t
  refine bound_lim (fun u => L.after u (z u)) (State.cK ct) (State.cL ct) (State.cR ct)
    ((hp.and_eventually (t.eventually (h.ev hr))).mono (fun u g => ?_))
  obtain ⟨hu,hu'⟩ := g
  have hl : L.base u ≤ z u := by unfold z; rarith [hy]
  rw [← hu.1.point_eq hl]
  exact bound hu ⟨hu.1.ready.lt.le.trans hl,(hu'.lt hu.1).le⟩

/-- Closedness down to the target rate. -/
theorem isClosed_region (L : Launch) : IsClosed L.closedRegion := by
  refine isClosed_of_closure_subset (fun p hp => ?_)
  have hf := mem_closure_iff_frequently.mp hp
  have hd : 0 < scale p / 200 := by rarith [scale_pos p]
  have hr : L.Ready p := by
    by_contra hn
    obtain ⟨T,hT,hn',hg⟩ := first_failure (P := L.Reach p) (show (0:ℝ) ≤ 3 by rarith)
      (L.zero p) hn (fun _ _ h => h.eventually_t.mono (fun _ g _ => g))
    refine hn' (advance ⟨hT.1,by rarith [hT.2]⟩ hd hg (fun t ht => ?_))
    have g := hg t ht
    obtain ⟨⟨_,hk⟩,hl,hb⟩ := slice_bound hf g ⟨ht.1,ht.2.le.trans hT.2⟩
    exact ⟨hk,hl,Reach.y_lower g ht.1,hb⟩
  have hs := finish hr hd (fun x hx h =>
    let hb := after_bound hf hr hx h
    ⟨hb.1,hb.2.1⟩)
  exact ⟨hs, le_of_tendsto_of_tendsto_of_frequently (scale_cont p) hs.κ_cd.continuousAt
    (hf.mono fun _ g => g.2)⟩

end Launch

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Shooting
