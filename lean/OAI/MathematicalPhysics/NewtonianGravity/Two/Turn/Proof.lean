module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.Turn.Spec
public import OAI.MathematicalPhysics.NewtonianGravity.Two.Euler.Spec
import OAI.MathematicalPhysics.NewtonianGravity.Two.Turn.Crossing
import OAI.MathematicalPhysics.NewtonianGravity.Two.Turn.Normalize
import OAI.MathematicalPhysics.NewtonianGravity.TurnLeg
import OAI.MathematicalPhysics.NewtonianGravity.Two.Turn.Transmission
import OAI.MathematicalPhysics.NewtonianGravity.Est
import OAI.MathematicalPhysics.NewtonianGravity.CAt.AutoCAt

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Turn
open Real Filter Transmission Triple
open scoped Topology ContDiff OAI.MathematicalPhysics.NewtonianGravity.Pair FastNormed FastBox
set_option maxSynthPendingDepth 3
open Euler hiding State
open Hom
attribute [local instance] boxCenter

section
variable (m : Wedge) (τ : Tune) (s : Side) (L : ℝ)

def unframe : ℂ →L[ℝ] Pair :=
  (center s 1 m.frame.k₂).symm.toContinuousLinearMap ∘L
    ContinuousLinearMap.mul ℝ ℂ (wave m.nu (-L))

/-- Oscillator datum of the bridge, parametrized by frame coordinates x. -/
def corner (u : ℝ) : Bend →L[ℝ] Bend :=
  let f := unframe m s L
  (f ∘L (τ.A s u).1).prodMap (f ∘L (τ.A s u).2)

def leftLaw (d : Response) (B u : ℝ) (x : Bend × ℝ) : State :=
  d.left u B⁻¹ (corner m τ s L u x.1, x.2)

def rightLaw (d : Response) (u : ℝ) (a : Pair) (x : Bend × ℝ) : State :=
  d.right u a (corner m τ s L u x.1, x.2)

private theorem corner_apply (u x) :
    corner m τ s L u x =
      (unframe m s L ((τ.A s u).1 x.1), unframe m s L ((τ.A s u).2 x.2)) := rfl

variable {m τ}

theorem Tuned.corner_good (h : Tuned m τ) (s : Side) (L : ℝ) :
    ∀ᶠ u in 𝓝 1, SplitBend (corner m τ s L u) ∧
      ∀ x, CAt ∞ (fun p : ℝ × Bend => corner m τ s L p.1 p.2) (u, x) := by
  have hi : Function.Injective (unframe m s L) := by
    intro x y e
    exact mul_left_cancel₀ (Complex.exp_ne_zero _) ((center s 1 m.frame.k₂).symm.injective e)
  filter_upwards [h.good, (h.smooth s).eventually] with u g c
  refine ⟨⟨mixes_clm _, fun x => ?_, fun x y e => ?_⟩, fun x => ?_⟩
  · simp only [corner_apply, bendFlip_apply, map_neg]
  · exact Prod.ext ((g.east s).1 (hi (congrArg Prod.fst e)))
      ((g.north s).1 (hi (congrArg Prod.snd e)))
  · simp only [corner_apply]
    cd [c]

end

namespace Sampling

variable {m : Wedge} {s : Side} {τ : Tune} {L : ℝ}

theorem encode_unframe (g : Setup m) (s : Side) (L z) :
    encode m.nu s (unframe m s L z) = wave m.nu (-L) * z := by
  have e (x) : encode m.nu s x = center s 1 m.frame.k₂ x := by
    rw [center_apply s zero_lt_one g.k₂, freq_eq, encode]
    refine Complex.ext rfl ?_
    dsimp only
    rw [div_neg, ← neg_div, neg_sub]
    congr 2
    cases s <;> simp only [Side.time_future, Side.time_past] <;> ring
  rw [e]
  exact (center s 1 m.frame.k₂).apply_symm_apply _

/-! ### Phases at the sampling times -/

theorem wave_shift (g : Setup m) (t) (k : ℕ) :
    wave m.nu (t + period m * k) = wave m.nu t := by
  unfold wave
  rw [mul_add, ← mul_assoc _ _ (k:ℝ), ← freq_eq m, freq_mul_period g.nu]
  rw [Complex.ofReal_add, add_mul, Complex.exp_add]
  push_cast
  rw [mul_comm (2 * (π:ℂ)), mul_assoc (k:ℂ), Complex.exp_nat_mul,
    Complex.exp_two_pi_mul_I, one_pow, mul_one]

def clock (m : Wedge) (A : ℝ) (i : ℕ) : ℝ :=
  arcosh (A * exp (period m * i))

variable {A : ℝ}

theorem clock_zero : clock m A 0 = arcosh A := by simp [clock]

theorem arcosh_factor (hA : 0 < A) (r : ℝ) :
    arcosh (A * exp r) = r + log (A + √(A^2 - ((exp r)⁻¹)^2)) := by
  have e : (A * exp r)^2 - 1 = exp r ^ 2 * (A^2 - ((exp r)⁻¹)^2) := by est [exp_pos r]
  rw [arcosh, e, sqrt_mul (sq_nonneg _), sqrt_sq (exp_pos r).le, mul_comm A, ← mul_add,
    log_mul (exp_pos r).ne' (add_pos_of_pos_of_nonneg hA (sqrt_nonneg _)).ne', log_exp]

theorem clock_limits (g : Setup m) (hA : 0 < A) :
    Tendsto (clock m A) atTop atTop ∧
      Tendsto (fun i => wave m.nu (clock m A i)) atTop (𝓝 (wave m.nu (log (2*A)))) := by
  let r (i : ℕ) := period m * i
  let f (t : ℝ) := log (A + √(A^2 - t^2))
  have hr : Tendsto r atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop g.per_pos
  have ht : Tendsto (fun i => (exp (r i))⁻¹) atTop (𝓝 0) :=
    (tendsto_exp_atTop.comp hr).inv_tendsto_atTop
  have cf : ContinuousAt f 0 :=
    (continuousAt_const.add (continuousAt_const.sub (continuousAt_id.pow 2)).sqrt).log
      (add_pos_of_pos_of_nonneg hA (sqrt_nonneg _)).ne'
  have hc : clock m A = fun i => r i + f ((exp (r i))⁻¹) :=
    funext fun _ => arcosh_factor hA _
  rw [hc]
  have h := cf.tendsto.comp ht
  refine ⟨hr.atTop_add h, ?_⟩
  have z : f 0 = log (2*A) := by simp [f, sqrt_sq hA.le, two_mul]
  have cw : Continuous (wave m.nu) := by unfold wave; fun_prop
  rw [← z]
  refine ((cw.tendsto _).comp h).congr ?_
  intro i
  beta_reduce
  rw [add_comm]
  exact (wave_shift g _ i).symm

/-- A homogeneous law with trails connected by transfers at the sampling
times gives the sampling condition after precomposition by `corner`. -/
theorem samples {u Ψ t : ℝ} {dir : Side} {v r : ℝ → ℝ} {f : Bend × ℝ → State}
    (g : Setup m) (hv : Continuous v) (hr : Continuous r)
    (hA : 0 < A) (ht : t = arcosh A)
    (hw : wave m.nu (log (2*A)) = wave m.nu Ψ)
    (hf : IsLinearMap ℝ f) (hd : ∀ x, f x = 0 → x.2 = 0)
    (trail : ∀ x, ∃ y : ℕ → State, y 0 = f x ∧ Tendsto y atTop (𝓝 (x.1, 0)) ∧
      ∀ i, Transfer m.nu v r
        (dir.time (clock m A i)) (dir.time (clock m A (i+1))) (y i) (y (i+1))) :
    Samples m (fun x => f (corner m τ s L u x.1, x.2)) v r (dir.time t)
      s dir Ψ L (τ.A s u) := by
  let D := (corner m τ s L u).prodMap (ContinuousLinearMap.id ℝ ℝ)
  refine ⟨((hf.mk' f).comp D.toLinearMap).isLinear, fun {x l} => hd (corner m τ s L u x, l), ?_⟩
  intro z x l hz e
  let w := corner m τ s L u x
  obtain ⟨y, y0, hy, tr⟩ := trail (w, l)
  have e' (i : ℕ) : z (dir.time (clock m A i)) = y i := by
    induction i with
    | zero =>
      rw [clock_zero, ← ht, y0]
      exact e
    | succ i ih =>
      exact Transfer.follow hv hr (tr i) hz ih
  obtain ⟨hc, hw'⟩ := clock_limits g hA
  rw [hw] at hw'
  exact ⟨clock m A, hc, hw', w, hy.congr (fun i => (e' i).symm),
    encode_unframe g .., encode_unframe g ..⟩

def arg (m : Wedge) (A : ℝ) (i : ℕ) := A * exp (period m * i)

theorem arg_succ (m : Wedge) (A i) :
    arg m A (i+1) = arg m A i * exp (period m) := by
  rw [arg, arg, Nat.cast_succ, mul_add, mul_one, exp_add, ← mul_assoc]

theorem arg_gt (g : Setup m) (hA : 1 < A) (i) : 1 < arg m A i :=
  hA.trans_le (le_mul_of_one_le_right (by est [hA])
    (one_le_exp (mul_nonneg g.per_pos.le (Nat.cast_nonneg _))))

theorem arcosh_clock {i x} (h : x = arg m A i) : arcosh x = clock m A i :=
  congrArg arcosh h

/-! ### Transfer on the turn -/

variable {F : Step} {u B R : ℝ}

theorem turn_transfer (g : Setup m) (hu : 0 < u) (hB : u / m.frame.b < B)
    (i : ℕ) (test : F.Test m s u 0 (fromLeft (period m) i B⁻¹)) (x) :
    let A := B / (u / m.frame.b)
    Transfer m.nu tanh (fun t => (cosh t)⁻¹)
      (s.time (clock m A i)) (s.time (clock m A (i+1))) x
      (F.run u 0 (fromLeft (period m) i B⁻¹) x) := by
  intro A
  let j := fromLeft (period m) i B⁻¹ * u
  have hb := g.b_pos
  have hBp := (div_pos hu hb).trans hB
  have hA : 1 < A := (one_lt_div (div_pos hu hb)).mpr hB
  have hj : 0 < j := mul_pos (mul_pos (exp_pos _) (inv_pos.mpr hBp)) hu
  have e : 1 / (j / m.frame.b) = arg m A i := by
    unfold arg A j fromLeft
    rw [neg_mul, exp_neg]
    est [hb, hBp, hu, exp_pos (period m * i)]
  have e₂ : exp (period m) / (j / m.frame.b) = arg m A (i+1) := by
    rw [arg_succ, ← e]; ring
  have hr : j / m.frame.b < 1 :=
    (one_lt_div (div_pos hj hb)).mp (e.symm ▸ arg_gt g hA i)
  have span := Track.turn_radial hb hj hr (hr.trans (one_lt_exp_iff.mpr g.per_pos)) s
  rw [turnTime, turnTime, arcosh_clock e, arcosh_clock e₂] at span
  unfold Step.Test at test
  rw [unitH_zero] at test
  exact test _ (Track.turn_complete hb hj) _ _ span x

/-! ### Transfer on the recollapse -/

theorem flip_time (s : Side) (t) : -s.time t = s.flip.time t := by
  cases s
  · rfl
  · exact neg_neg _

theorem collapse_transfer (g : Setup m) (hR : 0 < R) (hlt : R < m.frame.b)
    (i : ℕ) (x) :
    let a := fromRight (period m) (rate m) (i+1) (outer m R 0)
    let A := m.frame.b/R
    F.Test m s u a 0 →
    Transfer m.nu (fun t => -tanh t) (fun _ => 0)
      (s.flip.time (clock m A (i+1))) (s.flip.time (clock m A i)) x
      (F.run u a 0 x) := by
  intro a A test
  let B := arg m A (i+1)
  have hb := g.b_pos
  have hA : 1 < A := (one_lt_div hR).mpr hlt
  have hB : 1 < B := arg_gt g hA _
  have e : B / exp (period m) = arg m A i :=
    (div_eq_iff (exp_pos _).ne').mpr (arg_succ ..)
  have hE : exp (period m) < B :=
    (one_lt_div (exp_pos _)).mp (e.symm ▸ arg_gt g hA i)
  have eq : 2 * unitH a * B^2 = -m.frame.b^2 := by
    unfold a B arg A
    rw [fromRight_outer m hR, unitH_outer m (mul_pos hR (exp_pos _)), neg_mul, exp_neg]
    unfold energy
    field_simp
  have span := Track.collapse_radial hb eq s zero_lt_one hB (exp_pos _) hE
  have e₁ : B / 1 = arg m A (i+1) := div_one _
  rw [arcosh_clock e₁, arcosh_clock e, flip_time, flip_time] at span
  unfold Step.Test at test
  rw [zero_mul] at test
  exact test _ (Track.collapse_complete hb (zero_lt_one.trans hB) eq) _ _ span x

end Sampling

/-! ### Common smallness band -/

/-- Bridge data on a band of small inputs. -/
structure Band where
  F : Step
  d : Response
  ε : ℝ

namespace Band

structure Good (m : Wedge) (s : Side) (b : Band) : Prop where
  pos : 0 < b.ε
  physical : ∃ fee, b.F.Physical m s fee
  left {u v} : dist u 1 < b.ε → ‖v‖ < b.ε →
    b.d.LeftAt b.F (period m) u v
  right {u a} : dist u 1 < b.ε → ‖a‖ < b.ε →
    b.d.RightAt b.F (period m) (rate m) u a
  connect {a v} : ‖a‖ < b.ε → ‖v‖ < b.ε →
    b.d.ConnectAt b.F (period m) (rate m) (1, a, v)
  test {u a v} : dist u 1 < b.ε → ‖a‖ < b.ε → ‖v‖ < b.ε →
    (a = 0 ∨ v = 0) → a.2 = 0 → b.F.Test m s u a v

variable {m : Wedge} {s : Side}

theorem exists_good (g : Setup m) {F} (h : Step.Works m s F) :
    ∃ b, Good m s b := by
  obtain ⟨d, v⟩ := h.good.response g.per_pos g.rate_pos
  let p : ℝ × Pair × ℝ := (1, 0, 0)
  have l : Tendsto (fun q => (q.1, q.2.2)) (𝓝 p) (𝓝 (1, 0)) :=
    continuousAt_fst.prodMk continuousAt_snd.snd
  have r : Tendsto (fun q => (q.1, q.2.1)) (𝓝 p) (𝓝 (1, 0)) :=
    continuousAt_fst.prodMk continuousAt_snd.fst
  obtain ⟨ε, hε, H⟩ := Metric.eventually_nhds_iff.mp ((l.eventually v.left).and
    ((r.eventually v.right).and (v.connect.and h.test)))
  have near {u : ℝ} {a : Pair} {v : ℝ} (hu : dist u 1 < ε) (ha : ‖a‖ < ε) (hv : ‖v‖ < ε) :
      dist (u, a, v) p < ε := by
    rw [Prod.dist_eq]
    refine max_lt hu ?_
    change dist (a, v) (0, 0) < ε
    rw [Prod.dist_eq]
    exact max_lt ((dist_zero_right a).trans_lt ha) ((dist_zero_right v).trans_lt hv)
  exact ⟨⟨F, d, ε⟩, hε, h.physical,
    fun hu hv => (H (near hu ((norm_zero).trans_lt hε) hv)).1,
    fun hu ha => (H (near hu ha ((norm_zero).trans_lt hε))).2.1,
    fun ha hv => (H (near ((dist_self _).trans_lt hε) ha hv)).2.2.1,
    fun hu ha hv => (H (near hu ha hv)).2.2.2⟩

end Band

/-! ### Endpoint sampling -/

namespace Setup
open Sampling

variable {m : Wedge} {s : Side} {τ : Tune} {L B R u : ℝ} {b : Band}

/-- The left law samples turn tails: limiting states follow the geometric sequence
of cuts at radii B, B exp Δ, ... in inner units. -/
theorem samples_left (g : Setup m) (hb : Band.Good m s b)
    (hu : 0 < u) (hB : u / m.frame.b < B)
    (he : dist u 1 < b.ε) (hv : ‖B⁻¹‖ < b.ε)
    {k : ℕ} (hp : log (2*(B/(u/m.frame.b))) = τ.d - log u - L + period m * k) :
    SamplesTurn m τ s B L u (leftLaw m τ s L b.d B u) := by
  have h := hb.left he hv
  have hu' := div_pos hu g.b_pos
  refine samples g continuous_tanh continuous_sech (div_pos (hu'.trans hB) hu') rfl ?_
    h.linear (fun _ => h.datum) ?_
  · rw [hp, wave_shift g]
  intro x
  obtain ⟨z, hz, step, lim⟩ := h.trail x
  refine ⟨z, hz, lim, fun i => ?_⟩
  rw [← step i]
  exact turn_transfer g hu hB i
    (hb.test he (norm_zero.trans_lt hb.pos) ((norm_fromLeft_le g.per_pos i _).trans_lt hv)
      (.inl rfl) rfl)
    (z i)

/-- The right law at zero arm samples recollapse tails:
R, R exp(-Δ), ... in outer units. -/
theorem samples_right (g : Setup m) (hb : Band.Good m s b)
    (hR : 0 < R) (hlt : R < m.frame.b)
    (he : dist u 1 < b.ε) (ha : ‖outer m R 0‖ < b.ε)
    (hp : log (2*(m.frame.b/R)) = L) :
    SamplesCollapse m τ s R L u (rightLaw m τ s L b.d u (outer m R 0)) := by
  have h := hb.right he ha
  have z : (outer m R 0).2 = 0 := zero_mul _
  refine samples g continuous_tanh.neg continuous_const (div_pos g.b_pos hR) rfl
    (congrArg _ hp) (h.linear z) (fun _ => h.datum) ?_
  intro x
  obtain ⟨y, hy, step, lim⟩ := h.trail x
  refine ⟨y, hy, lim, fun i => ?_⟩
  rw [← step i]
  refine (collapse_transfer g hR hlt i _ (hb.test he
    ((norm_fromRight_le g.per_pos g.rate_pos _ _).trans_lt ha)
    (norm_zero.trans_lt hb.pos) (.inr rfl) ?_)).symm
  exact mul_eq_zero_of_right _ z

end Setup

/-! ### Timing the two samples -/

/-- Compatibility of sample phase, outer and inner radii, and spin sequence. -/
structure Timing (m : Wedge) (τ : Tune) (R B L : ℝ) (σ : ℕ → ℝ) : Prop where
  r_pos : 0 < R
  r_lt : R < m.frame.b
  b_pos : 0 < B
  b_gt : 1 / m.frame.b < B
  pos n : 0 < σ n
  tends : Tendsto σ atTop (𝓝 0)
  left {u} : 0 < u → ∃ k : ℕ,
    log (2*(B/(u/m.frame.b))) = τ.d - log u - L + period m * k
  right : log (2*(m.frame.b/R)) = L
  length : ∃ l : ℕ → ℕ, Tendsto l atTop atTop ∧
    ∀ᶠ n in atTop, R = σ n * B * exp (period m * l n)

/-- Initial spin scale. -/
def seed (m : Wedge) (τ : Tune) : ℝ :=
  4 * m.frame.b^2 * exp (-τ.d)

namespace Setup
variable {m : Wedge} {τ : Tune} {R : ℝ} (g : Setup m)
include g

theorem seed_pos (τ : Tune) : 0 < seed m τ :=
  mul_pos (mul_pos (by norm_num) (pow_pos g.b_pos 2)) (exp_pos _)

/-- Find compatible timing for any small outer radius and with inner radius
arbitrarily large. -/
theorem timing (τ : Tune) (hr : 0 < R) (hlt : R < m.frame.b) {P : ℝ → Prop}
    (hp : ∀ᶠ B in atTop, P B) :
    ∃ B L, Timing m τ R B L (spinSeq m (seed m τ)) ∧ P B := by
  have h := g.seed_pos τ
  have b := g.b_pos
  let B (k : ℕ) := (R / seed m τ) * exp (period m * k)
  have hB : Tendsto B atTop atTop :=
    (tendsto_exp_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop g.per_pos)).const_mul_atTop
      (div_pos hr h)
  obtain ⟨k, hk, p⟩ := (hB.eventually ((eventually_gt_atTop (1/m.frame.b)).and hp)).exists
  have hpos := (one_div_pos.mpr b).trans hk
  refine ⟨B k, _, ⟨hr, hlt, hpos, hk, spinSeq_pos _ h, spinSeq_tendsto g.nu _, ?_, rfl, ?_⟩, p⟩
  · intro u hu
    refine ⟨k, exp_injective ?_⟩
    rw [exp_add, exp_sub, exp_sub, exp_log hu, exp_log (by positivity), exp_log (by positivity)]
    unfold B seed
    rw [exp_neg]
    field_simp
    ring
  · refine ⟨fun n => n-k, tendsto_sub_atTop_nat k, ?_⟩
    filter_upwards [eventually_ge_atTop k] with n hn
    rw [spinSeq, Nat.cast_sub hn, mul_sub, exp_sub, neg_mul, exp_neg]
    unfold B
    field_simp

end Setup

/-- All the choices to realize a family on the given amplitude interval. -/
structure Kit where
  tune : Tune
  band : Side → Band
  σ : ℕ → ℝ
  R : ℝ
  B : ℝ
  L : ℝ
  M : ℝ

namespace Kit

structure Good (m : Wedge) (K : Kit) : Prop where
  setup : Setup m
  tuned : Tuned m K.tune
  band (s) : Band.Good m s (K.band s)
  timing : Timing m K.tune K.R K.B K.L K.σ
  M : 0 < K.M
  left s : ‖K.B⁻¹‖ < (K.band s).ε
  right s {c} : |c| < K.M → ‖outer m K.R c‖ < (K.band s).ε
  small {c} : |c| < K.M → armCuts.SmallAt m K.R energy c
  bare s σ u x : site m s K.R σ u 0 x = bare m s K.R σ u x

variable {m : Wedge} {τ : Tune} {b : Side → Band} {M : ℝ}

private theorem ev_outer (g : Setup m) {P : Pair → Prop} (M : ℝ)
    (h : ∀ᶠ a in 𝓝 0, P a) :
    ∀ᶠ R in 𝓝 0, ∀ c, |c| < M → P (outer m R c) :=
  have t : ∀ᶠ R in 𝓝 0, ∀ c ∈ Set.Icc (-M) M, P (outer m R c) :=
    isCompact_Icc.eventually_forall_of_forall_eventually
      (fun c _ => (g.outer_tends c).eventually h)
  t.mono fun _ ht c hc => ht c (abs_le.mp hc.le)

/-- For any sufficiently small outer cut we can arrange all the compatibility
conditions, by taking a sufficiently large inner cut. -/
theorem eventually_good (g : Setup m) (t : Tuned m τ)
    (hb : ∀ s, Band.Good m s (b s)) (hM : 0 < M) :
    ∀ᶠ R in 𝓝[>] (0 : ℝ), ∃ B L,
      Good m ⟨τ, b, spinSeq m (seed m τ), R, B, L, M⟩ := by
  have hi : ∀ᶠ B : ℝ in atTop, ∀ s, ‖B⁻¹‖ < (b s).ε := by
    have h : Tendsto (fun B : ℝ => ‖B⁻¹‖) atTop (𝓝 0) := by
      simpa only [norm_zero] using (tendsto_inv_atTop_zero (𝕜 := ℝ)).norm
    exact eventually_all.mpr fun s => h.eventually (gt_mem_nhds (hb s).pos)
  have ho : ∀ᶠ a : Pair in 𝓝 0, ∀ s, ‖a‖ < (b s).ε :=
    eventually_all.mpr fun s =>
      continuousAt_id.norm.eventually (gt_mem_nhds (norm_zero.trans_lt (hb s).pos))
  have p : Tendsto (fun a => (unitH a, unitB a)) (𝓝 0) (𝓝 (0, 0)) := by
    have c := (cd_unitH.prodMk cd_unitB).continuous.tendsto 0
    rwa [unitH_zero, unitB_zero] at c
  have q : ∀ᶠ a in 𝓝 0, armCuts.Small m (unitH a) (unitB a) :=
    p.eventually ((g.arm.open_small m).mem_nhds (g.arm.zero g.pos))
  let hr : 𝓝[>] (0 : ℝ) ≤ 𝓝 0 := nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin,
    hr (gt_mem_nhds g.b_pos),
    hr (eventually_all.mpr g.site_zero),
    hr (ev_outer g M ho), hr (ev_outer g M q)]
    with R hR hlt h0 ho q
  obtain ⟨B, L, j, left⟩ := g.timing τ hR hlt hi
  refine ⟨B, L, g, t, hb, j, hM, left, fun s _ h => ho _ h s, ?_, h0⟩
  intro c hc
  have e := q c hc
  rw [unitH_outer m hR, unitB_outer m hR] at e
  exact ⟨hR, e⟩

end Kit

/-! ## Assembly of repeated turns -/

namespace Kit

variable (m : Wedge) (K : Kit) (s : Side)

/-- Inner gate of a half-passage. -/
def inside : Gate where
  point n u _ := bare m s (K.σ n * K.B) (K.σ n) u
  law u _ := leftLaw m K.tune s K.L (K.band s).d K.B u

/-- Outer gate of a half-passage. -/
def outside : Gate where
  point n u c := site m s K.R (K.σ n) u c
  law u c := rightLaw m K.tune s K.L (K.band s).d u (outer m K.R c)

/-- Convert outer law to the limiting port perturbation (per σ), and take bend. -/
def view (p : Pair) (x : Bend) : Bend :=
  (toCut m K.R ((K.outside m s).law p.1 p.2 (x, 0))).1

def profile : Profile where
  cut s := Space.red m s K.R energy
  arm s := armBase m s K.R
  frame s p := toFrame (K.view m s p)

variable {m K s}

namespace Good
variable (g : K.Good m)
include g

/-! ### Properties of the profile -/

lemma near (s : Side) : ∀ᶠ u in 𝓝 (1 : ℝ), dist u 1 < (K.band s).ε :=
  Metric.ball_mem_nhds _ (g.band s).pos

lemma view_good (s : Side) {c} (hc : |c| < K.M) :
    ∀ᶠ p in 𝓝 (1, c), SplitBend (K.view m s p) ∧
      ContDiffAt ℝ ∞ ((K.profile m).frame s) p := by
  have i : ContinuousAt id ((1, c):Pair) := continuousAt_id
  filter_upwards [i.fst.eventually (g.near s),
    i.fst.eventually (g.tuned.corner_good s K.L),
    i.snd.abs.eventually (gt_mem_nhds hc)] with ⟨u, c⟩ hu corn hc
  have h := (g.band s).right hu (g.right s hc)
  constructor
  · exact g.setup.toCut_split g.timing.r_pos (h.split.comp corn.1)
  refine cd_toFrame ?_
  let f (z : Pair × Bend) :=
    ((z.1.1, outer m K.R z.1.2), corner m K.tune s K.L z.1.1 z.2, (0 : ℝ))
  have cf : ContDiffAt ℝ ∞ f ((u, c), 0) := by
    unfold f; cd [corn.2 0, cd_outer m K.R]
  have cr := (h.smooth (f ((u, c), 0)).2).comp ((u, c), 0) cf
  have cv := (toCut m K.R).contDiff.comp_contDiffAt _ cr
  exact cv.fst

lemma profile_good : (K.profile m).Good m energy K.R K.M where
  arm_eq _ _ := rfl
  small := g.small
  twin s {c} hc := by
    have h := g.small hc
    apply g.setup.space.twin
    have p := g.setup.arm.on_cut s h
    have z := g.setup.arm.center_zero s h.2
    exact (show armCuts.armAt s m _ _ _ = (0, _) from Prod.ext z rfl) ▸ p
  good s {c} hc := (g.view_good s hc).mono fun _ h => ⟨h.2, h.1.bij⟩

lemma reads (s : Side) :
    Reads K.σ K.M (K.profile m) s (K.outside m s) (toCut m K.R) where
  arm hc := (AnalyticAt.cAt (g.setup.arm.analyticAt s (g.small hc))).snd
  point _ _ _ _ := rfl
  limit hc := (g.view_good s hc).mono fun _ h => h.1.eq

/-! ### Seams -/

lemma inside_seam :
    Seam m energy (K.inside m .past) (K.inside m .future) (fun _ => 0) := by
  have d := g.timing
  apply g.setup.turn_seam (L := K.L) g.tuned d.pos d.tends d.b_gt (fun _ _ _ _ => rfl)
  intro s
  have h : ContinuousAt (fun u => u / m.frame.b) 1 := continuousAt_id.div_const _
  filter_upwards [lt_mem_nhds zero_lt_one, h.eventually (gt_mem_nhds d.b_gt), g.near s]
    with u hu hB he
  obtain ⟨k, hk⟩ := d.left hu
  exact g.setup.samples_left (g.band s) hu hB he (g.left s) hk

lemma outside_seam :
    Seam m energy (K.outside m .future) (K.outside m .past) K.tune.θ := by
  have d := g.timing
  apply g.setup.collapse_seam (L := K.L) g.tuned d.pos d.tends d.r_pos d.r_lt
    (fun _ _ _ _ => g.bare ..)
  intro s
  have h : |(0 : ℝ)| < K.M := abs_zero.trans_lt g.M
  exact (g.near s).mono fun u he =>
    g.setup.samples_right (g.band s) d.r_pos d.r_lt he (g.right s h) d.right

end Good

/-! ### The radius mesh through a long bridge -/

variable (m K)

/-- Radius after i steps from the inside. -/
def mesh (n i : ℕ) : ℝ :=
  K.σ n * K.B * exp (period m * i)

lemma mesh_zero (n) : K.mesh m n 0 = K.σ n * K.B := by simp [mesh]

lemma mesh_succ (n i) : K.mesh m n (i+1) = K.mesh m n i * exp (period m) := by
  rw [mesh, mesh, Nat.cast_succ, mul_add, mul_one, exp_add, ← mul_assoc]

variable {m K} {n k : ℕ}

lemma mesh_sub (n) {i} (hi : i ≤ k) :
    K.mesh m n k * exp (-period m * ((k-i : ℕ) : ℝ)) = K.mesh m n i := by
  rw [mesh, mesh, mul_assoc, ← exp_add, Nat.cast_sub hi]
  rw [neg_mul, mul_sub, neg_sub, add_sub_cancel]

namespace Good
variable (g : K.Good m)
include g

lemma mesh_pos (n i) : 0 < K.mesh m n i :=
  mul_pos (mul_pos (g.timing.pos n) g.timing.b_pos) (exp_pos _)

/-- The inputs from two-cut are exactly physical step inputs. -/
lemma mesh_inputs (e : K.R = K.mesh m n k) {i} (hi : i < k) (u c x) :
    (u, fromRight (period m) (rate m) (k-i) (outer m K.R c),
      fromLeft (period m) i K.B⁻¹, x) =
    stepAt m (K.mesh m n i) (K.σ n) u c x := by
  have h : K.σ n / K.mesh m n i = fromLeft (period m) i K.B⁻¹ := by
    rw [mesh, fromLeft, neg_mul, exp_neg]
    have hn := g.timing.pos n
    have hb := g.timing.b_pos
    field_simp
  rw [stepAt, h, fromRight_outer m g.timing.r_pos, e, mesh_sub _ hi.le]

/-! ### Physical half passage -/

lemma half (s : Side) :
    Half m energy K.M s (K.inside m s) (K.outside m s) := by
  intro P _ p u x a c l r hu e hx hc hM hl hr

  -- Use the boundary value problem, with phase x throughout
  have ha : CAt ∞ (fun t => outer m K.R (c t)) p :=
    (ContDiff.cAt (cd_outer m K.R)).fun_comp p hc
  have hx' : CAt ∞ (fun t => corner m K.tune s K.L (u t) (x t)) p := by
    have h := (g.tuned.corner_good s K.L).self_of_nhds.2 (x p)
    rw [← e] at h
    exact h.comp (f := fun t => (u t, x t)) p (hu.prodMk hx)
  obtain ⟨k, hk, length⟩ := g.timing.length
  obtain ⟨z, hi, ho, steps⟩ :=
    (g.band s).connect (g.right s hM) (g.left s) (v := K.B⁻¹)
      hu ha (Prod.ext e rfl) hx' hl hr hk

  -- The arm was included in the inside input, but is negligible there
  obtain ⟨y, hy, adjust⟩ :=
    g.setup.bare_inner s g.timing.pos g.timing.tends g.timing.b_pos hc hi

  -- Realize physically along the radius mesh
  obtain ⟨fee, hfee⟩ := (g.band s).physical
  let input n i t := stepAt m (K.mesh m n i) (K.σ n) (u t) (c t) (z n i t)
  let f n i t := fee (K.mesh m n i) (input n i t)
  refine ⟨y, fun n => z n (k n), fun n => ∑ i ∈ Finset.range (k n), f n i, hy, ho, ?_⟩
  filter_upwards [tendsto_fst.eventually length, tendsto_fst.eventually adjust,
    tendsto_fst.eventually (hk.eventually (eventually_gt_atTop 0)),
    tendsto_snd.eventually hu.eventually, tendsto_snd.eventually hc.eventually, steps]
    with ⟨n, t⟩ hn hy hk hu hc hz

  -- Chain k(n) physical hops; all parameter dependence local
  change K.R = K.mesh m n (k n) at hn
  let w i := site m s (K.mesh m n i) (K.σ n) (u t) (c t) (z n i t)
  have w0 : w 0 = (K.inside m s).point n (u t) (a t) (y n t) := by
    unfold w; rw [mesh_zero]; exact hy _ _
  have wk : w (k n) = (K.outside m s).point n (u t) (c t) (z n (k n) t) := by
    unfold w; rw [← hn]; rfl
  dsimp only
  rw [← w0, ← wk]
  refine Stride.chain g.setup.pos w hk ?_
  intro i hi
  have h := hz i hi
  dsimp only at h
  rw [g.mesh_inputs hn hi] at h
  obtain ⟨cz, mem, next⟩ := h
  obtain ⟨cf, sign, hop⟩ := hfee _ _ _ _ _ (g.mesh_pos n i) (g.timing.pos n) mem
  rw [next, ← mesh_succ] at hop
  have ci : ContinuousAt (input n i) t :=
    hu.continuousAt.prodMk
      (((cd_outer m _).continuous.continuousAt.comp hc.continuousAt).prodMk
        (continuousAt_const.prodMk cz))
  exact ⟨hop, sign, cf.comp (f := input n i) ci⟩

/-! ### Repeated turns -/

theorem available (k : ℕ) :
    Available m energy K.σ K.M (K.profile m) (fun u => (k:ℝ) • K.tune.θ u) := by
  have h := repeat_ready g.setup.pos g.M (g.half _) (g.half _) g.inside_seam g.outside_seam k
  exact h.available g.timing.tends (g.reads _) (g.reads _)

end Good
end Kit

theorem Setup.series {m τ} (g : Setup m) (t : Tuned m τ) :
    Series m energy (spinSeq m (seed m τ)) τ.θ := by
  have hb (s) : ∃ b, Band.Good m s b :=
    let ⟨_, h⟩ := g.step s
    Band.exists_good g h
  choose b hb using hb
  intro M hM
  filter_upwards [Kit.eventually_good g t hb hM] with R h
  obtain ⟨_, _, K⟩ := h
  exact ⟨_, K.profile_good, K.available⟩

public theorem spec (e : Euler.Spec) : Spec := by
  intro m hp hn
  have g : Setup m :=
    ⟨hp, hn, e.frame.frame hp, Space.spec hp, Leg.spec, e.armCut, e.radial⟩
  obtain ⟨d, θ, A, ph, h⟩ := linearSpec _ hn
  let τ : Tune := ⟨d, θ, A⟩
  have t : Tuned m τ := ⟨fun s => h.mono (fun _ h => h.1 s), h.mono (fun _ h => h.2)⟩
  exact ⟨seed m τ, θ, g.seed_pos τ, ph, g.series t⟩

end OAI.MathematicalPhysics.NewtonianGravity.Two.Turn
