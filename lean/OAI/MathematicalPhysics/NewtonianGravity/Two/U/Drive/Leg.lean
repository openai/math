module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.U.Drive.Scalar
import OAI.MathematicalPhysics.NewtonianGravity.TransmitBasic
import OAI.MathematicalPhysics.NewtonianGravity.ImplicitConv
import OAI.MathematicalPhysics.NewtonianGravity.IntegralConv
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

/-!
# Dense transmission factors through transverse excursions

As in "Choosing the size of a link", density comes from excursions
splitting the tangency, exploiting also the multiplicative law of
transmission. See here also `crossings` for existence of transverse
intersections near a contact.

## Elementary density step

An elementary density lemma to use with scalar transmission factors.
The argument that nondensity would imply logarithmic discreteness is
implemented directly via geometric progressions. A variant of the "second
difference" method will supply accumulating ratios.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.U.Drive.Density

open Filter Set
open scoped Topology

/-- Closure after allowing rescaling. -/
def scaled (r : ℝ) (s : Set ℝ) : Set ℝ :=
  closure {x | ∃ a ∈ s, ∃ k : ℤ, x = r ^ k * a}

variable {s t : Set ℝ} {r μ x y : ℝ}

theorem sub (r : ℝ) (hx : x ∈ s) : x ∈ scaled r s :=
  subset_closure ⟨x, hx, 0, by rw [zpow_zero, one_mul]⟩

theorem closed : IsClosed (scaled r s) := isClosed_closure

theorem shift (hr : r ≠ 0) (hx : x ∈ scaled r s) (k : ℤ) : r ^ k * x ∈ scaled r s := by
  refine MapsTo.closure (f := fun a => r ^ k * a) ?_ (continuous_const.mul continuous_id') hx
  rintro _ ⟨a, ha, i, rfl⟩
  exact ⟨a, ha, k+i, by rw [zpow_add₀ hr, mul_assoc]⟩

private theorem lift (f : ℝ → ℝ) (cf : Continuous f)
    (hf : ∀ a ∈ s, ∀ k : ℤ, f (r ^ k * a) ∈ scaled r t)
    (hx : x ∈ scaled r s) : f x ∈ scaled r t := by
  refine closure_minimal ?_ ((closed (s := t) (r := r)).preimage cf) hx
  rintro _ ⟨a, ha, k, rfl⟩
  exact hf a ha k

/-- Product closure up to one positive constant. -/
structure Multiply (C : Set ℝ) (μ : ℝ) : Prop where
  pos : 0 < μ
  mul {x y : ℝ} : x ∈ C → y ∈ C → μ * x * y ∈ C

private theorem multiply (hr : r ≠ 0) (hp : 0 < μ)
    (h : ∀ a ∈ s, ∀ b ∈ s, μ * a * b ∈ scaled r s) : Multiply (scaled r s) μ := by
  refine ⟨hp, fun {x y} hx hy => lift (fun b => μ * x * b)
    (continuous_const.mul continuous_id') (fun b hb j => ?_) hy⟩
  refine lift (fun a => μ * a * (r^j * b))
    ((continuous_const.mul continuous_id').mul continuous_const) (fun a ha i => ?_) hx
  have g := shift hr (h a ha b hb) (i+j)
  rw [zpow_add₀ hr] at g
  rwa [show _ * _ = r^i * r^j * (μ * a * b) by ac_rfl]

/-- Transfer from a dense supply of positive factors by squaring. -/
theorem square (hr : r ≠ 0)
    (hall : ∀ z : ℝ, 0 < z → z ∈ scaled r s)
    (h : ∀ a ∈ s, μ * a ^ 2 ∈ scaled r t)
    (hm : μ ≠ 0) (hx : 0 < x / μ) :
    x ∈ scaled r t := by
  rw [← mul_div_cancel₀ x hm, ← Real.sq_sqrt hx.le]
  refine lift (fun a => μ * a ^ 2) (continuous_const.mul (continuous_id'.pow 2))
    (fun a ha k => ?_) (hall _ (Real.sqrt_pos.mpr hx))
  rw [mul_pow, mul_left_comm, sq (r^k), ← zpow_add₀ hr]
  exact shift hr (h a ha) _

private def Ratio (C : Set ℝ) (t : ℝ) : Prop :=
  ∃ a ∈ C, 0 < a ∧ t * a ∈ C

variable {C : Set ℝ}

private theorem Ratio.div (h : Multiply C μ) (hx : Ratio C x) (hy : Ratio C y) (hp : 0 < y) :
    Ratio C (x/y) := by
  rcases hx with ⟨a, ha, ap, xa⟩
  rcases hy with ⟨b, hb, bp, yb⟩
  refine ⟨_, h.mul ha yb, mul_pos (mul_pos h.pos ap) (mul_pos hp bp), ?_⟩
  rw [mul_left_comm (μ*a), ← mul_assoc, div_mul_cancel₀ _ hp.ne',
    show x * _ = μ * (x*a) * b by ac_rfl]
  exact h.mul xa hb

/-- Ratio source. For amplitudes u accumulating above some positive amplitude,
the factors include x,y with a prescribed squared ratio. -/
def Source (C : Set ℝ) : Prop :=
  ∃ K, 0 < K ∧ ∃ u₀, 0 < u₀ ∧
    ∃ᶠ u in 𝓝[>] u₀, ∃ x ∈ C, ∃ y ∈ C, y ≠ 0 ∧ u * y^2 = K * x^2

private theorem Source.ratios (h : Multiply C μ) (hs : Source C) {b : ℝ} (hb : 1 < b) :
    ∃ t ∈ Ioo 1 b, Ratio C t := by
  rcases hs with ⟨K, hp, u₀, hu, freq⟩
  have pair (v) (hv : u₀ < v) : ∃ u ∈ Ioo u₀ v, Ratio C (u/K) := by
    obtain ⟨u, ⟨x,hx,y,hy,yn,e⟩, ub⟩ := (freq.and_eventually (Ioo_mem_nhdsGT hv)).exists
    refine ⟨u, ub, μ*y*y, h.mul hy hy, ?_, ?_⟩
    · rw [mul_assoc, ← sq]
      exact mul_pos h.pos (sq_pos_of_ne_zero yn)
    rw [mul_assoc μ, mul_left_comm _ μ, div_mul_eq_mul_div, ← sq, e, mul_div_cancel_left₀ _ hp.ne',
      sq, ← mul_assoc]
    exact h.mul hx hx
  obtain ⟨v, ⟨vlo,vhi⟩, rv⟩ := pair (b*u₀) ((one_mul _).symm.trans_lt (mul_lt_mul_of_pos_right hb hu))
  obtain ⟨w, ⟨wlo,whi⟩, rw'⟩ := pair v vlo
  have wp := hu.trans wlo
  have ratio := rv.div h rw' (div_pos wp hp)
  rw [div_div_div_cancel_right₀ hp.ne'] at ratio
  exact ⟨_, ⟨(one_lt_div wp).mpr whi, (div_lt_iff₀ wp).mpr
    (vhi.trans (mul_lt_mul_of_pos_left wlo (zero_lt_one.trans hb)))⟩, ratio⟩

private theorem Ratio.chain (h : Multiply C μ) (hx : Ratio C x) (n : ℕ) :
    ∃ a, 0 < a ∧ ∀ i ≤ n, x^i * a ∈ C := by
  obtain ⟨b, hb, bp, xb⟩ := hx
  induction n with
  | zero =>
    refine ⟨b, bp, fun i hi => ?_⟩
    rw [Nat.eq_zero_of_le_zero hi, pow_zero, one_mul]
    exact hb
  | succ n ih =>
    obtain ⟨a, ap, ha⟩ := ih
    refine ⟨μ * a * b, mul_pos (mul_pos h.pos ap) bp, ?_⟩
    rintro (_|i) hi
    · rw [← mul_assoc, mul_left_comm _ μ]
      exact h.mul (ha 0 (Nat.zero_le _)) hb
    · rw [pow_succ, show _ * _ = μ * (x^i * a) * (x * b) by ac_rfl]
      exact h.mul (ha i (Nat.le_of_succ_le_succ hi)) xb

private theorem Ratio.hit (hr : 0 < r) (hr1 : r < 1) (h : Multiply (scaled r s) μ)
    (hx : Ratio (scaled r s) x) (h1 : 1 < x) (hy : 0 < y) :
    ∃ z ∈ scaled r s, y ≤ z ∧ z < x*y := by
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt r⁻¹ h1
  obtain ⟨a, ha, chain⟩ := hx.chain h n
  obtain ⟨k, klo, khi⟩ := exists_mem_Ioc_zpow (div_pos hy ha) ((one_lt_inv₀ hr).mpr hr1)
  let c := r⁻¹^k * a
  have cp : 0 < c := mul_pos (zpow_pos (inv_pos.mpr hr) _) ha
  by_contra fail
  have bound (i : ℕ) (hi : i ≤ n) : x^i * c < y := by
    induction i with
    | zero =>
      rw [pow_zero, one_mul]
      exact (lt_div_iff₀ ha).mp klo
    | succ i ih =>
      by_contra! e
      apply fail
      refine ⟨_, ?_, e, ?_⟩
      · unfold c
        rw [mul_left_comm, inv_zpow, ← zpow_neg]
        exact shift hr.ne' (chain _ hi) _
      · rw [pow_succ', mul_assoc]
        exact mul_lt_mul_of_pos_left (ih (Nat.le_of_succ_le hi)) (zero_lt_one.trans h1)
  have w := (div_le_iff₀ ha).mp khi
  rw [add_comm, zpow_add₀ (inv_ne_zero hr.ne'), zpow_one, mul_assoc] at w
  exact not_lt_of_ge w ((mul_lt_mul_of_pos_right hn cp).trans (bound n le_rfl))

/-- Density criterion. -/
theorem positive (hr : 0 < r) (hr1 : r < 1)
    (hp : 0 < μ) (hm : ∀ a ∈ s, ∀ b ∈ s, μ * a * b ∈ scaled r s)
    (hs : Source (scaled r s)) (hy : 0 < y) : y ∈ scaled r s := by
  have h := multiply hr.ne' hp hm
  apply closed.closure_subset
  refine Metric.mem_closure_iff.mpr fun ε hε => ?_
  obtain ⟨x, ⟨x1,xb⟩, ratio⟩ := hs.ratios h ((one_lt_div hy).mpr (lt_add_of_pos_right y hε))
  obtain ⟨z,hz,l,u⟩ := ratio.hit hr hr1 h x1 hy
  refine ⟨z,hz,?_⟩
  rw [dist_comm, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr l)]
  exact sub_lt_iff_lt_add'.mpr (u.trans ((lt_div_iff₀ hy).mp xb))

end OAI.MathematicalPhysics.NewtonianGravity.Two.U.Drive.Density

/-!
# Attaching a transverse excursion

We continue with scalar Hénon dynamics. From any forward graph, make a
new one through a long dwell and then a transverse crossing. We have two
asymptotic laws:
* leading term of the momentum shift on scale rⁿ;
* derivative of new amplitude ≃ (factor of excursion) × derivative of
  original amplitude.

Both are proved smoothly, using scalar one-dwell transmission. We also
deduce product closure properties for the factors. Using the leg at a touch
then gives nearby crossings and density of factors modulo powers.
-/

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.U.Drive.Scalar

open Filter Transmit
open scoped Topology ContDiff

variable {A q : ℝ} {f : ℝ → ℝ} (h : Setup A)

/-- Asymptotic laws of the new forward graphs. -/
structure Leg (A : ℝ) (f : ℝ → ℝ) (q : ℝ) (B : Joint) (F : ℕ → ℝ → ℝ) : Prop where
  stable : ∀ᶠ z : ℕ × ℝ in atTop ×ˢ 𝓝 q, Stable A (F z.1) z.2
  conv : CConv ω atTop q F f
  shift : CConv ω atTop q
    (fun n x => (rate A ^ n)⁻¹ * (F n x - f x))
    (fun x => deriv (amplitude A f) x * B.u A)
  amp : CConv ω atTop q
    (fun n => deriv (amplitude A (F n)))
    (fun x => B.factor A * deriv (amplitude A f) x)

/-! ### Helpers -/

theorem fd_apply (f : ℝ → ℝ) (q x : ℝ) : fderiv ℝ f q x = deriv f q * x := by
  rw [← toSpanSingleton_deriv, mul_comm]
  rfl

private theorem inv_deriv (hne : deriv f q ≠ 0) : (fderiv ℝ f q).IsInvertible := by
  refine Symp.isInvertible_of_injective (fun x y e => ?_) rfl
  rw [fd_apply, fd_apply] at e
  exact mul_left_cancel₀ hne e

theorem conv_fixed (cf : ContDiffAt ℝ ω f q) :
    CConv ω (atTop (α := ℕ)) q (fun _ => f) f :=
  cConv_fixed (cf.eventually (by simp))

/-- Simple roots persist. -/
theorem conv_root {F : ℕ → ℝ → ℝ}
    (cf : CConv ω atTop q F f) (hz : f q = 0) (hne : deriv f q ≠ 0) :
    ∃ u : ℕ → ℝ, Tendsto u atTop (𝓝 q) ∧ ∀ᶠ n in atTop, F n (u n) = 0 := by
  have i := (((cConv_id (x := (q,q))).snd.post cf).implicit le_top hz (inv_deriv hne))
  have t := i.conv.tendsto_center
  rw [i.center] at t
  exact ⟨_, t, (tendsto_id.prodMk tendsto_const_nhds).eventually i.solves⟩

private theorem d_pow (A : ℝ) (n : ℕ) : (saddle A).d (saddle A).p0 ^ n =
    rate A ^ n • (1 : Op ℝ) := by
  change (rate A • (1 : Op ℝ)) ^ n = _
  rw [smul_pow, one_pow]

include h

/-- Arriving at a stable branch. -/
private theorem pullback {y g : ℝ → ℝ} {n : ℕ}
    (cf : ContDiffAt ℝ ω f q)
    (cy : ContinuousAt y q) (hg : Stable A g (y q))
    (e : ∀ᶠ x in 𝓝 q, (step A)^[n] (x, f x) = (y x, g (y x))) :
    Stable A f q ∧ rate A ^ n * amplitude A f q = amplitude A g (y q) := by
  have hf : Stable A f q := by
    refine ⟨cf, (hg.tends.comp (((tendsto_sub_atTop_nat n).comp tendsto_fst).prodMk
      (cy.tendsto.comp tendsto_snd))).congr' ?_⟩
    filter_upwards [tendsto_fst.eventually (eventually_ge_atTop n), tendsto_snd.eventually e]
      with ⟨k,x⟩ hk he
    change (step A)^[k-n] (y x, g (y x)) = _
    rw [← he, ← Function.iterate_add_apply, Nat.sub_add_cancel hk]
  refine ⟨hf, ?_⟩
  have w := h.K.amp_transport hf.stableAt hg.stableAt n e.self_of_nhds
  rw [blockD, d_pow] at w
  exact w

theorem Setup.decay : Tendsto (fun n : ℕ => rate A ^ n) atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one h.toBand.rate_pos.le h.toBand.rate_lt

private theorem Setup.nz (n : ℕ) : rate A ^ n ≠ 0 :=
  pow_ne_zero _ h.toBand.rate_pos.ne'

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {z : E} {g : ℕ → E → ℝ} {p : E → ℝ}

omit h in
theorem conv_shrink {r : ℕ → ℝ} (hr : Tendsto r atTop (𝓝 0))
    (q : ℝ) (cg : CConv ω atTop z g p) :
    CConv ω atTop z (fun n x => q + r n * g n x) (fun _ => q) := by
  simpa only [zero_mul, add_zero] using
    (cConv_const (tendsto_const_nhds (x := q))).add ((cConv_const hr).mul cg)

private theorem conv_scale (cf : ContDiffAt ℝ ω f q) (cg : CConv ω atTop z g p) :
    CConv ω atTop z (fun n x => (rate A ^ n)⁻¹ * (f (q + rate A ^ n * g n x) - f q))
      (fun x => deriv f q * p x) := by
  simp only [← fd_apply]
  exact (conv_fixed cf).slope (A := fun _ => q) le_top (cConv_const tendsto_const_nhds)
    cg (cConv_const h.decay) (Eventually.of_forall fun _ => h.nz _)
end

omit h

/-! ### Scalar specialization of the one-dwell formulas -/

/-- Correction to the momentum pair. -/
private def shift (A : ℝ) (f g : ℝ → ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  (deriv (amplitude A f) z.1 * amplitude A g z.2,
    -(deriv (amplitude A g) z.2 * amplitude A f z.1))

private theorem adj_fd (f : ℝ → ℝ) (x y : ℝ) :
    adj (fderiv ℝ f x) y = deriv f x * y := by
  rw [mul_comm]
  simpa only [Real.inner_apply, fd_apply, mul_one] using adj_inner_left (fderiv ℝ f x) y 1

include h in
private theorem interaction_eq {g : ℝ → ℝ} (n : ℕ) (z : ℝ × ℝ) (hg : Stable A g z.2) :
    interaction (saddle A) (station f) (station (-g)) n 0 z =
      rate A ^ n • shift A f g z := by
  rw [interaction, ampD, ampD, adj_fd, adj_fd,
    (hg.amplitude_rev h).deriv_eq, (hg.amplitude_rev h).self_of_nhds]
  rw [show (saddle A).d 0 ^ n = _ from d_pow A n, adj_smul, adj_one]
  change (deriv (amplitude A f) z.1 * (rate A ^ n * amplitude A g z.2),
    -(deriv (amplitude A g) z.2 * (rate A ^ n * amplitude A f z.1))) = _
  rw [mul_left_comm _ (rate A ^ n), mul_left_comm (deriv _ z.2), ← mul_neg]
  rfl

private structure Bridge (A : ℝ) (f : ℝ → ℝ) (q : ℝ) (B : Joint)
    (M : ℕ → ℝ × ℝ → ℝ × ℝ) : Prop where
  spans : ∀ᶠ z : ℕ × ℝ × ℝ in atTop ×ˢ 𝓝 (q,B.q),
    Spans ((step A)^[z.1]) z.2 (M z.1 z.2)
  conv : CConv ω atTop (q,B.q) M (fun z => (f z.1, -B.g z.2))
  expansion : CConv ω atTop (q,B.q)
    (fun n z => (rate A ^ n)⁻¹ • (M n z - (f z.1, -B.g z.2))) (shift A f B.g)

include h

variable {B : Joint} {M : ℕ → ℝ × ℝ → ℝ × ℝ}

private theorem conv_shift (hf : Stable A f q) (hg : Stable A B.g B.q) :
    CConv ω (atTop (α := ℕ)) (q,B.q) (fun _ => shift A f B.g) (shift A f B.g) :=
  let i := cConv_id (k := ω) (l := atTop (α := ℕ)) (x := (q,B.q))
  let s := conv_fixed (hf.amplitude_smooth h)
  let u := conv_fixed (hg.amplitude_smooth h)
  ((i.fst.post (conv_deriv s)).mul (i.snd.post u)).prodMk
    ((i.snd.post (conv_deriv u)).mul (i.fst.post s)).neg

private theorem bridge (hf : Stable A f q) (hg : Stable A B.g B.q) :
    ∃ M, Bridge A f q B M := by
  refine ⟨fun n => link (saddle A) (station f) (station (-B.g)) n 0, ?_⟩
  have info := h.K.single hf.stableAt hg.unstableAt
  have i := (cConv_const (tendsto_const_nhds (x := (0:ℝ)))).prodMk
    (cConv_id (k := ω) (l := atTop (α := ℕ)) (x := (q,B.q)))
  refine ⟨(i.tendsto_nhds.eventually info.gen).mono (fun _ w => w.spans), i.post info.conv, ?_⟩
  have p := h.toBand.rate_pos
  have lo : rate A < Real.sqrt (rate A) :=
    (Real.lt_sqrt p.le).mpr (by rw [sq]; exact mul_lt_of_lt_one_left p h.toBand.rate_lt)
  have hi := (Real.sqrt_lt p.le zero_le_one).mpr (by rw [one_pow]; exact h.toBand.rate_lt)
  have err := i.post (info.expansion lo hi)
  refine (err.add (conv_shift h hf hg)).congr ?_ (Eventually.of_forall fun _ => (zero_add _).symm)
  filter_upwards [tendsto_snd.eventually ((continuous_snd.tendsto _).eventually (hg.near h))]
    with z hz
  rw [pow_right_comm, Real.sq_sqrt p.le, interaction_eq h _ _ hz,
    smul_sub _ _ (rate A ^ _ • _), inv_smul_smul₀ (h.nz _), sub_add_cancel]
  rfl

/-! ### Solving at arrival

Use arriving position y = B.q + rⁿ z. The scaled mismatch of
momenta there tends smoothly to a function affine in z; so z as
function of starting position tends to `center`. The amplitude
transport reads the new amplitude as r⁻ⁿ times that at y; this
has a smooth limit after subtracting the position-independent
r⁻ⁿ times amplitude at B.q. Hence the derivative assertion.
-/

private def center (A : ℝ) (f : ℝ → ℝ) (B : Joint) (x : ℝ) : ℝ :=
  -(B.du A * amplitude A f x) / B.tilt

private def mismatch (A : ℝ) (B : Joint) (M : ℕ → ℝ × ℝ → ℝ × ℝ) (n : ℕ)
    (z : ℝ × ℝ) : ℝ :=
  let y := B.q + rate A ^ n * z.2
  (rate A ^ n)⁻¹ * (B.f y - (M n (z.1,y)).2)

private theorem mismatch_conv (hb : Crossing A B) (m : Bridge A f q B M) (z₀ : ℝ) :
    CConv ω atTop (q,z₀) (mismatch A B M)
      (fun z => B.tilt * z.2 - -(B.du A * amplitude A f z.1)) := by
  have i := cConv_id (k := ω) (l := atTop (α := ℕ)) (x := (q,z₀))
  have e := ((i.fst.prodMk (conv_shrink h.decay B.q i.snd)).post m.expansion).snd
  refine ((conv_scale h hb.toMeets.smooth i.snd).sub e).congr (Eventually.of_forall ?_) .rfl
  rintro ⟨n,x,z⟩
  rw [hb.zero, sub_zero]
  dsimp only [mismatch, Joint.gap, Prod.smul_snd, smul_eq_mul, Prod.snd_sub]
  rw [← mul_sub, sub_neg_eq_add, add_sub_add_right_eq_sub]

private def arrival (A : ℝ) (B : Joint) (Z : ℕ → ℝ → ℝ) (n : ℕ) (x : ℝ) :=
  B.q + rate A ^ n * Z n x

private theorem solve (hf : Stable A f q) (hb : Crossing A B) (m : Bridge A f q B M) :
    ∃ Z, CConv ω atTop q Z (center A f B) ∧
      ∀ᶠ z : ℕ × ℝ in atTop ×ˢ 𝓝 q, let y := arrival A B Z z.1 z.2
        B.f y = (M z.1 (z.2,y)).2 := by
  have cz : ContinuousAt (center A f B) q :=
    (continuousAt_const.mul (hf.amplitude_smooth h).continuousAt).neg.div_const _
  have e (x) : B.tilt * center A f B x - -(B.du A * amplitude A f x) = 0 :=
    sub_eq_zero.mpr (mul_div_cancel₀ _ hb.ne)
  have ne (z c : ℝ) : deriv (fun t => B.tilt * t - c) z ≠ 0 := by
    rw [(((hasDerivAt_id' z).const_mul B.tilt).sub_const c).deriv, mul_one]
    exact hb.ne
  have i := (mismatch_conv h hb m _).implicit_graph le_top cz
    (Eventually.of_forall e) (inv_deriv (ne _ (-(B.du A * amplitude A f q))))
  exact ⟨_, i.conv, i.solves.mono fun _ w =>
    sub_eq_zero.mp ((mul_eq_zero.mp w).resolve_left (inv_ne_zero (h.nz _)))⟩

private theorem leg_amp (hf : Stable A f q) (hb : Crossing A B) {F Z : ℕ → ℝ → ℝ}
    (cz : CConv ω atTop q Z (center A f B))
    (t : ∀ᶠ z : ℕ × ℝ in atTop ×ˢ 𝓝 q,
      rate A ^ z.1 * amplitude A (F z.1) z.2 = amplitude A B.f (arrival A B Z z.1 z.2)) :
    CConv ω atTop q (fun n => deriv (amplitude A (F n)))
      (fun x => B.factor A * deriv (amplitude A f) x) := by
  have a : CConv ω atTop q (fun n x => amplitude A (F n) x - (rate A ^ n)⁻¹ * B.s A)
      (fun x => B.factor A * amplitude A f x) := by
    refine (conv_scale h (hb.left.amplitude_smooth h) cz).congr
      (t.mono fun z tz => ?_) (Eventually.of_forall fun x => ?_)
    · unfold arrival at tz
      rw [← tz, mul_sub, inv_mul_cancel_left₀ (h.nz _)]
      rfl
    · dsimp only [center, Joint.factor, Joint.ds]
      rw [← mul_div_assoc, div_mul_eq_mul_div, mul_neg, neg_mul, mul_assoc]
  refine (conv_deriv a).congr (Eventually.of_forall fun _ => (deriv_sub_const _).symm) ?_
  exact (hf.near h).mono fun _ w =>
    (((w.amplitude_smooth h).differentiableAt (by simp)).hasDerivAt.const_mul _).deriv.symm

omit h in
private theorem join_germ {P : ℕ × ℝ → Prop} (hp : ∀ᶠ z in atTop ×ˢ 𝓝 q, P z) :
    ∀ᶠ z : ℕ × ℝ in atTop ×ˢ 𝓝 q, ∀ᶠ x in 𝓝 z.2, P (z.1,x) :=
  let ⟨_, ha, _, hb, e⟩ := eventually_prod_iff.mp hp
  eventually_prod_iff.mpr ⟨_, ha, _, hb.eventually_nhds, fun {_} a {_} b => b.mono (fun _ => e a)⟩

/-- Attach the transverse excursion. -/
theorem Stable.leg (hf : Stable A f q) (hb : Crossing A B) : ∃ F, Leg A f q B F := by
  obtain ⟨M, m⟩ := bridge h hf hb.right
  obtain ⟨Z, cz, sol⟩ := solve h hf hb m
  let y := arrival A B Z
  let F := fun n x => (M n (x,y n x)).1
  have cy : CConv ω atTop q y (fun _ => B.q) := conv_shrink h.decay B.q cz
  have i := cConv_id.prodMk cy
  have cf : CConv ω atTop q F f := (i.post m.conv).fst
  have join : ∀ᶠ z : ℕ × ℝ in atTop ×ˢ 𝓝 q,
      (step A)^[z.1] (z.2, F z.1 z.2) = (y z.1 z.2, B.f (y z.1 z.2)) := by
    filter_upwards [sol, i.tendsto_nhds.eventually m.spans] with z s t
    change B.f (y _ _) = _ at s
    rw [s]
    exact t
  have pb : ∀ᶠ z : ℕ × ℝ in atTop ×ˢ 𝓝 q, Stable A (F z.1) z.2 ∧
      rate A ^ z.1 * amplitude A (F z.1) z.2 = amplitude A B.f (y z.1 z.2) := by
    filter_upwards [cf.eventually_contDiffAt, cy.eventually_contDiffAt,
      cy.tendsto.eventually (hb.left.near h), join_germ join] with z c t g e
    exact pullback h c t.continuousAt g e
  exact ⟨F, pb.mono (fun _ w => w.1), cf, (i.post m.expansion).fst,
    leg_amp h hf hb cz (pb.mono fun _ w => w.2)⟩

omit h

/-! ### Product closure -/

def factors (A : ℝ) : Set ℝ := {a | ∃ C, Crossing A C ∧ C.factor A = a}

def symmetric (A : ℝ) : Set ℝ := {a | ∃ C, Crossing A C ∧ C.f = C.g ∧ C.factor A = a}

variable {C D : Joint}

private theorem compose (hc : Crossing A C) {F G : ℕ → ℝ → ℝ}
    (hf : Leg A C.f C.q B F) (hg : Leg A C.g C.q D G) :
    ∃ q : ℕ → ℝ, let J := fun n => Joint.mk (F n) (G n) (q n)
      (∀ᶠ n in atTop, Crossing A (J n)) ∧
      Tendsto (fun n => (J n).factor A) atTop (𝓝 (C.factor A * B.factor A * D.factor A)) := by
  have s := hf.conv.add hg.conv
  obtain ⟨q, t, hz⟩ := conv_root s hc.zero hc.ne
  have d := (conv_deriv s).tendsto_apply t
  refine ⟨q, ?_, ?_⟩
  · have p := tendsto_id.prodMk t
    filter_upwards [p.eventually hf.stable, p.eventually hg.stable,
      hz, d.eventually_ne hc.ne] with n l r z e
    exact ⟨⟨l, r, z⟩, e⟩
  · rw [show C.factor A = -_ / _ from rfl, div_mul_eq_mul_div, div_mul_eq_mul_div, neg_mul, neg_mul,
      show _ * D.factor A = B.factor A * C.ds A * (D.factor A * C.du A) by ac_rfl]
    exact ((hf.amp.tendsto_apply t).mul (hg.amp.tendsto_apply t)).neg.div d hc.ne

include h

theorem Crossing.product (hc : Crossing A C) {a b : ℝ} (ha : a ∈ factors A)
    (hb : b ∈ factors A) : C.factor A * a * b ∈ closure (factors A) := by
  obtain ⟨B, hB, rfl⟩ := ha
  obtain ⟨D, hD, rfl⟩ := hb
  obtain ⟨F, hf⟩ := hc.left.leg h hB
  obtain ⟨G, hg⟩ := hc.right.leg h hD
  obtain ⟨_, cr, t⟩ := compose hc hf hg
  exact mem_closure_of_tendsto t (cr.mono fun _ w => ⟨_, w, rfl⟩)

theorem Crossing.square (hc : Crossing A C) (e : C.f = C.g) {a : ℝ} (ha : a ∈ factors A) :
    C.factor A * a ^ 2 ∈ closure (symmetric A) := by
  obtain ⟨B, hB, rfl⟩ := ha
  obtain ⟨F, hf⟩ := hc.left.leg h hB
  obtain ⟨_, cr, t⟩ := compose hc hf (show Leg A C.g C.q B F by rwa [← e])
  rw [sq, ← mul_assoc]
  exact mem_closure_of_tendsto t (cr.mono fun _ w => ⟨_, w, rfl, rfl⟩)

/-! ### Splitting at a touch

Take a leg through B of positive incoming amplitude u. The leading
momentum shift is negative, so two transverse crossings form (scaled zoom
by rⁿ for leg indexed by 2n). Compute their factor magnitudes
asymptotically: this is what will give `Density.Source`.
-/

omit h

def Joint.quad (C : Joint) := (2:ℝ)⁻¹ * fderiv ℝ (fderiv ℝ C.gap) C.q 1 1

theorem Joint.second (C : Joint) (x : ℝ) :
    fderiv ℝ (fderiv ℝ C.gap) C.q x x = 2 * C.quad * x ^ 2 := by
  calc
    _ = fderiv ℝ (fderiv ℝ C.gap) C.q (x • (1:ℝ)) (x • (1:ℝ)) := by
      rw [smul_eq_mul, mul_one]
    _ = _ := by
      rw [map_smul, map_smul, smul_apply, smul_eq_mul, smul_eq_mul, quad]
      ring

namespace Touch

variable (hc : Touch A C)
include h hc

private def zoom (q r : ℝ) (f : ℝ → ℝ) (z : ℝ) :=
  (r ^ 2)⁻¹ * f (q + r * z)

private theorem taylor (z : ℝ) :
    CConv ω atTop z (fun n => zoom C.q (rate A ^ n) C.gap)
      (fun x => C.quad * x ^ 2) := by
  refine ((conv_fixed hc.toMeets.smooth).slope_sq (A := fun _ => C.q) le_top
    (cConv_const tendsto_const_nhds) cConv_id (cConv_const h.decay)
    (Eventually.of_forall fun _ => h.nz _)).congr (Eventually.of_forall ?_)
    (Eventually.of_forall ?_)
  · intro w
    rw [hc.zero, fd_apply, show deriv C.gap C.q = 0 from hc.slope,
      zero_mul, smul_zero, sub_zero, sub_zero]
    rfl
  · intro x
    dsimp only
    rw [smul_eq_mul, C.second, mul_assoc (2:ℝ), inv_mul_cancel_left₀ two_ne_zero]

theorem quad_pos : 0 < C.quad := by
  have t := (hc.taylor h 1).tendsto_center
  rw [one_pow, mul_one] at t
  refine lt_of_lt_of_le (by norm_num : (0:ℝ) < 0.5) (ge_of_tendsto t ?_)
  filter_upwards [((conv_shrink h.decay C.q (cConv_id (x := (1:ℝ)))).tendsto_center).eventually
    hc.quadratic] with n hn
  rw [add_sub_cancel_left, mul_one] at hn
  rw [zoom, mul_one, ← div_eq_inv_mul]
  exact (le_div_iff₀ (sq_pos_of_ne_zero (h.nz n))).mpr hn

omit h hc

private def limitGap (A : ℝ) (C B : Joint) (x : ℝ) :=
  C.quad * x ^ 2 + C.ds A * B.u A

private theorem gap_slope (A : ℝ) (C B : Joint) (z : ℝ) :
    deriv (limitGap A C B) z = 2 * C.quad * z := by
  unfold limitGap
  simp only [sq]
  have d := (hasDerivAt_id' z).mul (hasDerivAt_id' z)
  refine ((d.const_mul C.quad).add_const _).deriv.trans ?_
  ring

include h hc in
private theorem side {s : ℝ} (hs : s ≠ 0) (hu : 0 < B.u A) :
    ∃ z, limitGap A C B z = 0 ∧ 0 < z / s := by
  have hp := div_pos (neg_pos.mpr (mul_neg_of_neg_of_pos hc.ds_neg hu)) (hc.quad_pos h)
  have e : C.quad * Real.sqrt (-(C.ds A * B.u A) / C.quad) ^ 2 + C.ds A * B.u A = 0 := by
    rw [Real.sq_sqrt hp.le, mul_div_cancel₀ _ (hc.quad_pos h).ne', neg_add_cancel]
  rcases hs.lt_or_gt with l|g
  · refine ⟨_, ?_, div_pos_of_neg_of_neg (neg_neg_of_pos (Real.sqrt_pos.mpr hp)) l⟩
    rwa [limitGap, neg_sq]
  · exact ⟨_, e, div_pos (Real.sqrt_pos.mpr hp) g⟩

private theorem twice : Tendsto (fun n : ℕ => n+n) atTop atTop :=
  tendsto_atTop_mono (fun n => Nat.le_add_right n n) tendsto_id

private def perturbed (C : Joint) (F : ℕ → ℝ → ℝ) (n : ℕ) (x : ℝ) :=
  F (n+n) x + C.g x

include h hc in
private theorem perturb_conv {F : ℕ → ℝ → ℝ} (hf : Leg A C.f C.q B F) (z : ℝ) :
    CConv ω atTop z (fun n => zoom C.q (rate A ^ n) (perturbed C F n)) (limitGap A C B) := by
  have s := (conv_shrink h.decay C.q (cConv_id (x := z))).post (hf.shift.reindex twice)
  refine ((hc.taylor h z).add s).congr (Eventually.of_forall ?_) .rfl
  intro w
  rw [zoom, zoom, perturbed, Joint.gap, pow_add, ← sq, ← mul_add, ← add_sub_assoc,
    add_assoc, add_sub_cancel_left, add_comm (C.g _)]

private theorem zoom_deriv {r z : ℝ} (hr : r ≠ 0) (cf : DifferentiableAt ℝ f (q+r*z)) :
    deriv f (q+r*z) / r = deriv (zoom q r f) z := by
  have d := cf.hasDerivAt.comp z (((hasDerivAt_id' z).const_mul r).const_add q)
  refine Eq.trans ?_ ((d.const_mul _).deriv.symm)
  rw [sq, mul_inv_rev, mul_one, mul_assoc, mul_comm (deriv _ _) r, inv_mul_cancel_left₀ hr,
    div_eq_inv_mul]

include h hc

private def gain (A : ℝ) (C B : Joint) (z : ℝ) :=
  -(B.factor A * C.ds A * C.du A) / (2*C.quad*z)

/-- A new crossing near either simple root, with limiting scaled factor. -/
private theorem split (hb : Crossing A B) {z : ℝ} (hz : limitGap A C B z = 0) (zne : z ≠ 0) :
    ∃ (u : ℕ → ℝ) (J : ℕ → Joint), Tendsto u atTop (𝓝 z) ∧
      (∀ᶠ n in atTop, Crossing A (J n) ∧ (J n).g = C.g ∧ (J n).q = C.q + rate A ^ n * u n) ∧
      Tendsto (fun n => rate A ^ n * (J n).factor A) atTop (𝓝 (gain A C B z)) := by
  obtain ⟨F, hf⟩ := hc.left.leg h hb
  have ne := mul_ne_zero (mul_ne_zero two_ne_zero (hc.quad_pos h).ne') zne
  have pc := hc.perturb_conv h hf z
  obtain ⟨u, tu, hu⟩ := conv_root pc hz (by rwa [gap_slope])
  let x := fun n => C.q + rate A ^ n * u n
  have tx : Tendsto x atTop (𝓝 C.q) :=
    (conv_shrink h.decay C.q cConv_id).tendsto_apply tu
  let J : ℕ → Joint := fun n => ⟨F (n+n), C.g, x n⟩
  have m : ∀ᶠ n in atTop, Meets A (J n) := by
    filter_upwards [(twice.prodMk tx).eventually hf.stable, tx.eventually (hc.right.near h),
      hu] with n l r e
    exact ⟨l, r, (mul_eq_zero.mp e).resolve_left (inv_ne_zero (pow_ne_zero _ (h.nz n)))⟩
  have d : Tendsto (fun n => (J n).tilt / rate A ^ n) atTop (𝓝 (2*C.quad*z)) := by
    rw [← gap_slope A C B]
    refine ((conv_deriv pc).tendsto_apply tu).congr' (m.mono fun n mn => ?_)
    exact (zoom_deriv (h.nz n) (mn.smooth.differentiableAt (by simp))).symm
  refine ⟨u, J, tu, ?_, ?_⟩
  · filter_upwards [m, d.eventually_ne ne] with n mn dn
    exact ⟨⟨mn, fun e => dn ((congrArg (· / _) e).trans (zero_div _))⟩, rfl, rfl⟩
  · have l : Tendsto (fun n => (J n).ds A) atTop (𝓝 (B.factor A * C.ds A)) :=
      (hf.amp.reindex twice).tendsto_apply tx
    have r : Tendsto (fun n => (J n).du A) atTop (𝓝 (C.du A)) :=
      (conv_deriv (conv_fixed (hc.right.amplitude_smooth h))).tendsto_apply tx
    refine ((l.mul r).neg.div d ne).congr (fun n => ?_)
    dsimp
    rw [Joint.factor, div_div_eq_mul_div, mul_comm _ (rate A ^ n), mul_div_assoc]

/-- Nearby transverse crossings preserving the past branch. -/
theorem crossings {s : ℝ} (hs : s ≠ 0) :
    ∃ᶠ ε in 𝓝[>] (0:ℝ), ∃ J, Crossing A J ∧ J.g = C.g ∧ J.q = C.q + ε*s := by
  obtain ⟨B,hb,_,_,hu⟩ := h.base_neg
  obtain ⟨z,hz,p⟩ := hc.side h hs hu
  have ne : z ≠ 0 := by rintro rfl; rw [zero_div] at p; exact lt_irrefl _ p
  obtain ⟨u,J,t,good,_⟩ := hc.split h hb hz ne
  have d := t.div_const s
  have e : Tendsto (fun n => rate A ^ n * (u n / s)) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, (d.eventually_const_lt p).mono fun n dn =>
      mul_pos (pow_pos h.toBand.rate_pos n) dn⟩
    simpa only [zero_mul] using h.decay.mul d
  refine e.frequently (good.frequently.mono fun n w => ⟨J n, w.1, w.2.1, ?_⟩)
  rw [mul_assoc, div_mul_cancel₀ _ hs]
  exact w.2.2

omit h hc in
private theorem increasing {d : ℝ} (hf : HasDerivAt f d 0) (hd : 0 < d) :
    Tendsto f (𝓝[>] 0) (𝓝[>] (f 0)) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨hf.continuousAt.continuousWithinAt, ?_⟩
  filter_upwards [hf.tendsto_slope_zero_right.eventually_const_lt hd,
    self_mem_nhdsWithin] with x hx xp
  rw [zero_add] at hx
  exact sub_pos.mp (pos_of_mul_pos_right hx (inv_pos.mpr xp).le)

private theorem amplitudes :
    ∃ᶠ u in 𝓝[>] (C.u A), ∃ B, Crossing A B ∧ B.u A = u := by
  let p := fun ε : ℝ => C.q + ε * (-1)
  have e : p 0 = C.q := by simp only [p, zero_mul, add_zero]
  have d : HasDerivAt (amplitude A C.g) (C.du A) (p 0) := by
    rw [e]
    exact ((hc.right.amplitude_smooth h).differentiableAt (by simp)).hasDerivAt
  have dp : HasDerivAt p (1 * (-1)) 0 := ((hasDerivAt_id' _).mul_const _).const_add _
  have t := increasing (d.comp 0 dp)
    (mul_pos_of_neg_of_neg hc.du_neg (by rw [one_mul]; exact neg_one_lt_zero))
  rw [Function.comp_apply, e] at t
  refine t.frequently ((hc.crossings h (neg_ne_zero.mpr one_ne_zero)).mono ?_)
  rintro ε ⟨B, hb, g, q⟩
  exact ⟨B, hb, by rw [Joint.u, g, q]; rfl⟩

/-! ### Magnitudes of factors and density -/

private def coeff (A : ℝ) (C : Joint) :=
  (-C.ds A * C.du A ^ 2) / (4 * C.quad)

private theorem law {z : ℝ} (hz : limitGap A C B z = 0) (ne : z ≠ 0) :
    B.u A * gain A C B z ^ 2 = coeff A C * B.factor A ^ 2 := by
  have g := (hc.quad_pos h).ne'
  unfold gain coeff
  unfold limitGap at hz
  rw [div_pow, ← mul_div_assoc, div_mul_eq_mul_div, div_eq_div_iff
    (pow_ne_zero _ (mul_ne_zero (mul_ne_zero two_ne_zero g) ne))
    (mul_ne_zero (by norm_num) g)]
  linear_combination
    (4 * C.quad * C.ds A * C.du A ^ 2 * B.factor A ^ 2) * hz

variable {n : ℕ}

private theorem gain_mem (hn : 0 < n) (hb : Crossing A B)
    {z : ℝ} (hz : limitGap A C B z = 0) (ne : z ≠ 0) :
    gain A C B z ∈ Density.scaled (rate A ^ n) (factors A) := by
  obtain ⟨_,J,_,good,t⟩ := hc.split h hb hz ne
  have k : Tendsto (fun i => n*i) atTop atTop :=
    tendsto_atTop_mono (fun i => Nat.le_mul_of_pos_left i hn) tendsto_id
  refine mem_closure_of_tendsto (t.comp k) ((k.eventually good).mono fun i w =>
    ⟨(J (n*i)).factor A, ⟨_, w.1, rfl⟩, (i:ℤ), ?_⟩)
  rw [zpow_natCast, ← pow_mul]
  rfl

private theorem source (hn : 0 < n) :
    Density.Source (Density.scaled (rate A ^ n) (factors A)) := by
  have g := hc.quad_pos h
  have p : 0 < coeff A C :=
    div_pos (mul_pos (neg_pos.mpr hc.ds_neg) (sq_pos_of_ne_zero hc.du_neg.ne))
      (mul_pos (by norm_num) g)
  refine ⟨_, p, _, hc.u_pos, ((hc.amplitudes h).and_eventually self_mem_nhdsWithin).mono ?_⟩
  rintro _ ⟨⟨B,hb,rfl⟩,v⟩
  obtain ⟨z,hz,q⟩ := hc.side h one_ne_zero (hc.u_pos.trans v)
  rw [div_one] at q
  exact ⟨_, Density.sub _ ⟨B,hb,rfl⟩, _, hc.gain_mem h hn hb hz q.ne',
    div_ne_zero
      (neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero (hb.factor_ne h) hc.ds_neg.ne) hc.du_neg.ne))
      (mul_ne_zero (mul_ne_zero two_ne_zero g.ne') q.ne'),
    hc.law h hz q.ne'⟩

omit h hc in
private theorem lift {r : ℝ} {s : Set ℝ} : closure s ⊆ Density.scaled r s :=
  closure_minimal (fun _ => Density.sub _) Density.closed

/-- Symmetric-connector factors are dense modulo powers. -/
theorem dense (hn : 0 < n) {x : ℝ} (hx : x ≠ 0) :
    x ∈ Density.scaled (rate A ^ n) (symmetric A) := by
  obtain ⟨B,hb,e,p⟩ := h.base_pos
  have rp := h.toBand.rate_pos
  have rt := pow_pos rp n
  have all (z) (hz : 0 < z) : z ∈ Density.scaled (rate A ^ n) (factors A) :=
    Density.positive rt (pow_lt_one₀ rp.le h.toBand.rate_lt hn.ne') p
      (fun _ a _ b => lift (hb.product h a b)) (hc.source h hn) hz
  rcases hx.lt_or_gt with l|g
  · obtain ⟨D,hd,d,u,_⟩ := h.base_neg
    exact Density.square rt.ne' all (fun _ a => lift (hd.square h d a)) u.ne
      (div_pos_of_neg_of_neg l u)
  · exact Density.square rt.ne' all (fun _ a => lift (hb.square h e a)) p.ne'
      (div_pos g p)

end Touch
end OAI.MathematicalPhysics.NewtonianGravity.Two.U.Drive.Scalar
