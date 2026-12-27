module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Sonar.Cut.Heat
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Sonar.Cut.Ladder
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.Trim.Center.Center
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.Trim.Syzygy
public import Mathlib.Analysis.Calculus.LogDeriv
public import Mathlib.Analysis.Meromorphic.Basic
import OAI.NumberTheory.BirchSwinnertonDyer.Restriction
import OAI.NumberTheory.BirchSwinnertonDyer.Audio
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Moment.Core
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.Points.IsAV.Tone
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Sonar.CutAPI
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Sonar.Cut.Convoy
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.Points.IsAV.Correction
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Sonar.Ferry
import Mathlib.Analysis.Meromorphic.Order
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic

public section

noncomputable section

/-!
# Continuation criterion for identical spectra
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.Sonar.TrimSyzygy

open Cut Set Real MeasureTheory Filter
open scoped Topology

/-- Difference affine in log, up to exponential decay. -/
@[expose] def Twin (f g : ℝ → ℝ) : Prop :=
  ∃ a b : ℝ, Cools (fun y => f y - g y - (a + b * log y))

variable {f g h : ℝ → ℝ}

lemma Twin.symm (p : Twin f g) : Twin g f := by
  obtain ⟨a, b, c⟩ := p
  exact ⟨-a, -b, c.neg.congr (.of_forall fun _ => by dsimp; ring)⟩

lemma Twin.trans (p : Twin f g) (q : Twin g h) : Twin f h := by
  obtain ⟨a, b, c⟩ := p
  obtain ⟨u, v, w⟩ := q
  exact ⟨a+u, b+v, (c.add w).congr (.of_forall fun _ => by dsimp; ring)⟩

/-- Partial sum trajectory f; L in centered coordinates;
Q its log derivative, with residues m. -/
structure Body (f : ℝ → ℝ) (L Q : ℂ → ℂ) (m : ℂ → ℝ) : Prop where
  meas : Measurable f
  loc (b : ℝ) (hb : 0 ≤ b) : IntervalIntegrable f volume 0 b
  plays (x : ℝ) (hx : 1/2 < x) : ∃ v, Dip f x v ∧ L x = Complex.exp (-v : ℂ)
  analytic : AnalyticAt ℂ L 1
  mero : Meromorphic Q
  matches_log : Q =ᶠ[𝓝 1] logDeriv L
  res (z : ℂ) : Tendsto (fun w => (w-z)*Q w) (𝓝[≠] z) (𝓝 (m z : ℂ))

variable {L M Q R : ℂ → ℂ} {m n : ℂ → ℝ}
variable (F : Body f L Q m) (G : Body g M R n)

include F in
private lemma one_ne : L 1 ≠ 0 := by
  obtain ⟨_, _, e⟩ := F.plays 1 (by norm_num)
  rw [← Complex.ofReal_one, e]; exact Complex.exp_ne_zero _

include F G

private lemma ratio (p : Twin f g) :
    ∃ (δ : ℝ) (J : ℂ → ℂ) (b : ℂ), 0 < δ ∧ AnalyticOnNhd ℂ J {z | -δ < z.re} ∧
      ∀ x : ℝ, 1/2 < x → L x = Complex.exp (J x + b * Complex.log x) * M x := by
  obtain ⟨a, b, c⟩ := p
  obtain ⟨δ, H, hδ, an, e⟩ := c.extension
    ((F.meas.sub G.meas).sub (by fun_prop))
    (fun y hy => ((F.loc y hy).sub (G.loc y hy)).sub
      (intervalIntegrable_const.add (intervalIntegral.intervalIntegrable_log'.const_mul _)))
  refine ⟨δ, fun z => -H z - (a - b * Real.eulerMascheroniConstant), b, hδ,
    an.neg.sub analyticOnNhd_const, ?_⟩
  intro x hx
  have xp : 0 < x := by linarith
  obtain ⟨u, i, r⟩ := F.plays x hx
  obtain ⟨v, j, s⟩ := G.plays x hx
  have k := (i.sub j).sub ((Dip.const xp a).add ((Dip.logarithm xp).mul b))
  dsimp only
  rw [r, s, ← Complex.exp_add, e, k.val, ← Complex.ofReal_log xp.le]
  congr 1
  push_cast
  ring

private lemma germ {J : ℂ → ℂ} {b : ℂ} (a : AnalyticAt ℂ J 1)
    (e : ∀ x : ℝ, 1/2 < x → L x = Complex.exp (J x + b * Complex.log x) * M x) :
    Q - R =ᶠ[𝓝 1] fun z => deriv J z + b * z⁻¹ := by
  let u z := Complex.exp (J z + b * Complex.log z)
  have t : Tendsto Complex.ofReal (𝓝[≠] 1) (𝓝[≠] 1) := by
    have h : MapsTo Complex.ofReal ({1}ᶜ) {((1:ℝ):ℂ)}ᶜ :=
      fun _ h k => h (Complex.ofReal_injective k)
    simpa using (Complex.continuous_ofReal.continuousAt (x := 1)).continuousWithinAt.tendsto_nhdsWithin
      h
  have v : AnalyticAt ℂ u 1 :=
    (a.add (analyticAt_const.mul (analyticAt_clog Complex.one_mem_slitPlane))).cexp
  have r : L =ᶠ[𝓝 1] fun z => u z * M z := by
    apply (F.analytic.frequently_eq_iff_eventually_eq (v.mul G.analytic)).mp
    apply t.frequently
    apply Eventually.frequently
    filter_upwards [mem_nhdsWithin_of_mem_nhds (lt_mem_nhds (by norm_num : (1:ℝ)/2 < 1))]
      with x hx using e x hx
  filter_upwards [F.matches_log, G.matches_log, a.eventually_analyticAt,
    Complex.isOpen_slitPlane.mem_nhds Complex.one_mem_slitPlane,
    G.analytic.eventually_analyticAt, G.analytic.continuousAt.eventually_ne (one_ne G),
    r.eventually_nhds] with z p q j s k ne h
  have du := (j.differentiableAt.hasDerivAt.add ((Complex.hasDerivAt_log s).const_mul b)).cexp
  change L =ᶠ[𝓝 z] fun z => u z * M z at h
  change HasDerivAt u (u z * _) z at du
  have un : u z ≠ 0 := Complex.exp_ne_zero _
  have l : logDeriv L z = logDeriv (fun z => u z * M z) z := by
    rw [logDeriv_apply, logDeriv_apply, h.deriv_eq, h.eq_of_nhds]
  rw [Pi.sub_apply, p, q, l, logDeriv_fun_mul z un ne du.differentiableAt k.differentiableAt,
    add_sub_cancel_right, logDeriv_apply, du.deriv, mul_div_cancel_left₀ _ un]

theorem symmetry (p : Twin f g) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ z : ℂ, -δ < z.re → z ≠ 0 → m z = n z := by
  obtain ⟨δ, J, b, d, a, e⟩ := ratio F G p
  let H z := deriv J z + b * z⁻¹
  let D := {z : ℂ | -δ < z.re}
  have c : IsPreconnected D := (convex_halfSpace_gt Complex.reCLM.isLinear _).isPreconnected
  have one : (1:ℂ) ∈ D := by change -δ < 1; linarith
  have u : MeromorphicOn ((Q-R) - H) D :=
    (F.mero.sub G.mero).meromorphicOn.sub (fun z hz =>
      (a z hz).deriv.meromorphicAt.add (analyticAt_const.meromorphicAt.mul analyticAt_id.meromorphicAt.inv))
  refine ⟨δ, d, fun z hz ne => ?_⟩
  have t : Q - R =ᶠ[𝓝[≠] z] H := by
    rw [eventuallyEq_iff_sub]
    apply meromorphicOrderAt_eq_top_iff.mp
    by_contra h
    apply u.meromorphicOrderAt_ne_top_of_isPreconnected c hz one h
    rw [meromorphicOrderAt_eq_top_iff]
    apply eventuallyEq_iff_sub.mp
    exact (germ F G (a _ one) e).filter_mono nhdsWithin_le_nhds
  have v : ContinuousAt H z :=
    (a z hz).deriv.continuousAt.add (continuousAt_const.mul (continuousAt_id.inv₀ ne))
  have lim : Tendsto (fun w => (w-z)*H w) (𝓝[≠] z) (𝓝 0) := by
    simpa using (((continuousAt_id.sub_const z).mul v).mono_left
      (nhdsWithin_le_nhds (s := {z}ᶜ)))
  apply Complex.ofReal_injective
  exact sub_eq_zero.mp (tendsto_nhds_unique ((F.res z).sub (G.res z)) (lim.congr' (by
    filter_upwards [t] with w hw
    rw [← hw, Pi.sub_apply, mul_sub])))

end BSD.Sonar.TrimSyzygy

/-!
# Putting the criterion together
-/

namespace BSD.Sonar.TrimSyzygy

open BSDSpec.Sonar MeasureTheory Filter
open scoped ENNReal Topology ComplexConjugate
open Cut Set Real
open BSDSpec.Abelian BSDSpec.Sonar.Trim

/-- To apply Every at high ordinate. -/
@[expose] def StripTest : Prop :=
  ∀ (X Y : Points ℚ), X.IsAV → Y.IsAV →
    ∀ (m n : ℂ → ℝ), Marks X.euler m → Marks Y.euler n →
      (∃ δ : ℝ, 0 < δ ∧ ∀ z : ℂ, -δ < z.re → z ≠ 0 → m z = n z) →
      X.Isogenous Y

variable {K : Type} [Field K] [NumberField K]
variable {A : Points K}

open Liner

private lemma body (h : A.IsAV) {m} (hm : Marks A.euler m) :
    ∃ Q, Body (track A.euler) (fun z => A.euler.L (1+z)) Q m := by
  obtain ⟨f, an, k, -⟩ := (early_ready h hm).leading
  obtain ⟨Q, mero, e, r⟩ := hm
  have g := time_ladder (band K)
  have v := Complex.continuous_re.continuousAt (x := (1:ℂ))
    |>.eventually (lt_mem_nhds (by norm_num : 1/2 < (1:ℂ).re))
  refine ⟨Q, g.measurable_front _, fun b hb => g.int_front _ hb,
    fun x hx => ⟨_, g.dip_front (by linarith) (plays h x hx).1, (plays h x hx).2⟩, ?_, mero,
    v.mono (fun _ h => e h), r⟩
  have a : AnalyticAt ℂ (fun z => f (1+z)) 1 :=
    (an _ (.inl (by norm_num))).comp (analyticAt_const.add analyticAt_id)
  apply a.congr
  filter_upwards [v] with z hz
  exact k _ (by change 1/2 < z.re at hz; simp; linarith)

private lemma mark (h : A.IsAV) : ∃ m, Marks A.euler m :=
  (sharp.setup h).2.2.2.exists

private lemma res_good (h : A.IsAV) : (A.res ℚ).IsAV :=
  (weilRestriction ℚ K).res _ h

private lemma together (h : A.IsAV) :
    Twin (fun y => log (product A y)) (track (A.res ℚ).euler) := by
  obtain ⟨m, hm⟩ := mark h
  rw [track_eq (res_good h) h (restriction_L h)]
  obtain ⟨η, a, C, k⟩ := h.correction
  refine ⟨(A.tau : ℝ) / 2 * log 2, 0, η, a, Asymptotics.IsBigO.of_bound C ?_⟩
  filter_upwards [eventually_ge_atTop 1] with y hy
  rw [zero_mul, add_zero, (early_ready h hm).product_eq, log_exp, track,
    ← stream_re (band K), Real.norm_of_nonneg (exp_pos _).le]
  refine le_trans ?_ (k y hy)
  have u : (A.tau : ℂ) / 2 * log 2 = (((A.tau : ℝ)/2 * log 2 : ℝ) : ℂ) := by push_cast; rfl
  refine le_trans ?_ (Complex.abs_re_le_norm _)
  simp only [u, Complex.sub_re, Complex.ofReal_re, front, time_prime_le]; exact le_rfl

theorem pass (strip : StripTest) : Syzygy := by
  intro K L _ _ _ _ A B h k P Q p q
  have s := Twin.trans p (together h)
  have t := Twin.trans q (together k)
  constructor
  · intro r
    have b := (s.symm.trans r).trans t
    obtain ⟨m, hm⟩ := mark (res_good h)
    obtain ⟨n, hn⟩ := mark (res_good k)
    obtain ⟨_, u⟩ := body (res_good h) hm
    obtain ⟨_, v⟩ := body (res_good k) hn
    exact strip _ _ (res_good h) (res_good k) m n hm hn (symmetry u v b)
  · intro e
    rw [Cut.euler_eq (res_good h) (res_good k) e] at s
    exact s.trans t.symm

end BSD.Sonar.TrimSyzygy

/-!
# The every-center test in the strip
-/

namespace BSD.Sonar.TrimSyzygy

open BSDSpec Abelian BSDSpec.Sonar Choir BSDSpec.Sonar.Trim Center
open Filter Set Real

private lemma scale (B δ : ℝ) (hB : 1 ≤ B) (hd : 0 < δ) :
    ∀ᶠ R in atTop, Eligible R (2*R) ∧ depth B R (2*R) < δ := by
  filter_upwards [eventually_ge_atTop (200000:ℝ),
    tendsto_log_atTop.eventually (eventually_gt_atTop (2*B/δ))] with R hR hl
  have hp : 0 < log R := log_pos (by linarith)
  have p : 0 < R := by linarith
  have hi : m R (2*R) ≤ 2 * log R := by
    rw [two_mul (log R), ← log_mul p.ne' p.ne', m, abs_of_pos (show 0 < 2*R by positivity)]
    apply log_le_log (by positivity)
    nlinarith
  have pm : 0 < m R (2*R) := log_pos (by linarith [abs_nonneg (2*R)])
  constructor
  · unfold Eligible
    nlinarith [log_le_sub_one_of_pos pm, mul_le_mul_of_nonneg_right hR hp.le]
  have d : m R (2*R) / log R ≤ 2 := (div_le_iff₀ hp).mpr hi
  have b : beta R (2*R) ≤ 2 := by
    unfold beta
    linarith [log_le_sub_one_of_pos (div_pos pm hp)]
  rw [depth, div_lt_iff₀ hp]
  linarith [(div_lt_iff₀ hd).mp hl, mul_le_mul_of_nonneg_left b (by linarith : 0 ≤ B)]

private lemma survey (every : Every)
    {I : Type} [Fintype I] (X : I → Voice) (a : I → ℂ) (hx : 0 < h X a)
    (δ : ℝ) (hd : 0 < δ) : ∃ z : ℂ, -δ < z.re ∧ z ≠ 0 ∧ mix X a z ≠ 0 := by
  obtain ⟨_, recov⟩ := every.recovery
  obtain ⟨B, hB, w, hw, r⟩ :=
    ((eventually_ge_atTop 1).and (recov I X _ _ le_rfl zero_lt_one)).exists
  obtain ⟨R, h, ⟨e, b⟩, p⟩ := (r.and ((scale B δ hB hd).and (eventually_gt_atTop 1))).exists
  have count := ((h _ e).counts a hx).total
  have hp : 0 < R := by linarith
  have pos := (show 0 < w * R * log R from mul_pos (mul_pos hw hp) (log_pos p)).trans_le count
  obtain ⟨z, ⟨⟨d, _⟩, i⟩, m⟩ := Set.nonempty_of_ncard_ne_zero (ne_of_gt (Nat.cast_pos.mp pos))
  have v : 0 < z.im := by linarith [(abs_le.mp i).1]
  exact ⟨z, by linarith, by rintro rfl; simp at v, m⟩

private def ordinary {A : Points ℚ} (h : A.IsAV) {m} (hm : Marks A.euler m) : Voice :=
  ⟨A, h, 1, one_mul _, A.euler, (h.proj_one _).mpr rfl, m, hm⟩

open Trace.Moment in
lemma strip (every : Every) : StripTest := by
  rintro A B h k m n hm hn ⟨δ, hd, e⟩
  let X (i : Bool) := if i then ordinary h hm else ordinary k hn
  let a (i : Bool) : ℂ := if i then 1 else -1
  have law := goal.1 ℚ A B h k
  by_contra bad
  have d : pairing X a a = distSq A B := by
    simp only [pairing, Fintype.sum_bool, X, a, Bool.false_eq_true, _root_.ite_true, _root_.ite_false]
    simp only [Choir.multiplicity, ordinary]
    rw [corner_one A A h h, corner_one A B h k, corner_one B A k h,
      corner_one B B k k, distSq, law.symmetric]
    push_cast; simp; ring
  have pos : 0 < BSDSpec.Sonar.Trim.h X a := by
    rw [BSDSpec.Sonar.Trim.h, d, Complex.intCast_re]
    apply sqrt_pos.mpr
    exact_mod_cast lt_of_le_of_ne law.nonneg (Ne.symm (mt law.isogeny.mp bad))
  obtain ⟨z, hz, nz, mix_ne⟩ := survey every X a pos δ hd
  exact mix_ne (by simp [mix, X, a, ordinary, e z hz nz])

end BSD.Sonar.TrimSyzygy

end OAI.NumberTheory.BirchSwinnertonDyer
