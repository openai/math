module

public import OAI.NumberTheory.Langlands.Digit.OrdinaryModel

/-!
# Changing rounding conventions

Here and in `Graticule.GraticuleBox`. Complements the ordinary specification including
the exact-functor and band assertions. We used definite choices of
conventions (e.g. for representatives and rounding); here we verify
independence under changes.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.First
open Digit Filter Set
open scoped Topology

/-- Rounding choices as in `orddigit` (or slightly more general).
Use `u` = −log(radius), `r*` = radius approximation (`rad` times log p),
`temp` pointwise rational approximation (no need to specify basis for
provenance). Step functions on intervals use our half-open convention. -/
structure Graticule (s : Scale) (p : ℕ) [Fact p.Prime] where
  temp : ℕ → ℝ → ℚ
  rad : ℕ → ℝ → ℚ
  converge t : Tendsto (fun i => (temp i t : ℝ)) s.l (𝓝 t)
  add t v : ∀ᶠ i in s.l, temp i (t + v) = temp i t + temp i v
  uniform (ε : ℝ) : 0 < ε → ∀ᶠ i in s.l, ∀ u ∈ slit p,
    |rad i u * logP p - Real.exp (-u)| < ε
  step : ∀ᶠ i in s.l, StepOn (rad i) (slit p)

namespace Graticule

variable {s : Scale} {p : ℕ} [Fact p.Prime] (g : Graticule s p)

/-- Rounded depth in units log p. -/
def depth (t : ℝ) (i : ℕ) (u : ℝ) : ℚ := s.n i * g.temp i t * g.rad i u

variable {a b c d t : ℝ}

lemma step_depth (t : ℝ) : ∀ᶠ i in s.l, StepOn (g.depth t i) (slit p) :=
  g.step.mono fun _ hi => hi.map (_ * ·)

lemma depth_add (t v : ℝ) :
    ∀ᶠ i in s.l, ∀ u, g.depth (t+v) i u = g.depth t i u + g.depth v i u := by
  filter_upwards [g.add t v] with _ hi _
  rw [depth, depth, depth, hi, mul_add, add_mul]

lemma depth_zero : ∀ᶠ i in s.l, ∀ u, g.depth 0 i u = 0 := by
  simpa only [zero_add, left_eq_add] using g.depth_add 0 0

lemma accuracy (ha : a < t) (hb : t < b) :
    ∀ᶠ i in s.l, ∀ u ∈ slit p, g.depth t i u * logP p ∈
      Icc (s.n i * a * Real.exp (-u)) (s.n i * b * Real.exp (-u)) := by
  have h : {x : ℝ × ℝ | x.1 * x.2 ∈ Icc a b} ∈ 𝓝 (t,1) :=
    (continuous_fst.mul continuous_snd).continuousAt
      (by simpa only [Pi.mul_apply, mul_one] using Icc_mem_nhds ha hb)
  obtain ⟨S,hS,T,hT,h⟩ := mem_nhds_prod_iff.mp h
  obtain ⟨ε,hε,hT⟩ := Metric.mem_nhds_iff.mp hT
  filter_upwards [(g.converge t).eventually hS, g.uniform _ hε] with i hi hr u hu
  have hE := (exp_neg_bounds p hu).1
  have eu := Real.exp_pos (-u)
  have hU : g.rad i u * logP p / Real.exp (-u) ∈ T := hT (by
    rw [Metric.mem_ball, Real.dist_eq, div_sub_one eu.ne', abs_div, abs_of_pos eu]
    exact lt_of_le_of_lt (div_le_self (abs_nonneg _) hE) (hr u hu))
  have hp : g.temp i t * (g.rad i u * logP p / Real.exp (-u)) ∈ Icc a b :=
    h (mk_mem_prod hi hU)
  rw [← mul_div_assoc, mem_Icc, div_le_iff₀ eu, le_div_iff₀ eu] at hp
  simpa only [depth, Rat.cast_mul, Rat.cast_natCast, mul_assoc, mem_Icc] using
    And.intro (mul_le_mul_of_nonneg_left hp.1 (Nat.cast_nonneg (s.n i)))
      (mul_le_mul_of_nonneg_left hp.2 (Nat.cast_nonneg (s.n i)))

lemma depth_nonneg (h : 0 ≤ a) : ∀ᶠ i in s.l, ∀ u ∈ slit p, 0 ≤ g.depth a i u := by
  rcases h.eq_or_lt with rfl | h
  · exact g.depth_zero.mono fun _ hi u _ => (hi u).ge
  filter_upwards [g.accuracy h (lt_add_one _)] with i hi u hu
  have he := (hi u hu).1
  rw [mul_zero, zero_mul] at he
  exact_mod_cast nonneg_of_mul_nonneg_left he (logP_pos p)

lemma depth_le (h : a < b) :
    ∀ᶠ i in s.l, ∀ u ∈ slit p, g.depth a i u ≤ roundDepth p (s.n i) b u := by
  obtain ⟨t,ha,hb⟩ := exists_between h
  filter_upwards [g.accuracy (sub_one_lt _) ha,
    s.tends.eventually (eventually_roundDepth p hb (lt_add_one _))] with i hi he u hu
  exact_mod_cast le_of_mul_le_mul_right ((hi u hu).2.trans (he u).1) (logP_pos p)

lemma le_depth (h : a < b) :
    ∀ᶠ i in s.l, ∀ u ∈ slit p, roundDepth p (s.n i) a u ≤ g.depth b i u := by
  obtain ⟨t,ha,hb⟩ := exists_between h
  filter_upwards [s.tends.eventually (eventually_roundDepth p (sub_one_lt _) ha),
    g.accuracy hb (lt_add_one _)] with i he hi u hu
  exact_mod_cast le_of_mul_le_mul_right ((he u).2.trans (hi u hu).1) (logP_pos p)

variable {D : ℕ → Type} [∀ i, AddCommGroup (D i)]
local notation "G" => s.geom p D
variable {U V : OShell p D}

/-- Alternative rounded action. -/
def move (t : ℝ) (U : OShell p D) : OShell p D :=
  fun i u => qshift (g.depth t i u) (U i u)

/-- Literal model bounds as in orddigit, in these conventions. -/
def Boxed (a b : ℝ) (U : OShell p D) : Prop :=
  ∀ᶠ i in s.l, ∀ u ∈ slit p,
    g.move b (G).std i u ≤ U i u ∧ U i u ≤ g.move a (G).std i u

lemma move_zero (U : OShell p D) : ∀ᶠ i in s.l, g.move 0 U i = U i := by
  filter_upwards [g.depth_zero] with i hi
  funext u
  rw [move, hi, qshift_zero]

lemma move_add (a b : ℝ) (U : OShell p D) :
    ∀ᶠ i in s.l, g.move (a+b) U i = g.move a (g.move b U) i := by
  filter_upwards [g.depth_add a b] with i hi
  funext u
  rw [move, move, move, hi, qshift_add]

lemma boxed_of_roundBounds (h : s.RoundBounds a b U) (hc : c < a) (hd : b < d) :
    g.Boxed c d U := by
  filter_upwards [h, g.depth_le hc, g.le_depth hd] with i hi h1 h2 u hu
  exact ⟨le_trans (qshift_anti (h2 u hu)) (hi u hu).1,
    (hi u hu).2.trans (qshift_anti (h1 u hu))⟩

lemma boxed (h : s.Valid U) : ∃ a b, a ≤ b ∧ g.Boxed a b U := by
  obtain ⟨a,b,e,h⟩ := h.roundBounds
  exact ⟨_, _, by linarith, g.boxed_of_roundBounds h (sub_one_lt _) (lt_add_one _)⟩

variable {g}

lemma Boxed.roundBounds (h : g.Boxed a b U) (hc : c < a) (hd : b < d) :
    s.RoundBounds c d U := by
  filter_upwards [h, g.le_depth hc, g.depth_le hd] with i hi h1 h2 u hu
  exact ⟨le_trans (qshift_anti (h2 u hu)) (hi u hu).1,
    (hi u hu).2.trans (qshift_anti (h1 u hu))⟩

lemma Boxed.move (h : g.Boxed a b U) (t : ℝ) :
    g.Boxed (t+a) (t+b) (g.move t U) := by
  filter_upwards [h, g.move_add t a (G).std, g.move_add t b (G).std] with i hi ha hb u hu
  rw [ha, hb]
  exact ⟨qshift_mono (hi u hu).1,qshift_mono (hi u hu).2⟩

variable (g)
variable [API] [∀ i, Finite (D i)] [∀ i, PPower p (D i)]

/-- The class of model lattices is unchanged. -/
theorem model_iff : s.Model U ↔ (∃ a b, a ≤ b ∧ g.Boxed a b U) ∧
    ∀ᶠ i in s.l, FGOn (U i) (-logP p) 0 := by
  constructor
  · exact fun h => ⟨g.boxed h.valid, h.fg⟩
  · rintro ⟨⟨a,b,-,h⟩,hf⟩
    exact (h.roundBounds (sub_one_lt _) (lt_add_one _)).model hf

theorem valid (h : s.Valid U) (t : ℝ) : s.Valid (g.move t U) := by
  obtain ⟨a,b,-,hb⟩ := g.boxed h
  apply ((hb.move t).roundBounds (sub_one_lt _) (lt_add_one _)).valid
  -- Same argument for approximation as Valid.rounded.
  filter_upwards [h.eventually,g.step_depth t] with i hi hq
  obtain ⟨V, hs, hv, hae⟩ := hi.approx
  refine ⟨fun n u => qshift (g.depth t i u) (V n u), fun n => hq.map₂ (hs n) _,
    fun n u hu => (hv n u hu).qshift _, ?_⟩
  filter_upwards [hae, MeasureTheory.ae_restrict_mem measurableSet_Ioc] with u ht hu
  refine ht.congr' (Eventually.of_forall fun n => ?_)
  symm
  change (fiber p _).rank (qshift _ _) (qshift _ _) = _
  rw [← shift_q, ← shift_q]
  exact (fiber p _).rank_delta_delta _ (hv n u hu) (hi.isLat hu)

theorem model (h : s.Model U) (t : ℝ) : s.Model (g.move t U) :=
  ⟨g.valid h.valid _,(h.fg.and (g.step_depth t)).mono fun _ hi => hi.1.qshift hi.2⟩

variable [s.Rate D]

/-- Same translation in the metric quotient. -/
theorem rank_zero (h : s.Valid U) (t : ℝ) :
    (G).rank (g.move t U) (s.delta t U) = 0 := by
  -- As in rank_rounded.
  have k := g.valid h t
  rw [(G).rank_eq_zero_iff k (h.delta _)]
  constructor
  · have hc : Continuous fun a => (G).gap (g.move t U) (s.delta a U) := by
      refine (((G).continuous_gap_delta k h).comp
        (continuous_const (y := 0) |>.sub continuous_id')).congr ?_
      intro a
      exact ((G).gap_shift k h 0 a).symm.trans (by rw [Geometry.delta_zero]; rfl)
    apply tendsto_nhds_unique_of_eventuallyEq
      (hc.continuousWithinAt (s := Iio t)) tendsto_const_nhds
    filter_upwards [self_mem_nhdsWithin] with a ha
    exact Scale.gap_zero_of_le k (h.delta _)
      ((g.accuracy ha (lt_add_one _)).mono fun _ hi _ hu => qshift_le_shift (hi _ hu).1)
  · apply tendsto_nhds_unique_of_eventuallyEq
      (((G).continuous_gap_delta h k).continuousWithinAt (s := Ioi t)) tendsto_const_nhds
    filter_upwards [self_mem_nhdsWithin] with b hb
    exact Scale.gap_zero_of_le (h.delta _) k
      ((g.accuracy (sub_one_lt _) hb).mono fun _ hi _ hu => shift_le_qshift (hi _ hu).2)

theorem rank_rounded (h : s.Valid U) (t : ℝ) :
    (G).rank (g.move t U) (s.rounded t U) = 0 :=
  (G).rank_zero_trans (g.valid h t) (h.delta t) (h.rounded t) (g.rank_zero h _)
    ((G).rank_comm .. |>.trans (Scale.rank_rounded h _))

theorem metric (h : s.Valid U) (k : s.Valid V) :
    (G).dSq U V = 2 * ∫ t in Ioi 0,
      (G).gap (g.move t U) V + (G).gap (g.move t V) U := by
  simp_rw [(G).gap_congr_left (g.valid h _) (h.delta _) k (g.rank_zero h _),
    (G).gap_congr_left (g.valid k _) (k.delta _) h (g.rank_zero k _)]
  rfl

variable {g}

lemma Boxed.window (h : g.Boxed a b U) (hU : s.Valid U) : (G).Window a b U := by
  have v : s.Valid (G).std := Scale.valid_std
  refine ⟨hU, ((G).gap_congr_right hU (g.valid v a) (v.delta _) (g.rank_zero v _)).symm.trans
    (Scale.gap_zero_of_le hU (g.valid v _) (Eventually.mono h fun _ hi _ hu => (hi _ hu).2)),
    ((G).gap_congr_left (g.valid v b) (v.delta _) hU (g.rank_zero v _)).symm.trans
      (Scale.gap_zero_of_le (g.valid v _) hU (Eventually.mono h fun _ hi _ hu => (hi _ hu).1))⟩

theorem Boxed.cost (h : g.Boxed a b U) (hU : s.Valid U) :
    (G).cost U = (G).gap (g.move a (G).std) U + a * s.rate D := by
  have v : s.Valid (G).std := Scale.valid_std
  rw [Scale.cost_formula (h.window hU),
    (G).gap_congr_left (g.valid v a) (v.rounded _) hU (g.rank_rounded v _)]

end Graticule
end OAI.NumberTheory.Langlands.ArithmeticIntersections.First
