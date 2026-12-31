module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Parametrix.HalfConstruction
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Beam.Path.HalfFrame
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Semi
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEstPi
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymComp
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPDiff
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Root
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Tay.TaylorAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.TensRing.GeoTensorTactic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEstSym
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzCone
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseCalc
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Tay.TaylorSym

/-!
# Laurent decomposition of the inverse symbol

A root chart is described by the metric e and punctured frequency ξ with
a nonzero spatial component. For a future root chart we also require
`divisor ≠ 0`, excluding the other branch. On such a chart we give an exact
algebraic decomposition with the polarized singularity separated. Also
construct smooth chart cutoffs and show symbol estimates.

See [V] D1.4.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Parametrix

set_option autoImplicit false

open Beam Beam.Path Root Tay.Component
open scoped Accelerate

open Tay hiding q d T
local notation "τ" => (axis (X 4) 0)

local macro "entries" : tactic => `(tactic|
  simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, Pi.zero_apply,
    Pi.mul_apply, Finset.sum_apply, smul_eq_mul, axis_apply])

/-! ### Exact Laurent splitting -/

abbrev Chart (e : Mat 4) (ξ : X 4) := Venue e ξ.tail

lemma root_tail (e : Mat 4) (ξ : X 4) : (root e ξ).tail = ξ.tail := by simp [root, Ray.cov]

lemma root_gap (e : Mat 4) (ξ : X 4) : root e ξ + gap e ξ • τ = ξ := by
  funext i
  cases i using Fin.cases
  · simp [gap, axis_apply]
  · simp [root, Ray.cov, axis_apply, X.tail]

namespace Chart
open scoped TensRing
variable {e : Mat 4} {ξ : X 4} (h : Chart e ξ)
include h

lemma nd : (met (base e)).det ≠ 0 := det_base h.temp.isMetric

lemma char : Root.Char e (root e ξ) := h.null

lemma frame_ker (i : Polar) : lsym e (root e ξ) (frame e ξ.tail i) = 0 := h.kernel i

lemma speed_pos : 0 < speed e ξ := h.vp

lemma q_eq : Root.q e ξ = gap e ξ * divisor e ξ := by
  have hq := h.char.null
  unfold divisor
  conv => lhs; rw [← root_gap e ξ]
  conv => rhs; rw [show height e ξ = height e (root e ξ + gap e ξ • τ) by rw [root_gap]]
  unfold Root.q Mat.bil at *
  unfold speed height Mat.mv
  entries
  tens_ring [hq, h.temp.isMetric.inv.symm]

lemma secant_send (f : Mat 4) :
    secant e ξ f = send e (root e ξ) 0 f + gap e ξ • lsym e τ f := by
  funext k l
  simp only [secant, lsym_pr h.nd]
  entries
  unfold send sl
  tens_ring [pr_swap e]

lemma lsym_secant (f : Mat 4) :
    lsym e ξ f = lsym e (root e ξ) f + gap e ξ • secant e ξ f := by
  nth_rw 1 [← root_gap e ξ]
  funext k l
  simp only [secant, lsym_pr h.nd]
  entries
  tens_ring

lemma dot_lsym_secant (f : Mat 4) (i : Polar) :
    dot (frame e ξ.tail i) (lsym e ξ f) =
      gap e ξ * dot (frame e ξ.tail i) (secant e ξ f) := by
  rw [h.lsym_secant, (dot_linear₂ _).map_add, (dot_linear₂ _).map_smul,
    dot_lsym h.temp.isMetric, h.frame_ker, (dot_linear₂ _).map_zero, zero_add, smul_eq_mul]

lemma ne : ξ ≠ 0 := fun he => h.tail (he ▸ rfl)

lemma escape_ls (hd : divisor e ξ ≠ 0) (a : Column) :
    lsym e ξ (escape e ξ a) =
      lsym e (root e ξ) (rescue e ξ.tail a.1 a.2) -
        gap e ξ • lsym e τ (∑ i, frame e ξ.tail i a.1 a.2 • frame e ξ.tail i) := by
  rw [escape, (lsym_linear e ξ).map_sub, (lsym_linear e ξ).map_smul,
    res_spec.right h.temp h.ne, h.lsym_secant, h.q_eq]
  rw [smul_smul, mul_left_comm, inv_mul_cancel₀ hd, mul_one, smul_add]
  abel

/-- The regular part of the Laurent inverse. -/
lemma identity (hd : divisor e ξ ≠ 0) (a : Column) :
    lsym e ξ (escape e ξ a) +
        secant e ξ (∑ i, frame e ξ.tail i a.1 a.2 • frame e ξ.tail i)
      = unit a := by
  rw [h.escape_ls hd, h.secant_send]
  unfold root
  rw [← h.rescue_spec]
  abel

end Chart

lemma rise_pair (e : Mat 4) (ξ : X 4) : rise e ξ + rise e (-ξ) = 1 := by
  simp only [rise, elliptic, neg_neg]
  ring

lemma ratio_neg (e : Mat 4) (ξ : X 4) : ratio e (-ξ) = -ratio e ξ := by
  simp [ratio, den, needle, Root.q, height]

lemma secant_linear (e : Mat 4) (ξ : X 4) : IsLinearMap ℝ (secant e ξ) := by
  let l (ζ) : Mat 4 →ₗ[ℝ] Mat 4 := (lsym_linear e ζ).mk' _
  exact (l (root e ξ + τ) - l (root e ξ) + (gap e ξ - 1) • l τ).isLinear

/-- Splitting, weighted by rise. `route` combines both regular terms. -/
lemma route_identity {e : Mat 4} {ξ : X 4} (he : Temporal e) (hn : ξ ≠ 0)
    (hell : elliptic e ξ ≠ 0 → Root.q e ξ ≠ 0)
    (hroot : morning e ξ ≠ 0 → Chart e ξ ∧ divisor e ξ ≠ 0)
    (a : Column) :
    lsym e ξ (route e ξ a) +
        morning e ξ • secant e ξ (∑ i, frame e ξ.tail i a.1 a.2 • frame e ξ.tail i)
      = rise e ξ • unit a := by
  rw [route, (lsym_linear _ _).map_add, (lsym_linear _ _).map_smul, (lsym_linear _ _).map_smul,
    res_spec.right he hn, smul_smul, mul_assoc, add_assoc, ← smul_add, rise, add_smul]
  congr 1
  · by_cases hz : elliptic e ξ = 0
    · simp [hz]
    rw [inv_mul_cancel₀ (hell hz), mul_one]
  by_cases hz : morning e ξ = 0
  · simp [hz]
  rw [(hroot hz).1.identity (hroot hz).2]

/-! ### Quantitative charts -/

section
open scoped Dominance Est
variable [Run]
attribute [local instance] Run.curr
open Gauge

attribute [local instance] matAxes

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {ι : Type} [Axes P ι]
variable {x : ℋ P} {e : ℋ (P → Mat 4)} {ξ : ℋ (P → X 4)}

lemma inverse_fresh (h : Fresh x e) (hb : InBank (e x)) :
    Fresh x (fun y => (e y).inv) :=
  h.thenDo <| hb.safe.sym fun g hg => (show CAt ⊤ (fun z => z) g by est).matInv hg.isMetric.det

/-- Chart with nonzero frequency. Subpower conditions along any test family. -/
structure Lens (x : ℋ P) (e : ℋ (P → Mat 4)) (ξ : ℋ (P → X 4)) : Prop where
  banked : InBank (e x)
  metric : Fresh x e
  cov : Fresh x ξ
  mag : N.Mag 0 (ξ x)

/-- Nonzero spatial frequency too. -/
structure Sun (x : ℋ P) (e : ℋ (P → Mat 4)) (ξ : ℋ (P → X 4)) : Prop extends Lens x e ξ where
  hard : N.Mag 0 (ξ x).tail

omit [Run] in
lemma den_pos {e : Mat 4} {ξ : X 4} (he : Temporal e) (hn : ξ ≠ 0) :
    0 < den e ξ := by
  unfold den
  rw [← len_sq_dot]
  by_cases h : Root.q e ξ = 0
  · have hc : Root.Char e ξ := ⟨he, hn, h⟩
    have hz : needle e ξ ≠ 0 := mul_ne_zero hc.height_ne (by simpa using hc.tail_ne)
    positivity
  · have ht := len_pos.mpr hn
    positivity

lemma den_safe {z : ℋ (Mat 4 × X 4)}
    (h : N.g.Safe ({e | Temporal e} ×ˢ {ξ | ξ ≠ 0}) z) :
    N.g.Safe (Set.Ioi 0) (Function.uncurry den z) := by
  apply h.map
  · intro y hy
    have ht : Temporal y.1 := hy.1
    have hc : CAt ⊤ (fun y => den y.1 y.2) y := by
      have hq := q_c (x := y) (k := ⊤) contDiffAt_fst contDiffAt_snd ht.isMetric.det
      have hi : CAt ⊤ (fun y => y.1.inv) y := CAt.matInv contDiffAt_fst ht.isMetric.det
      unfold den needle height dotProduct Mat.mv
      est
    exact hc.continuousAt.continuousWithinAt
  · intro y hy
    exact den_pos (e := y.1) (ξ := y.2) hy.1 hy.2

lemma den_lo {e : ℋ (Mat 4)} {ξ : ℋ (X 4)} (h : InBank e) (hm : N.Mag 0 ξ) :
    N.Lo 0 (den e ξ) := by
  obtain ⟨a, ha, hx⟩ := normalize_mag hm
  have hd : N.g.Safe (Set.Ioi 0) (den e (a • ξ)) := den_safe (z := (e, a • ξ)) (h.safe.prod hx)
  have heq : Ev (den e (a • ξ) = a^6 * den e ξ) := by
    evt []
    simp only [den, needle, height, q_smul, Mat.mv_smul, Pi.smul_apply, smul_eq_mul,
      show (a • ξ).tail = a • ξ.tail from rfl, smul_dotProduct, dotProduct_smul]
    ring
  dominance only [hd.dom_one_left, heq, ha]

namespace Lens
variable (h : Lens x e ξ)
include h

lemma neg : Lens x e (fun y => -ξ y) :=
  ⟨h.banked, h.metric, h.cov.neg, h.mag.neg⟩

lemma pos : Ev (0 < den (e x) (ξ x)) :=
  (h.banked.temporal.and h.mag.2.ne_zero).mono fun he => den_pos he.1 he.2

lemma inv : Fresh x (fun y => (e y).inv) := inverse_fresh h.metric h.banked

lemma q_f : Fresh x (fun y => Root.q (e y) (ξ y)) := by
  unfold Root.q Mat.bil
  est [h.inv, h.cov]

lemma height_f : Fresh x (fun y => height (e y) (ξ y)) := by
  unfold height Mat.mv
  est [h.inv, h.cov]

lemma ratio_f : Fresh x (fun y => ratio (e y) (ξ y)) := by
  have hz : Fresh x (fun y => needle (e y) (ξ y)) := by unfold needle; est [h.height_f, h.cov]
  have hd : Fresh x (fun y => den (e y) (ξ y)) := by unfold den; est [h.q_f, h.cov]
  exact hz.mul (hd.inv_sqrt (den_lo h.banked h.mag) h.pos)

lemma res_f {b : ℋ (P → Mat 4)} (hb : Fresh x b) :
    Fresh x (fun y => res (e y) (ξ y) (b y)) :=
  (h.metric.pair (h.cov.pair hb)).thenDo
    (h.banked.sym_res h.mag (Scale.Bd.zero_iff.mpr hb.val))

end Lens

namespace Sun
variable (h : Sun x e ξ)
include h

lemma spot : Spot (e x) (ξ x).tail := ⟨h.banked, h.hard⟩

lemma speed_f : Fresh x (fun y => speed (e y) (ξ y)) :=
  ((h.metric.pair h.cov.tail).thenDo h.spot.vel_sym).apply 0

lemma speed_lo : N.Lo 0 (speed (e x) (ξ x)) := by
  have hl : N.g.Dom (1 : ℋ ℝ) (speed (e x) (ξ x)) := h.spot.vlo
  dominance only [hl]

lemma chart : Ev (Chart (e x) (ξ x)) := h.spot.venue

lemma root_f : Fresh x (fun y => root (e y) (ξ y)) :=
  (h.metric.pair h.cov.tail).thenDo h.spot.cov_sym

lemma frame_f : Fresh x (fun y => frame (e y) (ξ y).tail) :=
  (h.metric.pair h.cov.tail).thenDo h.spot.frame_sym

end Sun

/-- Estimates in a future root chart. -/
structure East (x : ℋ P) (e : ℋ (P → Mat 4)) (ξ : ℋ (P → X 4)) : Prop extends Sun x e ξ where
  lo : N.Lo 0 (divisor (e x) (ξ x))

namespace Lens
variable (h : Lens x e ξ)
include h

lemma morning_f : Fresh x (fun y => morning (e y) (ξ y)) := by
  unfold morning
  est [h.ratio_f]

lemma elliptic_f : Fresh x (fun y => elliptic (e y) (ξ y)) := by
  unfold elliptic
  est [h.morning_f, h.neg.morning_f]

lemma rise_f : Fresh x (fun y => rise (e y) (ξ y)) := by
  unfold rise
  est [h.elliptic_f, h.morning_f]
  dominance only

lemma elliptic_zone
    (ha : Ev (x ∈ tsupport (fun y => elliptic (e y) (ξ y)))) :
    N.Lo 0 (Root.q (e x) (ξ x)) := by
  have hs : Ev (den (e x) (ξ x) ≤ 2 * (Root.q (e x) (ξ x))^2 * len (ξ x)^2) := by
    evt [ha, h.ratio_f.cont, h.pos] with ha hc hp
    have ht : |ratio (e x) (ξ x)| ≤ (2:ℝ)/3 := by
      by_contra! ht
      apply (notMem_tsupport_iff_eventuallyEq.mpr _ : x ∉ tsupport _) ha
      filter_upwards [hc.abs.eventually (lt_mem_nhds ht)] with y hy
      rw [Pi.zero_apply, elliptic, morning, morning, ratio_neg]
      rcases lt_abs.mp hy with h | h
      · rw [Real.smoothTransition.one_of_one_le (by linarith only [h]),
          Real.smoothTransition.zero_of_nonpos (by linarith only [h]), add_zero, sub_self]
      · rw [Real.smoothTransition.zero_of_nonpos (by linarith only [h]),
          Real.smoothTransition.one_of_one_le (by linarith only [h]), zero_add, sub_self]
    have hq := pow_le_pow_left₀ (abs_nonneg _) ht 2
    rw [sq_abs, ratio, mul_pow, inv_pow, Real.sq_sqrt hp.le, ← div_eq_mul_inv,
      div_le_iff₀ hp] at hq
    rw [den, ← len_sq_dot] at hp hq ⊢
    linarith only [hq, hp]
  dominance only [hs, h.mag.len, h.pos, den_lo h.banked h.mag]

lemma morning_zone
    (ha : Ev (x ∈ tsupport (fun y => morning (e y) (ξ y)))) :
    East x e ξ := by
  have hi : Ev (1/3 * Real.sqrt (den (e x) (ξ x)) ≤ height (e x) (ξ x) * len (ξ x).tail^2) := by
    evt [ha, h.ratio_f.cont, h.pos] with ha hc hp
    rw [len_sq_dot, ← needle, ← le_div_iff₀ (Real.sqrt_pos.mpr hp)]
    change _ ≤ ratio (e x) (ξ x)
    by_contra! ht
    apply (notMem_tsupport_iff_eventuallyEq.mpr _ : x ∉ tsupport _) ha
    filter_upwards [hc.eventually (gt_mem_nhds ht)] with y hy
    exact Real.smoothTransition.zero_of_nonpos (by linarith only [hy])
  have s : Sun x e ξ := by
    refine ⟨h, Scale.Bd.zero_iff.mpr h.cov.tail.val, ?_⟩
    apply Scale.Lo.of_len
    dominance only [hi, h.pos, den_lo h.banked h.mag, h.height_f.val]
  refine ⟨s, ?_⟩
  have ht : Ev (speed (e x) (ξ x) ≤ divisor (e x) (ξ x)) := by
    evt [hi, h.pos] with hi hp
    exact le_add_of_nonneg_left
      (pos_of_mul_pos_left (lt_of_lt_of_le (by positivity) hi) (sq_nonneg _)).le
  dominance only [ht, s.speed_lo, s.chart.mono Chart.speed_pos]

end Lens

/-! ### Symbol estimates for the splitting -/

lemma fresh_expo {b : ℋ (P → Mat 4)} (hb : Fresh x b) (hξ : Fresh x ξ) :
    Fresh x (fun y => expo (ξ y) (b y)) := by
  unfold expo
  apply Sym.pi
  rintro ⟨d, i, j⟩
  cases d <;> simp +instances only [Dr.word, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
  all_goals change Fresh x _; est

@[est] lemma fresh_lsym (h : InBank (e x)) {b : ℋ (P → Mat 4)}
    (he : Fresh x e) (hξ : Fresh x ξ) (hb : Fresh x b) :
    Fresh x (fun y => lsym (e y) (ξ y) (b y)) := by
  have ht : Fresh x (fun y => Tay.l 0 (base (e y))) :=
    he.thenDo (h.safe.sym fun e he =>
      (l_snd_smooth (det_base he.isMetric) 0).chain (base_reg e))
  simp only [lsym, lin, cx_real]
  est [fresh_expo hb hξ]

namespace Sun
variable (h : Sun x e ξ)
include h

lemma rescue_f (a b : D) :
    Fresh x (fun y => rescue (e y) (ξ y).tail a b) :=
  (h.metric.pair h.cov.tail).thenDo (h.spot.rescue_sym a b)

lemma gap_f : Fresh x (fun y => gap (e y) (ξ y)) := by
  unfold gap
  est [h.root_f, h.cov]

lemma secant_f {b : ℋ (P → Mat 4)} (hb : Fresh x b) :
    Fresh x (fun y => secant (e y) (ξ y) (b y)) := by
  dsimp only [secant]
  est [h.metric, h.root_f, h.gap_f] <;> exact h.banked

lemma divisor_f : Fresh x (fun y => divisor (e y) (ξ y)) :=
  h.height_f.add h.speed_f

end Sun

lemma East.escape_f (h : East x e ξ) (a : Column) :
    Fresh x (fun y => escape (e y) (ξ y) a) := by
  dsimp only [escape]
  apply (h.rescue_f _ _).sub
  apply (h.divisor_f.inv h.lo).smul
  apply h.res_f
  est [h.secant_f (h.rescue_f a.1 a.2), h.frame_f, h.metric]
  exact h.banked

lemma Lens.route_f (h : Lens x e ξ) (a : Column) :
    Fresh x (fun y => route (e y) (ξ y) a) := by
  simp only [route, div_eq_mul_inv, mul_assoc, mul_smul]
  apply Fresh.add
  · apply h.elliptic_f.masked
    intro ha
    est [h.elliptic_zone ha, h.q_f, h.res_f (Fresh.fixed (unit a))]
  · exact h.morning_f.masked fun ha => (h.morning_zone ha).escape_f a

lemma Lens.action (h : Lens x e ξ) :
    Ev (∀ a, lsym (e x) (ξ x) (route (e x) (ξ x) a) +
        morning (e x) (ξ x) • secant (e x) (ξ x)
          (∑ i, frame (e x) (ξ x).tail i a.1 a.2 • frame (e x) (ξ x).tail i)
      = rise (e x) (ξ x) • unit a) := by
  have he : Ev (elliptic (e x) (ξ x) ≠ 0 → Root.q (e x) (ξ x) ≠ 0) :=
    Ev.imp_iff.mpr fun hn => (h.elliptic_zone
      (hn.mono fun he => subset_tsupport _ he)).ne_zero
  have hd : Ev (morning (e x) (ξ x) ≠ 0 →
      Chart (e x) (ξ x) ∧ divisor (e x) (ξ x) ≠ 0) := by
    refine Ev.imp_iff.mpr fun hn => ?_
    have w := h.morning_zone (hn.mono fun hd => subset_tsupport _ hd)
    exact w.chart.and w.lo.ne_zero
  evt [h.banked.temporal, h.mag.2.ne_zero, he, hd] with ht hn he hd
  exact route_identity ht hn he hd

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Parametrix
