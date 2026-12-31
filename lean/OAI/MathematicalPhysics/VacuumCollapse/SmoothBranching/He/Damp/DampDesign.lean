module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.He.Damp
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ground.StabField
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FastInstances.FastInstances
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Placement of detuning pads (Hc8.1, He2)

The criterion `Baffle` is local: test the metric only where damping
is active; for total strength, test a scalar integral on each relevant
spatial curve. In particular the criterion doesn't see choices of
extension of the metric to the entire torus.

`design` places pads of prescribed strength on finitely many rays, using
only rational parameters besides the period, with margin under perturbation.

Conventions: the tensor in the criterion is the *normalized dual*
with time entry −1; spatial period one.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.He.Damp

set_option autoImplicit false

noncomputable section
open scoped Extensions.Matrix RealArith

open Set Filter Topology Micro
open scoped Matrix.Norms.Elementwise ContDiff
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

@[expose] public section

def shift (a : Mat 4 4) : V 3 := fun i => a 0 i.succ

def disc (a : Mat 4 4) (ξ : V 3) : ℝ :=
  (shift a ⬝ᵥ ξ) ^ 2 + ξ ⬝ᵥ (a.submatrix Fin.succ Fin.succ).mulVec ξ

def cone (a : Mat 4 4) (v : V 3) : Prop :=
  ∀ ξ : V 3, (2 * ((v + shift a) ⬝ᵥ ξ)) ^ 2 ≤ disc a ξ

/-- Local damping criterion. -/
structure Baffle (d : Damp) (P L : ℝ) (a : Ground (Mat 4 4))
    (Y : Set (ℝ → V 3)) : Prop where
  active (t) (ht : t ∈ Icc 0 P) (x) (hx : ‖x‖ ≤ 1/2) (hp : d.pulse t ≠ 0)
    (hs : d.pad x ≠ 0) : cone (a t x) (d.vel x)
  strength (y) (hy : y ∈ Y) :
    4 * L * P ≤ ∫ t in 0..P, d.pulse t * d.mass * d.pad (y t) ^ 2

/-- A damping pad patch. -/
structure Spot where
  m : ℕ
  q : Fin 3 → ℚ
  v : Fin 3 → ℚ

def ofQ (q : Fin 3 → ℚ) : V 3 := fun i => q i

def sep (t : ℝ) : ℝ := Real.sin (Real.pi * t) ^ 2

def chord (x : V 3) : ℝ := ∑ i, sep (x i)

def Spot.height (s : Spot) (x : V 3) : ℝ := 2 - s.m * chord (x - ofQ s.q)

def Spot.pad (s : Spot) (x : V 3) : ℝ := Real.smoothTransition (s.height x)

def Spot.vel (s : Spot) (x : V 3) : V 3 :=
  Real.smoothTransition (s.height x + 1) • ofQ s.v

def beat (P : ℝ) (m : ℕ) (t : ℝ) : ℝ :=
  Real.smoothTransition (2 - m * sep (t / P - 1/2))

def install (P : ℝ) (m k : ℕ) {n : ℕ} (s : Fin n → Spot) : Damp where
  pulse t := k * beat P m t
  pad x := ∑ i, (s i).pad x
  vel x := ∑ i, (s i).vel x

def Simple (d : Damp) (P : ℝ) : Prop :=
  ∃ n m k : ℕ, ∃ s : Fin n → Spot, d = install P m k s

end

/-! ## Uniformization -/

lemma tube {A B : Type} [TopologicalSpace A] [TopologicalSpace B] {a : A} {s : Set B}
    (hs : IsCompact s) (p : A → B → Prop)
    (h : ∀ b ∈ s, ∀ᶠ z : A × B in 𝓝 (a, b), p z.1 z.2) :
    ∀ᶠ a' in 𝓝 a, ∀ b ∈ s, p a' b := by
  have e : ∀ᶠ z : A × B in 𝓝 a ×ˢ 𝓝ˢ s, p z.1 z.2 := by
    rw [← nhdsSet_singleton, ← isCompact_singleton.nhdsSet_prod_eq hs]
    apply mem_nhdsSet_iff_forall.mpr
    rintro ⟨a', b⟩ ⟨ha', hb⟩
    change a' = a at ha'
    subst a'
    exact h b hb
  obtain ⟨_, ha, _, hb, k⟩ := eventually_prod_iff.mp e
  exact ha.mono fun _ hu b hs => k hu (subset_of_mem_nhdsSet hb hs)

lemma findQ (x : V 3) (p : V 3 → Prop) (h : ∀ᶠ u in 𝓝 x, p u) :
    ∃ q, p (ofQ q) := by
  have d : DenseRange ofQ := DenseRange.piMap fun _ => Rat.denseRange_cast
  obtain ⟨_, hu, q, rfl⟩ := mem_closure_iff_nhds.mp (d x) _ h
  exact ⟨q, hu⟩

/-! ## Cone condition -/

lemma chooseVelocity (a : Mat 4 4) (ha : ∀ ξ : V 3, ξ ≠ 0 → 0 < disc a ξ) :
    ∃ q, ∀ᶠ a' in 𝓝 a, cone a' (ofQ q) := by
  let f (av : Mat 4 4 × V 3) (ξ : V 3) :=
    disc av.1 ξ - (2 * ((av.2 + shift av.1) ⬝ᵥ ξ)) ^ 2
  have ht : ∀ᶠ av in 𝓝 (a, -shift a), ∀ ξ ∈ Metric.sphere 0 1, 0 < f av ξ := by
    apply tube (isCompact_sphere _ _) (fun av ξ => 0 < f av ξ)
    intro ξ hξ
    have hc : Continuous fun z : (Mat 4 4 × V 3) × V 3 => f z.1 z.2 := by
      unfold f disc shift
      fun_prop
    apply (isOpen_lt continuous_const hc).mem_nhds
    have hne : ξ ≠ 0 := by rintro rfl; simp at hξ
    change 0 < f (a, -shift a) ξ
    simpa [f] using ha ξ hne
  rw [nhds_prod_eq] at ht
  obtain ⟨_, h1, _, h2, h⟩ := eventually_prod_iff.mp ht
  obtain ⟨q, hq⟩ := findQ _ _ h2
  refine ⟨q, h1.mono fun a' ha' ξ => ?_⟩
  by_cases hξ : ξ = 0
  · simp [hξ, disc]
  let r := ‖ξ‖⁻¹
  have hh := h ha' hq (r • ξ)
    (by rw [Metric.mem_sphere, dist_zero_right]; exact norm_smul_inv_norm (𝕜 := ℝ) hξ)
  simp only [f, disc, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul] at hh
  have hr : 0 < r := inv_pos.mpr (norm_pos_iff.mpr hξ)
  apply (mul_le_mul_iff_right₀ (pow_pos hr 2)).mp
  rw [disc]
  rarith [hh]

/-! ## Spatial patch choice -/

lemma cdSep : ContDiff ℝ ∞ sep := by unfold sep; fun_prop
lemma cdChord : ContDiff ℝ ∞ chord := by unfold chord sep; fun_prop

lemma chord_zero : chord 0 = 0 := by simp [chord, sep]

lemma sep_periodic : Function.Periodic sep 1 := by
  intro t
  simp [sep, mul_add, Real.sin_add_pi]

lemma sep_pos (t : ℝ) (hn : t ≠ 0) (hs : |t| < 1) : 0 < sep t := by
  obtain ⟨hl, hr⟩ := abs_lt.mp hs
  refine sq_pos_of_ne_zero ?_
  have hp := Real.pi_pos
  rcases hn.lt_or_gt with h | h
  · apply ne_of_lt (Real.sin_neg_of_neg_of_neg_pi_lt (by rarith [hp*h]) (by rarith [hp*hl]))
  · apply ne_of_gt (Real.sin_pos_of_pos_of_lt_pi (by rarith [hp*h]) (by rarith [hp*hr]))

lemma chord_pos (x : V 3) (hn : x ≠ 0) (hs : ‖x‖ < 1) : 0 < chord x := by
  obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := not_forall.mp (fun h => hn (funext h))
  exact Finset.sum_pos' (fun _ _ => sq_nonneg _)
    ⟨i, Finset.mem_univ _, sep_pos _ hi ((norm_le_pi_norm x i).trans_lt hs)⟩

lemma amplify {A B : Type} [PseudoMetricSpace A] [TopologicalSpace B] (s : Set B)
    (hs : IsCompact s) (f : A × B → ℝ) (hf : Continuous f) (a : A)
    (hp : ∀ b ∈ s, 0 < f (a, b)) :
    ∃ m : ℕ, ∀ᶠ x in 𝓝 a, ∀ b ∈ s, 3 < m * f (x, b) := by
  have h : ∀ᶠ z in 𝓝 ((0 : ℝ), a), ∀ b ∈ s, z.1 < f (z.2, b) := by
    refine tube hs (fun (z : ℝ × A) b => z.1 < f (z.2, b)) ?_
    intro b hb
    exact (isOpen_lt continuous_fst.fst (hf.comp
      (continuous_fst.snd.prodMk continuous_snd))).mem_nhds (hp b hb)
  obtain ⟨δ, hd, h⟩ := Metric.eventually_nhds_iff.mp h
  obtain ⟨m, hm⟩ := exists_nat_gt (6 / δ)
  rw [div_lt_iff₀ hd] at hm
  refine ⟨m, Metric.eventually_nhds_iff.mpr ⟨δ, hd, fun {x} hx b hb => ?_⟩⟩
  have hb' : δ/2 < f (x, b) := h (y := (δ/2, x))
    (by simp only [Prod.dist_eq, max_lt_iff, Real.dist_0_eq_abs]; exact ⟨abs_lt.mpr ⟨by rarith [hd],
      by rarith [hd]⟩, hx⟩) b hb
  have nn := Nat.cast_nonneg (α := ℝ) m
  rarith [nn*hb', hm]

lemma chooseSpot (c : V 3) (hc : ‖c‖ < 1/2) (v : Fin 3 → ℚ) {r : ℝ} (hr : 0 < r) :
    ∃ s : Spot, s.v = v ∧ 1 < s.height c ∧
      ∀ x, ‖x‖ ≤ 1/2 → -1 ≤ s.height x → dist x c < r := by
  let U := Metric.closedBall (0 : V 3) (1/2) \ Metric.ball c r
  have hu : IsCompact U := (isCompact_closedBall ..).diff Metric.isOpen_ball
  have hp : ∀ x ∈ U, 0 < chord (x-c) := by
    rintro x ⟨hx, hx'⟩
    rw [Metric.mem_closedBall, dist_zero_right] at hx
    have hne : x ≠ c := by rintro rfl; exact hx' (Metric.mem_ball_self hr)
    apply chord_pos _ (sub_ne_zero.mpr hne)
    rarith [norm_sub_le x c, hx, hc]
  obtain ⟨m, hm⟩ := amplify U hu (fun z => chord (z.2-z.1))
    (cdChord.continuous.comp (continuous_snd.sub continuous_fst)) c hp
  have h : ∀ᶠ x in 𝓝 c, 1 < 2 - m * chord (c-x) := by
    apply (isOpen_lt continuous_const (continuous_const.sub (continuous_const.mul
      (cdChord.continuous.comp (continuous_const.sub continuous_id))))).mem_nhds
    change 1 < 2 - m * chord (c-c)
    rw [sub_self, chord_zero]
    rarith
  obtain ⟨q, hq, h⟩ := findQ c _ (hm.and h)
  refine ⟨⟨m, q, v⟩, rfl, h, ?_⟩
  intro x hx h
  change -1 ≤ 2 - m * chord (x - ofQ q) at h
  by_contra hxr
  have hh := hq x ⟨by simpa using hx, hxr⟩
  rarith [h, hh]

lemma chooseBeat {P : ℝ} (hp : 0 < P) {r : ℝ} (hr : 0 < r) :
    ∃ m : ℕ, ∀ t ∈ Icc 0 P, 0 ≤ 2 - m * sep (t/P-1/2) → |t-P/2| < r := by
  let U := Icc 0 P \ Metric.ball (P/2) r
  have hu : IsCompact U := isCompact_Icc.diff Metric.isOpen_ball
  have h : ∀ t ∈ U, 0 < sep (t/P-1/2) := by
    rintro t ⟨⟨ht, ht'⟩, ht''⟩
    have tP := div_mul_cancel₀ t hp.ne'
    have h0 := div_nonneg ht hp.le
    have h1 := (div_le_one hp).mpr ht'
    refine sep_pos _ ?_ (abs_lt.mpr ⟨by rarith [h0], by rarith [h1]⟩)
    intro he
    have et : t = P/2 := by rarith [he * P, tP]
    subst t
    exact ht'' (Metric.mem_ball_self hr)
  obtain ⟨m, hm⟩ := amplify U hu (fun z : ℝ × ℝ => sep (z.2/P-1/2))
    (cdSep.continuous.comp (by fun_prop)) 0 h
  refine ⟨m, fun t ht h => ?_⟩
  rw [← Real.dist_eq]
  by_contra hn
  have h' : 3 < m * sep (t/P-1/2) := hm.self_of_nhds t ⟨ht, hn⟩
  rarith [h, h']

lemma beat_mid {P : ℝ} (hp : 0 < P) (m : ℕ) : beat P m (P/2) = 1 := by
  apply Real.smoothTransition.one_of_one_le
  have e : P/2/P=1/2 := (div_eq_iff hp.ne').mpr (by rarith)
  rw [e, sub_self, sep, mul_zero, Real.sin_zero]
  rarith

lemma beat_cd (P : ℝ) (m : ℕ) : ContDiff ℝ ∞ (beat P m) :=
  Real.smoothTransition.contDiff.comp (contDiff_const.sub
    (contDiff_const.mul (cdSep.comp ((contDiff_id.div_const P).sub contDiff_const))))

lemma spot_cd (s : Spot) : ContDiff ℝ ∞ s.height :=
  contDiff_const.sub (contDiff_const.mul (cdChord.comp (contDiff_id.sub contDiff_const)))

lemma spot_per (s : Spot) : TPer s.height := by
  intro x k
  have h : chord (x + grid k - ofQ s.q) = chord (x - ofQ s.q) := by
    apply Finset.sum_congr rfl
    intro i _
    simp only [Pi.sub_apply, Pi.add_apply, add_sub_right_comm]
    simpa only [grid, mul_one] using sep_periodic.int_mul (k i) (x i - ofQ s.q i)
  rw [Spot.height, Spot.height, h]

public lemma Simple.good {P : ℝ} {d : Damp} (h : d.Simple P) (hp : 0 < P) : d.Good P := by
  obtain ⟨n, m, k, s, rfl⟩ := h
  constructor
  · exact contDiff_const.mul (beat_cd P m)
  · simp only [install, Spot.vel, Spot.pad]
    apply ContDiff.sum
    intro i _
    exact Real.smoothTransition.contDiff.comp (spot_cd _)
  · simp only [install, Spot.vel, Spot.pad]
    apply ContDiff.sum
    intro i _
    exact
      (Real.smoothTransition.contDiff.comp ((spot_cd _).add contDiff_const)).smul contDiff_const
  · intro t
    simp only [install, beat, add_div, div_self hp.ne', add_sub_right_comm, sep_periodic _]
  · intro x k; simp only [install, Spot.pad, spot_per _ x k]
  · intro x k; simp only [install, Spot.vel, spot_per _ x k]
  · intro t; exact mul_nonneg (Nat.cast_nonneg _) (Real.smoothTransition.nonneg _)
  · intro x; simp only [install, Spot.pad, Pi.zero_apply]; exact Finset.sum_nonneg fun _ _ => Real.smoothTransition.nonneg _

open MeasureTheory in
public lemma Good.mass_nonneg {P : ℝ} {d : Damp} (h : d.Good P) : 0 ≤ d.mass :=
  integral_nonneg h.nc

open MeasureTheory in
public lemma Good.mass_pos {P : ℝ} {d : Damp} (h : d.Good P)
    {x} (hx : d.pad x ≠ 0) : 0 < d.mass := by
  have hi : Integrable d.pad tvol :=
    h.cc.continuous.continuousOn.integrableOn_compact isCompact_Icc
  unfold mass
  apply (integral_pos_iff_support_of_nonneg h.nc hi).mpr
  rw [tvol, Measure.restrict_apply' measurableSet_Icc]
  let y := x + grid (fun i => -⌊x i⌋)
  let box : Set (V 3) := univ.pi (fun _ => Ioo 0 1)
  have hy : y ∈ closure box := by
    rw [show box = _ from rfl, closure_pi_set]
    intro i _
    have e : y i = Int.fract (x i) := by simp [y, grid, Int.fract, sub_eq_add_neg]
    rw [closure_Ioo zero_ne_one, e]
    exact ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
  have hys : y ∈ Function.support d.pad := by
    rw [Function.mem_support]
    unfold y; rw [h.pc]; exact hx
  have hopen : IsOpen (Function.support d.pad) := isOpen_ne_fun h.cc.continuous continuous_const
  have hb : IsOpen box := isOpen_set_pi finite_univ fun _ _ => isOpen_Ioo
  refine ((hopen.inter hb).measure_pos volume
    (mem_closure_iff_nhds.mp hy _ (hopen.mem_nhds hys))).trans_le (measure_mono ?_)
  rintro t ⟨ht, ht'⟩
  exact ⟨ht, fun i => (ht' i trivial).1.le, fun i => (ht' i trivial).2.le⟩

lemma eventually_radius {p : ℝ → Prop} (h : ∃ r > 0, ∀ δ : ℝ, δ ≤ r → p δ) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), p δ := by
  obtain ⟨r, hr, h⟩ := h
  exact (eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds hr)).mono
    fun δ hδ => h δ hδ.le

section
variable {P : ℝ} {Y : Set (ℝ → V 3)} {a : Ground (Mat 4 4)} {n : ℕ}

lemma velocity_radius (c : V 3)
    (hc : ContinuousAt (Function.uncurry a) (P/2, c))
    (h : ∀ ξ : V 3, ξ ≠ 0 → 0 < disc (a (P/2) c) ξ) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∃ q, ∀ (t : ℝ) (x : V 3) (A : Mat 4 4),
      |t-P/2| < δ → dist x c < δ → dist A (a t x) < δ → cone A (ofQ q) := by
  obtain ⟨q, hq⟩ := chooseVelocity _ h
  obtain ⟨r, hr, hq⟩ := Metric.eventually_nhds_iff.mp hq
  obtain ⟨s, hs, hc⟩ := Metric.continuousAt_iff.mp hc (r/2) (half_pos hr)
  apply eventually_radius
  refine ⟨min s (r/2), lt_min hs (half_pos hr), fun δ hd =>
    ⟨q, fun t x A ht hx hA => hq ?_⟩⟩
  have hx' : dist (t, x) (P/2, c) < δ := by
    rw [Prod.dist_eq, max_lt_iff, Real.dist_eq]
    exact ⟨ht, hx⟩
  obtain ⟨hds, hdr⟩ := le_min_iff.mp hd
  have hax : dist (a t x) (a (P/2) c) < r/2 := @hc (t, x) (hx'.trans_le hds)
  exact (dist_triangle A (a t x) (a (P/2) c)).trans_lt
    ((add_lt_add (hA.trans_le hdr) hax).trans_le (add_halves r).le)

lemma path_radius (hp : 0 < P) {y : ℝ → V 3} (hy : ContinuousOn y (Icc 0 P)) (s : Spot)
    (hs : 1 < s.height (y (P/2))) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ (t : ℝ) (x : V 3), |t-P/2| < δ → dist x (y t) < δ →
      1 ≤ s.pad x := by
  obtain ⟨r, hr, h⟩ := Metric.eventually_nhds_iff.mp
    ((spot_cd s).continuous.continuousAt.eventually (eventually_gt_nhds hs))
  have hc := hy.continuousAt (Icc_mem_nhds (half_pos hp) (half_lt_self hp))
  obtain ⟨t, ht, hc⟩ := Metric.continuousAt_iff.mp hc (r/2) (half_pos hr)
  apply eventually_radius
  refine ⟨min t (r/2), lt_min ht (half_pos hr), fun δ hd u x hu hx => ?_⟩
  obtain ⟨hds, hdr⟩ := le_min_iff.mp hd
  refine (Real.smoothTransition.one_of_one_le (h ?_).le).ge
  rw [← Real.dist_eq] at hu
  exact (dist_triangle _ (y u) _).trans_lt (by rarith [hc (hu.trans_le hds), hx, hdr])

lemma some_height (P : ℝ) (m k : ℕ) (s : Fin n → Spot) {x}
    (hx : x ∈ tsupport (install P m k s).pad) : ∃ i, 0 ≤ (s i).height x := by
  let W (i : Fin n) := {z | 0 ≤ (s i).height z}
  have hw : IsClosed (⋃ i, W i) := isClosed_iUnion_of_finite fun _ =>
    isClosed_le continuous_const (spot_cd _).continuous
  have h : Function.support (install P m k s).pad ⊆ ⋃ i, W i := by
    intro z hz
    rw [mem_iUnion]
    by_contra hn
    apply hz
    change ∑ i, (s i).pad z = 0
    exact Finset.sum_eq_zero fun i _ => Real.smoothTransition.zero_of_nonpos
      (le_of_not_ge fun hi => hn ⟨i, hi⟩)
  exact mem_iUnion.mp (closure_minimal h hw hx)

lemma install_good (hp : 0 < P) (m k : ℕ) (s : Fin n → Spot) :
    (install P m k s).Good P := Simple.good ⟨_, _, _, _, rfl⟩ hp

lemma chooseGain (hp : 0 < P) (L : ℝ) (m : ℕ) (s : Fin n → Spot) :
    ∃ k : ℕ, let d := install P m k s
             ∀ y : ℝ → V 3, ContinuousOn y (Icc 0 P) →
             (∀ t ∈ Icc 0 P, beat P m t ≠ 0 → 1 ≤ d.pad (y t)) →
             4 * L * P ≤ ∫ t in 0..P, d.pulse t * d.mass * d.pad (y t) ^ 2 := by
  have hmid : P/2 ∈ Icc 0 P := ⟨(half_pos hp).le, (half_lt_self hp).le⟩
  have hb : 0 < beat P m (P/2) := by rw [beat_mid hp]; exact zero_lt_one
  have hi : 0 < ∫ t in 0..P, beat P m t :=
    intervalIntegral.integral_pos hp (beat_cd P m).continuous.continuousOn
      (fun _ _ => Real.smoothTransition.nonneg _) ⟨_, hmid, hb⟩
  obtain ⟨k, hk⟩ := exists_nat_gt ((4*L*P) / ((∫ t in 0..P, beat P m t) *
    (install P m 0 s).mass))
  use k
  intro d y hy he
  have g : d.Good P := install_good hp m k s
  have hm := g.mass_pos (zero_lt_one.trans_le (he _ hmid hb.ne')).ne'
  have hh : ContinuousOn (fun t => d.pulse t * d.mass) (Icc 0 P) :=
    g.cp.continuous.continuousOn.mul continuousOn_const
  apply le_trans (b := ∫ t in 0..P, d.pulse t * d.mass)
  · change _ ≤ ∫ t in 0..P, k * beat P m t * d.mass
    rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul, mul_assoc (k : ℝ)]
    exact ((div_lt_iff₀ (mul_pos hi hm)).mp hk).le
  · refine intervalIntegral.integral_mono_on hp.le
      (hh.intervalIntegrable_of_Icc hp.le)
      ((hh.mul ((g.cc.continuous.comp_continuousOn hy).pow 2)).intervalIntegrable_of_Icc hp.le)
      ?_
    intro t ht
    by_cases h : beat P m t = 0
    · have : d.pulse t = 0 := by simp [d, install, h]
      simp [this]
    exact le_mul_of_one_le_right (mul_nonneg (g.np t) hm.le) (one_le_pow₀ (he t ht h))

lemma separated (c : Fin n → V 3) (hc : Function.Injective c) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ i j, i ≠ j → 2*δ < dist (c i) (c j) := by
  refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
  by_cases h : i ≠ j
  · have hp := dist_pos.mpr (hc.ne h)
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds
      (eventually_lt_nhds (half_pos hp))] with δ hδ _
    rarith [hδ]
  · exact .of_forall fun _ h' => (h h').elim

end

/-- Choose damping with margin. All data must align at the midpoint of
the period. The parameter `a` is the normalized dual; for placement
we only need hyperbolicity and continuity at the targets. Perturbations
need to be small on the *active* pad, and needn't match to any particular
ordering of targets. -/
public theorem design {P : ℝ} {Y : Set (ℝ → V 3)} {a : Ground (Mat 4 4)}
    (hp : 0 < P)
    (hf : Y.Finite)
    (hy : ∀ y ∈ Y, ContinuousOn y (Icc 0 P))
    (hbox : ∀ y ∈ Y, ‖y (P/2)‖ < 1/2)
    (hc : ∀ y ∈ Y, ContinuousAt (Function.uncurry a) (P/2, y (P/2)))
    (ha : ∀ y ∈ Y, ∀ ξ : V 3, ξ ≠ 0 → 0 < disc (a (P/2) (y (P/2))) ξ)
    (L : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∃ d : Damp, d.Simple P ∧ d.Good P ∧
      (∀ t ∈ Icc 0 P, t ∈ tsupport d.pulse → |t-P/2| < ε) ∧
      (∀ x, ‖x‖ ≤ 1/2 → x ∈ tsupport d.pad → ∃ y ∈ Y, dist x (y (P/2)) < ε) ∧
      ∃ δ > (0 : ℝ), ∀ (a' : Ground (Mat 4 4)) (Y' : Set (ℝ → V 3)),
        (∀ t ∈ Icc 0 P, ∀ x : V 3, ‖x‖ ≤ 1/2 → d.pulse t ≠ 0 → d.pad x ≠ 0 →
          dist (a' t x) (a t x) < δ) →
        (∀ y' ∈ Y', ContinuousOn y' (Icc 0 P) ∧
          ∃ y ∈ Y, ∀ t ∈ Icc 0 P, dist (y' t) (y t) < δ) →
        d.Baffle P L a' Y' := by
  obtain ⟨n, c, hcj, hcr⟩ :
      ∃ (n : ℕ) (c : Fin n → V 3), Function.Injective c ∧
      Set.range c = {z | ∃ y ∈ Y, y (P/2) = z} := by
    let U := (fun y : ℝ → V 3 => y (P/2)) '' Y
    have : Finite U := (hf.image _).to_subtype
    let e := (Finite.equivFin U).symm
    refine ⟨_, fun i => (e i).val, Subtype.val_injective.comp e.injective, Set.ext fun z => ?_⟩
    constructor
    · rintro ⟨i, rfl⟩; exact (e i).property
    · intro hz
      exact ⟨e.symm ⟨z, hz⟩, congrArg Subtype.val (e.apply_symm_apply _)⟩
  have center (i) : ∃ y ∈ Y, y (P/2) = c i :=
    (Set.ext_iff.mp hcr _).mp ⟨_, rfl⟩
  have vel : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ i, ∃ q, ∀ (t : ℝ) (x : V 3) (A : Mat 4 4),
      |t-P/2| < r → dist x (c i) < r → dist A (a t x) < r → cone A (ofQ q) := by
    refine eventually_all.mpr fun i => ?_
    obtain ⟨y, hy, hei⟩ := center i
    rw [← hei]
    exact velocity_radius _ (hc y hy) (ha y hy)
  have small {r : ℝ} (hr : 0 < r) : ∀ᶠ δ in 𝓝[>] (0:ℝ), 0 < δ ∧ δ < r :=
    Filter.Eventually.and self_mem_nhdsWithin (eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds hr))
  obtain ⟨r, ⟨hr, hre⟩, vel, sepR⟩ := ((small he).and (vel.and (separated c hcj))).exists
  choose v hv using vel
  choose s hvv hc1 hnear using fun i => chooseSpot (c i)
    (by obtain ⟨y, hy, hei⟩ := center i; rw [← hei]; exact hbox y hy) (v i) hr
  have thick : ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ y ∈ Y, ∀ (t : ℝ) (x : V 3), |t-P/2| < δ →
      dist x (y t) < δ → 1 ≤ ∑ i, (s i).pad x := by
    refine hf.eventually_all.mpr fun y hy' => ?_
    obtain ⟨i, hi⟩ := (Set.ext_iff.mp hcr (y (P/2))).mpr ⟨_, hy', rfl⟩
    exact (path_radius hp (hy y hy') (s i) (hi ▸ hc1 i)).mono fun δ h t x ht hx =>
      (h t x ht hx).trans (Finset.single_le_sum (f := fun i => (s i).pad x)
        (fun _ _ => Real.smoothTransition.nonneg _) (Finset.mem_univ i))
  obtain ⟨δ, ⟨hd, hdr⟩, thick⟩ := ((small hr).and thick).exists
  obtain ⟨m, hm⟩ := chooseBeat hp hd
  obtain ⟨k, hk⟩ := chooseGain hp L m s
  let d := install P m k s
  have beat_supp : tsupport (beat P m) ⊆ {t | 0 ≤ 2 - m * sep (t/P-1/2)} := by
    refine closure_minimal ?_ (isClosed_le continuous_const
      (continuous_const.sub (continuous_const.mul (cdSep.continuous.comp
        ((continuous_id.div_const P).sub continuous_const)) )))
    intro t ht
    change (0:ℝ) ≤ _
    exact le_of_not_ge fun h => ht (Real.smoothTransition.zero_of_nonpos h)
  have pulse (t) (ht : t ∈ Icc 0 P) (hs : t ∈ tsupport d.pulse) : |t-P/2| < δ := by
    have h : Function.support d.pulse ⊆ Function.support (beat P m) := by
      intro t ht hz
      exact ht (by simp [d, install, hz])
    exact hm _ ht (beat_supp (closure_mono h hs))
  refine ⟨d, ⟨_, _, _, _, rfl⟩, install_good hp m k s,
    fun t ht hs => (pulse t ht hs).trans (hdr.trans hre), ?_, δ, hd, ?_⟩
  · intro x hx hx'
    obtain ⟨i, hi⟩ := some_height _ _ _ _ hx'
    obtain ⟨y, hy, hyi⟩ := center i
    exact ⟨y, hy, by rw [hyi]; exact (hnear i x hx (by rarith [hi])).trans hre⟩
  intro a' Y' ha' hy'
  constructor
  · intro t ht x hx hp hs
    obtain ⟨i, hi⟩ := some_height P m k s (subset_closure (s := Function.support d.pad) hs)
    have hxr := hnear i x hx (by rarith [hi])
    have hvel : d.vel x = ofQ (v i) := by
      change ∑ j, (s j).vel x = _
      rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
      · rw [Spot.vel, hvv, Real.smoothTransition.one_of_one_le (by rarith [hi]), one_smul]
      intro j _ hj
      have hh : (s j).height x + 1 ≤ 0 := by
        by_contra h
        have hjx := hnear j x hx (by rarith [h])
        rw [dist_comm] at hjx
        rarith [hjx, hxr, sepR j i hj, dist_triangle (c j) x (c i)]
      rw [Spot.vel, Real.smoothTransition.zero_of_nonpos hh, zero_smul]
    rw [hvel]
    exact hv i _ _ _ ((pulse t ht (subset_closure hp)).trans hdr)
      hxr ((ha' t ht x hx hp hs).trans hdr)
  · intro y' hy''
    obtain ⟨cy', y, hy, close⟩ := hy' y' hy''
    refine hk y' cy' fun t ht tb => thick y hy _ _ ?_ (close t ht)
    exact hm t ht (beat_supp (subset_closure tb))

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.He.Damp
