import Mathlib.Analysis.Calculus.Deriv.Prod
import OAI.Geometry.Skein.CupCap.CutoffProfiles

/-!
Rescaling and concatenating flows preserve their endpoint germs and the regularity of their slices.
-/

/-!
## Monotone interpolation lemma

Flows with matching ends are smoothly deformable.
-/

namespace OAI.Geometry.Skein.CupCap

noncomputable section

open Set Filter _root_.Topology
open LittleDisks (Homothety)
open scoped ContDiff

variable {A : Set ℝ} {a b : ℝ → ℝ} {x t d : ℝ} {u v : ℝ × ℝ → ℝ}

/-- Squeezing x derivative. -/
private lemma squeeze_deriv (ha : DifferentiableAt ℝ a x) (hb : DifferentiableAt ℝ b x)
    (h : ∀ y, a y ≤ b y) (e : a x = b x) : deriv a x = deriv b x := by
  have m : IsLocalMin (b - a) x := Eventually.of_forall fun y => by
    rw [Pi.sub_apply, e, sub_self]
    exact sub_nonneg.mpr (h y)
  exact (sub_eq_zero.mp ((deriv_sub hb ha).symm.trans m.deriv_eq_zero)).symm

private lemma dx (h : ContDiff ℝ ∞ u) (he : fderiv ℝ u (x, t) = 0) :
    deriv (fun y => u (y, t)) x = 0 := by
  refine ((h.differentiable (by simp) (x, t)).hasFDerivAt.comp_hasDerivAt x
    ((hasDerivAt_id' x).prodMk (hasDerivAt_const x t))).deriv.trans ?_
  rw [he]; rfl

private lemma dt (h : ContDiff ℝ ∞ u) (he : fderiv ℝ u (x, t) = 0) :
    deriv (fun s => u (x, s)) t = 0 := by
  refine ((h.differentiable (by simp) (x, t)).hasFDerivAt.comp_hasDerivAt t
    ((hasDerivAt_const t x).prodMk (hasDerivAt_id' t))).deriv.trans ?_
  rw [he]; rfl

private lemma squeeze_test (ha : RegularProfile a A) (hb : RegularProfile b A)
    (h : ContDiff ℝ ∞ u)
    (sand : ∀ x t, u (x, t) ∈ Icc (a x) (b x))
    (hz : u (x, t) ∈ A)
    (inner : a x < u (x, t) → u (x, t) < b x → fderiv ℝ u (x, t) ≠ 0) :
    fderiv ℝ u (x, t) ≠ 0 := by
  intro he
  have hw : DifferentiableAt ℝ (fun y => u (y, t)) x :=
    (h.comp (contDiff_id.prodMk contDiff_const)).differentiable (by simp) _

  apply inner _ _ he
  · refine lt_of_le_of_ne (sand x t).1 fun e => ha.sub x (e.symm ▸ hz) ?_
    exact (squeeze_deriv (ha.smooth.differentiable (by simp) _) hw
      (fun y => (sand y t).1) e).trans (dx h he)
  · refine lt_of_le_of_ne (sand x t).2 fun e => hb.sub x (e ▸ hz) ?_
    exact (squeeze_deriv hw (hb.smooth.differentiable (by simp) _)
      (fun y => (sand y t).2) e).symm.trans (dx h he)

/-- Explicit collar predicate on a scalar. -/
def Collar (u : ℝ × ℝ → ℝ) (d : ℝ) : Prop :=
  ∀ x t, (t ≤ -d → u (x, t) = u (x, -1)) ∧ (d ≤ t → u (x, t) = u (x, 1))

lemma Collar.mono {d'} (h : Collar u d) (le : d ≤ d') : Collar u d' :=
  fun x t => ⟨fun ht => (h x t).1 (ht.trans (neg_le_neg le)), fun ht => (h x t).2 (le.trans ht)⟩

namespace SmoothCutoff

lemma sweep_dt (s : SmoothCutoff) (a b : ℝ → ℝ) (lt : a x < b x) (hs : s.step t ∈ Ioo 0 1) :
    0 < deriv (fun t => s.sweep a b (x, t)) t := by
  rw [show deriv (fun t => s.sweep a b (x, t)) t = _ from
    (((s.step_smooth.differentiable (by simp) t).hasDerivAt.const_mul (b x - a x)).const_add (a x)).deriv]
  exact mul_pos (sub_pos.mpr lt) (s.step_pos hs)

theorem sweep_flow (s : SmoothCutoff) (ha : RegularProfile a A) (hb : RegularProfile b A)
    (le : a ≤ b) :
    Flow (s.sweep a b) A := by
  have smooth : ContDiff ℝ ∞ (s.sweep a b) :=
    (ha.smooth.comp contDiff_fst).add
      (((hb.smooth.sub ha.smooth).comp contDiff_fst).mul (s.step_smooth.comp contDiff_snd))
  have sand (x t) : s.sweep a b (x, t) ∈ Icc (a x) (b x) := by
    dsimp only [sweep]
    obtain ⟨p, q⟩ := s.step_mem t
    constructor
    · exact le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr (le x)) p)
    · linarith [mul_le_mul_of_nonneg_left q (sub_nonneg.mpr (le x))]
  refine ⟨smooth, ?_, ?_, ?_, ?_⟩
  · rintro ⟨x, t⟩
    exact ⟨(ha.mem x).1.trans (sand x t).1, (sand x t).2.trans (hb.mem x).2⟩
  · rintro ⟨x, t⟩ hz
    refine squeeze_test ha hb smooth sand hz ?_
    intro lt gt e
    have r := s.step_mem t
    apply (s.sweep_dt a b (lt.trans gt) (t := t) ⟨?_, ?_⟩).ne' (dt smooth e)
    · exact lt_of_le_of_ne r.1 (fun h => lt.ne' (s.sweep_step0 h.symm a b x))
    · exact lt_of_le_of_ne r.2 (fun h => gt.ne (s.sweep_step1 h a b x))

  · intro x t t' h
    dsimp only [sweep, step]
    gcongr
    · exact sub_nonneg.mpr (le x)
    · exact s.mono h
  · obtain ⟨d, hd, h⟩ := s.step_tail
    refine ⟨d, hd, fun x t => ?_⟩
    rw [s.sweep_bot, s.sweep_top]
    exact ⟨fun ht => s.sweep_step0 ((h t).1 ht) a b x,
      fun ht => s.sweep_step1 ((h t).2 ht) a b x⟩

end SmoothCutoff

lemma RegularProfile.const {x : ℝ} (hx : x ∈ Icc (-1) 1) (ha : x ∉ A) :
    RegularProfile (fun _ => x) A :=
  ⟨contDiff_const, fun _ => hx, fun _ h => (ha h).elim⟩

lemma RegularProfile.opposite (ha : RegularProfile a) : RegularProfile (fun x => -a x) := by
  refine ⟨ha.smooth.neg, fun x => ?_, fun x h => ?_⟩
  · obtain ⟨_, _⟩ := ha.mem x
    constructor <;> linarith
  · refine ((ha.smooth.differentiable (by simp) x).hasDerivAt.neg.deriv.trans_ne ?_)
    obtain ⟨_, _⟩ := h
    exact neg_ne_zero.mpr (ha.sub x (by constructor <;> linarith))

lemma SmoothCutoff.cup_flow (s : SmoothCutoff) {g h : Homothety ℝ} (le : g.hi ≤ h.lo) :
    Flow (s.cup g h) :=
  s.sweep_flow (RegularProfile.const (by constructor <;> norm_num) (fun h => lt_irrefl _ h.1))
    (s.doubleProfile_regularProfile le) (fun x => ((s.doubleProfile_regularProfile le).mem x).1)

lemma SmoothCutoff.cap_flow (s : SmoothCutoff) {g h : Homothety ℝ} (le : g.hi ≤ h.lo) :
    Flow (s.cap g h) :=
  s.sweep_flow (s.doubleProfile_regularProfile le).opposite
    (RegularProfile.const (by constructor <;> norm_num) (fun h => lt_irrefl _ h.2))
    (fun x => ((s.doubleProfile_regularProfile le).opposite.mem x).2)

namespace Flow

lemma between (hu : Flow u A) (x t) : u (x, t) ∈ Icc (u (x, -1)) (u (x, 1)) := by
  obtain ⟨d, hd, h⟩ := hu.collar
  constructor
  · rcases le_total t (-1) with ht|ht
    · exact ((h x t).1 (ht.trans (neg_le_neg hd.le))).ge
    · exact hu.mono x ht
  · rcases le_total t 1 with ht|ht
    · exact hu.mono x ht
    · exact ((h x t).2 (hd.le.trans ht)).le

lemma regularProfile_at (hu : Flow u A) (t) (h : ∀ᶠ t' in 𝓝 t, ∀ x, u (x, t') = u (x, t)) :
    RegularProfile (fun x => u (x, t)) A := by
  let a : ℝ → ℝ := fun x => u (x, t)
  have ha : ContDiff ℝ ∞ a := hu.smooth.comp (contDiff_id.prodMk contDiff_const)
  refine ⟨ha, fun _ => hu.mem _, fun x hx hn => hu.sub (x, t) hx ?_⟩
  have e : u =ᶠ[𝓝 (x, t)] a ∘ Prod.fst := by
    filter_upwards [continuous_snd.continuousAt (x := (x, t)) h] with z hz using (hz z.1)
  have h0 := (ha.differentiable (by simp) x).hasDerivAt
  rw [show deriv a x = 0 from hn] at h0
  rw [e.fderiv_eq, (h0.hasFDerivAt.comp (x, t) hasFDerivAt_fst).fderiv]
  ext <;> simp

lemma initial (hu : Flow u A) : RegularProfile (fun x => u (x, -1)) A := by
  obtain ⟨d, hd, h⟩ := hu.collar
  exact hu.regularProfile_at _ ((eventually_le_nhds (neg_lt_neg hd)).mono fun _ ht x => (h x _).1
      ht)

lemma regular_at_one (hu : Flow u A) : RegularProfile (fun x => u (x, 1)) A := by
  obtain ⟨d, hd, h⟩ := hu.collar
  exact hu.regularProfile_at _ ((eventually_ge_nhds hd).mono fun _ ht x => (h x _).2 ht)

end Flow

/-- Comparison sweep toward which we deform. -/
def endpointSweep (s : SmoothCutoff) (u : ℝ × ℝ → ℝ) :=
  s.sweep (fun x => u (x, -1)) (fun x => u (x, 1))

lemma Flow.endpointSweep_flow (hu : Flow u A) (s : SmoothCutoff) : Flow (endpointSweep s u) A :=
  s.sweep_flow hu.initial hu.regular_at_one (fun x => hu.mono x (show (-1 : ℝ) ≤ 1 by norm_num))

def mix (s : SmoothCutoff) (u : ℝ × ℝ → ℝ) (k : ℝ → ℝ) (z : ℝ × ℝ) :=
  u z + k z.1 * (endpointSweep s u z - u z)

lemma mix_mem (s : SmoothCutoff) (u : ℝ × ℝ → ℝ) {k : ℝ → ℝ} {z : ℝ × ℝ}
    (hk : k z.1 ∈ Icc 0 1)
    {r r' : ℝ} (hu : u z ∈ Icc r r') (hv : endpointSweep s u z ∈ Icc r r') :
    mix s u k z ∈ Icc r r' :=
  (convex_Icc ..).add_smul_sub_mem hu hv hk

lemma mix_initial (s : SmoothCutoff) (u : ℝ × ℝ → ℝ) (k : ℝ → ℝ) (x) :
    mix s u k (x, -1) = u (x, -1) := by
  simp [mix, endpointSweep, s.sweep_bot]

lemma mix_at_one (s : SmoothCutoff) (u : ℝ × ℝ → ℝ) (k : ℝ → ℝ) (x) :
    mix s u k (x, 1) = u (x, 1) := by
  simp [mix, endpointSweep, s.sweep_top]

lemma mix_collar {s : SmoothCutoff} (hu : Collar u d) (hv : Collar (endpointSweep s u) d)
    (k : ℝ → ℝ) :
    Collar (mix s u k) d := by
  intro x t
  dsimp only [mix]
  constructor
  · intro h
    rw [(hu x t).1 h, (hv x t).1 h]
  · intro h
    rw [(hu x t).2 h, (hv x t).2 h]

lemma Flow.mix_flow (hu : Flow u A) {s : SmoothCutoff} (fix : s.Fix d)
    (hd₀ : 0 ≤ d) (hd : d < 1) (col : Collar u d)
    {k : ℝ → ℝ} (ki : ∀ x, k x ∈ Icc 0 1) (ks : ContDiff ℝ ∞ k) :
    Flow (mix s u k) A := by
  have hv := hu.endpointSweep_flow s
  have smooth := hu.smooth.add ((ks.comp contDiff_fst).mul (hv.smooth.sub hu.smooth))
  refine ⟨smooth,
    fun z => mix_mem s u (ki _) (hu.mem z) (hv.mem z),
    ?_, ?_, ?_⟩

  · rintro ⟨x, t⟩ hz
    have sand (x t) : mix s u k (x, t) ∈ Icc (u (x, -1)) (u (x, 1)) :=
      mix_mem s u (ki _) (hu.between _ _) (by
        have q := hv.between x t
        simp only [endpointSweep, s.sweep_bot, s.sweep_top] at q
        exact q)
    by_cases zero : k x = 0
    · have atMin : IsLocalMin (k ∘ Prod.fst) (x, t) :=
        Eventually.of_forall fun z => zero.trans_le (ki z.1).1
      intro eq
      simp only [mix, zero, zero_mul, add_zero] at hz
      apply hu.sub (x, t) hz
      have e := ((hu.smooth.differentiable (by simp) (x, t)).hasFDerivAt.add
        (((ks.comp contDiff_fst).differentiable (by simp) (x, t)).hasFDerivAt.mul
          ((hv.smooth.sub hu.smooth).differentiable (by simp) (x,t)).hasFDerivAt)).fderiv
      rw [atMin.fderiv_eq_zero, show (k ∘ Prod.fst) (x, t) = 0 from zero,
        zero_smul, smul_zero, add_zero, add_zero] at e
      exact e.symm.trans eq
    refine squeeze_test hu.initial hu.regular_at_one smooth sand hz ?_
    intro lt gt e
    change u (x, -1) < mix s u k (x, t) at lt
    change mix s u k (x, t) < u (x, 1) at gt
    have diff : u (x, -1) < u (x, 1) := lt.trans gt
    have fs := fix d ⟨by linarith, le_rfl⟩

    have step : s.step t ∈ Ioo 0 1 := by
      obtain ⟨p, q⟩ := s.step_mem t
      constructor
      · refine lt_of_le_of_ne p fun h => ?_
        have td : t ≤ -d := by
          by_contra! nd
          have := s.mono nd.le
          rw [s.neg, fs] at this
          rw [SmoothCutoff.step] at h; linarith
        dsimp only [mix, endpointSweep] at lt
        rw [s.sweep_step0 h.symm, (col x t).1 td] at lt
        simp at lt
      · refine lt_of_le_of_ne q fun h => ?_
        have td : d ≤ t := by
          by_contra! nd
          have := s.mono nd.le
          rw [fs] at this
          rw [SmoothCutoff.step] at h; linarith
        dsimp only [mix, endpointSweep] at gt
        rw [s.sweep_step1 h, (col x t).2 td] at gt
        simp at gt
    have vpos : 0 < deriv (fun t => endpointSweep s u (x, t)) t :=
      s.sweep_dt _ _ diff step
    have upos := (hu.mono x).deriv_nonneg (x := t)
    have du := (((hu.smooth.comp (contDiff_const (c := x) |>.prodMk contDiff_id)).differentiable
      (by simp)) t).hasDerivAt
    have dv := (((hv.smooth.comp (contDiff_const (c := x) |>.prodMk contDiff_id)).differentiable
      (by simp)) t).hasDerivAt
    have dm : HasDerivAt (fun t => mix s u k (x, t))
        (deriv (fun t => u (x, t)) t + k x *
          (deriv (fun t => endpointSweep s u (x, t)) t - deriv (fun t => u (x, t)) t)) t :=
      du.add ((dv.sub du).const_mul (k x))

    have vanish := dm.deriv.symm.trans (dt (u := mix s u k) smooth e)
    linarith [mul_pos (lt_of_le_of_ne (ki x).1 (Ne.symm zero)) vpos,
      mul_nonneg (sub_nonneg.mpr (ki x).2) upos]
  · intro x t t' h
    dsimp only [mix]
    have p : u (x, t) ≤ u (x, t') := hu.mono x h
    have q : endpointSweep s u (x, t) ≤ endpointSweep s u (x, t') := hv.mono x h
    linarith [mul_le_mul_of_nonneg_left p (sub_nonneg.mpr (ki x).2),
      mul_le_mul_of_nonneg_left q (ki x).1]
  · obtain ⟨d', hd', hc⟩ := hv.collar
    exact ⟨_, max_lt hd hd',
      mix_collar (col.mono (le_max_left _ _)) (Collar.mono hc (le_max_right _ _)) _⟩

/-- A smooth motion fixing endpoints and columns in R. -/
structure FlowHomotopy (A R : Set ℝ) (u v : ℝ × ℝ → ℝ) where
  f : ℝ → ℝ × ℝ → ℝ
  smooth : ContDiff ℝ ∞ (Function.uncurry f)
  flow : ∀ p, Flow (f p) A
  collar : ∃ d : ℝ, d < 1 ∧ ∀ p, Collar (f p) d
  start : f (-1) = u
  finish : f 1 = v
  west (p x) : f p (x, -1) = u (x, -1)
  east (p x) : f p (x, 1) = u (x, 1)
  fix : ∀ p x, x ∈ R → ∀ t, f p (x, t) = u (x, t)

private def mixFlowHomotopy (hu : Flow u A) {s : SmoothCutoff} (fix : s.Fix d)
    (hd₀ : 0 ≤ d) (hd : d < 1) (col : Collar u d)
    {k : ℝ → ℝ} (ki : ∀ x, k x ∈ Icc 0 1) (ks : ContDiff ℝ ∞ k) :
    FlowHomotopy A {x | k x = 0} u (mix s u k) where
  f p := mix s u (fun x => s.step p * k x)
  smooth := by
    change ContDiff ℝ ∞ (fun z : ℝ × (ℝ × ℝ) => u z.2 + s.step z.1 * k z.2.1 *
      (endpointSweep s u z.2 - u z.2))

    exact (hu.smooth.comp contDiff_snd).add
      (((s.step_smooth.comp contDiff_fst).mul (ks.comp contDiff_snd.fst)).mul
        (((hu.endpointSweep_flow s).smooth.sub hu.smooth).comp contDiff_snd))
  flow p := by
    refine hu.mix_flow fix hd₀ hd col (fun x => ?_) (contDiff_const.mul ks)
    obtain ⟨a, b⟩ := s.step_mem p
    exact ⟨mul_nonneg a (ki x).1,
      (mul_le_of_le_one_left (ki x).1 b).trans (ki x).2⟩
  collar := by
    obtain ⟨d', hd', hc⟩ := (hu.endpointSweep_flow s).collar
    exact ⟨_, max_lt hd hd', fun _ =>
      mix_collar (col.mono (le_max_left _ _)) (Collar.mono hc (le_max_right _ _)) _⟩
  start := by ext; simp [mix, s.step_low le_rfl]
  finish := by ext; simp [mix, s.step_high le_rfl]
  west _ _ := mix_initial ..
  east _ _ := mix_at_one ..
  fix _ x e _ := by simp [mix, show k x = 0 from e]

theorem flowHomotopy
    (hu : Flow u A) (hv : Flow v A)
    (left : ∀ x, u (x, -1) = v (x, -1)) (right : ∀ x, u (x, 1) = v (x, 1))
    {k : ℝ → ℝ} (ki : ∀ x, k x ∈ Icc 0 1) (ks : ContDiff ℝ ∞ k)
    (outside : ∀ x, k x ≠ 1 → ∀ t, u (x, t) = v (x, t)) :
    ∃ w, Nonempty (FlowHomotopy A {x | k x = 0} u w) ∧
      Nonempty (FlowHomotopy A {x | k x = 0} v w) := by

  obtain ⟨d, hd, h⟩ := hu.collar
  obtain ⟨e, he, g⟩ := hv.collar
  let r := max 0 (max d e)
  have rz : 0 ≤ r := le_max_left ..
  have rl : r < 1 := max_lt zero_lt_one (max_lt hd he)
  obtain ⟨s, fix⟩ := SmoothCutoff.available rl
  refine ⟨_, ⟨mixFlowHomotopy hu fix rz rl (Collar.mono h (le_max_of_le_right
    (le_max_left ..))) ki ks⟩, ?_⟩
  have ru : endpointSweep s u = endpointSweep s v := by
    unfold endpointSweep; rw [funext left, funext right]
  have : mix s u k = mix s v k := by
    funext ⟨x, t⟩
    dsimp only [mix]; rw [ru]
    by_cases l : k x = 1
    · rw [l]; ring
    · rw [outside x l]
  rw [this]
  exact ⟨mixFlowHomotopy hv fix rz rl (Collar.mono g (le_max_of_le_right (le_max_right ..))) ki ks⟩

end

end OAI.Geometry.Skein.CupCap

/-! ## Reframing space and stacking scalar flows -/

namespace OAI.Geometry.Skein.CupCap

noncomputable section

open Set Filter _root_.Topology
open LittleDisks (Homothety)
open scoped ContDiff

variable {f g : ℝ × ℝ → ℝ} {A : Set ℝ}

/-- The first three fields needed locally for a flow. -/
structure RegularAt (A : Set ℝ) (f : ℝ × ℝ → ℝ) (z : ℝ × ℝ) : Prop where
  smooth : ContDiffAt ℝ ∞ f z
  mem : f z ∈ Icc (-1) 1
  sub : f z ∈ A → fderiv ℝ f z ≠ 0

lemma Flow.clear (hf : Flow f A) (z) : RegularAt A f z :=
  ⟨hf.smooth.contDiffAt, hf.mem _, hf.sub _⟩

lemma RegularAt.congr {z} (h : RegularAt A f z) (e : g =ᶠ[𝓝 z] f) : RegularAt A g z :=
  ⟨h.smooth.congr_of_eventuallyEq e, e.eq_of_nhds.symm ▸ h.mem,
    fun hg => e.fderiv_eq.trans_ne (h.sub (e.eq_of_nhds ▸ hg))⟩

/-- Coordinate change test (explicit inverses are convenient here). -/
lemma RegularAt.change {φ : ℝ × ℝ → ℝ × ℝ} {z}
    (h : RegularAt A f (φ z)) (ψ : ℝ × ℝ → ℝ × ℝ)
    (hf : ContDiff ℝ ∞ φ) (hg : ContDiff ℝ ∞ ψ)
    (l : ∀ p, ψ (φ p) = p) (r : ∀ p, φ (ψ p) = p) :
    RegularAt A (f ∘ φ) z := by
  have hs := h.smooth.comp z hf.contDiffAt
  refine ⟨hs, h.mem, fun hz he => h.sub hz ?_⟩
  have hs' : DifferentiableAt ℝ (f ∘ φ) (ψ (φ z)) := by
    rw [l]
    exact hs.differentiableAt (by simp)
  calc
    _ = fderiv ℝ ((f ∘ φ) ∘ ψ) (φ z) := by rw [show (f ∘ φ) ∘ ψ = f from
      funext fun z => congrArg f (r z)]
    _ = 0 := by
      rw [fderiv_comp _ hs' (hg.differentiable (by simp) _), l, he]
      simp

lemma Flow.of_clear
    (h : ∀ z, RegularAt A f z)
    (m : ∀ x : ℝ, Monotone (fun t => f (x, t)))
    (c : ∃ d, d < 1 ∧ Collar f d) : Flow f A :=
  ⟨contDiff_iff_contDiffAt.mpr (fun z => (h z).smooth),
    fun z => (h z).mem, fun z => (h z).sub, m, c⟩

lemma Flow.reframe_of (hf : Flow f A)
    {u v : ℝ → ℝ} (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v)
    (l : ∀ x, v (u x) = x) (r : ∀ x, u (v x) = x) :
    Flow (fun z => f (u z.1, z.2)) A := by
  refine Flow.of_clear (fun z => ?_) (fun x => hf.mono (u x)) ?_
  · exact (hf.clear _).change (φ := fun z => (u z.1, z.2))
      (fun z => (v z.1, z.2)) (by fun_prop) (by fun_prop)
      (by intro; simp only [l, Prod.mk.eta]) (by intro; simp only [r, Prod.mk.eta])
  · obtain ⟨d, e, h⟩ := hf.collar
    exact ⟨d, e, fun x t => h (u x) t⟩

lemma Flow.reframe (hf : Flow f A) (a : Homothety ℝ) :
    Flow (fun z => f (a.f z.1, z.2)) A :=
  hf.reframe_of (by unfold Homothety.f; fun_prop)
    (by unfold Homothety.f; fun_prop) a.inv_cancel a.f_inv

/-- Time stacking in two half-height slots. -/
def concat (f g : ℝ × ℝ → ℝ) (z : ℝ × ℝ) :=
  if z.2 ≤ 0 then f (z.1, 2*z.2+1) else g (z.1, 2*z.2-1)

lemma concat_low {x t} (h : t ≤ 0) : concat f g (x, t) = f (x, 2*t+1) :=
  ite_eq_left h

lemma concat_high {x t} (h : 0 ≤ t) (e : f (x, 1) = g (x, -1)) :
    concat f g (x, t) = g (x, 2*t-1) := by
  rcases h.eq_or_lt with rfl|h
  · rw [concat_low le_rfl, mul_zero, zero_add, zero_sub, e]
  exact ite_eq_right h.not_ge

lemma concat_initial (f g : ℝ × ℝ → ℝ) (x) :
    concat f g (x, -1) = f (x, -1) := by
  rw [concat_low (by norm_num)]
  norm_num

lemma concat_at_one (f g : ℝ × ℝ → ℝ) (x) :
    concat f g (x, 1) = g (x, 1) := by
  norm_num [concat]

lemma concat_low_germ (hf : Flow f A) (hg : Flow g A)
    (e : ∀ x, f (x, 1) = g (x, -1)) {x t} (ht : t ≤ 0) :
    concat f g =ᶠ[𝓝 (x, t)] (fun z => f (z.1, 2*z.2+1)) := by
  obtain ⟨d, l, p⟩ := hf.collar
  obtain ⟨d', l', q⟩ := hg.collar
  have h : t < (1-d')/2 := by linarith
  filter_upwards [continuous_snd.continuousAt (x := (x, t)) (eventually_le_nhds h)]
  rintro ⟨y, s⟩ (hs : s ≤ _)
  rcases le_total s 0 with h|h
  · exact concat_low h
  dsimp
  rw [concat_high h (e y), (q _ _).1 (by linarith), ← e, (p y (2*s+1)).2 (by linarith)]

lemma concat_high_germ (hf : Flow f A) (hg : Flow g A)
    (e : ∀ x, f (x, 1) = g (x, -1)) {x t} (ht : 0 ≤ t) :
    concat f g =ᶠ[𝓝 (x, t)] (fun z => g (z.1, 2*z.2-1)) := by
  obtain ⟨d, l, p⟩ := hf.collar
  obtain ⟨d', l', q⟩ := hg.collar
  have h : (d-1)/2 < t := by linarith
  filter_upwards [continuous_snd.continuousAt (x := (x, t)) (eventually_ge_nhds h)]
  rintro ⟨y, s⟩ (hs : _ ≤ s)
  rcases le_total 0 s with h|h
  · exact concat_high h (e _)

  dsimp
  rw [concat_low h, (p _ _).2 (by linarith), e, (q y (2*s-1)).1 (by linarith)]

lemma Flow.concat (hf : Flow f A) (hg : Flow g A)
    (e : ∀ x, f (x, 1) = g (x, -1)) : Flow (concat f g) A := by
  apply Flow.of_clear
  · rintro ⟨x, t⟩
    rcases le_total t 0 with h|h
    · exact ((hf.clear _).change (φ := fun z => (z.1, 2*z.2+1))
        (fun z => (z.1, (z.2-1)/2)) (by fun_prop) (by fun_prop)
        (by intro; ext <;> dsimp; ring) (by intro; ext <;> dsimp; ring)).congr
        (concat_low_germ hf hg e h)
    · exact ((hg.clear _).change (φ := fun z => (z.1, 2*z.2-1))
        (fun z => (z.1, (z.2+1)/2)) (by fun_prop) (by fun_prop)
        (by intro; ext <;> dsimp; ring) (by intro; ext <;> dsimp; ring)).congr
        (concat_high_germ hf hg e h)
  · intro x t s h
    dsimp
    rcases le_total 0 t with k|k
    · rw [concat_high k (e _), concat_high (k.trans h) (e _)]
      exact hg.mono x (by linarith)
    rcases le_total s 0 with m|m
    · rw [concat_low k, concat_low m]
      exact hf.mono x (by linarith)
    rw [concat_low k, concat_high m (e _)]
    exact (hf.between x _).2.trans ((e x).trans_le (hg.between x _).1)
  · obtain ⟨d, hd, p⟩ := hf.collar
    obtain ⟨d', hd', q⟩ := hg.collar
    obtain ⟨r, hr, u⟩ := exists_between (max_lt zero_lt_one (max_lt hd hd'))
    obtain ⟨a,b,c⟩ := show 0 < r ∧ d < r ∧ d' < r by simpa only [max_lt_iff] using hr
    refine ⟨(1+r)/2, by linarith, fun x t => ?_⟩
    rw [concat_initial, concat_at_one]
    constructor
    · intro h
      rw [concat_low (by linarith)]
      exact (p _ _).1 (by linarith)
    · intro h
      rw [concat_high (by linarith) (e _)]
      exact (q _ _).2 (by linarith)

lemma RegularProfile.constantParam {a : ℝ → ℝ} (ha : RegularProfile a A) :
    Flow (fun z => a z.1) A := by
  obtain ⟨s, _⟩ := SmoothCutoff.available zero_lt_one
  have e : s.sweep a a = fun z => a z.1 := by
    ext; rw [SmoothCutoff.sweep, sub_self, zero_mul, add_zero]
  exact e ▸ s.sweep_flow ha ha le_rfl

lemma Flow.low : Flow (fun _ => -1) :=
  (RegularProfile.const (by constructor <;> norm_num) (fun h => lt_irrefl _ h.1)).constantParam

lemma Flow.high : Flow (fun _ => 1) :=
  (RegularProfile.const (by constructor <;> norm_num) (fun h => lt_irrefl _ h.2)).constantParam

/-- Temporal sweep through the full vertical interval. -/
lemma SmoothCutoff.flow_of_cutoff (s : SmoothCutoff) : Flow (fun z => s z.2) := by
  have e : s.sweep (fun _ => -1) (fun _ => 1) = fun z => s z.2 := by
    ext; rw [SmoothCutoff.sweep, SmoothCutoff.step]; ring
  exact e ▸ s.sweep_flow Flow.low.initial Flow.high.initial (fun x => by norm_num)

end

end OAI.Geometry.Skein.CupCap
