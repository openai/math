module

import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.VortexWinding.SingleProof
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.VortexWinding.Bell.Marks
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.Models

/-! # The cap winding and traversal -/

open OAI.Analysis.Calculus.Gevrey OAI.Analysis.IncompressibleFlow.AmbientExtension
open OAI.Analysis.IncompressibleFlow.VolumePreserving OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace VorticityPreparation.VortexWinding.Bell

open Set Filter
open scoped Real Topology FastVector

open Clasp

/-! ## The gap map for the cap -/

section

variable {a b t : ℝ}

namespace Seed

def bend (a b t : ℝ) := t * step (a ^ 2) (b ^ 2) (t ^ 2)

@[fun_prop] theorem bend_gev (a b) : GevreyAt (bend a b) t := by unfold bend; fun_prop

theorem bend_zero (h : a ^ 2 < b ^ 2) (ht : |t| ≤ a) : bend a b t = 0 := by
  rw [bend, step_sq_lo h ht, mul_zero]

theorem bend_one (hb : 0 ≤ b) (h : a ^ 2 < b ^ 2) (ht : b ≤ |t|) : bend a b t = t := by
  rw [bend, step_sq_hi h hb ht, mul_one]

theorem bend_mono (h : a ^ 2 < b ^ 2) : Monotone (bend a b) := by
  intro x y he
  unfold bend
  rcases le_total 0 x with hx | hx
  · exact mul_le_mul he (step_mono h (by gcongr)) (step_nonneg ..) (hx.trans he)
  rcases le_total y 0 with hy | hy
  · exact (mul_le_mul_of_nonneg_right he (step_nonneg ..)).trans
      (mul_le_mul_of_nonpos_left (step_mono h (by nlinarith)) hy)
  exact (mul_nonpos_of_nonpos_of_nonneg hx (step_nonneg ..)).trans (mul_nonneg hy (step_nonneg ..))

def slowPart (t : ℝ) := t + bend 0.991 0.994 t
def extra := bend 0.996 0.998

/-- Longitude profile for the cap step. -/
def pulse (s : Seed) (t : ℝ) := slowPart t + (s.m - 2) * extra t

variable (s : Seed)

theorem rises : UniformRise 1 s.pulse := by
  refine ⟨one_pos, ?_⟩
  simp only [pulse, slowPart, one_mul, add_assoc, add_sub_cancel_left]
  exact (bend_mono (by norm_num)).add
    ((bend_mono (by norm_num)).const_mul (by linarith [s.m_large]))

theorem slow_near (ht : |t| ≤ 0.995) : s.pulse =ᶠ[𝓝 t] slowPart := by
  have he : ∀ᶠ y in 𝓝 t, |y| < 0.996 :=
    ContinuousAt.eventually_lt (by fun_prop) continuousAt_const (ht.trans_lt (by norm_num))
  filter_upwards [he] with y hy
  rw [pulse, extra, bend_zero (by norm_num) hy.le, mul_zero, add_zero]

theorem slow (ht : |t| ≤ 0.990) : s.pulse =ᶠ[𝓝 t] id := by
  apply (s.slow_near (ht.trans (by norm_num))).trans
  have he : ∀ᶠ y in 𝓝 t, |y| < 0.991 :=
    ContinuousAt.eventually_lt (by fun_prop) continuousAt_const (ht.trans_lt (by norm_num))
  filter_upwards [he] with y hy
  rw [slowPart, id, bend_zero (by norm_num) hy.le, add_zero]

theorem fast (ht : 0.999 ≤ |t|) : s.pulse =ᶠ[𝓝 t] fun x => s.m * x := by
  have he : ∀ᶠ y in 𝓝 t, 0.998 < |y| :=
    ContinuousAt.eventually_lt continuousAt_const (by fun_prop)
      (lt_of_lt_of_le (by norm_num) ht)
  filter_upwards [he] with y hy
  rw [pulse, slowPart, extra, bend_one (by norm_num) (by norm_num)
    (show 0.994 ≤ |y| by linarith), bend_one (by norm_num) (by norm_num) hy.le]
  ring

theorem pulse_back (h : |s.pulse t| ≤ 1.5) : |t| ≤ 0.995 := by
  rw [abs_le] at h ⊢
  constructor
  · apply s.rises.strictMono.le_iff_le.mp
    rw [(s.slow_near (by norm_num : |(-0.995 : ℝ)| ≤ 0.995)).self_of_nhds,
      slowPart, bend_one (by norm_num) (by norm_num) (by norm_num)]
    exact le_trans (by norm_num) h.1
  · apply s.rises.strictMono.le_iff_le.mp
    rw [(s.slow_near (by norm_num : |(0.995 : ℝ)| ≤ 0.995)).self_of_nhds,
      slowPart, bend_one (by norm_num) (by norm_num) (by norm_num)]
    exact h.2.trans (by norm_num)

def speed (s : Seed) := deriv s.pulse

@[fun_prop] theorem slowPart_gev : GevreyAt slowPart t := by unfold slowPart; fun_prop
@[fun_prop] theorem extra_gev : GevreyAt extra t := bend_gev _ _
@[fun_prop] theorem pulse_gev : GevreyAt s.pulse t := by unfold pulse; fun_prop
@[fun_prop] theorem speed_gev : GevreyAt s.speed t := s.pulse_gev.deriv_right

theorem speed_eq (t) : s.speed t = deriv slowPart t + (s.m - 2) * deriv extra t :=
  (slowPart_gev.differentiableAt.hasDerivAt.add
    (extra_gev.differentiableAt.hasDerivAt.const_mul _)).deriv

theorem speed_one (t) : 1 ≤ s.speed t :=
  s.rises.le s.pulse_gev.differentiableAt.hasDerivAt

def BoundedSpeed (s : Seed) (A : ℝ) :=
  ∀ t : ℝ, |t| ≤ 2 → s.speed t ≤ A * s.m ∧ (|s.pulse t| ≤ 1.5 → s.speed t ≤ A)

theorem boundedSpeed : ∃ A ≥ 1, ∀ s : Seed, s.BoundedSpeed A := by
  have hc : Continuous (fun t => max (deriv slowPart t) (deriv extra t)) :=
    continuous_iff_continuousAt.mpr fun _ =>
      slowPart_gev.deriv_right.continuousAt.max extra_gev.deriv_right.continuousAt
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := (-2 : ℝ)) (b := 2)).bddAbove_image hc.continuousOn
  refine ⟨max 1 B, le_max_left .., fun s t ht => ?_⟩
  obtain ⟨h₁, h₂⟩ := max_le_iff.mp ((hB ⟨t, abs_le.mp ht, rfl⟩).trans (le_max_right 1 B))
  constructor
  · rw [speed_eq]
    linarith [mul_le_mul_of_nonneg_left h₂ (show 0 ≤ s.m - 2 by linarith [s.m_large]),
      le_max_left 1 B]
  · intro he
    rw [speed, (s.slow_near (s.pulse_back he)).deriv_eq]
    exact h₁

end Seed

/-- The cap gap. -/
def spanCap : Ribbon where
  θ := fun _ => 1
  ε := 0.0005
  gev := fun _ => gevreyAt_const
  bound := by simp
  pos := by norm_num
  small := by norm_num

theorem spanCap_n (p) : spanCap.n p = p 2 - p 0 := by simp [Ribbon.n, spanCap]

namespace Seed

def ratio (s : Seed) (t : ℝ) := (s.b * √(s.speed t))⁻¹

def shift (s : Seed) (t : ℝ) :=
  sat (2 - s.a - s.ratio t) (s.pulse t - s.ratio t * t)

/-- The cap gap embedding. At a return it scales the thin direction exactly;
off return we saturate the shift to respect disk clearance. It agrees
with the winding at each seam. -/
def span (s : Seed) (p : R3) :=
  vec (s.shift (p 2) + s.ratio (p 2) * p 0)
    (s.ratio (p 2) * p 1) (s.pulse (p 2))

variable (s : Seed) {p : R3}

theorem speed_pos (t) : 0 < s.speed t := one_pos.trans_le (s.speed_one t)

theorem ratio_pos (t) : 0 < s.ratio t :=
  inv_pos.mpr (mul_pos s.b_pos (Real.sqrt_pos.mpr (s.speed_pos t)))

theorem ratio_small (t) : s.ratio t ≤ 1 / 100 := by
  rw [ratio, ← one_div]
  exact one_div_le_one_div_of_le (by norm_num)
    (s.raw.b_ge.trans (le_mul_of_one_le_right s.b_pos.le (Real.one_le_sqrt.mpr (s.speed_one t))))

@[fun_prop] theorem ratio_gev : GevreyAt s.ratio t := by
  have hb := s.b_pos
  have ht := s.speed_pos t
  unfold ratio
  fun_prop (disch := positivity)

@[fun_prop] theorem shift_gev : GevreyAt s.shift t := by unfold shift; fun_prop

@[fun_prop] theorem span_gev : GevreyAt s.span p := by unfold span; fun_prop

theorem speed_fast (ht : 0.999 ≤ |t|) : s.speed t = s.m := by
  rw [speed, (s.fast ht).deriv_eq]; simp

theorem ratio_fast (ht : 0.999 ≤ |t|) : s.ratio t = s.a := by
  rw [ratio, s.speed_fast ht, s.sqrt_m, a]

theorem span_seam {σ : ℝ} (hs : |σ| = 1) (ht : 0.999 ≤ σ * p 2) :
    s.span p = s.cuff σ p := by
  have hz : 0.999 ≤ |p 2| := ht.trans ((le_abs_self _).trans (by rw [abs_mul, hs, one_mul]))
  have he : 1.6 ≤ σ * (s.m * p 2 - s.a * p 2) := by
    rw [← sub_mul, mul_left_comm]
    nlinarith [s.m_large, s.a_small]
  rw [span, shift, (s.fast hz).self_of_nhds, s.ratio_fast hz,
    sat_end (by linarith [s.a_small]) hs he, cuff]
  congr 1
  ring

theorem span_sat (t) : 1.6 ≤ 2 - s.a - s.ratio t := by
  linarith [s.a_small, s.ratio_small t]

theorem span_back (hp : p ∈ spanCap.field) (hb : |s.span p 0| ≤ 1) :
    |s.span p 1| < 2 ∧ |spanCap.n (s.span p)| < spanCap.ε ∧ |s.pulse (p 2)| ≤ 1.5 := by
  have hr := s.ratio_pos (p 2)
  have hl : s.ratio (p 2) < 1 := (s.ratio_small _).trans_lt (by norm_num)
  have h₁ : |s.shift (p 2)| < 1.3 := by
    rw [show s.shift (p 2) = s.span p 0 - s.ratio (p 2) * p 0 by simp [span]]
    refine (abs_sub ..).trans_lt ?_
    rw [abs_mul, abs_of_pos hr]
    linarith [mul_le_of_le_one_right hr.le hp.1, s.ratio_small (p 2)]
  have he : spanCap.n (s.span p) = s.ratio (p 2) * spanCap.n p := by
    rw [spanCap_n, spanCap_n, span, vec_z, vec_x, shift, sat_small (s.span_sat _) h₁]
    ring
  have hn : |spanCap.n (s.span p)| < spanCap.ε := by
    rw [he, abs_mul, abs_of_pos hr]
    exact (mul_le_mul_of_nonneg_left hp.2.2 hr.le).trans_lt
      (mul_lt_of_lt_one_left spanCap.pos hl)
  refine ⟨?_, hn, ?_⟩
  · rw [span, vec_y, abs_mul, abs_of_pos hr]
    exact (mul_le_mul_of_nonneg_left hp.2.1 hr.le).trans_lt
      (mul_lt_of_lt_one_left (by norm_num) hl)
  · change |s.span p 2| ≤ _
    rw [spanCap_n] at hn
    obtain ⟨h₂, h₃⟩ := abs_lt.mp (show |_ - _| < (0.0005 : ℝ) from hn)
    rw [abs_le]
    constructor <;> linarith [(abs_le.mp hb).1, (abs_le.mp hb).2]

theorem seam_cap_far (hp : p ∈ spanCap.field) (hs : |p 0| = 1) :
    ∀ᶠ q in 𝓝 p, 0.999 < p 0 * q 2 := by
  refine ContinuousAt.eventually_lt continuousAt_const (by fun_prop) ?_
  have hn : |spanCap.n p| ≤ 0.0005 := hp.2.2
  rw [spanCap_n, abs_le] at hn
  rcases sign_cases hs with h | h <;> rw [h] <;> linarith [hn.1, hn.2]

theorem span_horizontal (p v : R3) (hv : v 2 = 0) :
    fderiv ℝ s.span p v = s.ratio (p 2) • v := by
  apply along_affine s.span_gev
  exact .of_forall fun t => by apply vec_ext <;> simp [span, hv] <;> ring

theorem span_vertical (p v : R3) :
    fderiv ℝ s.span p v 2 = s.speed (p 2) * v 2 :=
  vertical_eq s.span_gev s.pulse_gev.differentiableAt.hasDerivAt
    (fun _ => rfl) v

theorem ratio_speed (t) :
    s.ratio t * s.ratio t * s.speed t = 1 / s.b ^ 2 := by
  have hz := s.speed_pos t
  have hb := s.b_pos
  rw [← sq, ratio, inv_pow, mul_pow, Real.sq_sqrt hz.le]
  field_simp

theorem cap_works : Works s spanCap s.span where
  gev _ _ := s.span_gev
  det := .of_forall fun p => by
    rw [det_isotropic _ _ _ (s.span_vertical p) (s.span_horizontal p), ← mul_assoc, s.ratio_speed]
  inj := by
    intro p _ q _ e
    simp [span, vec] at e
    have ez := s.rises.strictMono.injective e.2.2
    rw [ez] at e
    have hr := (s.ratio_pos (q 2)).ne'
    exact vec_ext (mul_left_cancel₀ hr (add_left_cancel e.1))
      (mul_left_cancel₀ hr e.2.1) ez
  seam hp hs := (seam_cap_far hp hs).mono fun _ h => s.span_seam hs h.le
  bound {p} _ hx := by
    rw [span, vec_x, shift]
    refine (abs_add_le ..).trans_lt ?_
    rw [abs_mul, abs_of_pos (s.ratio_pos _)]
    exact (add_lt_add_of_le_of_lt (sat_bound (s.span_sat _))
      (mul_lt_of_lt_one_right (s.ratio_pos _) hx)).trans_le (by linarith)
  back hp hx := ⟨(s.span_back hp hx).1, (s.span_back hp hx).2.1⟩

end Seed

end

/-! ## The marked region -/

section
variable {s : Seed} {g : Ribbon} {F : R3 → R3} {r : ℝ} {M : Motion}
  {p : R3} {off q : R3 → ℝ} {σ : ℝ} {w : Set ℝ}

/-- Two scalar stamps of the longitude profile in physical space. -/
structure CapMarks (s : Seed) (r : ℝ) (off q : R3 → ℝ) : Prop where
  gev_off : LocallyGevrey off
  supp_off : HasCompactSupport off
  rooms : ∀ x ∈ pair room, ∀ᶠ y in 𝓝 x, off y = 0 ∧ q y = s.m
  ports : ∀ p ∈ spanCap.field, ∀ᶠ y in 𝓝 p,
    off (board r y) = r * (s.pulse (y 2) - s.m * y 2) ∧ q (board r y) = s.speed (y 2)

private theorem Small.label (h : Small g F r) (a : ℝ) (b : R3 → ℝ) (hb : LocallyGevrey b)
    (hc : ∀ p ∈ g.field, |p 0| = 1 → ∀ᶠ y in 𝓝 p, a = b y) :
    ∃ f : R3 → ℝ, LocallyGevrey f ∧ HasCompactSupport f ∧
      (∀ x ∈ pair room, ∀ᶠ y in 𝓝 x, f y = a) ∧
      ∀ p ∈ g.field, ∀ᶠ y in 𝓝 p, f (board r y) = b y := by
  obtain ⟨f, hf, hg⟩ := h.glue (fun _ _ => a) b hc
  let U := {x | GevreyAt f x}
  have hu : IsOpen U := isOpen_iff_mem_nhds.mpr fun _ hx => GevreyAt.eventually hx
  have hu' : body g r ⊆ U := by
    rintro x (⟨_, hs, hx⟩ | ⟨p, hp, rfl⟩)
    · exact gevreyAt_const.congr (hf _ _ hs hx)
    · exact (h.small hp).ratio.of_post_gev (pow_ne_zero _ h.pos.ne') ((hb _).congr (hg p hp))
  obtain ⟨c, hc, hs, hcu, -, he⟩ := exists_gev_cutoff (compact_body ..) hu hu'
  rw [eventually_nhdsSet_iff_forall] at he
  refine ⟨c * f, ?_, hs.mul_right, ?_, ?_⟩
  · intro x
    by_cases hx : x ∈ tsupport c
    · exact (hc _).mul (hcu hx)
    · refine (gevreyAt_const (c := (0 : ℝ))).congr ?_
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hx] with y hy
      simp [show c y = 0 from hy]
  · intro x hx
    obtain ⟨_, hs, hx⟩ := pair_room_subset hx
    filter_upwards [he _ (.inl ⟨_, hs, hx⟩), hf _ _ hs hx] with y hy hfy
    rw [Pi.mul_apply, hy, one_mul, hfy]
  · intro p hp
    filter_upwards [(continuous_board r).continuousAt.eventually (he _ (.inr ⟨_, hp, rfl⟩)),
      hg p hp] with y hy hgy
    rw [Pi.mul_apply, hy, one_mul]
    exact hgy

theorem Model.cap_marks (h : Model s spanCap s.span r M) :
    ∃ off q, CapMarks s r off q := by
  have he (p) (hp : p ∈ spanCap.field) (hs : |p 0| = 1) : ∀ᶠ y in 𝓝 p, 0.999 ≤ |y 2| := by
    filter_upwards [Seed.seam_cap_far hp hs] with y hy
    exact hy.le.trans ((le_abs_self _).trans (by rw [abs_mul, hs, one_mul]))
  obtain ⟨off, h₁, h₂, h₃, h₄⟩ := h.toSmall.label 0
    (fun y => r * (s.pulse (y 2) - s.m * y 2)) (by intro; fun_prop)
    (fun p hp hs => (he p hp hs).mono fun y hy => by rw [(s.fast hy).self_of_nhds]; ring)
  obtain ⟨q, -, -, k₃, k₄⟩ := h.toSmall.label s.m
    (fun y => s.speed (y 2)) (by intro; fun_prop)
    (fun p hp hs => (he p hp hs).mono fun _ hy => (s.speed_fast hy).symm)
  exact ⟨_, _, h₁, h₂, fun x hx => (h₃ x hx).and (k₃ x hx),
    fun p hp => (h₄ p hp).and (k₄ p hp)⟩

/-- The slow core; returns with pulse equal to input longitude. -/
def sleepy (r : ℝ) :=
  board r '' (spanCap.field ∩ {p | |p 2| ≤ 0.990})

namespace CapMarks

variable (m : CapMarks s r off q) (h : Model s spanCap s.span r M) {A : ℝ} {x : R3}
include m

theorem stamp (h : Model s spanCap s.span r M) (hp : volumeCoordinates p ∈ lit spanCap r univ) :
    Stamp s M off q p := by
  refine (h.stamps m.rooms ?_ hp).self_of_nhds
  intro y hy _
  filter_upwards [m.ports y hy] with z hz
  rw [hz.1, hz.2]
  exact ⟨by rw [Seed.span, vec_z]; ring, s.span_vertical z, s.span_horizontal z⟩

theorem tracks : Tracks s spanCap s.span r q (fun _ => 1) where
  continuous := continuousOn_const
  det := by simp
  one := by
    rintro x (hx | ⟨p, ⟨hp, _⟩, rfl⟩)
    · rw [(m.rooms _ hx).self_of_nhds.2]; exact s.m_one
    · rw [(m.ports _ hp).self_of_nhds.2]; exact s.speed_one _
  room_eq _ hx := (m.rooms _ hx).self_of_nhds.2
  back p hp _ := by
    rw [(m.ports _ hp).self_of_nhds.2]
    have hl : s.ratio (p 2) ≤ s.speed (p 2) :=
      (s.ratio_small _).trans ((by norm_num : (1 : ℝ) / 100 ≤ 1).trans (s.speed_one _))
    refine ⟨_, ⟨le_rfl, hl⟩, _, ⟨le_rfl, hl⟩, _, ⟨hl, le_rfl⟩, s.ratio_speed _, ?_, ?_⟩ <;>
      exact s.span_horizontal _ _ (by simp)

theorem bound (hs : s.BoundedSpeed A) (hA : 1 ≤ A) (x) (hx : x ∈ lit spanCap r univ) :
    q x ≤ A * s.m := by
  rcases hx with hx | ⟨p, ⟨hp, _⟩, rfl⟩
  · rw [(m.rooms _ hx).self_of_nhds.2]
    exact le_mul_of_one_le_left s.m_pos.le hA
  · rw [(m.ports _ hp).self_of_nhds.2]; exact (hs _ (field_z hp)).1

include h

theorem return_bound (hs : s.BoundedSpeed A) (hx : x ∈ lit spanCap r univ)
    (hr : Flux.next M s.L x ∉ pair room) : q x ≤ A := by
  rcases hx with hx | ⟨p, ⟨hp, _⟩, rfl⟩
  · exact (hr (interior_subset (h.roomNext hx))).elim
  rw [h.gap_eq hp] at hr
  have hx : |s.span p 0| ≤ 1 := by
    by_contra! he
    exact hr (h.lands hp he.le)
  rw [(m.ports _ hp).self_of_nhds.2]
  exact (hs _ (field_z hp)).2 (s.span_back hp hx).2.2

theorem sleepy_step (hx : x ∈ sleepy r) :
    Flux.next M s.L x ∈ sleepy r ∧ q x = 1 := by
  obtain ⟨p, ⟨hp, hz⟩, rfl⟩ := hx
  change |p 2| ≤ 0.990 at hz
  rw [h.gap_eq hp, (m.ports _ hp).self_of_nhds.2, Seed.speed, (s.slow hz).deriv_eq, deriv_id]
  have he : s.pulse (p 2) = p 2 := (s.slow hz).self_of_nhds
  have hb : |s.span p 0| ≤ 1 := by
    have hr := s.ratio_pos (p 2)
    have hl : 0 ≤ 1 - s.ratio (p 2) := by linarith [s.ratio_small (p 2)]
    have h₁ : |(1 - s.ratio (p 2)) * p 2| ≤ 1 - s.ratio (p 2) := by
      rw [abs_mul, abs_of_nonneg hl]
      exact mul_le_of_le_one_right hl (hz.trans (by norm_num))
    rw [Seed.span, vec_x, Seed.shift, he, ← one_sub_mul,
      sat_middle (h₁.trans (by linarith))]
    refine (abs_add_le ..).trans ?_
    rw [abs_mul (s.ratio _), abs_of_pos hr]
    linarith [mul_le_of_le_one_right hr.le hp.1]
  obtain ⟨h₁, h₂⟩ := h.works.back hp hb
  exact ⟨⟨_, ⟨⟨hb, h₁.le, h₂.le⟩, show |s.pulse (p 2)| ≤ _ by rwa [he]⟩, rfl⟩, rfl⟩

end CapMarks

end

/-! ## The cylinder -/

/-- Launch the cylinder slantwise through the gap, short cross section.
Here in rescaled coordinates. -/
def feed (r η : ℝ) (p : R3) :=
  vec (1.124 * p 2 + η * p 0) (η / r * p 1) (1.124 * p 2)

@[fun_prop] theorem continuous_feed (r η) : Continuous (feed r η) := by
  unfold feed; fun_prop

theorem source_ok (W) : IsCompact (Cap.source W) ∧ Convex ℝ (Cap.source W) := by
  have e : Cap.source W = {p | |p 0| ≤ W ∧ |p 1| ≤ W ∧ p 2 ∈ Icc (-2) 2} := by
    ext p
    simp [Cap.source, ctube, and_assoc, abs_le]
  rw [e]
  exact closed_box ..

structure FitFeed (r η W : ℝ) : Prop where
  pos : 0 < r
  tiny : r < 0.1
  ηpos : 0 < η
  ηle : η ≤ 1
  fits : ∀ p ∈ Cap.source W, |feed r η p 1| < 2 ∧ |spanCap.n (feed r η p)| < spanCap.ε

variable {r η W : ℝ} {p : R3}

theorem fitFeed (hr : 0 < r) (ht : r < 0.1) (W : ℝ) : ∃ η, FitFeed r η W := by
  refine Eventually.exists (f := 𝓝[>] (0 : ℝ)) ?_
  have h : ∀ᶠ η in 𝓝 0, ∀ p ∈ Cap.source W,
      |feed r η p 1| < 2 ∧ |spanCap.n (feed r η p)| < spanCap.ε := by
    refine (source_ok W).1.eventually_forall_of_forall_eventually fun p hp => ?_
    apply Eventually.and <;>
      apply ContinuousAt.eventually_lt (by unfold feed; fun_prop) continuousAt_const
    · simp [feed]
    · simpa [spanCap_n, feed] using spanCap.pos
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds h, Ioc_mem_nhdsGT one_pos]
    with η he hη using ⟨hr, ht, hη.1, hη.2, he⟩

namespace FitFeed
variable (f : FitFeed r η W) (hp : p ∈ Cap.source W)
include f hp

omit f hp in
theorem z (r η : ℝ) (p : R3) : |feed r η p 2| = 1.124 * |p 2| := by
  rw [feed, vec_z, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1.124)]

theorem x_error : abs (|feed r η p 2| - |feed r η p 0|) < 0.0005 :=
  (abs_abs_sub_abs_le_abs_sub ..).trans_lt (by rw [← spanCap_n]; exact (f.fits p hp).2)

theorem x : |feed r η p 0| < 3 := by
  linarith [abs_lt.mp (f.x_error hp), z r η p, show |p 2| ≤ 2 from hp.2]

theorem small : smallAt r (feed r η p) := by
  have h {x : ℝ} (hx : |x| < 3) : |r * x| < 0.3 := by
    rw [abs_mul, abs_of_pos f.pos]
    linarith [mul_lt_mul_of_pos_left hx f.pos, f.tiny]
  constructor <;> apply h
  · exact (f.fits _ hp).1.trans (by norm_num)
  · rw [z]
    linarith [show |p 2| ≤ 2 from hp.2]

theorem fast (hz : 0.895 ≤ |p 2|) : board r (feed r η p) ∈ pair room := by
  exact (f.small hp).lands
    (by linarith [abs_lt.mp (f.x_error hp), z r η p]) (f.x hp).le

theorem interior_lit : board r (feed r η p) ∈ interior (lit spanCap r univ) :=
  board_interior f.pos.ne' (f.small hp) (f.x hp)
    (fun _ => ⟨(f.fits _ hp).1, (f.fits _ hp).2, by simp⟩)

theorem slow (hz : |p 2| ≤ 0.88) : board r (feed r η p) ∈ sleepy r := by
  have h : |feed r η p 2| ≤ 0.990 := by rw [z]; linarith
  exact mem_image_of_mem _ ⟨⟨by linarith [abs_lt.mp (f.x_error hp)],
    (f.fits _ hp).1.le, (f.fits _ hp).2.le⟩, h⟩

end FitFeed

theorem ratio_feed (r η : ℝ) (p : R3) :
    Ratio (feed r η) p (η * (η / r) * 1.124) := by
  have hg (p) : GevreyAt (feed r η) p := by unfold feed; fun_prop
  refine ⟨hg _, .of_forall fun q => ?_⟩
  have h (v) := along_affine (hg q) (v := v) (w := feed r η v)
    (.of_forall fun t => by apply vec_ext <;> simp [feed] <;> ring)
  rw [Ambient.detD, det_cols, h, h, h]
  simp [vol, feed, ax]; ring

def Insert (s r η W : ℝ) :=
  ∀ O : R3 ≃ₗᵢ[ℝ] R3, O.toLinearEquiv.toLinearMap.det = 1 →
    ∃ T : Motion, T.IsMove ∧ T.IsGevrey ∧ (∃ S, IsCompact S ∧ T.SupportedIn S) ∧
      ∀ᶠ p in 𝓝ˢ (Cap.source W), T 1 (O p) = s • board r (feed r η p)

theorem FitFeed.insert (f : FitFeed r η W) : ∃ s > 0, Insert s r η W := by
  let D := r ^ 2 * (η * (η / r) * 1.124)
  have hη := f.ηpos
  have hr := f.pos
  have hD : 0 < D := by unfold D; positivity
  let s := D⁻¹ ^ (((3 : ℕ) : ℝ)⁻¹)
  have hs : 0 < s := by unfold s; positivity
  have he : s ^ 3 * D = 1 := by
    rw [show s ^ 3 = D⁻¹ from Real.rpow_inv_natCast_pow (by positivity) (by decide),
      inv_mul_cancel₀ hD.ne']
  refine ⟨s, hs, fun O ho => ?_⟩
  let K := O '' Cap.source W
  have hK : IsCompact K := (source_ok W).1.image O.continuous
  have hc : Convex ℝ K := (source_ok W).2.linear_image O.toLinearEquiv.toLinearMap
  let g x := s • board r (feed r η (O.symm x))
  have hg x : g (O x) = s • board r (feed r η x) := by simp [g]
  have rr x (hx : x ∈ K) : Ratio g x 1 := by
    obtain ⟨p, hp, rfl⟩ := hx
    have o : Ratio O p 1 := by
      refine ⟨?_, .of_forall fun x => ?_⟩
      · change GevreyAt (O.toContinuousLinearEquiv : R3 →L[ℝ] R3) p
        fun_prop
      · rw [Ambient.detD, O.hasFDerivAt.fderiv]
        exact ho
    apply o.of_post one_ne_zero
    rw [one_mul, ← he]
    exact (((ratio_feed r η p).post (f.small hp).ratio).post (ratio_scale s _)).congr
      (.of_forall hg)
  have hi : InjOn g K := by
    rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ e
    rw [hg, hg] at e
    have hd := smallAt.inj hr.ne' (f.small hp) (f.small hq) (smul_right_injective _ hs.ne' e)
    simp [feed, vec, show (1.124 : ℝ) ≠ 0 by norm_num, div_ne_zero hη.ne' hr.ne'] at hd
    obtain ⟨hx, hy, hz⟩ := hd
    rw [hz] at hx
    exact congrArg O (vec_ext (mul_left_cancel₀ hη.ne' (add_left_cancel hx)) hy hz)
  obtain ⟨T, hm, ht, ⟨_, hS, _, hs⟩, he⟩ :=
    Ambient.extend_convex hK hc isOpen_univ isPreconnected_univ (subset_univ _)
      (fun x hx => (rr x hx).gev) hi (mapsTo_univ ..)
      (eventually_nhdsSet_iff_forall.mpr fun x hx => (rr x hx).near)
  refine ⟨T, hm, ht, ⟨_, hS, hs⟩, eventually_nhdsSet_iff_forall.mpr fun p hp => ?_⟩
  filter_upwards [O.continuous.continuousAt.eventually
    (eventually_nhdsSet_iff_forall.mp he _ ⟨_, hp, rfl⟩)] with x hx using hx.trans (hg x)

variable {s : Seed} {M : Motion}

/-- Package cap data, including a gate locating trusted points.
Warp estimates through every number of steps. -/
theorem Model.cap (h : Model s spanCap s.span r M)
    {A : ℝ} (hA : 1 ≤ A) (hs : s.BoundedSpeed A) (W : ℝ) :
    ∃ c : Cap, c.Law W s.b s.L (max s.charge (A ^ 2)) s.d := by
  let S := lit spanCap r univ
  obtain ⟨off, q, m⟩ := h.cap_marks
  obtain ⟨η, f⟩ := fitFeed h.pos h.tiny W
  obtain ⟨z, hz, hz'⟩ := f.insert
  let F := board r ∘ feed r η
  have e : IsCompact (Flux.next M s.L '' S ∪ F '' Cap.source W) := by
    refine IsCompact.union ?_ ((source_ok W).1.image (by unfold F; fun_prop))
    exact (compact_lit _ _ isClosed_univ).image_of_continuousOn (fun x hx =>
      (h.toFits.ratio h.works h.toSmall (lit_body hx)).gev.continuousAt.continuousWithinAt)
  obtain ⟨gate, gg, sg, sub, range, ge⟩ := exists_gev_cutoff e
    (isOpen_interior (s := S)) (union_subset
      (h.mapsLit h.works h.toSmall returns_univ).image_subset
      (image_subset_iff.mpr fun _ hx => f.interior_lit hx))
  have lit_mem {x} (hx : 0 < gate x) : x ∈ S :=
    interior_subset (sub (subset_tsupport _ hx.ne'))
  let K := max s.charge (A ^ 2)
  have hk : A ≤ K := (le_self_pow₀ hA (by decide : 2 ≠ 0)).trans (le_max_right ..)
  obtain ⟨C, hC, warp⟩ := h.sharp m.tracks hA (m.bound hs hA) (le_max_left ..) (le_max_right ..)
  let c : Cap := ⟨M, gate, off, q, pair room, sleepy r, η, r * 1.124, z, C⟩
  have efeed (p) : volumeCoordinates (c.feed p) = F p := by
    unfold F Function.comp board
    congr 1
    have hr := h.pos
    apply vec_ext <;> simp [Cap.feed, c, mount, feed]
    · ring
    · field_simp
    · ring
  obtain ⟨_, hc, _, hsupp⟩ := h.bodyMove.supp
  refine ⟨c, {
    move := h.bodyMove.move
    gev := h.bodyMove.gev
    supp := ⟨_, hc, hsupp⟩
    gev_gate := gg
    gev_off := m.gev_off
    supp_gate := sg
    supp_off := m.supp_off
    gate_mem := range
    bound := ?_
    next := fun hx => ge.self_of_nhdsSet _ (.inl ⟨_, lit_mem hx, rfl⟩)
    lift_eq := fun hp => (m.stamp h (lit_mem hp)).placed
    longitude := fun hp => (m.stamp h (lit_mem hp)).vertical
    transverse := fun hp => (m.stamp h (lit_mem hp)).horizontal
    q_mem := fun hx => ⟨m.tracks.one _ (lit_mem hx), (m.bound hs hA _ (lit_mem hx)).trans
      (mul_le_mul_of_nonneg_right hk s.m_pos.le)⟩
    q_le := fun hx hr => (m.return_bound h hs (lit_mem hx) hr).trans hk
    fast := fun _ hx => ⟨interior_subset (h.roomNext hx), (m.rooms _ hx).mono fun _ hy => hy.2⟩
    slow := fun _ hx => m.sleepy_step h hx
    η_mem := ⟨f.ηpos, f.ηle⟩
    β_mem := show r * 1.124 ∈ Ioc 0 1 from
      ⟨mul_pos h.pos (by norm_num), by linarith [h.tiny]⟩
    scale_pos := hz
    feed_gate := fun hp => ge.self_of_nhdsSet _ (.inr ⟨_, hp, (efeed _).symm⟩)
    feed_fast := fun hp ht => by rw [efeed]; exact f.fast hp ht
    feed_slow := fun hp ht => by rw [efeed]; exact f.slow hp ht
    insertion := ?_
    one_le_C := hC
    warp := ?_ }⟩
  · intro p hp
    obtain ⟨⟨hx₁, hx₂⟩, hy⟩ := h.box (lit_mem hp)
    exact ⟨abs_le.mpr ⟨by linarith, by linarith⟩, hy.trans (by norm_num)⟩
  · intro O ho
    obtain ⟨T, h₁, h₂, h₃, h₄⟩ := hz' O ho
    exact ⟨T, h₁, h₂, h₃, h₄.mono fun p he => by rw [efeed]; exact he⟩
  · intro j x
    obtain ⟨l, v, h₁, h₂, h₃, h₄, h₅⟩ := warp j x
    exact ⟨l, v, h₁, h₂, h₃, fun hx => h₄ (lit_mem hx), h₅⟩

theorem _root_.OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.VortexWinding.exists_caps :
    ∀ᶠ b in atTop, ∀ L : ℝ, 10 ≤ L → L ^ 3 = b ^ 2 →
    ∃ K ≥ 1, ∀ d : ℕ, Odd d → 3 ≤ d → ∀ W ≥ 1, ∃ c : Cap, c.Law W b L K d := by
  obtain ⟨A, hA, h⟩ := Seed.boundedSpeed
  obtain ⟨B, _, hB⟩ := exists_single_vol
  filter_upwards [hB] with b hb L hL hs
  refine ⟨max (Flux.tariff (Flux.diskCost b B)) (A ^ 2),
    (one_le_pow₀ hA).trans (le_max_right ..), ?_⟩
  intro d hd hge W _
  obtain ⟨c, f, hf⟩ := hb d d hd hd
  let s : Seed := ⟨b, B, L, d, c, f, hf, hge, hL, hs⟩
  obtain ⟨_, _, hm⟩ := s.cap_works.model.exists
  exact hm.cap hA (h s) W

end VorticityPreparation.VortexWinding.Bell

end

end OAI.MathematicalPhysics.NavierStokes
