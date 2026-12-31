module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.Core.Freeze
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.JPrice
import Mathlib.MeasureTheory.Function.Floor

/-!
# Modulation split and point decomposition in the core

Here we give a criterion for decomposing clips into shards (`Issued`),
handling in particular the contributions away from the wave cone.
We will use this to cover raw inputs from the cylinder.

Compare ADS: long/short split.
We use a different threshold (adapted per band) and localization
strategy: pieces with approximate support (tags), rather than
restricting the long parts again in boxes. A short part can be
localized using a smoothing weight tailored to the cone
(`Modulation.light`). More precisely, we divide by the weight, obtaining
a film with L² control; cut into boxes (square summable); then
apply the smoothing weight back to each piece (retaining
localization and with bounded fare; no box commutator needed).

* Two Fourier filters (on the model torus); preservation of support
  conditions.
* Energy calculus (including full modulation, `meter`).
* `bass`: low modulation part. `Located.bass_pin`: a criterion
  to get a pin after filtering.
* `Issued.add`.
* Decomposition in boxes, tagged with points.
* `issued_outer` (away from the cone).
* `issued_ell`, `issued_of_bass`: criteria we will use for the
  elliptic and wave components respectively.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.Core

set_option autoImplicit false

@[expose] public section

noncomputable section
open scoped Extensions.Matrix Ultra.Grow

open Micro Ultra RM Action MeasureTheory
open scoped Real Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

sb_fix_matrix

/-! ## Splitting a clip in modulation

We define two weights depending on a modulation threshold `D`.
* `low`: cutoff for wave components to modulation within twice this threshold.
  At slightly higher resolution than the `pitch`, this lets us
  build pins with line tags.
* `light`: a smoothing weight, pricing in `fare` what the input
  costs in unweighted square sum; in the high modulation region
  it also satisfies the reverse bound, so there we can invert it.
  This weight is also one on elliptic components.
-/

open scoped ContDiff

/-- Standard cutoff, one on the unit interval. -/
def bell (t : ℝ) : ℝ := Real.smoothTransition (3 - 2 * t ^ 2)

theorem bell_nonneg (t) : 0 ≤ bell t := Real.smoothTransition.nonneg _

theorem bell_le (t) : bell t ≤ 1 := Real.smoothTransition.le_one _

theorem bell_one {t} (h : |t| ≤ 1) : bell t = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith [(sq_le_one_iff_abs_le_one _).mpr h])

theorem bell_zero {t} (h : 4/3 ≤ |t|) : bell t = 0 :=
  Real.smoothTransition.zero_of_nonpos (by
    linarith [pow_le_pow_left₀ (by norm_num) h 2, sq_abs t])

theorem bell_smooth : ContDiff ℝ ∞ bell := Real.smoothTransition.contDiff.comp (by fun_prop)

namespace Modulation

def low (D : ℝ) (n : Note) : ℝ :=
  match waveSign n.2 with
  | none => 0
  | some s => bell (defect s (freq n.1) / D)

def light (D : ℝ) (n : Note) : ℝ :=
  match waveSign n.2 with
  | none => 1
  | some s => (√√(D ^ 2 + defect s (freq n.1) ^ 2))⁻¹

/-- Outside low modulation (up to overlap). -/
def Far (D : ℝ) (n : Note) : Prop :=
  ∀ s, waveSign n.2 = some s → D ≤ |defect s (freq n.1)|

variable {D R p : ℝ} {n : Note}

theorem low_mem (D n) : low D n ∈ Set.Icc 0 1 := by
  unfold low; split
  · exact ⟨le_rfl, zero_le_one⟩
  · exact ⟨bell_nonneg _, bell_le _⟩

theorem low_ne (hD : 0 < D) (h : low D n ≠ 0) :
    ∃ s, waveSign n.2 = some s ∧ |defect s (freq n.1)| ≤ 2 * D := by
  unfold low at h; split at h
  · exact False.elim (h rfl)
  · refine ⟨_, by assumption, ?_⟩
    by_contra! hh
    apply h
    apply bell_zero
    rw [abs_div, abs_of_pos hD, le_div_iff₀ hD]; linarith

theorem far_of_ne (h : low D n ≠ 1) : Far D n := by
  intro s e
  by_contra! hh
  apply h
  rw [low, e]
  have hp : 0 < D := (abs_nonneg _).trans_lt hh
  exact bell_one (by rw [abs_div, abs_of_pos hp, div_le_one hp]; exact hh.le)

theorem light_pos (hD : 0 < D) (n) : 0 < light D n := by
  unfold light; split <;> positivity

theorem light_upper (hR : 0 < R) (hD : R⁻¹ ≤ D) (n) :
    √(massWeight R n) * light D n ≤ 2 := by
  have hd := (inv_pos.mpr hR).trans_le hD
  cases he : waveSign n.2 <;> simp only [light, massWeight, he]
  · norm_num
  · rename_i s
    set x := defect s (freq n.1)
    rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    have h1 : D ≤ √(D ^ 2 + x ^ 2) := Real.le_sqrt_of_sq_le (by simp [sq_nonneg])
    have h2 : |x| ≤ √(D ^ 2 + x ^ 2) := Real.le_sqrt_of_sq_le (by simp [sq_nonneg])
    linarith

theorem light_lower (hR : 0 < R) (hD : 0 < D) (hn : Far D n) :
    (light D n)⁻¹ ≤ 2 * √(massWeight R n) := by
  cases he : waveSign n.2 <;> simp only [light, massWeight, he]
  · norm_num
  · rename_i s
    have hh := hn s he
    rw [inv_inv, Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    set x := defect s (freq n.1)
    apply le_trans (b := 2 * |x|) _ (by linarith [abs_nonneg x, inv_pos.mpr hR])
    rw [Real.sqrt_le_iff]
    exact ⟨by positivity, by nlinarith [sq_abs x]⟩

/-! ## Filters

We implement both weights as smooth multipliers, matching on `notes`
using an extra cutoff.
-/

/-- Cutoff in the variable rescaled by the center frequency. -/
def veil (o : Option Sense) (ξ : V 4) : ℝ :=
  bell (rad ξ ^ 2 / 256 ^ 2) *
    (if o.isSome then 1 - bell (2 * rad (space ξ) ^ 2) else 1)

theorem veil_one (hp : 0 < p) (hn : n ∈ notes p) :
    veil (waveSign n.2) (p⁻¹ • freq n.1) = 1 := by
  obtain ⟨h, hv⟩ := mem_notes.mp hn
  rw [veil, bell_one, one_mul]
  · split
    · rename_i hs
      have ht : 1 ≤ rad (space (p⁻¹ • freq n.1)) := by
        change 1 ≤ rad (p⁻¹ • space (freq n.1))
        rw [rad_smul, abs_of_pos (inv_pos.mpr hp), le_inv_mul_iff₀ hp, mul_one]
        exact hv hs
      rw [bell_zero, sub_zero]
      exact le_trans (by linarith [one_le_pow₀ ht (n := 2)]) (le_abs_self (2 * _))
    · rfl
  · rw [abs_of_nonneg (by positivity), div_le_one (by norm_num)]
    apply pow_le_pow_left₀ (rad_nonneg _)
    rw [rad_smul, abs_of_pos (inv_pos.mpr hp), inv_mul_le_iff₀ hp, mul_comm]
    exact modes_rad_bound h

theorem veil_smooth (o) : ContDiff ℝ ∞ (veil o) := by
  have hs : ContDiff ℝ ∞ (fun ξ : V 4 => space ξ) :=
    contDiff_pi.mpr fun i => contDiff_apply ℝ ℝ i.succ
  have h := bell_smooth.comp ((contDiff_sq_rad (n := 4)).div_const (256 ^ 2))
  unfold veil
  split
  · exact h.mul (contDiff_const.sub (bell_smooth.comp
      (contDiff_const.mul (contDiff_sq_rad.comp hs))))
  · exact h.mul contDiff_const

def veilSet (o : Option Sense) : Set (V 4) :=
  {ξ | rad ξ ≤ 512 ∧ (o.isSome → 1/2 ≤ rad (space ξ))}

theorem veil_zero {o ξ} (h : ξ ∉ veilSet o) : veil o ξ = 0 := by
  by_cases hx : rad ξ ≤ 512
  · have ha : o.isSome := by_contra fun hh => h ⟨hx, (hh · |>.elim)⟩
    have hb : rad (space ξ) ≤ 1/2 :=
      le_of_not_ge fun hh => h ⟨hx, fun _ => hh⟩
    have hc : |2 * rad (space ξ) ^ 2| ≤ 1 := by
      rw [abs_of_nonneg (by positivity)]
      linarith [pow_le_pow_left₀ (rad_nonneg _) hb 2]
    rw [veil, ite_eq_left ha, bell_one hc, sub_self, mul_zero]
  · rw [veil, bell_zero, zero_mul]
    rw [abs_of_nonneg (by positivity)]
    linarith [pow_le_pow_left₀ (by norm_num) (le_of_not_ge hx) 2]

theorem veilSet_compact (o) : IsCompact (veilSet o) := by
  refine (isCompact_rad_le _).inter_right ?_
  have hs : Continuous (fun ξ : V 4 => rad (space ξ)) :=
    continuous_rad.comp (continuous_pi (fun i => continuous_apply i.succ))
  by_cases ho : o.isSome
  · simp only [ho, true_implies]
    exact isClosed_le continuous_const hs
  · simp [ho]; exact isClosed_univ

inductive FilterKind | bass | treble

variable (k : FilterKind)

def weight : FilterKind → ℝ → Note → ℝ
  | .bass => low
  | .treble => light

def waveWeight : FilterKind → ℝ → ℝ → ℝ
  | .bass, _, t => bell t
  | .treble, D, t => (√√(D ^ 2 + (D * t) ^ 2))⁻¹

def gain (D : ℝ) : Option Sense → V 4 → ℝ
  | none => fun _ => match k with | .bass => 0 | .treble => 1
  | some s => fun ξ => waveWeight k D (defect s ξ)

/-- Rescaled filter, evaluated at frequency divided by modulation width.
`W` will be the ratio of center frequency to modulation width. -/
def profile (D W : ℝ) (o : Option Sense) (ξ : V 4) : ℝ :=
  veil o (W⁻¹ • ξ) * gain k D o ξ

theorem profile_weight (hp : 0 < p) (hD : 0 < D) (hn : n ∈ notes p) :
    profile k D (p / D) (waveSign n.2) (D⁻¹ • freq n.1) = weight k D n := by
  rw [profile, smul_smul, show (p / D)⁻¹ * D⁻¹ = p⁻¹ by field_simp, veil_one hp hn, one_mul]
  have ed (s : Sense) : defect s (D⁻¹ • freq n.1) = defect s (freq n.1) / D := by
    simp only [defect, Pi.smul_apply, smul_eq_mul]
    rw [show space (D⁻¹ • freq n.1) = D⁻¹ • space (freq n.1) from rfl,
      rad_smul, abs_of_pos (inv_pos.mpr hD)]
    ring
  cases e : waveSign n.2 <;> cases k <;>
    simp [gain, weight, low, light, e, waveWeight, ed, mul_div_cancel₀ _ hD.ne']

/-! ## Jets at the modulation scale -/

section
open scoped Ultra.JPrice

open Filter Topology

theorem waveWeight_jet (b : Budget) {D : Hy ℝ} (hD : Ev (1 ≤ D)) (x : Hy ℝ) :
    AllJetAt b 1 (waveWeight k D) x := by
  cases k
  · by_cases hx : Ev (|x| ≤ 4/3)
    · exact .of_compact (isCompact_Icc (a := -(4/3)) (b := 4/3))
        (fun _ _ => bell_smooth.contDiffAt) (hx.mono fun t => abs_le.mp t)
    · refine AllJetAt.zero.congr ?_
      filter_upwards [ev_not.mpr hx] with _ hh
      filter_upwards [continuous_abs.continuousAt.eventually (lt_mem_nhds (lt_of_not_ge hh))]
        with y hy using bell_zero (le_of_lt hy)
  · change AllJetAt b 1 (fun t => (√√(D ^ 2 + (D * t) ^ 2))⁻¹) x
    ajprice [hD]

theorem delta_id {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (b : Budget) (x : Hy E) : AllJetAt b 1 (fun y => y - x) x := by
  have h : AllJetAt b 1 (fun y => y) (-x + x) :=
    .id (by simp only [neg_add_cancel, norm_zero]; ugrow [])
  simpa only [sub_eq_add_neg, add_comm] using
    (AllJetAt.comp_add_left (x := x) (-x) h)

theorem delta_defect (s : Sense) (b : Budget) (x : Hy (V 4))
    (hx : 1 + ‖x‖ ≲[b] rad (sp x)) (hp : Ev (0 < rad (sp x))) :
    AllJetAt b 1 (fun y => defect s y - defect s x) x := by
  have hl : Ev (‖sp x‖ ≤ rad (sp x)) := .of_forall (norm_le_rad _)
  have hd : AllJetAt b 1
      (fun y => (y - x) 0 + s.val / 2 *
        ((sp (y - x) ⬝ᵥ (sp y + sp x)) / (rad (sp y) + rad (sp x)))) x := by
    ajprice [hx, hp, hl, delta_id b x]
  refine hd.congr ?_
  filter_upwards [hp] with _ hp
  filter_upwards with y
  have he : (sp (y - x) ⬝ᵥ (sp y + sp x)) / (rad (sp y) + rad (sp x)) =
      rad (sp y) - rad (sp x) := by
    rw [div_eq_iff (add_pos_of_nonneg_of_pos (rad_nonneg _) hp).ne',
      show sp (y - x) = sp y - sp x from rfl,
      sub_dotProduct, dotProduct_add, dotProduct_add,
      dotProduct_comm (sp y) (sp x), ← rad_sq, ← rad_sq]
    ring
  rw [he, Pi.sub_apply]
  change (y 0 + s.val * rad (sp y) / 2) - (x 0 + s.val * rad (sp x) / 2) = _
  ring

variable {D W : Hy ℝ}

theorem profile_fleet (b : Budget) (hD : Ev (1 ≤ D)) (hW : Ev (1 ≤ W)) (o) (l : ℕ) :
    Fleet b (W ^ l) l (profile k D W o) := by
  intro x
  by_cases hx : Ev (W⁻¹ • x ∈ veilSet o)
  · have h : 1 + ‖x‖ ≲[b] W := by
      have hh : Ev (|W⁻¹| * ‖x‖ ≤ 512) := hx.mono fun h => by
        simpa [norm_smul] using (norm_le_rad _).trans h.1
      ugrow [hh, hW]
    have hg : AllJetAt b 1 (gain k D o) x := by
      cases o
      · cases k
        · exact .zero
        · exact .const (by ugrow [])
      · rename_i s
        have hh : Ev (1 / 2 ≤ |W⁻¹| * rad (sp x)) :=
          hx.mono fun h => (h.2 rfl).trans_eq (rad_smul ..)
        exact (waveWeight_jet k b hD (defect s x)).comp_centered
          (delta_defect s b x (by ugrow [h, hW, hh]) (by ugrow [hW, hh]))
    have hv : AllJetAt b 1 (veil o) (W⁻¹ • x) :=
      .of_compact (veilSet_compact _) (fun _ _ => (veil_smooth o).contDiffAt) hx
    unfold profile
    ajprice [hg, hv, h, hW]
  · refine JetAt.zero.congr ?_
    filter_upwards [ev_not.mpr hx] with _ h
    have ct : Continuous (fun y : V 4 => W⁻¹ • y) := by fun_prop
    filter_upwards [ct.continuousAt.eventually ((veilSet_compact o).isClosed
      |>.isOpen_compl.mem_nhds h)] with y hy
    rw [profile, veil_zero hy, zero_mul]

end

/-! ## Multipliers -/

def panel (D W : ℝ) (ξ : V 4) : Matrix LeafIx LeafIx ℂ :=
  Matrix.diagonal fun i => profile k D W (waveSign i) ξ

def switch (p D : ℝ) : Dial 4 LeafIx LeafIx :=
  ⟨freqBall 4 (512 * p), fun j => panel k D (p / D) (D⁻¹ • freq j)⟩

theorem panel_fleet {D W : Hy ℝ} (b : Budget) (hD : Ev (1 ≤ D)) (hW : Ev (1 ≤ W)) (l : ℕ) :
    Fleet b (W ^ l) l (panel k D W) := by
  intro x
  refine JetAt.pi (W := fun _ : LeafIx => LeafIx → ℂ) fun i => JetAt.pi fun j => ?_
  simp only [panel, Matrix.diagonal_apply]
  split
  · exact (profile_fleet k b hD hW _ l x).map Complex.ofRealCLM
  · exact .zero

theorem switch_finite (hp : 0 < p) (hD : 0 < D) : (switch k p D).Finite := by
  intro j hj
  change j ∉ freqBall .. at hj
  have he (o) : p⁻¹ • freq j ∉ veilSet o := by
    intro h
    apply hj
    rw [mem_freqBall, mul_comm, ← inv_mul_le_iff₀ hp, ← abs_of_pos (inv_pos.mpr hp),
      ← Real.norm_eq_abs, ← norm_smul]
    exact (norm_le_rad _).trans h.1
  simp only [switch, panel, profile, smul_smul,
    show (p / D)⁻¹ * D⁻¹ = p⁻¹ by field_simp, veil_zero (he _), zero_mul,
    Complex.ofReal_zero, Matrix.diagonal_zero]

/-- Apply a weight pointwise to a clip. -/
def shade (a : Note → ℝ) : Clip →ₗ[ℂ] Clip where
  toFun x n := a n • x n
  map_add' _ _ := funext fun _ => smul_add ..
  map_smul' c _ := funext fun _ => smul_comm _ c _

theorem shade_apply (a x n) : shade a x n = a n • x n := rfl

end Modulation

theorem tape_on {p n} (h : n ∈ notes p) (f : Film) :
    tape p f n = listenCf f n.1 n.2 := by
  rw [tape, ite_eq_left h]
  rfl

theorem tape_off {p n} (h : n ∉ notes p) (f : Film) : tape p f n = 0 := by
  rw [tape, ite_eq_right h]

theorem tape_lin (p) : Lin (tape p) := by
  apply Lin.lam
  intro n
  unfold tape
  split
  · exact (Lin.lift analyze (Lin.lam fun _ => (Lin.id.eval _).eval _)).eval _
  · exact Lin.zero

namespace Modulation

theorem tape_switch (k) {p D} (hp : 0 < p) (hD : 0 < D) (f : Film) :
    tape p ((switch k p D).play f) = shade (weight k D) (tape p f) := by
  funext n
  rw [shade_apply]
  by_cases hn : n ∈ notes p
  · rw [tape_on hn, tape_on hn, Dial.play_cf _ (switch_finite k hp hD)]
    simp only [switch, panel, Matrix.mulVec_diagonal, profile_weight k hp hD hn]
    rfl
  · rw [tape_off hn, tape_off hn, smul_zero]

end Modulation

/-! ## Preservation of location -/

open Modulation

section

variable [Request] [Design]

/-- Threshold for the modulation split. -/
def threshold [Moment] (p : ℝ) : ℝ := p * pitch ^ 2

variable [Scene] {C : Hy Cell} {p : Hy ℝ}

theorem High.split_scale (hp : High C p) (hc : BasicScale C) :
    Ev (1 ≤ threshold p ∧ threshold p ≤ p ∧ C.R⁻¹ ≤ threshold p ∧
      2 * threshold p ≤ p * pitch) ∧
    (p / threshold p ≺[faint] threshold p * C.R * pitch) := by
  unfold threshold
  ugrow [hc.fast, hp.fast, pitch_scale, hp.pitch_sep, hc.radius_small]

theorem switch_pulse [SnapFleetTorus] (hc : BasicScale C) (hp : High C p)
    (k) (X Y : Hy (V 4)) :
    Audible (Touch C X Y) ((switch k p (threshold p)).pulse (X - Y)) := by
  let D : Hy ℝ := threshold p
  let W : Hy ℝ := p / D
  have hs := hp.split_scale hc
  have hd : Ev (1 ≤ D) := by ugrow [hs]
  have hw : Ev (1 ≤ W) := hs.1.mono fun h => (one_le_div (by linarith [h.1])).mpr h.2.1
  let M : Hy (Dial 4 LeafIx LeafIx) := switch k p D
  let t : Hy ℝ := ‖intoCube (X - Y)‖
  let B : Hy ℝ := W ^ 16 * D ^ 4
  have hb : B ≲[coarse] 1 := by
    unfold B W D
    ugrow [hs, hc.fast, hp.fast, faint_coarse]
  have fin : Ev M.Finite := (hp.pos.and hd).mono fun h => switch_finite k h.1 (one_pos.trans_le h.2)
  have decay (l : ℕ) : ‖M.pulse (X - Y)‖ ≲[faint] B / ((1 + D * t) / W) ^ l := by
    have h := Dial.decay fin (.of_forall fun _ => rfl)
      (panel_fleet k faint hd hw (l+16)) le_rfl hd (X - Y)
    simp only [div_pow, div_div_eq_mul_div]
    simp only [pow_add] at h
    unfold B t
    ugrow [h]
  constructor
  · ugrow [decay 0, hb, faint_coarse]
  · intro h
    apply power_decay _ hb decay
    unfold Touch at h
    unfold t W D
    ugrow [hs, h]

variable {f : Hy Film}

theorem Usable.integrable (hf : Usable f) : Ev (Integrable f tvol) :=
  (room_tvol 4).integrable (hf.meas.mono fun h => h.aestronglyMeasurable) hf.poly

/-- Witness for the location part of a pin. -/
structure Located (C : Hy Cell) (p : Hy ℝ) (a : Hy Tag) (x : Hy Clip) : Prop where
  sound : Ev a.sound
  witness : ∃ f : Hy Film, Ev (TPer f ∧ Measurable f ∧ tape p f = x) ∧
    ∀ X : Hy (V 4), Audible (Follows a (C.offset X)) (f X)

variable {a : Hy Tag} {x : Hy Clip}

theorem Located.pin (h : Located C p a x) (hf : fare C.R p x ≲[faint] 1)
    (hcap : Line a → Cap p x a.v) : Pin C p a x := by
  obtain ⟨f, hf', hs⟩ := h.witness
  exact ⟨h.sound, hf, ⟨f, ⟨hf'.mono (·.1), hf'.mono (·.2.1), fun X => (hs X).poly⟩,
    hf'.mono (·.2.2), fun X hX => by_contra fun hn => hX ((hs X).quiet hn)⟩, hcap⟩

theorem Located.shade [LocalGeoAPI] [SnapFleetTorus] (h : Located C p a x)
    (hc : Arena C) (hp : High C p) (k) :
    Located C p a (shade (weight k (threshold p)) x) := by
  obtain ⟨f, hf, hs⟩ := h.witness
  have hu : Usable f := ⟨hf.mono (·.1), hf.mono (·.2.1), fun X => (hs X).poly⟩
  let M : Hy (Dial 4 LeafIx LeafIx) := switch k p (threshold p)
  refine ⟨h.sound, M.play f, ?_, ?_⟩
  · filter_upwards [hp.pos, (hp.split_scale hc.scale).1, hf] with _ hp hd hf
    refine ⟨M.per _, (M.continuous _).measurable, ?_⟩
    rw [← hf.2.2]
    exact tape_switch k hp (one_pos.trans_le hd.1) f
  · intro X
    refine (Audible.integral (room_tvol 4) ?_).congr
      (hu.integrable.mono fun hi => M.eval hi X)
    intro Y
    exact ((switch_pulse hc.scale hp k X Y).mulVec (hs Y)).mono
      fun h' => h'.2.touch h.sound hc h'.1.symm

end

/-! ## Energy -/

open Front.Tcook

theorem rss_congr {I : Type*} {s : Finset I} {f g : I → ℝ}
    (h : ∀ i ∈ s, f i = g i) : rss s f = rss s g :=
  congrArg Real.sqrt (Finset.sum_congr rfl fun i hi => by rw [h i hi])

section

variable {n : ℕ} {I : Type} [Fintype I] {f : V n → I → ℂ}

theorem rss_listen_le (hf : MemLp f 2 tvol) (s : Finset (Λ n × I)) :
    rss s (fun z => ‖listenCf f z.1 z.2‖) ≤ √(Fintype.card I) * lpNorm f 2 tvol := by
  have hs : s ⊆ (s.image Prod.fst) ×ˢ Finset.univ := fun z hz =>
    Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hz, Finset.mem_univ _⟩
  apply (rss_subset hs _).trans
  refine le_of_sq_le_sq ?_ (mul_nonneg (by positivity) lpNorm_nonneg)
  rw [rss_sq, Finset.sum_product, Finset.sum_comm, mul_pow, Real.sq_sqrt (by positivity)]
  conv_rhs =>
    rw [← nsmul_eq_mul, ← Finset.card_univ (α := I), ← Finset.sum_const]
  refine Finset.sum_le_sum fun i _ => ?_
  simp only [listenCf]
  rw [← rss_sq]
  exact pow_le_pow_left₀ (rss_nonneg ..)
    ((rss_analyze_le (hf.eval i) _).trans (lp_mono hf fun _ => norm_le_pi_norm ..)) _

theorem le_rss_listen (hf : MemLp f 2 tvol) {s : Finset (Λ n × I)}
    (hs : ∀ j i, (j, i) ∉ s → listenCf f j i = 0) :
    lpNorm f 2 tvol ≤ rss s (fun z => ‖listenCf f z.1 z.2‖) := by
  have h : s ⊆ (s.image Prod.fst) ×ˢ Finset.univ := fun z hz =>
    Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hz, Finset.mem_univ _⟩
  refine le_of_sq_le_sq ?_ (rss_nonneg ..)
  rw [rss_sq, Finset.sum_subset h (fun z _ hz => by simp [hs z.1 z.2 hz]),
    Finset.sum_product, Finset.sum_comm]
  simp only [listenCf]
  calc
    _ ≤ ∑ i, lpNorm (fun X => f X i) 2 tvol ^ 2 := by
      rw [lp_sum_sq hf.eval, lp_two_sq hf.aestronglyMeasurable]
      refine integral_mono (lp_sq_int hf)
        (integrable_finsetSum _ (fun i _ => lp_sq_int (hf.eval i))) fun X => ?_
      change ‖f X‖ ^ 2 ≤ ∑ i, ‖f X i‖ ^ 2
      rw [← rss_sq]
      apply pow_le_pow_left₀ (by positivity)
      exact (pi_norm_le_iff_of_nonneg (rss_nonneg ..)).mpr fun i =>
        le_rss (fun i => ‖f X i‖) (Finset.mem_univ i)
    _ = _ := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← rss_sq, rss_analyze_eq (hf.eval i)]
      exact fun j hj => hs j i fun hmem => hj (Finset.mem_image_of_mem _ hmem)

end

/-- Unweighted clip energy (square root). -/
def bulk (p : ℝ) (x : Clip) : ℝ :=
  rss (notes p) fun n => ‖x n‖

theorem bulk_nonneg (p x) : 0 ≤ bulk p x := rss_nonneg ..

theorem bulk_tape (p) {f : Film} (hf : MemLp f 2 tvol) :
    bulk p (tape p f) ≤ √(Fintype.card LeafIx) * lpNorm f 2 tvol := by
  apply le_trans _ (rss_listen_le hf (notes p))
  exact (rss_congr (fun n hn => by rw [tape_on hn])).le

/-- With one full modulation (and inverse-radius floor). -/
def meter (R p : ℝ) (x : Clip) : ℝ :=
  rss (notes p) fun n => massWeight R n * ‖x n‖

theorem meter_nonneg (R p x) : 0 ≤ meter R p x := rss_nonneg ..

theorem fare_interp {R} (hR : 0 ≤ R) (p x) :
    fare R p x ^ 2 ≤ bulk p x * meter R p x := by
  rw [fare_sq hR]
  apply le_trans _ (sum_mul_le_rss ..)
  exact (Finset.sum_congr rfl fun n _ => by ring).le

/-- Clip supported in the notes. -/
def CutClip (p : ℝ) (x : Clip) : Prop := ∀ n ∉ notes p, x n = 0

theorem cut_tape (p f) : CutClip p (tape p f) := fun _ h => tape_off h _

section
variable {p : ℝ} {x : Clip}

theorem CutClip.shade (hx : CutClip p x) (a) : CutClip p (shade a x) := by
  intro n hn
  rw [shade_apply, hx n hn, smul_zero]

def playback (p : ℝ) (x : Clip) : Film :=
  series (modes p) fun j i => x (j, i)

theorem playback_cont (p x) : Continuous (playback p x) := continuous_series ..

theorem playback_per (p x) : TPer (playback p x) := per_series _ _ _

theorem playback_mem (p x) : MemLp (playback p x) 2 tvol := memLp_tvol (playback_cont ..) _

theorem playback_cf (hx : CutClip p x) (j i) : listenCf (playback p x) j i = x (j, i) := by
  rw [playback, listenCf_series]
  split
  · rfl
  · rename_i h
    exact (hx _ fun hh => h (mem_notes.mp hh).1).symm

theorem playback_tape (hx : CutClip p x) : tape p (playback p x) = x := by
  funext n
  by_cases hn : n ∈ notes p
  · rw [tape_on hn, playback_cf hx]
  · rw [tape_off hn, hx n hn]

theorem playback_lp (hx : CutClip p x) : lpNorm (playback p x) 2 tvol ≤ bulk p x := by
  simpa only [playback_cf hx, bulk] using le_rss_listen (playback_mem p x)
    (fun j i h => (playback_cf hx j i).trans (hx _ h))

theorem playback_point (hx : CutClip p x) (X) :
    ‖playback p x X‖ ≤ (modes p).card * bulk p x := by
  refine norm_sum_le_of_le _ ?_ |>.trans (le_of_eq (by rw [Finset.sum_const, nsmul_eq_mul]))
  intro j _
  rw [norm_smul, norm_osc, one_mul]
  refine (pi_norm_le_iff_of_nonneg (bulk_nonneg ..)).mpr fun i => ?_
  by_cases hn : (j, i) ∈ notes p
  · exact le_rss (fun n => ‖x n‖) hn
  · dsimp only; rw [hx _ hn, norm_zero]; exact bulk_nonneg ..

end

namespace Modulation

variable {R D p : ℝ} {x : Clip}

theorem shade_norm (a x n) : ‖shade a x n‖ = |a n| * ‖x n‖ := norm_smul ..

theorem fare_light (hR : 0 < R) (hD : R⁻¹ ≤ D) (p x) :
    fare R p (shade (light D) x) ≤ 2 * bulk p x := by
  have hd := (inv_pos.mpr hR).trans_le hD
  rw [fare_rss hR.le, bulk, ← rss_mul (by norm_num)]
  refine rss_mono (fun _ _ => credit_nonneg ..) fun n _ => ?_
  rw [credit, shade_norm, abs_of_pos (light_pos hd n), ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (light_upper hR hD n) (by positivity)

/-- A clip in the high modulation or elliptic region. -/
def Outer (D : ℝ) (x : Clip) : Prop := ∀ n, x n ≠ 0 → Far D n

theorem invert_light (hR : 0 < R) (hD : 0 < D) (p) (hx : Outer D x) :
    bulk p (shade (light D)⁻¹ x) ≤ 2 * fare R p x := by
  rw [fare_rss hR.le, ← rss_mul (by norm_num)]
  refine rss_mono (fun _ _ => norm_nonneg _) fun n _ => ?_
  rw [shade_norm, Pi.inv_apply, abs_of_pos (inv_pos.mpr (light_pos hD n)), credit, ← mul_assoc]
  by_cases hz : x n = 0
  · simp [hz]
  · exact mul_le_mul_of_nonneg_right (light_lower hR hD (hx _ hz)) (by positivity)

theorem shade_inv (hD : 0 < D) (x) :
    shade (light D) (shade (light D)⁻¹ x) = x := by
  funext n
  rw [shade_apply, shade_apply, Pi.inv_apply, smul_smul,
    mul_inv_cancel₀ (light_pos hD n).ne', one_smul]

end Modulation

/-! ## The split -/

def OnlyWave (x : Clip) : Prop := ∀ n, waveSign n.2 = none → x n = 0

def OnlyEll (x : Clip) : Prop := ∀ n, waveSign n.2 ≠ none → x n = 0

theorem OnlyEll.outer {x} (hx : OnlyEll x) (D) : Outer D x :=
  fun n hz _ h => False.elim (hz (hx n (by simp [h])))

theorem OnlyEll.fare {x} (hx : OnlyEll x) (R p) : fare R p x = bulk p x := by
  refine congrArg Real.sqrt (Finset.sum_congr rfl fun n _ => ?_)
  by_cases hn : waveSign n.2 = none
  · simp [massWeight, hn]
  · simp [hx n hn]

section
variable [Request] [Design]

section

variable [Moment]

def bass (p : ℝ) : Clip →ₗ[ℂ] Clip := shade (low (threshold p))

def upper (p : ℝ) : Clip →ₗ[ℂ] Clip := shade (1 - low (threshold p))

theorem bass_upper (p x) : bass p x + upper p x = x := by
  funext n
  rw [bass, upper, Pi.add_apply, shade_apply, shade_apply, Pi.sub_apply, Pi.one_apply,
    sub_smul, one_smul, add_sub_cancel]

theorem bass_bound (p x n) : ‖bass p x n‖ ≤ ‖x n‖ := by
  rw [bass, shade_norm, abs_of_nonneg (low_mem _ _).1]
  exact mul_le_of_le_one_left (by positivity) (low_mem _ _).2

theorem upper_bound (p x n) : ‖upper p x n‖ ≤ ‖x n‖ := by
  rw [upper, shade_norm, Pi.sub_apply, Pi.one_apply,
    abs_of_nonneg (sub_nonneg.mpr (low_mem _ _).2)]
  exact mul_le_of_le_one_left (by positivity) (sub_le_self _ (low_mem _ _).1)

theorem outer_upper (p x) : Outer (threshold p) (upper p x) := by
  intro n hn
  apply far_of_ne
  intro h
  exact hn (by simp [upper, shade_apply, h])

variable {R : ℝ}

theorem fare_bass (hR : 0 ≤ R) (p x) : fare R p (bass p x) ≤ fare R p x :=
  fare_mono hR fun _ _ => bass_bound ..

theorem fare_upper (hR : 0 ≤ R) (p x) : fare R p (upper p x) ≤ fare R p x :=
  fare_mono hR fun _ _ => upper_bound ..

theorem fare_upper_meter (hR : 0 ≤ R) {x} (hx : OnlyWave x) (p) :
    √(threshold p) * fare R p (upper p x) ≤ meter R p x := by
  rw [fare_rss hR, ← rss_mul (by positivity)]
  refine rss_mono (fun _ _ => mul_nonneg (Real.sqrt_nonneg _) (credit_nonneg ..)) fun n _ => ?_
  have hn := massWeight_nonneg hR n
  by_cases hz : upper p x n = 0
  · rw [credit, hz, norm_zero, mul_zero, mul_zero]; positivity
  have hl : threshold p ≤ massWeight R n := by
    unfold massWeight
    split
    · rename_i e
      exact False.elim (hz (by rw [upper, shade_apply, hx n e, smul_zero]))
    · exact (outer_upper p x n hz _ (by assumption)).trans (le_add_of_nonneg_left (by positivity))
  rw [credit, ← mul_assoc]
  refine mul_le_mul ?_ (upper_bound ..) (by positivity) hn
  exact (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hl) (by positivity)).trans_eq
    (Real.mul_self_sqrt hn)

end

variable [Scene] {C : Hy Cell} {p : Hy ℝ} {x : Hy Clip}

theorem bass_fare (hc : BasicScale C) (p : Hy ℝ) (x : Hy Clip) :
    fare C.R p (bass p x) ≲ fare C.R p x := by
  have hh : Ev (0 ≤ fare C.R p (bass p x) ∧ fare C.R p (bass p x) ≤ fare C.R p x) :=
    hc.radius.mono fun h => ⟨fare_nonneg .., fare_bass h.1.le ..⟩
  ugrow [hh]

/-- Velocity part of a cap, conditional on wave component. -/
def VelocityCap (p : Hy ℝ) (x : Hy Clip) (v : Hy (V 3)) : Prop :=
  ∀ (n : Hy Note), Ev (n ∈ notes p) → ¬ ‖x n‖ ≺[coarse] 1 →
    Ev (∀ s, waveSign n.2 = some s → dist (velocity s (space (freq n.1))) v ≤ pitch)

/-- Low part: sufficient criterion using location and velocity. -/
theorem Located.bass_pin [LocalGeoAPI] [SnapFleetTorus]
    {a} (h : Located C p a x) (hc : Arena C) (hp : High C p)
    (hf : fare C.R p (bass p x) ≲[faint] 1) (hv : VelocityCap p x a.v) :
    Pin C p a (bass p x) := by
  refine Located.pin (h.shade hc hp .bass) hf ?_
  intro _ n hn hz
  have hx : Ev (‖bass p x n‖ ≤ ‖x n‖) := .of_forall (bass_bound ..)
  have hne : Ev (0 < ‖bass p x n‖) := by ugrow [hz]
  filter_upwards [hne, hv n hn (by ugrow [hx, hz]), (hp.split_scale hc.scale).1] with _ hne hv hs
  obtain ⟨s, e, d⟩ := low_ne (n := n) (one_pos.trans_le hs.1) (by
    intro ee
    exact (norm_pos_iff.mp hne) (by rw [bass, shade_apply, ee, zero_smul]))
  exact ⟨s, e, d.trans hs.2.2.2, hv s e⟩

/-! ## Adding issued clips -/

theorem Follows.congr {a a' : Hy Tag} {z} (h : Follows a z) (ha : Ev (a' = a)) :
    Follows a' z := by
  have hl : Line a' → Line a := fun l => (ha.and l).mono fun e =>
    (congrArg Tag.line e.1.symm).trans e.2
  have he : Ev (a'.gap z = a.gap z) := ha.mono fun e => by rw [e]
  exact ⟨fun hz => by ugrow [he, h.near hz], fun l => h.limited (hl l), fun l => h.time (hl l)⟩

theorem Pin.congr {a a' : Hy Tag} {y : Hy Clip} (h : Pin C p a x)
    (he : Ev (a' = a ∧ y = x)) : Pin C p a' y where
  sound := (he.and h.sound).mono fun e => by rw [e.1.1]; exact e.2
  fare_bound := by
    have ee : Ev (fare C.R p y = fare C.R p x) := he.mono fun e => congrArg _ e.2
    ugrow [ee, h.fare_bound]
  loc := by
    obtain ⟨f, hf, eq, hh⟩ := h.loc
    exact ⟨f, hf, (he.and eq).mono (fun e => e.2.trans e.1.2.symm),
      fun Y hy => (hh Y hy).congr (he.mono (·.1))⟩
  cap l n hn hz := by
    have hl : Line a := (he.and l).mono fun e => (congrArg Tag.line e.1.1.symm).trans e.2
    have ee : Ev (‖y n‖ = ‖x n‖) := he.mono fun e => by rw [e.2]
    filter_upwards [he, h.cap hl n hn (by ugrow [ee, hz])] with _ e hh
    rwa [e.1]

namespace Shards

def union (S T : Shards) : Shards where
  ι := S.ι ⊕ T.ι
  inh := ⟨.inl S.inh.default⟩
  ids := S.ids.disjSum T.ids
  tag := Sum.elim S.tag T.tag
  mass := Sum.elim S.mass T.mass
  clip := Sum.elim S.clip T.clip

section

omit [Request] [Design] [Scene]
variable (S T : Shards)

theorem mass_disjSum (s t) :
    (S.union T).massOn (Finset.disjSum s t) = S.massOn s + T.massOn t :=
  Finset.sum_disjSum ..

theorem batch_disjSum (s t) :
    (S.union T).batch (Finset.disjSum s t) = S.batch s + T.batch t :=
  Finset.sum_disjSum ..

theorem portions {u : Finset (S.ι ⊕ T.ι)} (h : u ⊆ (S.union T).ids) :
    u.toLeft ⊆ S.ids ∧ u.toRight ⊆ T.ids :=
  ⟨fun _ hi => Finset.inl_mem_disjSum.mp (h (Finset.mem_toLeft.mp hi)),
   fun _ hi => Finset.inr_mem_disjSum.mp (h (Finset.mem_toRight.mp hi))⟩

theorem mass_union (u : Finset (S.ι ⊕ T.ι)) :
    (S.union T).massOn u = S.massOn u.toLeft + T.massOn u.toRight := by
  rw [← mass_disjSum, Finset.toLeft_disjSum_toRight]

theorem batch_union (u : Finset (S.ι ⊕ T.ι)) :
    (S.union T).batch u = S.batch u.toLeft + T.batch u.toRight := by
  rw [← batch_disjSum, Finset.toLeft_disjSum_toRight]

end
end Shards

variable {y : Hy Clip} {g : Prop}

theorem fare_triangle (hc : BasicScale C) (p : Hy ℝ) (x y : Hy Clip) :
    fare C.R p (x + y) ≲ fare C.R p x + fare C.R p y := by
  have he : Ev (0 ≤ fare C.R p (x + y) ∧
      fare C.R p (x + y) ≤ fare C.R p x + fare C.R p y) :=
    hc.radius.mono fun h => ⟨fare_nonneg .., fare_add_le h.1.le ..⟩
  ugrow [he]

section

open Shards
variable {S T : Hy Shards}

theorem Painted.union (hc : BasicScale C) (h : Painted C p x S) (h' : Painted C p y T) :
    Painted C p (x + y) (S.union T) where
  card := by
    simp only [Shards.union, Finset.card_disjSum, Nat.cast_add]
    ugrow [h.card, h'.card]
  total := by
    filter_upwards [h.total, h'.total] with _ e e'
    rw [e, e']; exact (S.batch_disjSum ..).symm
  nonneg := by
    filter_upwards [h.nonneg, h'.nonneg] with _ n n' i hi
    rcases Finset.mem_disjSum.mp hi with ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩
    · exact n _ hj
    · exact n' _ hj
  mass := by
    have he : Ev ((S.union T).massOn (S.union T).ids = S.massOn S.ids + T.massOn T.ids) :=
      .of_forall (S.mass_disjSum ..)
    ugrow [he, h.mass, h'.mass]
  price u hu := by
    change [UIdx] → Finset (S.ι ⊕ T.ι) at u
    have hl := hu.mono fun hh => (S.portions T hh).1
    have hr := hu.mono fun hh => (S.portions T hh).2
    simp only [mass_union, batch_union]
    ugrow [h.price u.toLeft hl, h'.price u.toRight hr,
      fare_triangle hc p (S.batch u.toLeft) (T.batch u.toRight),
      h.massOn_nonneg u.toLeft hl, h'.massOn_nonneg u.toRight hr]
  pin i hi := by
    let : [UIdx] → Nonempty S.ι := ⟨S.inh.default⟩
    let : [UIdx] → Nonempty T.ι := ⟨T.inh.default⟩
    rcases ev_or.mp (hi.mono fun v => Finset.mem_disjSum.mp v) with hl | hr
    · obtain ⟨j, hj⟩ := ev_exists'.mp hl
      refine (h.pin j (hj.mono (·.1))).congr ?_
      filter_upwards [hj] with _ he
      rw [← he.2]
      exact ⟨rfl, rfl⟩
    · obtain ⟨j, hj⟩ := ev_exists'.mp hr
      refine (h'.pin j (hj.mono (·.1))).congr ?_
      filter_upwards [hj] with _ he
      rw [← he.2]
      exact ⟨rfl, rfl⟩

private def SmallPortions (S : Hy Shards) (P : Hy (Tag → Prop)) (B : Hy ℝ) : Prop :=
  ∀ s : Portion S, Ev (s ⊆ S.ids ∧ ∀ i ∈ s, P (S.tag i)) → S.massOn s ≲[faint] B

private theorem small_union {P B}
    (h : SmallPortions S P B) (h' : SmallPortions T P B) :
    SmallPortions (S.union T) P B := by
  intro u hu
  change [UIdx] → Finset (S.ι ⊕ T.ι) at u
  have hl := h u.toLeft (hu.mono fun v =>
    ⟨(S.portions T v.1).1, fun _ hi => v.2 _ (Finset.mem_toLeft.mp hi)⟩)
  have hr := h' u.toRight (hu.mono fun v =>
    ⟨(S.portions T v.1).2, fun _ hi => v.2 _ (Finset.mem_toRight.mp hi)⟩)
  simp only [mass_union]
  ugrow [hl, hr]

theorem Spread.union (h : Spread C S) (h' : Spread C T) : Spread C (S.union T) where
  line δ hδ t ht := small_union (h.line δ hδ t ht) (h'.line δ hδ t ht)
  path q hq := small_union (h.path q hq) (h'.path q hq)

end

theorem Issued.add (hc : BasicScale C) (hx : Issued C p x g) (hy : Issued C p y g) :
    Issued C p (x + y) g := by
  obtain ⟨_, h, s⟩ := hx
  obtain ⟨_, h', s'⟩ := hy
  exact ⟨_, h.union hc h', fun hg => (s hg).union (s' hg)⟩

theorem Issued.congr (hx : Issued C p x g) (h : Ev (y = x)) : Issued C p y g := by
  obtain ⟨S, hx, s⟩ := hx
  exact ⟨S, {hx with total := (h.and hx.total).mono fun e => e.1.trans e.2}, s⟩

end

/-! ## Point decomposition

We take a film and localize by a disjoint partition of the torus.
Shards are obtained by taping these pieces, with smoothing.
-/

namespace PointShard

def box (p : ℝ) (X : V 4) : Λ 4 := fun i => ⌊p * intoCube X i⌋

theorem box_meas (p) : Measurable (box p) :=
  Measurable.of_eval fun i =>
    (measurable_const.mul ((measurable_pi_apply i).comp cube_measurable)).floor

section
variable {p : ℝ}

theorem box_mem [LocalGeoAPI] (hp : 1 ≤ p) (X) : box p X ∈ modes p := by
  rw [mem_modes]
  intro i
  have hi : |p * intoCube X i| ≤ p * (1 / 2) := by
    rw [abs_mul, abs_of_pos (one_pos.trans_le hp)]
    exact mul_le_mul_of_nonneg_left ((norm_le_pi_norm _ i).trans (norm_intoCube X)) (by linarith)
  unfold box
  have h := abs_le.mp hi
  rw [abs_le]
  constructor
  · linarith [Int.lt_floor_add_one (p * intoCube X i)]
  · linarith [Int.floor_le (p * intoCube X i)]

theorem box_close (hp : 0 < p) (X) : dist (intoCube X) (p⁻¹ • grid (box p X)) ≤ p⁻¹ := by
  rw [dist_eq_norm, pi_norm_le_iff_of_nonneg (by positivity)]
  intro i
  simp only [Pi.sub_apply, Pi.smul_apply, grid, box, smul_eq_mul, Real.norm_eq_abs]
  set t := intoCube X i
  rw [show t - p⁻¹ * ⌊p * t⌋ = p⁻¹ * (p * t - ⌊p * t⌋) by field_simp, abs_mul,
    abs_of_pos (inv_pos.mpr hp), abs_of_nonneg (sub_nonneg.mpr (Int.floor_le _))]
  exact mul_le_of_le_one_right (by positivity) (by linarith [Int.lt_floor_add_one (p * t)])

end

def mark (z : V 4) : Tag := ⟨space z, 0, z 0, false⟩

theorem mark_sound (z) : (mark z).sound := by simp [mark, Tag.sound]

theorem mark_gap (z w) : (mark z).gap w ≤ 3 * dist w z := by
  simpa [Tag.gap, Tag.atTime, mark] using Tag.gap_lip (mark_sound z) z w

def tag [Period] (C : Cell) (p : ℝ) (j : Λ 4) : Tag :=
  mark (C.R⁻¹ • (p⁻¹ • grid j - C.chart.focus C.c))

theorem tag_gap [Period] (C : Cell) {p} (hp : 0 < p) (X) :
    (tag C p (box p X)).gap (C.offset X) ≤ 3 * (|C.R⁻¹| * p⁻¹) := by
  apply (mark_gap ..).trans
  rw [Cell.offset, dist_eq_norm, ← smul_sub, norm_smul,
    sub_sub_sub_cancel_right, ← dist_eq_norm, Real.norm_eq_abs]
  gcongr
  exact box_close hp X

def crop (p : ℝ) (f : Film) (s : Finset (Λ 4)) : Film :=
  (box p ⁻¹' s).indicator f

section
variable {p : ℝ} {f : Film}

theorem crop_eq (p f s X) : crop p f s X = if box p X ∈ s then f X else 0 :=
  @Set.indicator_apply _ _ _ (box p ⁻¹' s) f X (Finset.decidableMem _ _)

theorem crop_meas (hf : Measurable f) (p s) : Measurable (crop p f s) :=
  hf.indicator (box_meas p s.measurableSet)

theorem crop_per [LocalGeoAPI] (hf : TPer f) (p s) : TPer (crop p f s) := by
  intro X j
  have h : box p (X + grid j) = box p X := by unfold box; rw [intoCube_add]
  rw [crop_eq, crop_eq, h, hf X j]

theorem crop_mem (hf : MemLp f 2 tvol) (p s) : MemLp (crop p f s) 2 tvol :=
  hf.indicator (box_meas p s.measurableSet)

theorem crop_total [LocalGeoAPI] (hp : 1 ≤ p) (f) : crop p f (modes p) = f :=
  funext fun X => (crop_eq ..).trans (ite_eq_left (box_mem hp X))

private theorem crop_sum_aux {E : Type} [AddCommMonoid E] {r : (LeafIx → ℂ) → E}
    (hr : r 0 = 0) (p f s X) :
    ∑ j ∈ s, r (crop p f {j} X) = r (crop p f s X) := by
  simp [crop_eq, apply_ite r, hr]

theorem crop_sum (p f s) : ∑ j ∈ s, crop p f {j} = crop p f s := by
  funext X
  rw [Finset.sum_apply]
  exact crop_sum_aux (r := id) rfl ..

theorem crop_lp (hf : MemLp f 2 tvol) (p s) :
    ∑ j ∈ s, lpNorm (crop p f {j}) 2 tvol ^ 2 = lpNorm (crop p f s) 2 tvol ^ 2 := by
  simp_rw [lp_two_sq (crop_mem hf p _).aestronglyMeasurable]
  rw [← integral_finsetSum _ (fun _ _ => lp_sq_int (crop_mem hf ..))]
  refine integral_congr_ae (Filter.Eventually.of_forall fun X => ?_)
  exact crop_sum_aux (r := fun y => ‖y‖ ^ 2) (by simp) p f s X

theorem crop_lp_le (hf : MemLp f 2 tvol) (p s) :
    lpNorm (crop p f s) 2 tvol ≤ lpNorm f 2 tvol := by
  refine lp_mono hf fun t => ?_
  rw [crop_eq]
  split
  · exact le_rfl
  · simp

end

variable [Request] [Design]

section
variable [Moment]

def wrap (p : ℝ) (f : Film) : Clip := shade (light (threshold p)) (tape p f)

variable [Period]

def pack (C : Cell) (p : ℝ) (f : Film) : Shards where
  ι := Λ 4
  inh := inferInstance
  ids := modes p
  tag := tag C p
  mass j := lpNorm (crop p f {j}) 2 tvol ^ 2
  clip j := wrap p (crop p f {j})

theorem batch (C p f) (s : Finset (Λ 4)) : (pack C p f).batch s = wrap p (crop p f s) := by
  change ∑ j ∈ s, wrap p (crop p f {j}) = _
  rw [← crop_sum]
  unfold wrap
  rw [Lin.map_sum (tape_lin p), map_sum]

end

variable [Scene]
variable {C : Hy Cell} {p : Hy ℝ} {f : Hy Film}

theorem tag_follows (hp : High C p)
    (X : Hy (V 4)) (j : Hy (Λ 4)) (hj : Ev (box p X = j)) :
    Follows (tag C p j) (C.offset X) := by
  have nl : ¬ Line (tag C p j) := by
    change ¬ Ev (false = true)
    rw [ev_const]; decide
  have he : Ev (0 ≤ (tag C p j).gap (C.offset X) ∧
      (tag C p j).gap (C.offset X) ≤ 3 * (|C.R⁻¹| * p⁻¹)) := by
    filter_upwards [hp.pos, hj] with _ hp e
    rw [← e]
    exact ⟨Tag.nonneg .., tag_gap C hp X⟩
  exact ⟨fun _ => by ugrow [he, hp.pitch_sep, hp.pos, pitch_scale],
    fun h => False.elim (nl h), fun h => False.elim (nl h)⟩

theorem located [LocalGeoAPI] (hp : High C p) (hf : Usable f)
    (j : Hy (Λ 4)) :
    Located C p (tag C p j) (tape p (crop p f {j})) := by
  refine ⟨.of_forall (mark_sound _), crop p f {j},
    (hf.per.and hf.meas).mono (fun h => ⟨crop_per h.1 _ _, crop_meas h.2 _ _, rfl⟩), ?_⟩
  intro X
  by_cases hj : Ev (box p X = j)
  · refine ((Audible.full (hf.poly X)).congr ?_).mono fun _ => tag_follows hp X j hj
    filter_upwards [hj] with _ h
    rw [crop_eq, ite_eq_left (Finset.mem_singleton.mpr h)]
  · refine Audible.zero.congr ?_
    filter_upwards [ev_not.mpr hj] with _ h
    rw [crop_eq, ite_eq_right (mt Finset.mem_singleton.mp h)]

theorem wrap_fare (hc : BasicScale C) (hp : High C p) (hf : Ev (MemLp f 2 tvol)) :
    fare C.R p (wrap p f) ≲ lpNorm f 2 tvol := by
  have he : Ev (0 ≤ fare C.R p (wrap p f) ∧ fare C.R p (wrap p f) ≤
      2 * (√(Fintype.card LeafIx) * lpNorm f 2 tvol)) := by
    filter_upwards [hf, hc.radius, (hp.split_scale hc).1] with _ hf hr hs
    exact ⟨fare_nonneg .., (fare_light hr.1 hs.2.2.1 p _).trans
      (mul_le_mul_of_nonneg_left (bulk_tape p hf) (by norm_num))⟩
  ugrow [he]

omit [Request] [Design] [Scene] in
theorem crop_lp_bound (p : Hy ℝ) (hf : Ev (MemLp f 2 tvol)) (s : Hy (Finset (Λ 4))) :
    lpNorm (crop p f s) 2 tvol ≲ lpNorm f 2 tvol := by
  have he : Ev (0 ≤ lpNorm (crop p f s) 2 tvol ∧ lpNorm (crop p f s) 2 tvol ≤ lpNorm f 2 tvol) :=
    hf.mono fun h => ⟨lpNorm_nonneg, crop_lp_le h p s⟩
  ugrow [he]

theorem mass (C : Hy Cell) (p : Hy ℝ) (hf : Ev (MemLp f 2 tvol)) (s : Hy (Finset (Λ 4))) :
    (pack C p f).massOn s ≲ lpNorm f 2 tvol ^ 2 := by
  have he : Ev ((pack C p f).massOn s = lpNorm (crop p f s) 2 tvol ^ 2) :=
    hf.mono fun h => crop_lp h p s
  ugrow [he, crop_lp_bound p hf s]

theorem painted [LocalGeoAPI] [SnapFleetTorus] (hc : Arena C) (hp : High C p)
    (hf : Usable f) (hm : Ev (MemLp f 2 tvol)) (hl : lpNorm f 2 tvol ≲[faint] 1) :
    Painted C p (wrap p f) (pack C p f) where
  card := by
    change ↑(modes p).card ≲[coarse] 1
    ugrow [hp.card_modes, hp.fast, hc.scale.fast, faint_coarse]
  total := by
    filter_upwards [hp.one_le] with _ h
    change wrap p f = (pack C p f).batch (modes p)
    rw [batch, crop_total h]
  nonneg := .of_forall fun _ _ => sq_nonneg _
  mass := by ugrow [mass C p hm (pack C p f).ids, hl]
  price s _ := by
    change Hy (Finset (Λ 4)) at s
    have he : Ev ((pack C p f).massOn s = lpNorm (crop p f s) 2 tvol ^ 2 ∧
        fare C.R p ((pack C p f).batch s) = fare C.R p (wrap p (crop p f s))) := by
      filter_upwards [hm] with _ h
      exact ⟨crop_lp h p s, congrArg _ (batch C p f s)⟩
    ugrow [he, wrap_fare hc.scale hp (hm.mono fun h => crop_mem h p s)]
  pin j _ := by
    change Hy (Λ 4) at j
    change Pin C p (tag C p j) (wrap p (crop p f {j}))
    have loc : Located C p (tag C p j) (wrap p (crop p f {j})) :=
      (located hp hf j).shade hc hp .treble
    refine loc.pin ?_ ?_
    · ugrow [wrap_fare hc.scale hp (hm.mono fun h => crop_mem h p {j}), crop_lp_bound p hm {j}, hl]
    · intro h
      have : false = true := ev_const.mp h
      contradiction

end PointShard

variable [Request] [Design]

open Years

/-- Amount in the crossing condition (slightly smaller than needed). -/
def voucher [Moment] (δ : ℝ) : ℝ := N ^ (-δ / 10^8)

variable [Scene] {C : Hy Cell} {p : Hy ℝ} {x : Hy Clip} {g : Prop}

open scoped Years.TimePrice RM.BudgetPrice SessionPrice in
theorem voucher_scale {δ} (hδ : δ = cross₁ ∨ δ = cross₂) :
    (pitch ≺[faint] voucher cross₁) ∧
    (voucher cross₁ ≲[faint] voucher δ) ∧
    (voucher δ ≲[faint] N ^ (-δ / 10^9)) ∧
    (voucher δ ≺[faint] 1) := by
  unfold voucher
  rcases hδ with rfl | rfl <;> price []

namespace PointShard

theorem spread {f : Hy Film} (C : Hy Cell) (p : Hy ℝ) (hf : Ev (MemLp f 2 tvol))
    (hl : lpNorm f 2 tvol ≲[faint] voucher cross₁) : Spread C (pack C p f) := by
  have h (δ) (hδ : δ = cross₁ ∨ δ = cross₂) (s : Shards.Portion (pack C p f)) :
      (pack C p f).massOn s ≲[faint] N ^ (-δ / 10^9) := by
    ugrow [mass C p hf s, hl, voucher_scale hδ]
  exact ⟨fun δ hδ _ _ s _ => h δ hδ s, fun _ _ s _ => h _ (.inr rfl) s⟩

end PointShard

/-! ## Criteria for issuance -/

variable [LocalGeoAPI] [SnapFleetTorus]

open PointShard in
/-- High modulation (or elliptic) can be issued with point shards,
asking only for energy bounds. -/
theorem issued_outer (hc : Arena C) (hp : High C p)
    (hcut : Ev (CutClip p x)) (hx : Ev (Outer (threshold p) x))
    (h : fare C.R p x ≲[faint] 1)
    (hs : g → fare C.R p x ≲[faint] voucher cross₁) :
    Issued C p x g := by
  let y : Hy Clip := shade (light (threshold p))⁻¹ x
  have hy : Ev (CutClip p y) := hcut.mono fun v => v.shade _
  have hd : Ev (0 < threshold p) :=
    (hp.split_scale hc.scale).1.mono fun h => one_pos.trans_le h.1
  have hb : bulk p y ≲ fare C.R p x := by
    have he : Ev (0 ≤ bulk p y ∧ bulk p y ≤ 2 * fare C.R p x) := by
      filter_upwards [hx, hc.scale.radius, hd] with _ v r d
      exact ⟨bulk_nonneg .., invert_light r.1 d p v⟩
    ugrow [he]
  let f : Hy Film := playback p y
  have hf : Usable f := by
    refine ⟨.of_forall (playback_per _ _),
      .of_forall (fun [UIdx] => (playback_cont _ _).measurable), ?_⟩
    intro X
    have he : Ev (‖f X‖ ≤ (modes p).card * bulk p y) := hy.mono fun v => playback_point v _
    ugrow [he, hb, h, hp.card_modes, hp.fast, hc.scale.fast, faint_coarse]
  have hm : Ev (MemLp f 2 tvol) := .of_forall (playback_mem ..)
  have hl : Ev (0 ≤ lpNorm f 2 tvol ∧ lpNorm f 2 tvol ≤ bulk p y) :=
    hy.mono fun v => ⟨lpNorm_nonneg, playback_lp v⟩
  have hi : Issued C p (wrap p f) g := by
    refine ⟨_, painted hc hp hf hm (by ugrow [hl, hb, h]), ?_⟩
    exact fun hg => spread C p hm (by ugrow [hl, hb, hs hg])
  apply hi.congr
  filter_upwards [hd, hy] with _ hd hy
  change x = wrap p (playback p y)
  rw [wrap, playback_tape hy]
  exact (shade_inv hd x).symm

theorem issued_zero (hc : Arena C) (hp : High C p) (g) : Issued C p 0 g :=
  issued_outer hc hp (.of_forall fun _ _ => rfl)
    (.of_forall fun _ h => False.elim (h rfl))
    (by simp only [fare_zero]; ugrow []) (fun _ => by simp only [fare_zero]; ugrow [])

/-- Elliptic tape. -/
theorem issued_ell (hc : Arena C) (hp : High C p)
    {f : Hy Film} (hf : Ev (MemLp f 2 tvol)) (hx : Ev (OnlyEll (tape p f)))
    (h : lpNorm f 2 tvol ≲[faint] 1)
    (hs : g → lpNorm f 2 tvol ≲[faint] voucher cross₁) :
    Issued C p (tape p f) g := by
  have he : Ev (0 ≤ fare C.R p (tape p f) ∧
      fare C.R p (tape p f) ≤ √(Fintype.card LeafIx) * lpNorm f 2 tvol) := by
    filter_upwards [hf, hx] with _ hf hx using
      ⟨fare_nonneg .., (hx.fare ..).trans_le (bulk_tape _ hf)⟩
  exact issued_outer hc hp (.of_forall (cut_tape _ _)) (hx.mono fun v => v.outer _)
    (by ugrow [he, h]) (fun hg => by ugrow [he, hs hg])

/-- To issue a clip it suffices to issue its low-modulation part,
if we also have an energetic gain at high modulation in the case
of the gain clause. -/
theorem issued_of_bass (hc : Arena C) (hp : High C p) (hx : Ev (CutClip p x))
    (hl : Issued C p (bass p x) g)
    (h : fare C.R p x ≲[faint] 1)
    (hs : g → fare C.R p (upper p x) ≲[faint] voucher cross₁) :
    Issued C p x g := by
  have he : Ev (0 ≤ fare C.R p (upper p x) ∧ fare C.R p (upper p x) ≤ fare C.R p x) :=
    hc.scale.radius.mono fun v => ⟨fare_nonneg .., fare_upper v.1.le ..⟩
  have hu : Issued C p (upper p x) g :=
    issued_outer hc hp (hx.mono fun v => v.shade _) (.of_forall (outer_upper _ _))
      (by ugrow [he, h]) hs
  exact (hl.add hc.scale hu).congr (.of_forall (bass_upper p x).symm)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.Core
