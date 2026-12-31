module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ShearAmplifier.Cell.Kernel
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ShearAmplifier.Tone
public import OAI.Analysis.AsymptoticField.CIWidth
public import OAI.Analysis.AsymptoticField.AnalyticDisc.DiscParam
public import OAI.Analysis.AsymptoticField.SmoothSawtooth
import OAI.Analysis.AsymptoticField.JetScale


open OAI.Analysis.AsymptoticField.AnalyticDisc OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.Analysis.AsymptoticField.Tropical
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace PressureFeedback.ShearAmplifier.Cell

open Analysis.AsymptoticField Set
open Real (exp)
open scoped FastCol

open scoped Estimates Topology
open Filter

variable [Scale]

/-! ## Ramps -/

section
namespace Ramp
variable {f : 𝓡 → 𝓡} {x : 𝓡}

abbrev Ball (r : ℝ) := {v : 𝓡 | ‖v‖ ≤ r}

-- Periodisation with a gentle tail cutoff.
def fade (f : 𝓡 → 𝓡) (x : 𝓡) := cgate (-(1 / 4)) (1 / 4) (1 / 8) x * f x
def wrap (f : 𝓡 → 𝓡) (x : 𝓡) := fade f (cbar 1 x)

lemma fold (f : 𝓡 → 𝓡) : ToFold 1 (fade f) :=
  ⟨1 / 4, 0, by norm_num, fun y hy => mul_eq_zero_of_left
    (not_ne_iff.mp fun h => hy.not_ge (cgate.abs_lt (by norm_num) h).le) _⟩

lemma regular_wrap (hf : Regular f) : Regular (wrap f) :=
  (fold f).reg ((cgate.reg _ _ _).mul hf)

lemma per_wrap (f : 𝓡 → 𝓡) : Function.Periodic (wrap f) 1 :=
  fun x => congrArg (fade f) (cbar_periodic zero_le_one x)

lemma wrap_loc (hx : ‖x‖ < 1) : wrap f =ᶠ[𝓝 x] f := by
  filter_upwards [continuous_norm.continuousAt.eventually_lt continuousAt_const hx] with y hy
  have h : |y| < 1 / 4 - 1 / 8 := col_abs_lt (by norm_num) (by norm_num; trop [hy])
  have h' := abs_lt.mp (h.trans (by norm_num : (1 / 4 - 1 / 8 : 𝓡) < 1 / 2))
  rw [wrap, cbar_of_mem ⟨h'.1.le, h'.2⟩, fade, cgate.one_of_abs_le (by norm_num) h.le, one_mul]

lemma jet_wrap {r A} (hr : r ≤ 1)
    (hf : JetBound (Ball r) f (cbar 1 x) A) : JetBound (Ball r) (wrap f) x A :=
  (fold f).jetNorm (((cgate.jetNorm (by trop [hr])).mul hf).mono (one_mul _).le)

lemma bar_near (hx : |x| < 2 / 3) : ‖cbar 1 x‖ = ‖x‖ := by
  refine (norm_cbar_le 1 x).eq_of_not_lt fun h => ?_
  have g : |cbar 1 x| < 1 / 3 := col_abs_lt (by norm_num) (by trop [norm_le_of_abs_le hx.le, h])
  obtain ⟨k, hk, e⟩ := cbar_eq_add 1 x
  rw [mul_one] at e
  have hk' : |k| < 1 := by
    rw [← (sub_eq_iff_eq_add'.mpr e)]
    exact (abs_sub _ _).trans_lt (by tiny_linarith)
  rw [not_ne_iff.mp (fun u => hk'.not_ge (one_le_abs_int hk u)), add_zero] at e
  exact h.ne (congrArg _ e)

lemma deriv_regular (hf : Regular f) : Regular (deriv f) := by
  rw [deriv_as_dirDerivWithin]
  exact hf.cd uniqueDiffOn_univ _

lemma deriv_per (hf : Function.Periodic f 1) : Function.Periodic (deriv f) 1 :=
  fun x => (deriv_comp_add_const f 1 x).symm.trans (by rw [show (fun x => _) = f from funext hf])

lemma jet_deriv {r A} (hr : 0 < r) (hf : JetBound (Ball r) f x A) :
    JetBound (Ball r) (deriv f) x (A / r) := by
  rw [deriv_as_dirDerivWithin]
  exact hf.dirDerivWithin_of_width 1 hr (fun c hc => by simp [Ball, hc])

end Ramp

variable [p : Params]

/-- Width of the edge transition. -/
def δ := cpowN (-p.B 740)
lemma δ_pos : 0 < δ := cpowN_pos _
lemma norm_δ : ‖δ‖ = exp (-p.B 740) := norm_cpowN _

namespace Costs
attribute [scoped trop_rule] norm_δ
end Costs
open scoped Costs

namespace Ramp
variable (b : Bool) {x : 𝓡}

def gate (x : 𝓡) := if b then cramp δ δ x else 1
def line (x : 𝓡) := gate b x * (x ^ 2 * 2⁻¹)

/-- Local jet width: outside the transition, derivatives cost
much less than inverse transition width. This keeps `bend` and
its periodized counterpart bounded. -/
def size (x : 𝓡) : ℝ := max ‖x‖ ‖δ‖

lemma size_pos (x) : 0 < size x := (norm_pos_iff.mpr δ_pos.ne').trans_le (le_max_right ..)

lemma gate_lo (hx : x < δ) : gate true =ᶠ[𝓝 x] fun _ => 0 :=
  (gt_mem_nhds hx).mono fun _ hy => cramp.left δ_pos hy.le

lemma gate_hi (hx : 2 * δ < x) : gate true =ᶠ[𝓝 x] fun _ => 1 :=
  (lt_mem_nhds hx).mono fun _ hy => cramp.right δ_pos ((two_mul δ).symm.trans_le hy.le)

lemma regular_line : Regular (line b) := by
  have g : Regular (gate b) := by
    cases b
    · exact .const _
    · exact cramp.reg _ _
  exact g.mul ((RegularOn.id.pow _).mul (.const _))

lemma jet_gate : JetBound (Ball (size x)) (gate b) x 1 := by
  cases b
  · exact (JetBound.const (1 : 𝓡)).mono norm_one.le
  rcases lt_or_ge x δ with h | h
  · exact ((JetBound.const _).mono (by simp)).congr (gate_lo h)
  rcases lt_or_ge (2 * δ) x with g | g
  · exact ((JetBound.const _).mono norm_one.le).congr (gate_hi g)
  have he := norm_mono (δ_pos.le.trans h) g
  exact cramp.jetNorm (by unfold size; trop [he])

lemma jet_line : JetBound (Ball (size x)) (line b) x (size x ^ 2) := by
  have i : JetBound (Ball (size x)) (fun y => y) x (size x) :=
    JetBound.id_box (le_max_left ..)
  exact ((jet_gate b).mul ((i.pow _).mul (JetBound.const _))).mono (by trop [size_pos x])

def vel := deriv (line b)
def bend := deriv (vel b)
/-- Third derivative of a ramp on the line. With transition:
unit mass, localized between δ and 2δ. -/
def comet := deriv (bend b)

lemma regular_vel : Regular (vel b) := deriv_regular (regular_line b)
lemma regular_bend : Regular (bend b) := deriv_regular (regular_vel b)
lemma regular_comet : Regular (comet b) := deriv_regular (regular_bend b)

lemma line_flat {c : 𝓡} (h : gate b =ᶠ[𝓝 x] fun _ => c) :
    vel b x = c * x ∧ bend b x = c ∧ comet b x = 0 := by
  have h₀ : line b =ᶠ[𝓝 x] fun t => c * (t ^ 2 * 2⁻¹) :=
    h.mono fun _ e => by rw [line, e]
  have h₁ : vel b =ᶠ[𝓝 x] fun t => c * t :=
    h₀.deriv.mono fun t e =>
      e.trans (by
        rw [(((hasDerivAt_pow 2 t).mul_const _).const_mul c).deriv]
        ring)
  have h₂ : bend b =ᶠ[𝓝 x] fun _ => c :=
    h₁.deriv.mono fun _ e => e.trans (by simp)
  exact ⟨h₁.eq_of_nhds, h₂.eq_of_nhds, h₂.deriv_eq.trans (by simp)⟩

lemma base (x : 𝓡) : vel false x = x ∧ comet false x = 0 := by
  obtain ⟨h, _, g⟩ := line_flat false (x := x) (c := 1) (Eventually.of_forall fun _ => rfl)
  exact ⟨h.trans (one_mul _), g⟩

lemma vel_lo (hx : x < δ) : vel true x = 0 :=
  (line_flat true (gate_lo hx)).1.trans (zero_mul _)
lemma bend_lo (hx : x < δ) : bend true x = 0 := (line_flat true (gate_lo hx)).2.1
lemma bend_hi (hx : 2 * δ < x) : bend true x = 1 := (line_flat true (gate_hi hx)).2.1

lemma comet_support (h : comet true x ≠ 0) : ‖x‖ ≤ ‖δ‖ := by
  have l : δ ≤ x := le_of_not_gt fun e => h (line_flat true (gate_lo e)).2.2
  have r : x ≤ 2 * δ := le_of_not_gt fun e => h (line_flat true (gate_hi e)).2.2
  trop [norm_mono (δ_pos.le.trans l) r]

lemma subset_ball : Ball ‖δ‖ ⊆ Ball (size x) :=
  fun _ hx => (show ‖_‖ ≤ _ from hx).trans (le_max_right ..)

lemma jet_comet : JetBound (Ball ‖δ‖) (comet b) x ‖δ‖⁻¹ := by
  have r := size_pos x
  have h := jet_deriv r (jet_deriv r (jet_deriv r (jet_line b)))
  exact (h.mono (by unfold size; trop [])).mono_set subset_ball

def pot := wrap (line b)
def first := deriv (pot b)
def second := deriv (first b)
def third := deriv (second b)

lemma regular_pot : Regular (pot b) := regular_wrap (regular_line b)
lemma regular_first : Regular (first b) := deriv_regular (regular_pot b)
lemma regular_second : Regular (second b) := deriv_regular (regular_first b)
lemma regular_third : Regular (third b) := deriv_regular (regular_second b)

lemma per_pot : Function.Periodic (pot b) 1 := per_wrap _
lemma per_first : Function.Periodic (first b) 1 := deriv_per (per_pot b)
lemma per_second : Function.Periodic (second b) 1 := deriv_per (per_first b)
lemma per_third : Function.Periodic (third b) 1 := deriv_per (per_second b)

lemma first_eq (hx : ‖x‖ < 1) : first b x = vel b x := (wrap_loc hx).deriv_eq
lemma third_eq (hx : ‖x‖ < 1) : third b x = comet b x :=
  (wrap_loc hx).deriv.deriv.deriv_eq

variable [Separated p]

lemma cost (x : 𝓡) :
    JetBound (Ball ‖δ‖) (first b) x 1 ∧ JetBound (Ball ‖δ‖) (second b) x 1 ∧
    JetBound (Ball ‖δ‖) (third b) x (size (cbar 1 x))⁻¹ := by
  have r := size_pos (cbar 1 x)
  have small : size (cbar 1 x) ≤ 1 := by
    unfold size
    trop [norm_cbar_le_period zero_lt_one x]
  have h := jet_deriv r (jet_wrap small (jet_line b))
  have g := jet_deriv r h
  exact ⟨(h.mono (by trop [small, r])).mono_set subset_ball,
    (g.mono (by trop [r])).mono_set subset_ball,
    ((jet_deriv r g).mono (by trop [r])).mono_set subset_ball⟩

lemma third_outer (hx : |x| < 2 / 3) (h : ‖x‖ = 1) : ‖third b x‖ ≤ 1 := by
  exact (cost b x).2.2.norm.trans (by unfold size; trop [bar_near hx, h])

lemma jets (x : 𝓡) : JetBound (Ball ‖δ‖) (first b) x 1 ∧ JetBound (Ball ‖δ‖) (second b) x 1 ∧
    JetBound (Ball ‖δ‖) (third b) x ‖δ‖⁻¹ := by
  obtain ⟨h, g, t⟩ := cost b x
  exact ⟨h, g, t.mono (by unfold size; trop [])⟩

end Ramp

namespace Ramp

def width := cpowN (-p.B 735)
lemma width_pos : 0 < width := cpowN_pos _
lemma width_norm : ‖width‖ = exp (-p.B 735) := norm_cpowN _
def cut := cgate (-(2 * width)) (2 * width) width
/-- Periodic extension mask. -/
def mask := wrap cut
lemma regular_mask : Regular mask := regular_wrap (cgate.reg _ _ _)
lemma per_mask : Function.Periodic mask 1 := per_wrap _

variable [Separated p] {x : 𝓡}

lemma mask_here (hx : ‖x‖ ≤ ‖δ‖) : mask x = 1 := by
  rw [mask, (wrap_loc (by trop [hx])).eq_of_nhds]
  apply cgate.one_of_abs_le width_pos
  rw [two_mul, add_sub_cancel_right]
  exact (col_abs_lt width_pos.le (by trop [width_norm, hx])).le

omit [Separated p] in
lemma mask_there (hx : |x| < 2 / 3) (h : (cap 735)⁻¹ < ‖x‖) : mask x = 0 := by
  refine mul_eq_zero_of_right _ (not_ne_iff.mp fun g => ?_)
  trop [norm_le_of_abs_le (cgate.abs_lt width_pos g).le, width_norm, bar_near hx, h]

lemma jet_mask (x : 𝓡) : JetBound (Ball ‖δ‖) mask x 1 :=
  jet_wrap (by trop []) (cgate.jetNorm (by trop [width_norm]))

end Ramp

end

/-! ## Edges and assembly -/

open scoped Costs

/-- Central period. -/
def band := uIcc (-(1 / 2) : 𝓡) (1 / 2)

lemma mem_band {y} : y ∈ band ↔ |y| ≤ 1 / 2 := by
  rw [band, uIcc_of_le (by norm_num), mem_Icc, abs_le]

lemma band_of_small {y : 𝓡} (hy : ‖y‖ < 1) : y ∈ band :=
  mem_band.mpr (col_abs_lt (by norm_num) (by trop [hy])).le

inductive Side where
  | left
  | right

open Side

/-- Pulse controls: focus parameters, jump taper χ and offset taper. -/
abbrev Pulse := Focus × 𝓡 × 𝓡

namespace Side

def proj : Side → Edge →L[𝓒] 𝓒
  | left => .fst ..
  | right => .snd ..

def sign : Side → 𝓡
  | left => 1
  | right => -1

lemma norm_sign (i) : ‖sign i‖ = 1 := by cases i <;> simp [sign]

lemma norm_proj (i : Side) (x) : ‖i.proj x‖ ≤ ‖x‖ := by
  cases i
  · exact le_max_left ..
  · exact le_max_right ..

variable [p : Params]

def root : Side → 𝓡
  | left => csqrt a₁
  | right => csqrt a₂

lemma left_sq : left.root ^ 2 = a₁ := sq_csqrt a₁_pos.le
lemma right_sq : right.root ^ 2 = a₂ := sq_csqrt a₂_pos.le

lemma root_ne (i) : root i ≠ 0 := by
  cases i
  · exact (csqrt_pos.mpr a₁_pos).ne'
  · exact (csqrt_pos.mpr a₂_pos).ne'

lemma norm_left : ‖left.root‖ = 1 := by
  rw [root, norm_csqrt a₁_pos.le, norm_a₁, Real.sqrt_one]

lemma norm_right : ‖right.root‖ = ‖Δ‖ := by
  rw [root, norm_csqrt a₂_pos.le, norm_a₂, Real.sqrt_sq (norm_nonneg _)]

lemma norm_root [Separated p] (i) : Trop.Trigger ‖root i‖ (‖Δ‖ ≤ ‖root i‖ ∧ ‖root i‖ ≤ 1) := by
  cases i
  · constructor <;> trop [norm_left]
  · constructor <;> trop [norm_right]

end Side

lemma edge_ext {x y : Edge} (h : ∀ i : Side, i.proj x = i.proj y) : x = y :=
  Prod.ext (h left) (h right)

lemma edge_norm {x : Edge} {c : ℝ} (h : ∀ i : Side, ‖i.proj x‖ ≤ c) : ‖x‖ ≤ c :=
  max_le (h left) (h right)

namespace Pulse
variable (d : Pulse)

def f := d.1
def χ := d.2.1
def taper := d.2.2

variable [Params]

structure OK : Prop where
  focus : d.f.OK
  pair : d.χ ∈ Icc 0 1
  offset : d.taper ∈ Icc 0 1
  full : d.χ ≠ 0 → d.taper = 1

def shot := d.χ * J d.f
/-- Between the transitions, `P` has this slope. -/
def stem := d.shot - d.taper * d.f.L
def site (i : Side) := -i.sign * (gap d.f / 2)

lemma site_gap : d.site right - d.site left = gap d.f := by
  simp only [site, Side.sign]; ring

lemma site_norm (i) : ‖d.site i‖ = ‖gap d.f‖ := by
  unfold site; trop [i.norm_sign]

lemma shot_norm : ‖d.shot‖ = ‖d.χ‖ * ‖J d.f‖ := norm_mul _ _

def coord (i : Side) (y : 𝓡) := i.sign * (d.site i - y)

lemma coord_norm (i y) : ‖d.coord i y‖ = ‖y - d.site i‖ := by
  rw [coord, norm_mul, i.norm_sign, one_mul, norm_sub_rev]

lemma coord_diff (i y) : HasDerivAt (d.coord i) (-i.sign) y := by
  simpa only [mul_neg_one] using!
    (((hasDerivAt_id' y).const_sub (d.site i)).const_mul i.sign)

lemma coord_regular (i) : Regular (d.coord i) := by unfold coord; fun_prop

lemma coord_per {g : 𝓡 → 𝓡} (h : Function.Periodic g 1) (i) :
    Function.Periodic (fun y => g (d.coord i y)) 1 := by
  intro y
  dsimp only
  rw [show d.coord i (y + 1) = d.coord i y + -i.sign by unfold coord; ring]
  cases i
  · exact h.neg _
  · rw [Side.sign, neg_neg, h]

/-- Superposition; coefficient `v` flips under differentiation
because the left ramp is reflected (both ramps face outward). -/
def mix (v : 𝓡) (g : Bool → 𝓡 → 𝓡) (y : 𝓡) :=
  d.stem * g false y - d.shot *
    (v * g true (d.coord left y) + a₂ * g true (d.coord right y))

def bed : Bed where
  P := d.mix (-a₁) Ramp.first
  W := d.mix a₁ Ramp.second
  edge := d.mix (-a₁) Ramp.third

def prim := d.mix a₁ Ramp.pot

section
variable (v : 𝓡) {g : Bool → 𝓡 → 𝓡}

lemma mix_loop (r : ∀ b, Regular (g b)) (h : ∀ b, Function.Periodic (g b) 1) :
    Loop (d.mix v g) := by
  constructor
  · have ht i := (r true).after (d.coord_regular i)
    exact ((NearlyInternalOn.const _).mul (r false).ni).sub ((NearlyInternalOn.const _).mul
      (((NearlyInternalOn.const _).mul (ht left).ni).add
        ((NearlyInternalOn.const _).mul (ht right).ni)))
  · intro y
    simp only [mix, h false y, d.coord_per (h true) _ y]

lemma mix_der (r : ∀ b, Regular (g b)) (y) :
    HasDerivAt (d.mix v g) (d.mix (-v) (fun b => deriv (g b)) y) y := by
  have h b x := (differentiableOn_univ.mp (r b).diff x).hasDerivAt
  have j i := (h true _).comp y (d.coord_diff i y)
  simpa only [mix, Side.sign, neg_neg, mul_neg_one, mul_one, neg_mul, mul_neg] using!
    (((h false y).const_mul d.stem).sub
      ((((j left).const_mul v).add ((j right).const_mul a₂)).const_mul d.shot))

end

lemma bed_ok : d.bed.OK where
  loopP := d.mix_loop _ Ramp.regular_first Ramp.per_first
  loopW := d.mix_loop _ Ramp.regular_second Ramp.per_second
  loopEdge := d.mix_loop _ Ramp.regular_third Ramp.per_third
  dP y := by simpa only [neg_neg] using! d.mix_der (-a₁) Ramp.regular_first y
  dW := d.mix_der _ Ramp.regular_second

lemma intervalIntegral_P (a : 𝓡) : intervalIntegral a (a + 1) d.bed.P = 0 := by
  have h : Loop d.prim := d.mix_loop _ Ramp.regular_pot Ramp.per_pot
  rw [intervalIntegral_eq_sub_of_deriv (g := d.bed.P) ordConnected_univ h.ni
    (fun x _ => d.mix_der _ Ramp.regular_pot x)
    trivial trivial, h.periodic, sub_self]

def bump (i : Side) (y) := Ramp.comet true (d.coord i y)
def slab (i : Side) := {y | ‖y - d.site i‖ ≤ ‖δ‖}

lemma slab_size {i y} (hy : y ∈ d.slab i) : ‖y - d.site i‖ ≤ ‖δ‖ := hy
lemma site_mem (i) : d.site i ∈ d.slab i := by simp [slab]

lemma ni_bump (i) : NearlyInternal (d.bump i) :=
  ((Ramp.regular_comet true).after (d.coord_regular i)).ni

lemma norm_bump (i y) : ‖d.bump i y‖ ≤ ‖δ‖⁻¹ := (Ramp.jet_comet _).norm

lemma bump_support {i y} (hy : d.bump i y ≠ 0) : y ∈ d.slab i :=
  (d.coord_norm i y).symm.trans_le (Ramp.comet_support hy)

/-- Smooth residual charge (on `band`, lives only far away). -/
def tail (y) := d.bed.edge y - d.shot * (a₁ * d.bump left y - a₂ * d.bump right y)

def mask (i : Side) (y) := Ramp.mask (d.coord i y)

lemma mask_loop (i) : Loop (d.mask i) :=
  ⟨(Ramp.regular_mask.after (d.coord_regular i)).ni, d.coord_per Ramp.per_mask i⟩

end Pulse

namespace Costs
attribute [scoped trop_rule] Side.norm_proj Side.norm_sign Side.norm_left Side.norm_right
  Side.norm_root Pulse.coord_norm Pulse.site_norm Pulse.shot_norm Pulse.norm_bump
end Costs
open scoped Costs

namespace Pulse

variable [p : Params] [Separated p]

lemma norm_mask (d : Pulse) (i y) : ‖d.mask i y‖ ≤ 1 := (Ramp.jet_mask _).norm

namespace OK
variable {d : Pulse} (h : d.OK) {y : 𝓡} {i : Side}
include h

lemma cost :
    (cap 731)⁻¹ ≤ ‖gap d.f‖ ∧ ‖gap d.f‖ ≤ (cap 729)⁻¹ ∧
    ‖sp 1.013‖ ≤ ‖J d.f‖ ∧ ‖J d.f‖ ≤ ‖sp 1.017‖ ∧
    ‖d.χ‖ ≤ 1 ∧ ‖d.stem‖ ≤ ‖J d.f‖ := by
  have c := norm_mono h.pair.1 h.pair.2
  have e := norm_mono h.offset.1 h.offset.2
  unfold stem
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> trop [h.focus.norm, c, e]

lemma site_small (i) : ‖d.site i‖ < 1 := by trop [h.cost]

lemma site_close (i) : |d.site i| < 1 / 6 :=
  col_abs_lt (by norm_num) (by trop [h.site_small i])

lemma slab_small (hy : y ∈ d.slab i) : ‖y‖ < 1 := by trop [h.site_small i, d.slab_size hy]

lemma slab_band (hy : y ∈ d.slab i) : y ∈ band := band_of_small (h.slab_small hy)

lemma coord_small (i) (hy : ‖y‖ < 1) : ‖d.coord i y‖ < 1 := by trop [h.site_small i, hy]

lemma coord_near (i) (hy : y ∈ band) : |d.coord i y| < 2 / 3 := by
  have := h.site_close i
  have := mem_band.mp hy
  rw [coord, abs_mul, show |i.sign| = 1 by cases i <;> simp [Side.sign], one_mul]
  exact (abs_sub _ _).trans_lt (by tiny_linarith)

lemma mix_norm {v g C} (hv : ‖v‖ ≤ 1) (hg : ∀ b x, ‖g b x‖ ≤ C) (y) :
    ‖d.mix v g y‖ ≤ ‖J d.f‖ * C := by
  unfold mix
  trop [h.cost, hv, hg false y, hg true (d.coord left y), hg true (d.coord right y)]

lemma norm_P (y) : ‖d.bed.P y‖ ≤ ‖J d.f‖ :=
  (h.mix_norm (by trop []) (fun b x => (Ramp.jets b x).1.norm) y).trans_eq (mul_one _)

lemma norm_W (y) : ‖d.bed.W y‖ ≤ ‖J d.f‖ :=
  (h.mix_norm (by trop []) (fun b x => (Ramp.jets b x).2.1.norm) y).trans_eq (mul_one _)

lemma norm_edge (y) : ‖d.bed.edge y‖ ≤ cap 741 :=
  (h.mix_norm (by trop []) (fun b x => (Ramp.jets b x).2.2.norm) y).trans (by trop [h.cost])

lemma P_lip (x y) : ‖d.bed.P x - d.bed.P y‖ ≤ ‖x - y‖ * ‖J d.f‖ := by
  exact (d.bed_ok.loopP.ni.mono (subset_univ _)).norm_sub_le
    (fun t _ => d.bed_ok.dP t) (fun t _ => h.norm_W t)

lemma P_site (i) : d.bed.P (d.site i) = d.stem * d.site i := by
  have g j : Ramp.first true (d.coord j (d.site i)) = 0 := by
    rw [Ramp.first_eq _ (h.coord_small j (h.site_small i))]
    apply Ramp.vel_lo
    have hg := gap_pos h.focus
    cases i <;> cases j <;> simp only [coord, site, Side.sign] <;> tiny_linarith [δ_pos]
  simp only [bed, mix, g, mul_zero, add_zero, sub_zero,
    Ramp.first_eq _ (h.site_small i), (Ramp.base _).1]

lemma tail_zero (hy : ‖y‖ < 1) : d.tail y = 0 := by
  simp only [tail, bed, mix, bump, Ramp.third_eq _ hy, (Ramp.base _).2,
    Ramp.third_eq _ (h.coord_small _ hy)]
  ring

lemma bump_far (i) (hy : ‖y‖ = 1) : d.bump i y = 0 :=
  not_ne_iff.mp fun e => (h.slab_small (d.bump_support e)).ne hy

lemma tail_norm (hy : y ∈ band) : ‖d.tail y‖ ≤ ‖J d.f‖ := by
  have hb := mem_band.mp hy
  have hn : ‖y‖ ≤ 1 := by trop [norm_le_of_abs_le hb]
  rcases hn.eq_or_lt with g | g
  · have f := Ramp.third_outer false (hb.trans_lt (by norm_num)) g
    have j (i) := Ramp.third_outer true (h.coord_near i hy) (by trop [g, h.site_small i])
    simp only [tail, h.bump_far _ g, bed, mix]
    trop [f, j left, j right, h.cost]
  · rw [h.tail_zero g, norm_zero]
    exact norm_nonneg _

lemma mask_far (i) (hy : y ∈ band) (hn : ‖y‖ = 1) : d.mask i y = 0 :=
  Ramp.mask_there (h.coord_near i hy) (by trop [hn, h.site_small i])

omit h in
lemma mask_here (hy : y ∈ d.slab i) : d.mask i y = 1 :=
  Ramp.mask_here (by trop [d.slab_size hy])

lemma mask_there {j} (hy : y ∈ d.slab i) (hne : i ≠ j) : d.mask j y = 0 := by
  have g : ‖d.site i - d.site j‖ = ‖gap d.f‖ := by
    cases i <;> cases j
    · contradiction
    · rw [norm_sub_rev, site_gap]
    · rw [site_gap]
    · contradiction
  apply Ramp.mask_there (h.coord_near j (h.slab_band hy))
  rw [coord_norm, ← sub_add_sub_cancel y (d.site i)]
  trop [d.slab_size hy, g, h.cost]

lemma ci_bump (i) : HasCI (-(1 / 2)) (1 / 2) (d.bump i) 1 := by
  let r y := -i.sign * Ramp.bend true (d.coord i y)
  have hr : NearlyInternal r :=
    (NearlyInternalOn.const _).mul ((Ramp.regular_bend true).after (d.coord_regular i)).ni
  have hd y : HasDerivAt r (d.bump i y) y := by
    have g := (differentiableOn_univ.mp (Ramp.regular_bend true).diff (d.coord i y)).hasDerivAt
    have k := (g.comp y (d.coord_diff i y)).const_mul (-i.sign)
    have e (c : 𝓡) : -i.sign * (c * -i.sign) = c := by cases i <;> simp [Side.sign]
    rwa [e] at k
  refine ⟨(d.ni_bump i).mono (subset_univ _), ?_⟩
  rw [intervalIntegral_eq_sub_of_deriv ordConnected_univ hr (fun x _ => hd x) trivial trivial]
  have := abs_lt.mp (h.site_close i)
  have : 2 * δ < 1 / 4 := col_lt (by norm_num) (by trop [])
  have hp := δ_pos
  cases i
  · simp only [r, coord, Side.sign]
    rw [Ramp.bend_lo (by tiny_linarith), Ramp.bend_hi (by tiny_linarith)]
    norm_num
  · simp only [r, coord, Side.sign]
    rw [Ramp.bend_hi (by tiny_linarith), Ramp.bend_lo (by tiny_linarith)]
    norm_num

end OK
end Pulse

/-!
## Profile variation

Nearly internal dependence and Disc variation of the bed with
focus. Through moving licenses we use very small variation in the
focus and both masks, so the jump sites move much less than their
regularization width.
-/

open scoped DiffRules
variable [p : Params]

section NI
variable {X : Type} {X₀ : ℕ → Type} [Model X X₀] {U : Set X}
variable {d : X → Pulse} {y : X → 𝓡}

structure Sent (d : X → Pulse) (U : Set X) : Prop where
  ni : NearlyInternalOn d U
  ok : ∀ x ∈ U, (d x).OK

namespace Sent
variable (h : Sent d U)
include h

lemma burst : NearlyInternalOn (fun x => J (d x).f) U :=
  (NearlyInternalOn.const _).div h.ni.fst.snd.fst fun _ hx => (h.ok _ hx).focus.D_pos.ne'

lemma shot : NearlyInternalOn (fun x => (d x).shot) U :=
  h.ni.snd.fst.mul h.burst

lemma gap : NearlyInternalOn (fun x => ShearAmplifier.gap (d x).f) U :=
  ((NearlyInternalOn.const _).mul h.ni.fst.fst.snd).inv fun _ hx =>
    mul_ne_zero mu_pos.ne' (h.ok _ hx).focus.r_pos.ne'

lemma coord (hy : NearlyInternalOn y U) (i) : NearlyInternalOn (fun x => (d x).coord i (y x)) U :=
  (NearlyInternalOn.const _).mul
    (((NearlyInternalOn.const _).mul (h.gap.div (.const _) (fun _ _ => two_ne_zero))).sub hy)

lemma mix (hy : NearlyInternalOn y U) {g : Bool → 𝓡 → 𝓡} (hg : ∀ b, Regular (g b)) (v) :
    NearlyInternalOn (fun x => (d x).mix v g (y x)) U :=
  ((h.shot.sub (h.ni.snd.snd.mul h.ni.fst.snd.snd)).mul ((hg _).ni.after hy)).sub
    (h.shot.mul (((NearlyInternalOn.const _).mul ((hg _).ni.after (h.coord hy _))).add
      ((NearlyInternalOn.const _).mul ((hg _).ni.after (h.coord hy _)))))

lemma P (hy : NearlyInternalOn y U) : NearlyInternalOn (fun x => (d x).bed.P (y x)) U :=
  h.mix hy Ramp.regular_first _

lemma W (hy : NearlyInternalOn y U) : NearlyInternalOn (fun x => (d x).bed.W (y x)) U :=
  h.mix hy Ramp.regular_second _

lemma edge (hy : NearlyInternalOn y U) : NearlyInternalOn (fun x => (d x).bed.edge (y x)) U :=
  h.mix hy Ramp.regular_third _

lemma bump (hy : NearlyInternalOn y U) (i) : NearlyInternalOn (fun x => (d x).bump i (y x)) U :=
  (Ramp.regular_comet _).ni.after (h.coord hy _)

lemma mask (hy : NearlyInternalOn y U) (i) : NearlyInternalOn (fun x => (d x).mask i (y x)) U :=
  Ramp.regular_mask.ni.after (h.coord hy _)

end Sent

end NI

/-- Tight variations of *parameters*, for path families. -/
structure Tempered (a b : Focus) : Prop where
  axis : ‖b.D - a.D‖ ≤ (cap 751)⁻¹
  lens : ‖b.L - a.L‖ ≤ (cap 751)⁻¹
  height : ‖b.r - a.r‖ ≤ ‖B‖ ^ 2 / cap 751

structure Drift (a b : Pulse) : Prop extends Tempered a.f b.f where
  pair : ‖b.χ - a.χ‖ ≤ (cap 751)⁻¹
  offset : ‖b.taper - a.taper‖ ≤ (cap 751)⁻¹

/-- A disc of pulse parameters, with small variation. -/
structure Soft (d : 𝓡 → Pulse) : Prop where
  ok : ∀ z, ‖z‖ < 1 → (d z).OK
  drift : ∀ z, ‖z‖ < 1 → Drift (d 0) (d z)
  disc : Disc d

variable [Separated p]

lemma Tempered.control {a b} (h : Tempered a b) (ha : a.OK) :
    ‖b.D‖ = ‖a.D‖ ∧ ‖b.r‖ = ‖a.r‖ ∧
    ‖J b - J a‖ ≤ (cap 750)⁻¹ ∧ ‖gap b - gap a‖ ≤ (cap 750)⁻¹ := by
  have d : ‖b.D‖ = ‖a.D‖ := by trop [ha.norm, h.axis]
  have r : ‖b.r‖ = ‖a.r‖ := by trop [ha.norm, h.height]
  refine ⟨d, r, ?_, ?_⟩
  · unfold J
    trop [ha.norm, h.axis, d]
  · unfold gap
    trop [ha.norm, h.height, r]

lemma Drift.coord {a b} (h : Drift a b) (ha : a.OK) {x y : 𝓡}
    (hy : ‖y - x‖ ≤ (cap 750)⁻¹) (i) :
    ‖b.coord i y - a.coord i x‖ ≤ (cap 750)⁻¹ := by
  unfold Pulse.coord Pulse.site
  trop [hy, (h.toTempered.control ha.focus).2.2.2]

namespace Ramp
lemma first_lip (b) (x y : 𝓡) : ‖first b x - first b y‖ ≤ ‖x - y‖ := by
  simpa only [mul_one] using ((regular_first b).ni.mono (subset_univ _)).norm_sub_le
    (a := y) (b := x) (fun t _ => (differentiableOn_univ.mp (regular_first b).diff t).hasDerivAt)
    (fun t _ => (jets b t).2.1.norm)
end Ramp

attribute [local trop_rule] Ramp.first_lip

lemma Drift.P {a b} (h : Drift a b) (ha : a.OK) (hb : b.OK) {x y : 𝓡}
    (hy : ‖y - x‖ ≤ (cap 750)⁻¹) :
    ‖b.bed.P y - a.bed.P x‖ ≤ (cap 749)⁻¹ := by
  have h₀ c u : ‖Ramp.first c u‖ ≤ 1 := (Ramp.jets c u).1.norm
  dsimp only [Pulse.bed, Pulse.mix, Pulse.stem, Pulse.shot]
  trop [hy, h.coord ha hy left, h.coord ha hy right, h₀ false x,
    h₀ true (a.coord left x), h₀ true (a.coord right x), (h.toTempered.control ha.focus).2.2.1,
    h.lens, h.pair, h.offset, ha.cost, hb.cost, norm_mono ha.offset.1 ha.offset.2, ha.focus.norm]

namespace Soft
variable {d : 𝓡 → Pulse} (h : Soft d)
include h

lemma burst : Disc (fun z => J (d z).f) := by
  simp only [J, div_eq_mul_inv]
  exact (Disc.const _).mul (h.disc.fst.snd.fst.inv_of_norm_le (fun z hz =>
    ((h.drift z hz).toTempered.control (h.ok 0 (by simp)).focus).1.le))

lemma shot : Disc (fun z => (d z).shot) :=
  h.disc.snd.fst.mul h.burst

lemma stem : Disc (fun z => (d z).stem) :=
  h.shot.sub (h.disc.snd.snd.mul h.disc.fst.snd.snd)

lemma site (i) : Disc (fun z => (d z).site i) := by
  simp only [Pulse.site, gap, mul_inv, div_eq_mul_inv]
  exact (Disc.const _).mul (((Disc.const _).mul
    (h.disc.fst.fst.snd.inv_of_norm_le (fun z hz =>
      ((h.drift z hz).toTempered.control (h.ok 0 (by simp)).focus).2.1.le))).mul (Disc.const _))

variable (y : 𝓡) {v : 𝓡} (hv : ‖v‖ ≤ (cap 750)⁻¹)
include hv

lemma at_coord {g : 𝓡 → 𝓡} (rg : Regular g) {A}
    (jg : ∀ t, JetBound (Ramp.Ball ‖δ‖) g t A) (i) :
    Disc (fun z => g ((d z).coord i (y + z * v))) := by
  have a := (Disc.const i.sign).mul
    ((h.site i).sub (Disc.affine y v))
  exact a.compose_cjet (by trop []) (fun z hz =>
    ((h.drift z hz).coord (h.ok 0 (by simp))
      (by simpa using show ‖z * v‖ ≤ _ from by trop [hv, hz]) i).trans
       (by trop [])) (rg.mono (subset_univ _)) (fun _ _ => jg _)

lemma mix {g} (rg : ∀ b, Regular (g b)) {A}
    (jg : ∀ b t, JetBound (Ramp.Ball ‖δ‖) (g b) t A) (k) :
    Disc (fun z => (d z).mix k g (y + z * v)) := by
  have b := h.at_coord y hv (rg true) (jg true)
  have a : Disc (fun z => g false (y + z * v)) :=
    (BDisc.of_cjet_line isOpen_univ (rg false) (fun _ _ => jg _ _) (by
      show ‖v‖ ≤ _
      trop [hv]) (mapsTo_univ ..)).disc
  exact (h.stem.mul a).sub (h.shot.mul (((Disc.const _).mul (b _)).add ((Disc.const _).mul (b _))))

lemma P : Disc (fun z => (d z).bed.P (y + z * v)) :=
  h.mix y hv Ramp.regular_first (fun _ _ => (Ramp.jets _ _).1) _

lemma W : Disc (fun z => (d z).bed.W (y + z * v)) :=
  h.mix y hv Ramp.regular_second (fun _ _ => (Ramp.jets _ _).2.1) _

lemma edge : Disc (fun z => (d z).bed.edge (y + z * v)) :=
  h.mix y hv Ramp.regular_third (fun _ _ => (Ramp.jets _ _).2.2) _

lemma mask (i) : Disc (fun z => (d z).mask i (y + z * v)) :=
  h.at_coord y hv Ramp.regular_mask Ramp.jet_mask _

omit hv in
lemma bump (i) : Disc (fun z => (d z).bump i y) := by
  simpa only [mul_zero, add_zero] using!
    h.at_coord y (v := 0) (by trop []) (Ramp.regular_comet true) (fun _ => Ramp.jet_comet _) i

end Soft

end PressureFeedback.ShearAmplifier.Cell

end

end OAI.MathematicalPhysics.NavierStokes
