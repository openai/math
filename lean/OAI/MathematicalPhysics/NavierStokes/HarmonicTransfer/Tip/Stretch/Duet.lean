module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Tip.Stretch.ScalarStretchConstruction

/-!
# Scalar stretch analysis and assembling a pair

## The stretch near its center

* Focusing law: exact sharp norms, and jet control at the regular
  scale, with input at that scale mapping to output at scale one.
* Slope through transition: after a full horizontal stretch
  (`J=0`), enough turn angle except very near the center. Quantified
  using logarithmic rates measured in output coordinates.
-/

open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace HarmonicTransfer.Tip.Stretch
open Analysis.AsymptoticField ScalarLine Set Filter Topology
open scoped FastCol
variable [Scale]

/-- Input regular scale. -/
abbrev focus (E x : 𝓡) : ℝ := min 1 (max ‖x‖ ‖E‖⁻¹)

namespace Recipe.Good
open Window

variable {r : Recipe} {E x : 𝓡}

theorem norm_ge (hE : 1 ≤ E) : 1 ≤ ‖E‖ := by ctrop (mode := fine) [hE]
theorem fp (hE : 1 ≤ E) (x) : 0 < focus E x := by
  unfold focus
  trop [norm_ge hE]

variable (h : Good r) (hE : 1 ≤ E)
include h

theorem u_n (E) : ‖r.u E‖ = ‖E‖⁻¹ := by unfold u; trop [h.μn]
theorem chi_jet (x) : JetBound (dirs 1) r.chi x 1 := by
  simpa only [chi, h.broad_n] using jet_pane r.core r.broad x

include hE

theorem root_n (x) : ‖r.root E x‖ = max ‖x‖ ‖E‖⁻¹ := by
  ctrop (mode := fine) [h.root_sq hE x, h.u_n E]

theorem root_jet (x) : JetBound (dirs (focus E x)) (r.root E) x ‖r.root E x‖ := by
  have e : JetBound (dirs (focus E x)) (fun t => t) x (max ‖x‖ ‖E‖⁻¹) :=
    .id (le_max_left ..) (fun _ hv => le_trans hv (min_le_right ..))
  exact ((e.pow 2).add (.const _)).csqrt (h.base_pos hE x)
    (by ctrop (mode := fine) [h.root_sq hE x, h.u_n E])

theorem spike_jet (x) : JetBound (dirs (focus E x)) (r.spike E) x (focus E x)⁻¹ := by
  have c : ‖r.coeff E‖ ≤ 1 := by unfold coeff; trop [h.u_n E, h.μn, norm_ge hE]
  exact (((JetBound.const _).mul ((h.chi_jet _).mono_ball (min_le_left ..))).div
    (h.root_jet hE x) (h.root_pos hE _).ne' le_rfl).mono
    (by trop [c, norm_ge hE, h.root_n hE x])

theorem rate_jet (x) : JetBound (dirs (focus E x)) (r.jumpRate E) x (focus E x)⁻¹ := by
  have p := fp hE x
  rcases le_or_gt (focus E x) ‖r.jL‖ with le | lt
  · have c : ‖r.jump E‖ ≤ 1 := by
      ctrop (mode := fine) [h.jump_nn E, h.jump_le E, h.wn]
    exact ((JetBound.const _).mul ((h.launch.jet_bell _).mono_ball le)).mono (by trop)
  apply JetBound.congr ((JetBound.const 0).mono (by trop))
  rcases le_or_gt (2 * E) r.A with off | on
  · exact Eventually.of_forall fun _ => by simp [jumpRate, h.jump_off off]
  have lx : r.jL + r.jL < |x| := by
    ctrop (mode := fine) [lt, h.jl_n, hE, on, h.ap, h.jl_pos]
  filter_upwards [continuous_abs.continuousAt.eventually (lt_mem_nhds lx)] with y hy
  exact mul_eq_zero_of_right _ (h.launch.bell_zero (le_of_lt hy))

theorem taper_jet (x) : JetBound (dirs 1) (r.taper E) x 1 := by
  have c : ‖r.mass E‖ ≤ 1 := by
    ctrop (mode := fine) [h.mass_nn hE, h.mass_le hE, h.wn]
  have j := h.band.jet_bell x
  rw [h.broad_n] at j
  exact ((JetBound.const _).mul j).mono (by trop)

/-- Sharp jet estimate for the dilation. Note the jump bell at scale `A⁻¹`
is only active when `E` is also large and `x` in the bell support; see
`rate_jet`. -/
theorem d_jet (x) : JetBound (dirs (focus E x)) (r.d E) x (focus E x)⁻¹ :=
  ((((JetBound.const _).add (h.spike_jet hE x)).add (h.rate_jet hE x)).sub
    ((h.taper_jet hE x).mono_ball (min_le_left ..))).mono (by trop [fp hE x])

theorem spike_le_d (x) : r.spike E x ≤ r.d E x :=
  (le_add_of_nonneg_left (by norm_num : (0 : 𝓡) ≤ 2 / 3)).trans (h.d_large hE x)

theorem d_n (x) : ‖r.d E x‖ = (focus E x)⁻¹ := by
  refine le_antisymm (h.d_jet hE x).norm ?_
  rcases lt_or_ge (focus E x) 1 with l | g
  · have core : |x| ≤ r.core := by
      ctrop (mode := fine) [l, h.core_n, h.core_pos]
    have c : ‖r.coeff E‖ = 1 := by unfold coeff; trop [l, h.μn, h.u_n E, norm_ge hE]
    have s : ‖r.spike E x‖ = (focus E x)⁻¹ := by
      rw [spike, h.chi_core core]
      trop [l, h.root_n hE x, c]
    rw [← s]
    exact norm_mono (h.spike_nn hE x) (h.spike_le_d hE x)
  trop [g, h.d_one_le hE x]

theorem f_n_le (x) : ‖r.f E x‖ ≤ max ‖x‖ 1 := by
  rcases le_total r.W |x| with hx | hx
  · rw [h.f_out hE hx]
    exact le_max_left ..
  ctrop (mode := fine) [(h.f_mem hE le_rfl x).mpr hx, h.wn]

/-- In norm, the stretch to the origin agrees with the local dilation. -/
theorem f_n (x) : ‖r.f E x‖ = ‖x‖ * ‖r.d E x‖ := by
  obtain ⟨z, hz, e⟩ := (h.line hE).mvt' 0 x
  rw [f_zero, sub_zero, sub_zero] at e
  have n := h.f_n_le hE x
  rw [e, norm_mul] at n ⊢
  trop [dc_norm_step hz, n, h.d_n hE z, h.d_n hE x, norm_ge hE]

/-!
## Transversality at the end of a dry stretch

Prove `transverse` in three zones. When dry (`J=0`), spatial derivative
of dilation is that of spike plus an infinitesimal error. Spike slopes
down going out, with the weighted lower bound in `spike'_le`.

* Far: dilation of order one, incoming slope turns out, spike derivative
  has helpful sign.
* Middle: spike derivative dominates (even after division by dilation
  squared); `near_shear` uses that the quantity `x*spike` is
  infinitesimal.
* Innermost (`|x| ≤ u`): no slope control requested; explicit lower
  bound on dilation instead.
-/

private theorem root' (x) : HasDerivAt (r.root E) (x / r.root E x) x := by
  apply ((hasDerivAt_csqrt (h.base_pos hE x)).comp x
    (((hasDerivAt_id' x).fun_pow 2).add_const _)).congr_deriv
  change (2 * r.root E x)⁻¹ * _ = _
  norm_num
  ring

private theorem spike' (x) :
    deriv (r.spike E) x =
      r.coeff E * edge r.core r.broad x / r.root E x -
      r.spike E x * x / r.root E x ^ 2 := by
  have chi' : HasDerivAt r.chi (edge r.core r.broad x) x := (pane_line ..).hd x
  have p := h.root_pos hE x
  have d := (chi'.const_mul (r.coeff E)).fun_div (h.root' hE x) p.ne'
  refine (d.congr_deriv ?_).deriv
  rw [spike]
  field_simp

theorem spike'_le (x) :
    r.spike E x * (x ^ 2 / r.root E x ^ 2) ≤ x * -deriv (r.spike E) x := by
  rw [h.spike' hE, neg_sub, mul_sub]
  have neg : x * (r.coeff E * edge r.core r.broad x / r.root E x) ≤ 0 := by
    rw [← mul_div_assoc, mul_comm x, mul_assoc, (h.band.sides _).2.2, neg_mul]
    exact div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (h.coeff_nn hE)
        (neg_nonpos.mpr (mul_nonneg (h.band.bell_mem _).1 (abs_nonneg _))))
      (h.root_pos hE x).le
  linear_combination neg

theorem spike'_sign (x) : 0 ≤ x * -deriv (r.spike E) x :=
  (mul_nonneg (h.spike_nn hE x) (by positivity)).trans (h.spike'_le hE x)

variable (dry : r.J = 0)
include dry

omit h hE in
lemma dry_rep : r.d E = fun y => 1 + r.spike E y - r.taper E y := by
  funext y
  rw [d, jumpRate, jump_dry dry, zero_mul, add_zero]

theorem dry_d (x) : r.d E x ≤ 1 + r.spike E x := by
  rw [dry_rep dry]
  exact sub_le_self _ (h.taper_nn hE _)

theorem dry_d' (x) : deriv (r.d E) x - deriv (r.spike E) x ≺ₐ 1 := by
  have S := mk_line (h.bulge_line hE).regular_d
  have B := mk_line (tail_line r.core r.broad).regular_d
  have e := (((S.hd x).const_add 1).sub ((B.hd x).const_mul (r.mass E))).deriv
  change deriv (fun y => 1 + r.spike E y - r.taper E y) x = _ at e
  rw [dry_rep dry, e, sub_right_comm, sub_self, zero_sub]
  have : r.W ≼ₐ r.broad := by unfold broad; ctrop
  ctrop [this, h.broad_pos, bell'_arch r.core r.broad x, h.mass_dry hE dry]

private theorem far_d (hx : r.μ ≤ |x|) : r.d E x ≼ₐ 1 := by
  have sp : r.spike E x ≼ₐ 1 := by
    rw [spike]
    ctrop [h.coeff_nn hE, h.coeff_le hE, h.chi_nn x, h.chi_le x,
      h.μp, hx, h.root_ge_abs hE x]
  ctrop [sp, h.dry_d hE dry x, h.d_pos hE x]

private theorem far_turn (hx : r.μ ≤ |x|) {s} (hs : 1 ≼ₐ s) (pos : 0 < x * s) :
    r.d E x ^ 2 ≼ₐ (s * r.d E x - deriv (r.d E) x) := by
  have arch : 1 ≼ₐ (s * r.d E x - deriv (r.spike E) x) := by
    have i : x * s * r.d E x ≤ x * (s * r.d E x - deriv (r.spike E) x) := by
      linear_combination h.spike'_sign hE x
    ctrop [pos, hs, i, h.d_ge hE x]
  rw [← sub_sub_sub_cancel_right _ _ (deriv (r.spike E) x)]
  ctrop [arch, h.dry_d' hE dry x, h.far_d hE dry hx]

omit hE dry in
private theorem coeff_ge (he : 2 ≤ E) : r.μ / 2 ≤ r.coeff E := by
  have : r.u E ≤ r.μ / 2 := div_le_div_of_nonneg_left h.μp.le (by norm_num) he
  rw [coeff, le_sub_comm, sub_half]
  exact this

omit dry in
theorem inner_d (he : 2 ≤ E) (hx : |x| ≤ r.u E) : E / 4 ≤ r.d E x := by
  refine le_trans ?_ (h.spike_le_d hE x)
  rw [spike, h.chi_core (hx.trans ((h.u_le hE).trans h.μ_core.le)), mul_one]
  have rt := (h.root_le hE x).trans (add_le_add_left hx _)
  apply le_trans _ (div_le_div₀ (h.coeff_nn hE) (h.coeff_ge he) (h.root_pos hE x) rt)
  apply le_of_eq
  rw [u, ← two_mul]
  field_simp [(zero_lt_one.trans_le hE).ne', h.μp.ne']
  norm_num

private theorem near_shear (he : 2 ≤ E) (lo : r.u E ≤ |x|) (hi : |x| ≤ r.μ) :
    r.d E x ^ 2 ≺ₐ deriv (r.spike E) x := by
  have rx : r.root E x ≼ₐ x := by
    ctrop [h.root_pos hE x, h.root_le hE x, lo, h.up hE]
  have xr := h.root_ge_abs hE x
  have s : 1 ≼ₐ r.spike E x ∧ r.spike E x * x ≼ₐ r.μ := by
    rw [spike, h.chi_core (hi.trans h.μ_core.le)]
    constructor
    · ctrop [rx, hi, h.coeff_ge he, h.μp, h.root_pos hE x]
    · ctrop [xr, h.coeff_nn hE, h.coeff_le hE]
  have ds : r.d E x ≼ₐ r.spike E x := by
    ctrop [s.1, h.dry_d hE dry x, h.d_pos hE x]
  have m : r.μ ≺ₐ 1 := by ctrop [h.oμ, h.wp, h.w_le]
  ctrop [h.spike'_le hE x, h.spike_nn hE x, rx, h.root_pos hE x,
    s.1, s.2, ds, m]

/-- If `s` is the input gap's logarithmic derivative (at input stretch
coordinate `x`), the output logarithmic derivative (with respect to
output stretch coordinate) is `(s*d-d')/d^2`. The hypotheses on `s`
guarantee this is at least order one except in the central zone, where
instead we have essentially maximal expansion. -/
theorem transverse (he : 2 ≤ E) {s} (hs : s ≼ₐ 1)
    (out : r.μ ≤ |x| → 1 ≼ₐ s ∧ 0 < x * s) :
    r.d E x ^ 2 ≼ₐ (s * r.d E x - deriv (r.d E) x) ∨ E / 4 ≤ r.d E x := by
  rcases le_total r.μ |x| with hx | hx
  · exact .inl (h.far_turn hE dry hx (out hx).1 (out hx).2)
  rcases le_total |x| (r.u E) with lo | lo
  · exact .inr (h.inner_d hE he lo)
  left
  ctrop [h.near_shear hE dry he lo hx, h.dry_d' hE dry x, h.d_ge hE x, hs]

end Recipe.Good

/-!
## Scalar stretch transitions

Use a scalar stretch on a *pair* of disjoint intervals and identity
elsewhere. All such maps are diffeomorphisms. We often describe jets
at a point by its origin (input point).

Between two expansion stages, consider the *backward* scalar map,
going from the more to the less expanded coordinate. Its derivative
has relative jet bounds at unit scale. This transition is also the
ingredient of the generating function for global compact maps.
-/

open Function

theorem line_joint {X : Type} {X₀ : ℕ → Type} [Model X X₀]
    [NormedAddCommGroup X] [NormedSpace 𝓡 X]
    {f d : X → 𝓡 → 𝓡} (h : ∀ x, Line (f x) (d x)) (r : Regular (uncurry f)) : Regular (uncurry d) :=
  (r.cd uniqueDiffOn_univ (0, 1)).congr (fun p _ =>
    ((h p.1).hd p.2).unique (hasDerivAt_dirDerivWithin_right r.atPoint.diff))

/-- The same `Recipe` running in parallel at two centers. -/
structure Duet where
  r : Recipe
  c : Bool → 𝓡

namespace Duet
variable (p : Duet)

structure Good : Prop extends Recipe.Good p.r where
  apart : 2 * p.r.W < |p.c true - p.c false|

/-- Away from the other center's support. -/
def uses (b : Bool) (x : 𝓡) : Prop := p.r.W < |x - p.c (!b)|

/-- Stretch at expansion stage `E`. -/
def φ (E x : 𝓡) :=
  x + (p.r.f E (x - p.c true) - (x - p.c true)) +
      (p.r.f E (x - p.c false) - (x - p.c false))

/-- Dilation of the stretch. -/
def ρ (E x : 𝓡) :=
  p.r.d E (x - p.c true) + p.r.d E (x - p.c false) - 1

/-- Map taking stage `F` back to stage `E`. -/
def back (E F y : 𝓡) := p.φ E (invFun (p.φ F) y)
/-- Dilation of the map back. -/
def rate (E F y : 𝓡) :=
  p.ρ E (invFun (p.φ F) y) * (p.ρ F (invFun (p.φ F) y))⁻¹

namespace Good
variable {p : Duet} {E F x : 𝓡} {b : Bool}

theorem uses_open (hu : p.uses b x) : ∀ᶠ y in 𝓝 x, p.uses b y :=
  ((continuous_id.sub continuous_const).abs.continuousAt.eventually (lt_mem_nhds hu))

theorem chart_of {a} (hx : |x - p.c b| ≤ a)
    (r : p.r.W + a < |p.c true - p.c false|) : p.uses b x := by
  have l : p.r.W + a < |p.c b - p.c (!b)| := by
    cases b
    · rw [abs_sub_comm]; exact r
    · exact r
  rw [abs_sub_comm] at hx
  unfold uses
  linarith [abs_sub_le (p.c b) x (p.c (!b))]

variable (h : Good p)
include h

theorem use (hx : |x - p.c b| ≤ p.r.W) : p.uses b x :=
  chart_of hx (by rw [← two_mul]; exact h.apart)

theorem chart (x) : ∃ b, p.uses b x := by
  rcases le_or_gt |x - p.c true| p.r.W with le | gt
  · exact ⟨_, h.use le⟩
  exact ⟨false, gt⟩

theorem ρ_eq (E) (hu : p.uses b x) : p.ρ E x = p.r.d E (x - p.c b) := by
  have e := h.toGood.d_out E (le_of_lt hu)
  cases b <;> simp only [Bool.not_true, Bool.not_false] at e <;> rw [ρ, e] <;> ring

section
variable {X : Type} {X₀ : ℕ → Type} [Model X X₀]
  [NormedAddCommGroup X] [NormedSpace 𝓡 X] [ModelVectorSpace X X₀] [FiniteDimensional 𝓡 X]
  {e g : X → 𝓡}

theorem regular_φ (re : Regular e) (rg : Regular g) (ge : ∀ x, 1 ≤ e x) :
    Regular fun x => p.φ (e x) (g x) := by
  have sub b := rg.sub (.const (p.c b))
  have term b := (h.toGood.regular_f re (sub b) ge).sub (sub b)
  exact (rg.add (term true)).add (term false)

end

theorem φ_one (x) : p.φ 1 x = x := by simp [φ, h.toGood.f_one]
theorem ρ_one (x) : p.ρ 1 x = 1 := by simp [ρ, h.toGood.d_one]
theorem ρ_out (E) (hx : ∀ b, p.r.W ≤ |x - p.c b|) : p.ρ E x = 1 := by
  simp [ρ, h.toGood.d_out E (hx _)]

variable (hE : 1 ≤ E)
include hE

theorem φ_eq (hu : p.uses b x) : p.φ E x = p.c b + p.r.f E (x - p.c b) := by
  have e := h.toGood.f_out hE (le_of_lt hu)
  cases b <;> simp only [Bool.not_true, Bool.not_false] at e <;> rw [φ, e] <;> ring

theorem φ_out (hx : ∀ b, p.r.W ≤ |x - p.c b|) : p.φ E x = x := by
  simp [φ, h.toGood.f_out hE (hx _)]

theorem ρ_ge (x) : 2 / 3 ≤ p.ρ E x := by
  obtain ⟨b, hu⟩ := h.chart x
  rw [h.ρ_eq _ hu]
  exact h.toGood.d_ge hE _

theorem shift (x) : |p.φ E x - x| ≤ 2 * p.r.W := by
  obtain ⟨b, hu⟩ := h.chart x
  rw [h.φ_eq hE hu, add_comm, ← sub_sub_eq_add_sub]
  rcases le_total p.r.W |x - p.c b| with hx | hx
  · rw [h.toGood.f_out hE hx, sub_self, abs_zero]
    exact (mul_pos zero_lt_two h.wp).le
  rw [two_mul]
  exact (abs_sub _ _).trans (add_le_add ((h.toGood.f_mem hE le_rfl _).mpr hx) hx)

theorem disp (x) : ‖p.φ E x - x‖ ≤ 1 := by
  ctrop (mode := fine) [h.shift hE x, h.wn]

theorem road : Road (p.φ E) (p.ρ E) := by
  refine Line.road ⟨h.regular_φ (.const E) .id (fun _ => hE), fun x => ?_⟩
    (fun x => lt_of_lt_of_le (by norm_num) (h.ρ_ge hE x)) (h.disp hE)
  obtain ⟨b, hu⟩ := h.chart x
  rw [h.ρ_eq E hu]
  refine ((HasDerivAt.comp_sub_const x (p.c b) ((h.toGood.line hE).hd _)).const_add
    (p.c b)).congr_of_eventuallyEq ?_
  exact (uses_open hu).mono (fun _ hy => h.φ_eq hE hy)

theorem ρ_hi (x) : ‖p.ρ E x‖ ≤ ‖E‖ := by
  obtain ⟨b, hu⟩ := h.chart x
  rw [h.ρ_eq _ hu, h.toGood.d_n hE]
  trop [Recipe.Good.norm_ge hE]

theorem jet_ρ (x) : JetBound (dirs ‖p.ρ E x‖⁻¹) (p.ρ E) x ‖p.ρ E x‖ := by
  obtain ⟨b, hu⟩ := h.chart x
  rw [h.ρ_eq _ hu, h.toGood.d_n hE, inv_inv]
  refine JetBound.congr ((h.toGood.d_jet hE (x - p.c b)).comp (f := fun y => y - p.c b)
    ((PositiveOrderJetBound.id_box x (Recipe.Good.fp hE _).le).sub_const (p.c b))) ?_
  exact (uses_open hu).mono fun _ hy => h.ρ_eq _ hy

theorem jet_φ (x) : PositiveOrderJetBound (dirs ‖p.ρ E x‖⁻¹) (p.φ E) x (dirs 1) :=
  (h.road hE).jetNorm_unit (h.jet_ρ hE x)

theorem back_φ (F) (x) : p.back F E (p.φ E x) = p.φ F x := by
  rw [back, (h.road hE).left]

theorem rate_φ (F) (x) : p.rate F E (p.φ E x) = p.ρ F x / p.ρ E x := by
  rw [rate, (h.road hE).left, div_eq_mul_inv]

theorem back_same (x) : p.back E E x = x := (h.road hE).right x

theorem rate_same (x) : p.rate E E x = 1 :=
  mul_inv_cancel₀ ((h.road hE).pos _).ne'

theorem back_road (hF : 1 ≤ F) : Road (p.back E F) (p.rate E F) :=
  (h.road hE).comp (h.road hF).inverse

theorem back_out (hF : 1 ≤ F) (hx : ∀ b, p.r.W ≤ |x - p.c b|) : p.back E F x = x := by
  simpa [h.φ_out hE hx, h.φ_out hF hx] using h.back_φ hF E x

omit hE in
theorem rate_out (E) (hF : 1 ≤ F) (hx : ∀ b, p.r.W ≤ |x - p.c b|) : p.rate E F x = 1 := by
  simpa [h.ρ_out _ hx, h.φ_out hF hx] using h.rate_φ hF E x

omit hE in
theorem rate_as_ratio (E F y) : ∃ x, p.rate E F y = p.r.d E x / p.r.d F x := by
  obtain ⟨b, hu⟩ := h.chart (invFun (p.φ F) y)
  rw [rate, h.ρ_eq E hu, h.ρ_eq F hu, ← div_eq_mul_inv]
  exact ⟨_, rfl⟩

section
variable (hF : E ≤ F)
include hF

theorem rate_le (y) : p.rate E F y ≤ 1 + p.r.W / 2 := by
  obtain ⟨x, r⟩ := h.rate_as_ratio E F y
  rw [r]
  exact h.toGood.ratio hE hF _

theorem rate_hi (y) : ‖p.rate E F y‖ ≤ 1 := by
  ctrop (mode := fine) [h.wn, h.rate_le hE hF y, (h.back_road hE (hE.trans hF)).pos y]

theorem rate_lo (y) : ‖E / F‖ ≤ ‖p.rate E F y‖ := by
  obtain ⟨x, r⟩ := h.rate_as_ratio E F y
  rw [r, norm_div, norm_div, h.toGood.d_n hE, h.toGood.d_n (hE.trans hF)]
  ctrop (mode := fine) [hE, hF]

/-- The dilation going backward has bounded relative jet in the more expanded
coordinate. Indeed, this dilation is a ratio of two dilations in input
coordinates, each controlled at the finer of the two input focusing scales.
Inverting the stretch also respects this scale. -/
theorem jet_rate (y) : JetBound (dirs 1) (p.rate E F) y ‖p.rate E F y‖ := by
  have hf := hE.trans hF
  let x := invFun (p.φ F) y
  have j := (h.road hf).jetNorm_inv y (h.jet_φ hf x)
  have le : ‖p.ρ F x‖⁻¹ ≤ ‖p.ρ E x‖⁻¹ := by
    have i : ‖p.ρ E x * (p.ρ F x)⁻¹‖ ≤ 1 := h.rate_hi hE hF y
    trop [i, (h.road hE).norm_pos x]
  have je := ((h.jet_ρ hE x).mono_ball le).comp (f := invFun (p.φ F)) j
  have jf := (h.jet_ρ hf x).comp (f := invFun (p.φ F)) j
  rw [rate, norm_mul, norm_inv]
  exact je.mul (jf.inv ((h.road hf).pos _).ne' le_rfl)

theorem jet_back (y) : PositiveOrderJetBound (dirs 1) (p.back E F) y (dirs 1) :=
  (h.back_road hE (hE.trans hF)).jetNorm_map (h.jet_rate hE hF y)
    (by trop [h.rate_hi hE hF y]) zero_le_one

theorem jet_back_sub (y) : JetBound (dirs 1) (fun y => p.back E F y - y) y 1 := by
  refine PositiveOrderJetBound.cjet
    ((h.jet_back hE hF y).sub (.id_box y zero_le_one) fun _ ha _ hb => um_sub ha hb) ?_
  obtain ⟨x, rfl⟩ := (h.road (hE.trans hF)).surj y
  rw [h.back_φ (hE.trans hF)]
  exact um_trans' (h.disp hE x) (h.disp (hE.trans hF) x)

end

omit hE

section
variable {X : Type} {X₀ : ℕ → Type} [Model X X₀]
  [NormedAddCommGroup X] [NormedSpace 𝓡 X] [ModelVectorSpace X X₀] [FiniteDimensional 𝓡 X]
  {e f : X → 𝓡} (re : Regular e) (rf : Regular f) (ge : ∀ x, 1 ≤ e x) (gf : ∀ x, 1 ≤ f x)
include re rf ge gf

theorem regular_back :
    Regular fun q : X × 𝓡 => p.back (e q.1) (f q.1) q.2 :=
  h.regular_φ (re.after RegularOn.id.fst)
    (Road.regular_joint (F := fun x => p.φ (f x))
      (h.regular_φ (rf.after RegularOn.id.fst) RegularOn.id.snd (fun x => gf x.1))
      (D := fun x => p.ρ (f x)) (fun x => h.road (gf x)))
    (fun _ => ge _)

theorem regular_rate :
    Regular fun q : X × 𝓡 => p.rate (e q.1) (f q.1) q.2 :=
  line_joint (fun x => (h.back_road (ge x) (gf x)).toLine) (h.regular_back re rf ge gf)

end

end Good
end Duet
end HarmonicTransfer.Tip.Stretch

end

end OAI.MathematicalPhysics.NavierStokes
