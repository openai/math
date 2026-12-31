module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.TieGlazierDeck
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.FourierFrequency
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Budget.BudgetOps
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsMatrix
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.APITieResponse
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.Glaze
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsGalaxyYears
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.SatBound
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.VGrow

/-!
# Displacement and parameter derivatives in the axial estimate

In the ray kernel arguments (ADS Xray), the cap geometry is used even when
differentiating a symbol, e.g. as the high-frequency direction changes. We can
differentiate a parameter at a cost of the inverse aperture, a *tilt* in the
kernel estimate. This file explains the resulting bounds starting from joint jets.

* `Scope` sets up the scales and a direction. The peak is (k^4) times
  isotropic cubic decay and additional rapid thin-tail decay.
* `Seed` describes a multiplying symbol. Its `vibrate` kernel and displacement
  derivative are controlled at the peak rate; paying a tilt on symbols or
  taking a parameter derivative costs an extra factor (1+k|d|).
* `Ctrl` is an estimate with an accompanying difference estimate. `Twins`
  organizes this for the seeds.

We produce axial kernel estimates at the chart-frequency level.
See ADS Xflat (cap multipliers) and Xray (phase primitive).

The parameter jet test `Ribbon` below is arranged for applying
`twins_of`, in particular with *one additional instance* of the solder
parameter varied at unit scale, not at aperture scale, for interpolating
in the background. We prove that it induces a cap test in the frame frequencies.

We then apply to localized kernels (calling the operation `varnish`;
using it at given source parameters on
these symbols is called `art`). Differentiating such an expression at the
source along a ray, the term of top order is `front`, from differentiating
the phase. The derivative along another ray at the target costs no parameter
jet, and if the ray tangents are close then its top term is close to minus
`front`, even in the thin peak regime.

* `Bench.bare_coat` etc.: the bare response and each of the symbols
  for decomposing the residuals (from ADS Xflat algebra) fit the test.
* `Scope` at a `Site`: chart coordinates vs. the final kernel majorant
  (including `thin`, which we can pay simply from wall decay in chart
  coordinates).
* `Stroke.along`, `Stroke.first`: derivative estimates.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.Glazier

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix Ultra.Grow Ultra.JGrow

open Ultra RM Years Action Matrix
open scoped Matrix.Norms.Elementwise ContDiff
open scoped FastInstances FastInstances.Normed FastInstances.Elementwise

sb_fix_matrix

section

open Filter Micro
open scoped Topology

variable {E F G H : Type}

/-! ## Vibrations with bounded frequencies -/

def Edge [Zero F] (A : V 4 → F) (r : ℝ) : Prop :=
  ∀ ξ, r < ‖ξ‖ → A ξ = 0

def BFreq [Zero F] (A : V 4 → F) : Prop :=
  ∃ r, Edge A r

lemma BFreq.of [Zero F] {A : V 4 → F} {r : ℝ} (h : Edge A r) : BFreq A := ⟨r, h⟩

lemma BFreq.mono [Zero F] [Zero G] {A : V 4 → F} {B : V 4 → G} (h : BFreq A)
    (hb : ∀ ξ, A ξ = 0 → B ξ = 0) : BFreq B :=
  let ⟨r, h⟩ := h
  ⟨r, fun ξ hg => hb ξ (h ξ hg)⟩

lemma BFreq.add [AddZeroClass F] {A B : V 4 → F} (h : BFreq A) (g : BFreq B) :
    BFreq (fun ξ => A ξ + B ξ) :=
  let ⟨r, h⟩ := h
  let ⟨s, g⟩ := g
  ⟨max r s, fun ξ hξ => by
    obtain ⟨ha, hb⟩ := max_lt_iff.mp hξ
    simp only [h _ ha, g _ hb, add_zero]⟩

lemma BFreq.sub [AddGroup F] {A B : V 4 → F} (h : BFreq A) (g : BFreq B) :
    BFreq (fun ξ => A ξ - B ξ) := by
  simp only [sub_eq_add_neg]
  exact h.add (g.mono (by intros; simp_all))

section
variable [NormedAddCommGroup F] [NormedSpace ℂ F]
    {A B : V 4 → F} {r : ℝ}

lemma Edge.vibrate (h : Edge A r) (d : V 4) :
    vibrate d A = ∑ l ∈ freqBall 4 r, osc l d • A (freq l) :=
  tsum_eq_sum fun _ hn => by rw [h _ (not_le.mp <| mt mem_freqBall.mpr hn), smul_zero]

lemma BFreq.sum (h : BFreq A) (d : V 4) :
    Summable (fun l => osc l d • A (freq l)) :=
  let ⟨r, h⟩ := h
  summable_of_ne_finset_zero (s := freqBall 4 r) fun _ hn => by
    rw [h _ (not_le.mp <| mt mem_freqBall.mpr hn), smul_zero]

lemma vibrate_add (h : BFreq A) (g : BFreq B) (d : V 4) :
    vibrate d (fun ξ => A ξ + B ξ) = vibrate d A + vibrate d B := by
  simp only [vibrate, smul_add]
  exact (h.sum d).tsum_add (g.sum d)

lemma vibrate_sub (h : BFreq A) (g : BFreq B) (d : V 4) :
    vibrate d (fun ξ => A ξ - B ξ) = vibrate d A - vibrate d B := by
  simp only [vibrate, smul_sub]
  exact (h.sum d).tsum_sub (g.sum d)

lemma vibrate_zero (d : V 4) : vibrate d (fun _ => (0 : F)) = 0 := by simp [vibrate]

lemma vibrate_map [NormedAddCommGroup G] [NormedSpace ℂ G]
    (h : BFreq A) (L : F →ₗ[ℂ] G) (d : V 4) :
    vibrate d (fun ξ => L (A ξ)) = L (vibrate d A) := by
  obtain ⟨r, h⟩ := h
  have hh : Edge (fun ξ => L (A ξ)) r := fun ξ hr => by simp [h _ hr]
  rw [hh.vibrate, h.vibrate, map_sum]
  simp only [map_smul]

/-- The phase multiplier. -/
def tone (A : V 4 → F) (v ξ : V 4) : F :=
  (Complex.I * (ξ ⬝ᵥ v : ℝ)) • A ξ

lemma Edge.tone (h : Edge A r) (v : V 4) : Edge (tone A v) r :=
  fun _ hr => by unfold Glazier.tone; rw [h _ hr, smul_zero]

lemma BFreq.tone (h : BFreq A) (v : V 4) : BFreq (tone A v) :=
  let ⟨r, h⟩ := h
  ⟨r, h.tone v⟩

lemma tone_add (v w ξ : V 4) : tone A (v+w) ξ = tone A v ξ + tone A w ξ := by
  simp only [tone, dotProduct_add, Complex.ofReal_add, mul_add, add_smul]

variable [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F]

lemma BFreq.cd (h : BFreq A) : ContDiff ℝ ∞ (fun d => vibrate d A) := by
  obtain ⟨_, h⟩ := h
  simp only [h.vibrate]
  exact ContDiff.sum fun _ _ => (contDiff_osc _).smul contDiff_const

end

section
variable [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {A B : E → V 4 → F} {r : ℝ}

/-- Local finiteness in a smooth parameter (centered at 0). -/
structure Plays (A : E → V 4 → F) : Prop where
  supp : ∃ r, ∀ᶠ z in 𝓝 0, Edge (A z) r
  cd (ξ : V 4) : ContDiffAt ℝ ∞ (fun z => A z ξ) 0

def pulse (A : E → V 4 → F) (v : E) (ξ : V 4) : F :=
  fderiv ℝ (fun z => A z ξ) 0 v

lemma pulse_zero : pulse A 0 = fun _ => 0 := funext fun _ => map_zero _

lemma dimmed_pulse (h : ∀ᶠ z in 𝓝 0, Edge (A z) r) (v : E) : Edge (pulse A v) r := by
  intro ξ hr
  have : (fun z => A z ξ) =ᶠ[𝓝 0] fun _ => 0 := h.mono fun _ h => h _ hr
  simp [pulse, this.fderiv_eq]

lemma Plays.lit (h : Plays A) : BFreq (A 0) :=
  let ⟨r, h⟩ := h.supp
  ⟨r, h.self_of_nhds⟩

lemma Plays.litPulse (h : Plays A) (v : E) : BFreq (pulse A v) :=
  let ⟨r, h⟩ := h.supp
  ⟨r, dimmed_pulse h _⟩

variable [NormedSpace ℂ F]

lemma shift_pulse (h : Plays A) (g : Plays B) (d : V 4) (v w : E) :
    vibrate d (pulse A v) - vibrate d (pulse B w) =
      vibrate d (pulse (fun z ξ => A z ξ - B z ξ) v) + vibrate d (pulse B (v-w)) := by
  have he : pulse (fun z ξ => A z ξ - B z ξ) v = fun ξ => pulse A v ξ - pulse B v ξ :=
    funext fun ξ => by
      rw [pulse, fderiv_fun_sub ((h.cd _).differentiableAt (by simp))
        ((g.cd _).differentiableAt (by simp))]; rfl
  have hf : pulse B (v-w) = fun ξ => pulse B v ξ - pulse B w ξ :=
    funext fun ξ => map_sub _ _ _
  rw [he, hf, vibrate_sub (h.litPulse _) (g.litPulse _), vibrate_sub (g.litPulse _) (g.litPulse _)]
  abel

variable [IsScalarTower ℝ ℂ F]

lemma Plays.smooth (h : Plays A) (d : V 4) :
    ContDiffAt ℝ ∞ (fun p : E × V 4 => vibrate p.2 (A p.1)) (0, d) := by
  obtain ⟨r, hr⟩ := h.supp
  refine (show ContDiffAt ℝ ∞ (fun p : E × V 4 =>
    ∑ l ∈ freqBall 4 r, osc l p.2 • A p.1 (freq l)) (0, d) from ?_).congr_of_eventuallyEq ?_
  · exact ContDiffAt.sum fun _ _ =>
      ((contDiff_osc _).contDiffAt.comp _ contDiffAt_snd).smul
        ((h.cd _).comp (f := Prod.fst) (0, d) contDiffAt_fst)
  · filter_upwards [(continuousAt_fst (p := (0, d))).eventually hr] with _ hh
    exact hh.vibrate _

lemma Plays.move (h : Plays A) {z : ℝ → E} {v : E} {d : ℝ → V 4} {w : V 4} {t : ℝ}
    (hz : HasDerivAt z v t) (hz0 : z t = 0) (hd : HasDerivAt d w t) :
    HasDerivAt (fun τ => vibrate (d τ) (A (z τ)))
      (vibrate (d t) (pulse A v) + vibrate (d t) (tone (A 0) w)) t := by
  obtain ⟨r, hr⟩ := h.supp
  rw [(dimmed_pulse hr v).vibrate, (hr.self_of_nhds.tone w).vibrate, ← Finset.sum_add_distrib]
  have hc : Tendsto z (𝓝 t) (𝓝 0) := hz0 ▸ hz.continuousAt
  apply HasDerivAt.congr_of_eventuallyEq _ ((hc.eventually hr).mono fun _ hh => hh.vibrate _)
  apply HasDerivAt.fun_sum
  intro l _
  have ho := ((contDiff_osc (k := ∞) l).differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t hd
  have hb := ((h.cd (freq l)).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq t hz hz0.symm
  refine (ho.smul hb).congr_deriv ?_
  simp only [Function.comp_apply, hz0, tone, pulse, smul_smul]
  unfold osc; rw [fderiv_cis_dot, mul_comm _ (cis _)]

end

/-! ## Axial kernels -/

structure Scope where
  b : Budget
  k : Hy ℝ
  a : Hy ℝ
  π : Hy (V 4)
  scales : CapScales k a
  unit : ‖π‖ ≐ 1
  log : Real.log (2 + k) ≲[b] 1

namespace Scope

variable (s : Scope)

def gap (ξ : Hy (V 4)) : Hy ℝ :=
  s.a + axisGap (s.k⁻¹ • ξ) s.π

lemma gap_pos (ξ : Hy (V 4)) : Ev (0 < s.gap ξ) :=
  s.scales.a_pos.mono fun h => add_pos_of_pos_of_nonneg h (norm_nonneg _)

lemma gap_sm {ξ : Hy (V 4)} (h : ‖ξ‖ ≲ s.k) : s.gap ξ ≲ 1 := by
  have hg := Deck.gap_small (s.k⁻¹ • ξ) s.π
  simp only [norm_smul, Real.norm_eq_abs] at hg
  unfold gap
  ugrow [hg, h, s.scales.a_pos, s.scales.a_le]

def peak (j : ℕ) (d : Hy (V 4)) : Hy ℝ :=
  s.k ^ 4 / ((1 + s.k * ‖d‖) ^ 3 * (1 + s.k * s.a * ‖d‖ + s.k * |s.π ⬝ᵥ d|) ^ j)

abbrev W := ℝ × V 4

def launch (ξ : Hy (V 4)) : Hy (W → V 4) :=
  fun w => ξ + (s.k * w.1) • s.π + (s.k * s.gap ξ) • w.2

lemma launch_jet {ξ : Hy (V 4)} (h : ‖ξ‖ ≲ s.k) :
    CapJet s.b s.k (s.launch ξ) := by
  unfold launch
  jgrow [h, s.unit, s.gap_sm h]

lemma launch_zero (ξ : Hy (V 4)) : Ev (s.launch ξ 0 = ξ) :=
  .of_forall (by simp [launch])

variable [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F]
    [IsScalarTower ℝ ℂ F] [FiniteDimensional ℝ F]

lemma axial [StirAPI] {t : ℕ} {B : Hy ℝ} {d : Hy (V 4)} {A : Hy (V 4 → F)}
    (hs : ∃ C : ℝ, Ev (Edge A (C * s.k)))
    (ha : ∀ ξ : Hy (V 4), ‖ξ‖ ≲ s.k →
      CapJet s.b (B / s.gap ξ ^ t) (fun w => A (s.launch ξ w)))
    (ht : t ≤ 3) (hd : Ev (‖d‖ ≤ 0.9)) (j : ℕ) :
    ‖vibrate d A‖ ≲[s.b] B * (1 + s.k * ‖d‖) ^ t * s.peak j d := by
  apply (StirAPI.axial s.scales hd s.unit ht hs ha j).trans
  have hx : Ev (0 < 1 + s.k * ‖d‖) := s.scales.k_pos.mono fun h => by positivity
  simp only [peak]

  have p : Ev ((1+s.k*‖d‖) ^ (3-t) * (1+s.k*‖d‖)^t = (1+s.k*‖d‖)^3) :=
    .of_forall (pow_sub_mul_pow _ ht)
  ugrow [p, hx, s.log]

end Scope

open Scope

section
variable [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- An axial symbol with tilt t. -/
structure Seed (s : Scope) (t : ℕ) (B : Hy ℝ) (A : Hy (E → V 4 → F)) : Prop where
  supp : PackedFreq s.k A
  jet (ξ : Hy (V 4)) (hξ : ‖ξ‖ ≲ s.k) :
    CapJet s.b (B / s.gap ξ ^ t)
      (fun w : E × W => A (s.gap ξ • w.1) (s.launch ξ w.2))

namespace Seed

variable {s : Scope} {t : ℕ} {B : Hy ℝ} {A : Hy (E → V 4 → F)}
    {d : Hy (V 4)}

lemma plays (h : Seed s t B A) : Ev (Plays A) := by
  obtain ⟨C, hs⟩ := h.supp
  suffices hd : Ev (∀ ξ, ContDiffAt ℝ ∞ (fun z => A z ξ) 0) from
    (hs.and hd).mono fun q => ⟨⟨_, q.1⟩, q.2⟩
  rw [ev_forall]
  intro ξ
  by_cases hξ : ‖ξ‖ ≲ s.k
  · filter_upwards [(h.jet ξ hξ).sm, s.launch_zero ξ, s.gap_pos ξ] with i hh hz hg

    have hcd : ContDiffAt ℝ ∞ (fun z : E => ((s.gap ξ)⁻¹ • z, (0 : W))) 0 :=
      (contDiffAt_const.smul contDiffAt_id).prodMk contDiffAt_const
    let L (w : E × W) := A (s.gap ξ • w.1) (s.launch ξ w.2)
    have hj := ContDiffAt.comp (g := L) _ (by simp only [smul_zero]; exact hh) hcd
    simpa only [Function.comp_def, L, smul_smul, mul_inv_cancel₀ hg.ne', one_smul, hz] using hj
  · have hz : Ev (C * s.k < ‖ξ‖) := by ugrow [hξ]
    filter_upwards [hs, hz] with i hh hz
    exact contDiffAt_const.congr_of_eventuallyEq (hh.mono fun _ hh => hh ξ hz)

private lemma supp0 (h : Seed s t B A) : ∃ C : ℝ, Ev (Edge (A 0) (C * s.k)) :=
  let ⟨C, hs⟩ := h.supp
  ⟨C, hs.mono fun h => h.self_of_nhds⟩

private lemma zero_left (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (b : Budget) :
    CapJet b 1 (fun w : W => ((0 : E), w)) :=
  JAt.zero.prodMk (JAt.id .norm_zero_bound)

private lemma jet0 (h : Seed s t B A) {ξ : Hy (V 4)} (hξ : ‖ξ‖ ≲ s.k) :
    CapJet s.b (B / s.gap ξ ^ t) (fun w => A 0 (s.launch ξ w)) := by
  simpa only [smul_zero] using (zero_left E s.b).comp_left (h.jet _ hξ)

private lemma fderiv_scaled {g : ℝ} (hg : 0 < g) (v : E)
    (A : E → V 4 → F) (l : W → V 4)
    (hh : ContDiffAt ℝ ∞ (fun p : E × W => A (g • p.1) (l p.2)) 0) :
    ∀ᶠ w in 𝓝 0, pulse A v (l w) =
      fderiv ℝ (fun p : E × W => A (g • p.1) (l p.2)) (0, w) (g⁻¹ • v, 0) := by
  have ht : Tendsto (fun w : W => ((0 : E), w)) (𝓝 0) (𝓝 0) := tendsto_const_nhds.prodMk_nhds tendsto_id
  filter_upwards [ht.eventually ((hh.of_le (m := 1) (by simp)).eventually (by simp))] with w hw
  let L (p : E × W) := A (g • p.1) (l p.2)
  let f (z : E) := (g⁻¹ • z, w)
  have h0 : f 0 = (0, w) := by simp [f]
  have hj : DifferentiableAt ℝ L (f 0) := h0.symm ▸ hw.differentiableAt (by simp)
  have hd := hj.hasFDerivAt.comp (f := f) 0 (((hasFDerivAt_id _).const_smul g⁻¹).prodMk
    (hasFDerivAt_const _ _))
  have : L ∘ f = fun z => A z (l w) := by
    funext z; simp [L, f, smul_smul, hg.ne']
  rw [this, h0] at hd
  rw [pulse, hd.fderiv]
  rfl

private lemma jetPulse (h : Seed s 0 B A) (v : Hy E) {ξ : Hy (V 4)} (hξ : ‖ξ‖ ≲ s.k) :
    CapJet s.b (B * ‖v‖ / s.gap ξ) (fun w => pulse A v (s.launch ξ w)) := by
  have hj := h.jet ξ hξ
  simp only [pow_zero, div_one] at hj
  have hc : CapJet s.b (‖v‖ / s.gap ξ) (fun _ : W => ( (s.gap ξ)⁻¹ • v, (0 : W))) := by
    refine (JAt.const ?_).prodMk .zero
    simp only [norm_smul, Real.norm_eq_abs]
    ugrow []
  refine ((((zero_left E s.b).comp_left hj.fderiv).clm_apply hc).mono ?_).congr ?_
  · ugrow []
  · filter_upwards [s.gap_pos ξ, hj.sm] with _ hg hh
    exact fderiv_scaled hg _ _ _ hh

variable [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F] [FiniteDimensional ℝ F] [StirAPI]

lemma size (h : Seed s 0 B A) (hd : Ev (‖d‖ ≤ 0.9)) (j : ℕ) :
    ‖vibrate d (A 0)‖ ≲[s.b] B * s.peak j d := by
  simpa only [pow_zero, mul_one] using s.axial h.supp0 (fun _ => h.jet0) (by decide) hd j

lemma tilt (h : Seed s 1 B A) (hd : Ev (‖d‖ ≤ 0.9)) (j : ℕ) :
    ‖vibrate d (A 0)‖ ≲[s.b] B * (1 + s.k * ‖d‖) * s.peak j d := by
  simpa only [pow_one] using s.axial h.supp0 (fun _ => h.jet0) (by decide) hd j

lemma tilt_pulse (h : Seed s 0 B A) (hd : Ev (‖d‖ ≤ 0.9)) (j : ℕ) (v : Hy E) :
    ‖vibrate d (pulse A v)‖ ≲[s.b] B * ‖v‖ * (1 + s.k * ‖d‖) * s.peak j d := by
  refine (s.axial (t := 1) (B := B * ‖v‖) ?_ ?_ (by decide) hd j).trans (by simp only [pow_one]; exact .rfl)
  · obtain ⟨C, h⟩ := h.supp
    exact ⟨C, h.mono fun hs => dimmed_pulse hs _⟩
  · simpa only [pow_one] using fun _ => h.jetPulse v

lemma tone_size (h : Seed s 0 B A) (hd : Ev (‖d‖ ≤ 0.9)) (j : ℕ) (v : Hy (V 4)) :
    ‖vibrate d (tone (A 0) v)‖ ≲[s.b] s.k * ‖v‖ * B * s.peak j d := by
  refine (s.axial (t := 0) (B := s.k * ‖v‖ * B) ?_ ?_ (by decide) hd j).trans ?_
  · obtain ⟨C, h⟩ := h.supp0
    exact ⟨C, h.mono fun h => h.tone _⟩
  · intro ξ hξ
    have hh := h.jet0 hξ
    simp only [pow_zero, div_one] at hh ⊢
    exact ((((s.launch_jet hξ).bilinear dotProductB (.const' v)).map
      (((ContinuousLinearMap.mul ℝ ℂ) Complex.I).comp Complex.ofRealCLM)).algSMul hh)
  · simp only [pow_zero, mul_one]; exact .rfl

end Seed
end

/-! ## Moving between two backgrounds

We will simultaneously prove estimates in each of two backgrounds
and a difference estimate, often just by bilinearity given estimates for
the difference of each factor separately.
-/

structure Ctrl [NormedAddCommGroup E] (b : Budget) (δ R : Hy ℝ) (x : Hy (Bool → E)) : Prop where
  side (i : Bool) : ‖x i‖ ≲[b] R
  diff : ‖x true - x false‖ ≲[b] δ * R

namespace Ctrl

variable [NormedAddCommGroup E] {b : Budget} {δ R S : Hy ℝ} {x y : Hy (Bool → E)}

lemma mono (hx : Ctrl b δ R x) (h : R ≲[b] S) : Ctrl b δ S x :=
  ⟨fun i => (hx.side i).trans h, hx.diff.trans ((.refl δ : δ ≲[b] δ).mul h)⟩

lemma congr (hx : Ctrl b δ R x) (h : ∀ i, Ev (y i = x i)) : Ctrl b δ R y :=
  ⟨fun i => Budget.Bound.trans (.norm_ev_eq (h i)) (hx.side i),
    Budget.Bound.trans (.norm_ev_eq <| ((h true).and (h false)).mono
      fun q => congrArg₂ (· - ·) q.1 q.2) hx.diff⟩

lemma const {x : Hy E} (hx : ‖x‖ ≲[b] R) : Ctrl b δ R (fun _ => x) :=
  ⟨fun _ => hx, .norm_gap_self⟩

lemma zero : Ctrl b δ R (fun _ => (0 : E)) := .const .norm_zero_bound

lemma add (hx : Ctrl b δ R x) (hy : Ctrl b δ R y) : Ctrl b δ R (fun i => x i + y i) where
  side i := (hx.side i).norm_add (hy.side i)
  diff := by simp only [add_sub_add_comm]; exact hx.diff.norm_add hy.diff

lemma neg (hx : Ctrl b δ R x) : Ctrl b δ R (fun i => -x i) where
  side i := by simp only [norm_neg]; exact hx.side i
  diff := by simp only [neg_sub_neg]; exact hx.diff.norm_gap_symm

lemma sub (hx : Ctrl b δ R x) (hy : Ctrl b δ R y) : Ctrl b δ R (fun i => x i - y i) := by
  simp only [sub_eq_add_neg]; exact hx.add hy.neg

variable [NormedAddCommGroup F] [NormedSpace ℝ E] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]

lemma map (L : E →L[ℝ] F) (hx : Ctrl b δ R x) : Ctrl b δ R (fun i => L (x i)) := by
  have h {T : Hy ℝ} {z : Hy E} (hz : ‖z‖ ≲[b] T) : ‖L z‖ ≲[b] T :=
    .norm_of_le (.of_forall (L.le_opNorm _)) (by ugrow [hz])
  exact ⟨fun i => h (hx.side i), by simp only [← map_sub]; exact h hx.diff⟩

lemma fst {x : Hy (Bool → E × F)} (hx : Ctrl b δ R x) : Ctrl b δ R (fun i => (x i).1) :=
  hx.map (.fst ℝ E F)

lemma snd {x : Hy (Bool → E × F)} (hx : Ctrl b δ R x) : Ctrl b δ R (fun i => (x i).2) :=
  hx.map (.snd ℝ E F)

lemma prod {y : Hy (Bool → F)} (hx : Ctrl b δ R x) (hy : Ctrl b δ R y) :
    Ctrl b δ R (fun i => (x i, y i)) :=
  ((hx.map (.inl ℝ E F)).add (hy.map (.inr ℝ E F))).congr fun _ => .of_forall (by simp)

lemma bilinear {y : Hy (Bool → F)} (L : E →L[ℝ] F →L[ℝ] G)
    (hx : Ctrl b δ R x) (hy : Ctrl b δ S y) :
    Ctrl b δ (R*S) (fun i => L (x i) (y i)) := by
  have h {T U : Hy ℝ} {z : Hy E} {w : Hy F} (hz : ‖z‖ ≲[b] T) (hw : ‖w‖ ≲[b] U) :
      ‖L z w‖ ≲[b] T * U := (b.of_bound (Deck.bilinear L z w)).trans (hz.mul hw)
  refine ⟨fun i => h (hx.side i) (hy.side i), ?_⟩
  apply Budget.Bound.norm_gap_trans (g := L (x false) (y true))
  · simpa only [map_sub, _root_.sub_apply, mul_assoc] using h hx.diff (hy.side true)
  · simp only [← map_sub]
    exact (h (hx.side false) hy.diff).trans (by ugrow [])

lemma smul {x : Hy (Bool → ℝ)} (hx : Ctrl b δ R x) (hy : Ctrl b δ S y) :
    Ctrl b δ (R*S) (fun i => x i • y i) :=
  hx.bilinear (.lsmul ℝ ℝ) hy

lemma ap {f : Hy (Bool → E →L[ℝ] F)} (hf : Ctrl b δ R f) (hx : Ctrl b δ S x) :
    Ctrl b δ (R*S) (fun i => f i (x i)) :=
  hf.bilinear (.id ..) hx

end Ctrl

section
variable [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

structure Twins (s : Scope) (δ : Hy ℝ) (t : ℕ) (B : Hy ℝ) (A : Hy (Bool → E → V 4 → F)) : Prop where
  side (i : Bool) : Seed s t B (A i)
  diff : Seed s t (δ * B) (fun z ξ => A true z ξ - A false z ξ)

namespace Twins

variable {s : Scope} {δ B : Hy ℝ} {A : Hy (Bool → E → V 4 → F)}
    [NormedSpace ℂ F]

private lemma eq_sub {t : ℕ} (h : Twins s δ t B A) (d : Hy (V 4)) :
    Ev (vibrate d (A true 0) - vibrate d (A false 0) =
      vibrate d (fun ξ => A true 0 ξ - A false 0 ξ)) :=
  ((h.side true).plays.and (h.side false).plays).mono
    fun q => (vibrate_sub q.1.lit q.2.lit _).symm

variable [IsScalarTower ℝ ℂ F] [FiniteDimensional ℝ F] [StirAPI]
    {d : Hy (V 4)}

lemma size (h : Twins s δ 0 B A) (hd : Ev (‖d‖ ≤ 0.9)) (j : ℕ) :
    Ctrl s.b δ (B * s.peak j d) (fun i => vibrate d (A i 0)) :=
  ⟨fun i => (h.side i).size hd j, Budget.Bound.trans (.norm_ev_eq (h.eq_sub d))
    (by simpa only [mul_assoc] using h.diff.size hd j)⟩

lemma tilt (h : Twins s δ 1 B A) (hd : Ev (‖d‖ ≤ 0.9)) (j : ℕ) :
    Ctrl s.b δ (B * (1 + s.k * ‖d‖) * s.peak j d) (fun i => vibrate d (A i 0)) :=
  ⟨fun i => (h.side i).tilt hd j, Budget.Bound.trans (.norm_ev_eq (h.eq_sub d))
    (by simpa only [mul_assoc] using h.diff.tilt hd j)⟩

lemma tilt_pulse (h : Twins s δ 0 B A) (hd : Ev (‖d‖ ≤ 0.9)) (j : ℕ)
    {v : Hy (Bool → E)} {R : Hy ℝ} (hv : Ctrl s.b δ R v) :
    Ctrl s.b δ (B * R * (1 + s.k * ‖d‖) * s.peak j d)
      (fun i => vibrate d (pulse (A i) (v i))) := by
  refine ⟨fun i => ((h.side i).tilt_pulse hd j _).trans (by ugrow [hv.side i]), ?_⟩
  have he := ((h.side true).plays.and (h.side false).plays).mono
    fun q => shift_pulse q.1 q.2 d (v true) (v false)
  apply Budget.Bound.trans (.norm_ev_eq he)
  exact ((h.diff.tilt_pulse hd j _).trans (by ugrow [hv.side true])).norm_add
    (((h.side false).tilt_pulse hd j _).trans (by ugrow [hv.diff]))

end Twins
end

/-! ## Twin estimates by interpolation -/

section
variable [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {s : Scope} {δ B : Hy ℝ}

private lemma spread [CompleteSpace F] {b : Budget} {e : Hy (Bool → G)}
    (he : Ctrl b δ 1 e)
    (f : Hy (G × E → F))
    (hj : ∀ x : Hy G, Ev (x ∈ segment ℝ (e true) (e false)) →
      CapJet b B (fun u : G × E => f (x + u.1, u.2))) :
    (∀ i, CapJet b B (fun u => f (e i, u))) ∧
    CapJet b (B * δ) (fun u => f (e true, u) - f (e false, u)) := by
  have h (z : Hy (G × E))
      (hz : Ev (z ∈ segment ℝ (e true, 0) (e false, 0))) :
      SmoothJetAt b B f z := by
    have eq : Ev (z.1 ∈ segment ℝ (e true) (e false) ∧ z.2 = 0) := by
      filter_upwards [hz] with i hz
      obtain ⟨r, t, hr, ht, hrt, hz⟩ := hz
      rw [←hz]
      exact ⟨⟨r, t, hr, ht, hrt, rfl⟩, by simp⟩
    have hh := JAt.comp_add_left (x := z) (-z)
      ((hj z.1 (eq.mono fun q => q.1)).congr_point (.of_forall (by simp)))
    refine hh.congr ?_
    filter_upwards [eq] with _ q
    exact Eventually.of_forall fun _ => by simp [q.2]
  have g (i : Bool) : CapJet b 1 (fun u : E => (e i, u)) :=
    (JAt.const (he.side i)).prodMk (.id .norm_zero_bound)
  refine ⟨fun i => (g i).comp_left (h _ (.of_forall <| by
    cases i <;> [exact right_mem_segment ..; exact left_mem_segment ..])),
    Deck.jet_comp_sub ?_ (g true) (g false) h⟩
  simp only [Prod.mk_sub_mk, sub_self]
  exact (JAt.const (by simpa only [mul_one] using he.diff)).prodMk .zero

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
lemma packed_sub {k : Hy ℝ} (hk : Ev (0 < k)) {A B : Hy (E → V 4 → F)}
    (h : PackedFreq k A) (g : PackedFreq k B) :
    PackedFreq k (fun z ξ => A z ξ - B z ξ) := by
  obtain ⟨C, h⟩ := h
  obtain ⟨D, g⟩ := g
  refine ⟨max C D, ?_⟩
  filter_upwards [hk, h, g] with i hk h g
  filter_upwards [h, g] with z h g
  intro ξ hξ
  exact sub_eq_zero.mpr ((h _ ((mul_le_mul_of_nonneg_right (le_max_left _ _) hk.le).trans_lt hξ)).trans
    (g _ ((mul_le_mul_of_nonneg_right (le_max_right _ _) hk.le).trans_lt hξ)).symm)

lemma twins_of [CompleteSpace F] {e : Hy (Bool → G)} {t : ℕ} (he : Ctrl s.b δ 1 e)
    (A : Hy (G → E → V 4 → F))
    (hs : ∀ i, PackedFreq s.k (A (e i)))
    (hj : ∀ x : Hy G, Ev (x ∈ segment ℝ (e true) (e false)) →
      ∀ ξ : Hy (V 4), ‖ξ‖ ≲ s.k →
      CapJet s.b (B / s.gap ξ ^ t) (fun u : G × E × W =>
        A (x + u.1) (s.gap ξ • u.2.1) (s.launch ξ u.2.2))) :
    Twins s δ t B (fun i => A (e i)) := by
  have h (ξ : Hy (V 4)) (hξ : ‖ξ‖ ≲ s.k) := spread he
    (fun u : G × E × W => A u.1 (s.gap ξ • u.2.1) (s.launch ξ u.2.2))
    (fun x hx => hj x hx ξ hξ)
  exact ⟨fun i => ⟨hs i, fun ξ hξ => (h ξ hξ).1 i⟩,
    packed_sub s.scales.k_pos (hs true) (hs false),
    fun ξ hξ => (h ξ hξ).2.mono (by ugrow [])⟩

end

end

open Glaze Scope Filter
open scoped Topology

variable {F : Type}

/-! ## Annuli -/

def band (k : ℝ) (ξ : V 4) : ℝ := bumpBand (rad ξ / k)
def broad (k : ℝ) (ξ : V 4) : ℝ := wideRing (k⁻¹ • ξ)

def pairedBand (k : ℝ) (o : Option ℝ) (ξ : V 4) :=
  band k ξ * o.elim (1 : ℝ) (fun l => band l ξ)

structure Profiles : Prop where
  band_cd : ContDiff ℝ ∞ (fun ξ : V 4 => bumpBand (rad ξ))
  broad_cd : ContDiff ℝ ∞ wideRing
  band_support {k : ℝ} (hk : 0 < k) {ξ : V 4} (h : band k ξ ≠ 0) :
    rad ξ ∈ Set.Icc (k / 2) (2*k)
  broad_support {k : ℝ} (hk : 0 < k) {ξ : V 4} (h : broad k ξ ≠ 0) :
    rad ξ ∈ Set.Icc (k / 8) (6*k)
  broad_one {k : ℝ} (hk : 0 < k) {ξ : V 4} (h : band k ξ ≠ 0) : broad k ξ = 1
  vent_one {k : ℝ} (hk : 0 < k) {ξ : V 4} (h : band k ξ ≠ 0) :
    ventProfile (rad ξ / k) = 1

lemma pairedBand_ne {k : ℝ} {o : Option ℝ} {ξ : V 4} (h : pairedBand k o ξ ≠ 0) :
    band k ξ ≠ 0 := left_ne_zero_of_mul h

/-- Bounded smooth jet of the rescaled cutoff on bounded sets. -/
private structure Corona (k : Hy ℝ) (f : Hy (V 4 → ℝ)) : Prop where
  support : Ev (∀ ξ : V 4, f ξ ≠ 0 → rad ξ ∈ Set.Icc (k/8) (6*k))
  jet {ξ : Hy (V 4)} (h : ‖ξ‖ ≲ 1) :
    SmoothJetAt .base 1 (fun ξ => f (k • ξ)) ξ

namespace Corona

variable (pr : Profiles) {k : Hy ℝ} (hk : Ev (0 < k))
include pr hk

private lemma broad : Corona k (broad k) where
  support := hk.mono fun h _ => pr.broad_support h
  jet h := (smooth_jet_of_bound _ pr.broad_cd h).congr
    (hk.mono fun hk => Eventually.of_forall fun _ => by
      beta_reduce; rw [Glazier.broad, smul_smul, inv_mul_cancel₀ hk.ne', one_smul])

private lemma band : Corona k (band k) where
  support := hk.mono fun h _ hf =>
    let ⟨hl, hr⟩ := pr.band_support h hf
    ⟨by linarith only [h, hl], by linarith only [h, hr]⟩
  jet h := (smooth_jet_of_bound _ pr.band_cd h).congr
    (hk.mono fun hk => Eventually.of_forall fun _ => by
      beta_reduce; rw [Glazier.band, rad_smul, abs_of_pos hk, mul_div_cancel_left₀ _ hk.ne'])

end Corona

lemma extra_or {k : Hy ℝ} (hk : Ev (0 < k)) {o : Hy (Option ℝ)} (ho : Ev (testable k o)) :
    Ev (o = none) ∨ ∃ l : Hy ℝ, Ev (o = some l) ∧ Ev (1 ≤ l) ∧ l ≐ k := by
  have h : Ev (o = none ∨ ∃ l, o = some l) := .of_forall (by intro; cases o <;> simp)
  rw [ev_or, ev_exists] at h
  refine h.imp_right ?_
  rintro ⟨l, hl⟩
  have h := (ho.and hl).mono fun q => q.1 _ (Option.mem_def.mpr q.2)
  rw [ev_and, ev_and] at h
  exact ⟨l, hl, h.1, by ugrow [h, hk]⟩

private lemma Corona.paired (pr : Profiles) {k : Hy ℝ} (hk : Ev (0 < k))
    {o : Hy (Option ℝ)} (ho : Ev (testable k o)) :
    Corona k (pairedBand k o) where
  support := (Corona.band pr hk).support.mono fun h _ hf => h _ (pairedBand_ne hf)
  jet {ξ} hξ := by
    have h := (Corona.band pr hk).jet hξ
    rcases extra_or hk ho with he|⟨l, he, hl, heq⟩
    · exact h.congr (he.mono fun he => Eventually.of_forall fun _ => by simp [pairedBand, he])
    have hp := hl.mono fun h => zero_lt_one.trans_le h
    have hz : SmoothJetAt .base 1 (fun u : V 4 => (l⁻¹ * k) • u) ξ := by
      jgrow [hξ, heq]
    have h2 := hz.comp_left ((Corona.band pr hp).jet (Budget.bound_base.mp hz.val))
    apply ((h.mul h2).mono (by ugrow [])).congr
    filter_upwards [hp, he] with i hp he
    exact Eventually.of_forall fun _ => by
      simp [pairedBand, he, smul_smul, mul_inv_cancel_left₀ hp.ne']

/-! ## Symbols -/

/-- Chart point, solder, frame frequency of the ray. -/
abbrev Param := V 4 × Mat 4 4 × V 4
abbrev Glyph (F : Type) := Param → V 4 → F
abbrev Col := Ix.State → ℂ

/-- Frequencies in frame coordinates. -/
def pitch (s : Tile) (Y η : V 4) := s.chart.freq Y *ᵥ η

/-- Localization in the exchange frequencies and pullback to the chart. -/
def ink [SMul ℝ F] (s : Tile) (k : ℝ) (f : V 4 → ℝ)
    (A : S3 → Mat 4 4 → ℝ → V 4 → V 4 → F) : Glyph F := fun z η =>
  let ξ := pitch s z.1 η
  f ξ • A (s.chart.pt z.1).2 z.2.1 (s.aperture k) ξ z.2.2

/-- Bare response in chart coordinates. -/
def bare [TieSym] (s : Tile) (k : ℝ) : Glyph Col :=
  ink s k (broad k) response

section
variable [ResidualSym]

/-- Primitive symbol for the combination tested on one ray. -/
def singlePrim (s : Tile) (k : ℝ) : Glyph Col :=
  ink s k (band k) fun q e a ξ π => Complex.I • rColumn q e a ξ π

def singleError (s : Tile) (k : ℝ) : Glyph Col :=
  ink s k (band k) eColumn

/-- Primitive symbol for pairing two rays. -/
def pairPrim (s : Tile) (k : ℝ) (o : Option ℝ) : Glyph ℂ :=
  ink s k (pairedBand k o) fun q e a ξ π => Complex.I • rScalar q e a ξ π

def pairError (s : Tile) (k : ℝ) (o : Option ℝ) : Glyph ℂ :=
  ink s k (pairedBand k o) eScalar

end

def mark [Period] (s : Tile) (w : Tip) : Param := (s.chart.focus w.y, w.e, w.π)

/-- Recenter a symbol. -/
def center (A : Glyph F) (z : Param) : Glyph F := fun u => A (z+u)

lemma center_zero (A : Glyph F) (z : Param) : center A z 0 = A z := by simp [center]

/-! ## Setting up a kernel estimate at a chart source -/

section
variable [Request] [Design] [Scene]

abbrev loss : Budget := Budget.subpow 0 M⁻¹

structure Tick where
  s : Hy Tile
  k : Hy ℝ
  pr : Profiles
  shape : Ev (s.Shape k)
  dyad : Ev (k ∈ dyads)
  one_le : Ev (1 ≤ k)
  scales : CapScales k (s.aperture k)
  log : Real.log (2+k) ≲[loss] 1

namespace Tick
variable (t : Tick)

abbrev a : Hy ℝ := t.s.aperture t.k

lemma pos : Ev (0 < t.k) := t.scales.k_pos

lemma a_mem : Ev (t.a ∈ Set.Ioc (0:ℝ) 1) := t.scales.a_pos.and t.scales.a_le

abbrev chart : Hy Patch := t.s.chart

end Tick

/-- A tile and source. The majorant is fixed once we specify these data. -/
structure Site extends Tick where
  y : Hy ESU
  π : Hy (V 4)
  in_cube : Ev (s.chart.valid y ∧ ‖s.chart.focus y‖ ≤ 0.1)
  unit : ‖π‖ ≐ 1

namespace Site

variable (t : Site)

def Y : Hy (V 4) := t.chart.focus t.y
def axis : Hy (V 4) := t.chart.cot t.Y *ᵥ t.π

lemma cube : Ev (‖t.Y‖ ≤ 0.1) := t.in_cube.mono fun h => h.2

lemma bounded : ‖t.Y‖ ≲ 1 := by ugrow [t.cube]

lemma deck : Ev (OnDeck t.chart t.y) := t.in_cube.mono fun h => ⟨h.1, h.2.trans (by norm_num)⟩

variable [LocalGeoAPI]

/-- The setting for axial estimates. -/
abbrev scope : Scope :=
  { b := loss, k := t.k, a := t.a, π := t.axis
    scales := t.scales, log := t.log
    unit := (Deck.cot_equiv t.chart t.bounded t.π).trans t.unit }

lemma axis_eq : Ev (t.chart.freq t.Y *ᵥ t.axis = t.π) :=
  .of_forall (by simp [axis, mulVec_mulVec, Patch.freq_cot])

end Site

/-- Plus a pair of solder values at the source. -/
structure Bench extends Site where
  δ : Hy ℝ
  e : Hy (Bool → Mat 4 4)
  nearOne (i : Bool) : ‖e i - 1‖ ≺ 1
  ctrl : Ctrl loss δ 1 e

namespace Bench

variable (t : Bench)

def z : Hy (Bool → Param) := fun i => (t.Y, t.e i, t.π)

lemma near_segment {x : Hy (Mat 4 4)} (hx : Ev (x ∈ segment ℝ (t.e true) (t.e false))) :
    ‖x-1‖ ≺ 1 := by
  ugrow [Deck.on_segment hx 1, t.nearOne true, t.nearOne false]

/-- A condition on parametrized symbols sufficient for the axial estimates,
keeping differences in the background. Both the price and the tilt refer
to symbol estimates. -/
abbrev Coat [LocalGeoAPI] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (p : ℕ) (B : Hy ℝ) (A : Hy (Glyph F)) : Prop :=
  Twins t.scope t.δ p B (fun i => center A (t.z i))

end Bench

variable [LocalGeoAPI]

private abbrev Pigment (F : Type) := S3 → Mat 4 4 → ℝ → V 4 → V 4 → F

private lemma packed (t : Bench) {f : Hy (V 4 → ℝ)} (hf : Corona t.k f)
    [NormedAddCommGroup F] [NormedSpace ℝ F] (A : Pigment F) (i : Bool) :
    PackedFreq t.k (center (ink t.s t.k f A) (t.z i)) := by
  obtain ⟨C, _, hc⟩ := uniformizeBound
    (fun p : V 4 × V 4 => ‖p.1‖ < 1 ∧ f (pitch t.s p.1 p.2) ≠ 0)
    (fun p => ‖p.2‖) (fun _ => t.k) (by
      intro p hp
      have hb : ‖p.1‖ ≲ 1 := by ugrow [hp.mono fun h => h.1]
      apply (Deck.freq_equiv t.chart hb p.2).2.trans
      apply (Deck.rad_equiv (pitch t.s p.1 p.2)).2.trans
      have h := (hf.support.and hp).mono fun q => q.1 _ q.2.2
      ugrow [t.pos, h.mono fun h => h.1, h.mono fun h => h.2])
  refine ⟨C, ?_⟩
  filter_upwards [hc, t.cube, t.pos] with _ h hy hk
  have hh : ContinuousAt (fun u : Param => ‖(t.z i + u).1‖) 0 := by fun_prop
  filter_upwards [hh.eventually (gt_mem_nhds (a := 1)
    (by simp only [add_zero]; exact hy.trans_lt (by norm_num)))] with u hu η hη
  suffices he : f (pitch t.s (t.z i + u).1 η) = 0 by simp only [center, ink, he, zero_smul]
  by_contra hn
  apply hη.not_ge
  simpa [abs_of_pos hk] using h ((t.z i + u).1, η) ⟨hu, hn⟩

/-! ## The ribbon test -/

/-- A cap in exchange frequency, together with its center in parameter space. -/
structure Ribbon extends Site where
  x : Hy (Mat 4 4)
  η : Hy (V 4)
  near : ‖x-1‖ ≺ 1
  bound : ‖η‖ ≲ k

namespace Ribbon

variable (r : Ribbon)

abbrev Room := Mat 4 4 × Param × W

/-- The chart aperture. -/
abbrev g : Hy ℝ := r.scope.gap r.η

def p : Hy (Room → Param) :=
  fun u => (r.Y, r.x + u.1, r.π) + r.g • u.2.1

def q : Hy (Room → S3) :=
  fun u => (r.chart.pt (r.p u).1).2

def D : Hy (Room → Mat 4 4) :=
  fun u => r.chart.freq (r.p u).1

def l : Hy (Room → V 4) :=
  fun u => r.scope.launch r.η u.2.2

/-- The frame frequency tested on. -/
def ξ : Hy (Room → V 4) :=
  fun u => r.D u *ᵥ r.l u

/-- The frame aperture. -/
def gf : Hy ℝ :=
  r.a + axisGap (r.k⁻¹ • r.ξ 0) (r.p 0).2.2

lemma p0 : Ev (r.p 0 = (r.Y, r.x, r.π)) := .of_forall (by simp [p])

lemma ξ0 : Ev (r.ξ 0 = r.chart.freq r.Y *ᵥ r.η) :=
  (r.p0.and (r.scope.launch_zero r.η)).mono fun h => by
    unfold ξ D l; rw [h.1]; simp only [Prod.snd_zero, h.2]

lemma ξ_eqv : ‖r.ξ 0‖ ≐ ‖r.η‖ :=
  SameOrder.trans (.of_ev_eq <| r.ξ0.mono fun h => congrArg norm h)
    (Deck.freq_equiv r.chart r.bounded r.η)

lemma gap_frame : r.gf ≐ r.g := by
  have he := Deck.gap_equiv (.of_forall (Patch.cot_freq _ _))
    (Deck.freq r.chart r.bounded) (Deck.cot r.chart r.bounded) (r.k⁻¹ • r.η) r.axis
  have ht : axisGap (r.k⁻¹ • r.ξ 0) (r.p 0).2.2 ≐ axisGap (r.k⁻¹ • r.η) r.axis := by
    apply SameOrder.trans (.of_ev_eq _) he
    filter_upwards [r.p0, r.ξ0, r.axis_eq] with i hp hξ ha
    rw [hξ, hp, ha, mulVec_smul]
  change r.a + axisGap _ _ ≐ r.a + axisGap (r.k⁻¹ • r.η) r.axis
  unfold axisGap at ht ⊢
  ugrow [ht, r.scales.a_pos]

lemma p_jet : CapJet loss 1 r.p := by
  have hx : ‖r.x‖ ≲ 1 := by vgrow! [r.near]
  unfold p
  have hz : ‖(0 : Room)‖ ≲ 1 := .const _
  jgrow [hz, hx, r.bounded, r.unit, r.scope.gap_sm r.bound]

lemma q_jet : CapJet loss 1 (fun u => (r.q u).1) :=
  r.p_jet.fst.comp_left ((Deck.pt_jet _ r.chart r.bounded).congr_point
    (r.p0.mono fun h => (congrArg Prod.fst h).symm))

lemma D_jet : CapJet loss 1 r.D :=
  r.p_jet.fst.comp_left ((Deck.freq_jet _ r.chart r.bounded).congr_point
    (r.p0.mono fun h => (congrArg Prod.fst h).symm))

lemma l_jet : CapJet loss r.k r.l :=
  ((JAt.id (x := fun [UIdx] => (0 : Room)) .norm_zero_bound).snd.snd).comp_left
    (r.scope.launch_jet r.bound)

lemma ξ_jet : CapJet loss r.k r.ξ :=
  (r.D_jet.bilinear mulVecB r.l_jet).mono (by simp only [one_mul]; exact .rfl)

/-! ### Alignment -/

lemma D_small : CapJet loss r.g (fun u => r.D u - r.chart.freq r.Y) := by
  have hj : CapJet loss r.g (fun u : Room => r.g • u.2.1.1) :=
    ((JAt.const (by ugrow [] : ‖r.g‖ ≲[loss] r.g)).smul
      (JAt.id .norm_zero_bound).snd.fst.fst).mono (by ugrow [])
  have hc : CapJet loss 1 (fun _ : Room => r.Y) := .const (loss.of_bound r.bounded)
  refine (Deck.jet_comp_sub (h := r.chart.freq) ?_ r.p_jet.fst hc
    (B := 1) (A := r.g) ?_).mono (by ugrow [])
  · simpa [p] using hj
  · intro z hz
    apply Deck.freq_jet
    refine Deck.segment_bound ?_ r.bounded hz
    vgrow [r.p0.mono fun h => congrArg Prod.fst h, r.bounded]

def α : Hy ℝ :=
  r.k * Deck.aln (r.k⁻¹ • r.η) r.axis

def c : Hy (Room → ℝ) :=
  fun u => r.α + r.k * u.2.2.1

lemma center_gap : ‖r.η - r.α • r.axis‖ ≲ r.k * r.g := by
  have he : Ev (‖r.η - r.α • r.axis‖ =
      r.k * axisGap (r.k⁻¹ • r.η) r.axis) := by
    filter_upwards [r.pos] with i hk
    nth_rw 1 [← abs_of_pos hk]
    unfold axisGap
    rw [← Real.norm_eq_abs, ← norm_smul, smul_sub, smul_smul, smul_smul, mul_inv_cancel₀ hk.ne', one_smul]
    rfl
  change ‖_‖ ≲ r.k * (r.a + axisGap (r.k⁻¹ • r.η) r.axis)
  unfold axisGap at he ⊢
  ugrow [he, r.scales.a_pos]

lemma c_jet : CapJet loss r.k r.c := by
  have ha : r.α ≲ r.k := by
    unfold α
    vgrow [Deck.aln_bound (r.k⁻¹ • r.η) r.axis, r.bound,
      show ‖r.axis‖ ≐ 1 from r.scope.unit]
  unfold c
  jgrow [ha]

lemma chart_gap : CapJet loss (r.k*r.g) (fun u => r.l u - r.c u • r.axis) := by
  have h : CapJet loss (r.k*r.g)
      (fun u : Room => (r.η - r.α • r.axis) + (r.k*r.g) • u.2.2.2) := by
    jgrow [r.center_gap]
  refine h.congr (.of_forall ?_)
  intro
  refine Eventually.of_forall fun u => ?_
  change r.η + (r.k * u.2.2.1) • r.axis + (r.k*r.g) • _ - _ = _
  rw [c, add_smul]; abel_nf

lemma frame_gap : CapJet loss (r.k*r.gf) (fun u => r.ξ u - r.c u • (r.p u).2.2) := by
  have hp : CapJet loss r.g (fun u => (r.p u).2.2 - r.π) := by
    simp [p]; jgrow []
  have hc : CapJet loss 1 (fun _ : Room => r.chart.freq r.Y) :=
    .const (loss.of_bound (Deck.freq _ r.bounded))
  have h1 := (r.D_small.bilinear mulVecB r.l_jet).mono (by ugrow [] : r.g*r.k ≲[loss] r.k*r.g)
  have h2 := hc.bilinear mulVecB r.chart_gap
  simp only [one_mul] at h2
  refine (((h1.add h2).sub (r.c_jet.smul hp)).mono (by ugrow [r.gap_frame])).congr ?_
  filter_upwards [r.axis_eq] with i ha
  refine Eventually.of_forall fun u => ?_
  change r.ξ u - _ = (r.D u - r.chart.freq r.Y) *ᵥ r.l u + r.chart.freq r.Y *ᵥ (r.l u - r.c u • r.axis) - _
  rw [ξ, sub_mulVec, mulVec_sub, mulVec_smul, ha, smul_sub]
  abel

lemma test (h : ‖r.ξ 0‖ ≐ r.k) :
    CapTest loss r.k 1 r.a r.q (fun u => (r.p u).2.1) r.ξ (fun u => (r.p u).2.2) where
  k_pos := r.pos
  p_pos := .of_forall one_pos
  a_mem := r.a_mem
  near_id := by
    vgrow [r.near, r.p0.mono fun h => congrArg (fun z => z.2.1 - 1) h]
  xi_size := h
  pi_size := SameOrder.trans (.of_ev_eq (r.p0.mono fun h => congrArg (fun z => ‖z.2.2‖) h)) r.unit
  q_jet := r.q_jet
  e_jet := r.p_jet.snd.fst
  xi_jet := r.ξ_jet
  pi_jet := r.p_jet.snd.snd
  aligned := ⟨r.c, r.frame_gap⟩

private lemma cutoff {f : Hy (V 4 → ℝ)} (hf : Corona r.k f) :
    CapJet loss 1 (fun u => f (r.ξ u)) := by
  have hz : CapJet loss 1 (fun u => r.k⁻¹ • r.ξ u) := by jgrow [r.ξ_jet]
  have hx : ‖r.k⁻¹ • r.ξ 0‖ ≲ 1 := by vgrow [r.ξ_eqv, r.bound]
  refine (hz.comp_left ((hf.jet hx).mono_budget (Budget.base_le loss))).congr ?_
  filter_upwards [r.pos] with i hk
  exact Eventually.of_forall fun u => by simp [smul_smul, hk.ne']

private lemma off {f : Hy (V 4 → ℝ)} (hf : Corona r.k f) (h : ¬ ‖r.ξ 0‖ ≐ r.k) :
    Ev (∀ᶠ u in 𝓝 0, f (r.ξ u) = 0) := by
  have hl : Ev (rad (r.ξ 0) < r.k / 8) := by
    ugrow [h, r.ξ_eqv, r.bound, r.pos, Deck.rad_equiv (r.ξ 0)]
  filter_upwards [hl, hf.support, r.ξ_jet.sm] with i hl hs hj
  filter_upwards [(continuous_rad.continuousAt.comp hj.continuousAt).eventually (gt_mem_nhds hl)]
    with u hu
  by_contra h
  exact hu.not_ge (hs _ h).1

end Ribbon

section
variable [NormedAddCommGroup F] [NormedSpace ℝ F]

private def Suited (t : Tick) (p : ℕ) (B : Hy ℝ) (A : Pigment F) : Prop :=
  ∀ (q : Hy (Ribbon.Room → S3)) (e : Hy (Ribbon.Room → Mat 4 4))
    (ξ π : Hy (Ribbon.Room → V 4)),
    CapTest loss t.k 1 t.a q e ξ π →
    CapJet loss (B / (t.a + axisGap (t.k⁻¹ • ξ 0) (π 0)) ^ p)
      (fun u => A (q u) (e u) t.a (ξ u) (π u))

private lemma Ribbon.ink_jet (r : Ribbon) {f : Hy (V 4 → ℝ)} (hf : Corona r.k f)
    {p : ℕ} {B : Hy ℝ} {A : Pigment F} (hA : Suited r.toTick p B A) :
    CapJet loss (B / r.g ^ p) (fun u => ink r.s r.k f A (r.p u) (r.l u)) := by
  by_cases h : ‖r.ξ 0‖ ≐ r.k
  · have hj := (r.cutoff hf).smul (hA _ _ _ _ (r.test h))
    have he : r.gf ^ p ≐[loss] r.g ^ p :=
      ⟨(loss.of_bound r.gap_frame.1).pow _, (loss.of_bound r.gap_frame.2).pow _⟩
    exact hj.mono (show 1 * (B / r.gf ^ p) ≲[loss] B / r.g ^ p by ugrow [he])
  · refine JAt.zero.congr ?_
    filter_upwards [r.off hf h] with i ho
    filter_upwards [ho] with u hu
    change f (r.ξ u) • _ = 0
    rw [hu, zero_smul]

private lemma ink_coat [CompleteSpace F] (t : Bench) {p : ℕ} {B : Hy ℝ}
    {f : Hy (V 4 → ℝ)} (hf : Corona t.k f)
    {A : Pigment F} (hA : Suited t.toTick p B A) :
    t.Coat p B (ink t.s t.k f A) := by
  refine twins_of t.ctrl
    (fun x => center (ink t.s t.k f A) (t.Y, x, t.π))
    (packed t hf A) ?_
  intro x hx η hη
  let r : Ribbon := ⟨t.toSite, x, η, t.near_segment hx, hη⟩
  exact r.ink_jet hf hA

end

namespace Bench

variable (t : Bench) [KitSym] [TieSym]

lemma bare_coat [TieSymOK] :
    t.Coat 0 t.k⁻¹ (bare t.s t.k) := by
  apply ink_coat t (Corona.broad t.pr t.pos)
  intro _ _ _ _ h
  simpa only [pow_zero, div_one] using TieSymOK.caps h

variable [ResidualSym] [ResidualSymOK]

lemma singlePrim_coat :
    t.Coat 0 (t.k⁻¹ ^ 2) (singlePrim t.s t.k) := by
  apply ink_coat t (Corona.band t.pr t.pos)
  intro _ _ _ _ h
  simpa only [pow_zero, div_one] using!
    (ResidualSymOK.caps h).1.map (ContinuousLinearMap.lsmul ℝ ℂ Complex.I)

lemma singleError_coat :
    t.Coat 1 (t.k⁻¹ * t.a^3) (singleError t.s t.k) := by
  apply ink_coat t (Corona.band t.pr t.pos)
  intro _ _ _ _ h
  simpa only [pow_one] using (ResidualSymOK.caps h).2.2.1

lemma pairPrim_coat {o : Hy (Option ℝ)} (ho : Ev (testable t.k o)) :
    t.Coat 0 (t.k⁻¹ ^ 3) (pairPrim t.s t.k o) := by
  apply ink_coat t (Corona.paired t.pr t.pos ho)
  intro _ _ _ _ h
  simpa only [pow_zero, div_one] using!
    (ResidualSymOK.caps h).2.1.map (ContinuousLinearMap.lsmul ℝ ℂ Complex.I)

lemma pairError_coat {o : Hy (Option ℝ)} (ho : Ev (testable t.k o)) :
    t.Coat 1 (t.k⁻¹ ^ 2 * t.a^3) (pairError t.s t.k o) := by
  apply ink_coat t (Corona.paired t.pr t.pos ho)
  intro _ _ _ _ h
  simpa only [pow_one] using (ResidualSymOK.caps h).2.2.2

end Bench

end

/-! ## The chart kernel

Here we use axial symbols (typically the primitive symbols). The exact
calculus formulas require only local finiteness and smoothness.
-/

section
variable [Period]

def drift (s : Tile) (x y : ESU) := s.chart.focus x - s.chart.focus y

def weight (s : Tile) (x y : ESU) := s.curtain x * s.curtain y

def velocity (s : Tile) (w : Tip) :=
  (s.chart.freq (s.chart.focus w.y))ᵀ *ᵥ w.n

def trimDot (s : Tile) (w : Tip) :=
  fderiv ℝ s.trim (s.chart.focus w.y) (velocity s w)

variable [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F]

/-- Localization and vibration. -/
def varnish (s : Tile) (x y : ESU) (A : V 4 → F) :=
  weight s x y • vibrate (drift s x y) A

lemma varnish_add (s : Tile) (x y : ESU) {A B : V 4 → F} (h : BFreq A) (g : BFreq B) :
    varnish s x y (fun η => A η + B η) = varnish s x y A + varnish s x y B := by
  unfold varnish; rw [vibrate_add h g, smul_add]

def art (s : Tile) (A : Glyph F) (x : ESU) (w : Tip) :=
  varnish s x w.y (A (mark s w))

/-- Contribution of differentiating the phase, for motion at the source. -/
def front (s : Tile) (A : Glyph F) (x : ESU) (w : Tip) :=
  varnish s x w.y (tone (A (mark s w)) (-velocity s w))

variable [LocalGeoAPI] {s : Tile} {x : ESU} {w : Tip} {A : Glyph F}

lemma varnish_off (hx : ¬ OnDeck s.chart x) (y : ESU) (A : V 4 → F) :
    varnish s x y A = 0 := by simp [varnish, weight, Tile.curtain_zero hx]

lemma bare_bridge [TieSym] (hy : OnDeck s.chart w.y) (k : ℝ) :
    art s (bare s k) x w = bridge s k w.e x w.y w.π := by
  simp only [art, varnish, bare, vibrate, ink, mark, hy.space_eq]
  rw [bridge]
  rfl

variable [IsScalarTower ℝ ℂ F]

private abbrev Amb := (ℝ × V 4) × (ℝ × V 4) × Mat 4 4 × V 4

lemma nice_art (hy : OnDeck s.chart w.y) (h : Plays (center A (mark s w))) :
    Nice (art s A) x w := by
  let X (p : Amb) := Deck.back p.1
  let Y (p : Amb) := Deck.back p.2.1
  let Z (p : Amb) : Param := (s.chart.focus (Y p), p.2.2)
  let o : Amb := embed x w
  refine ⟨fun p => varnish s (X p) (Y p) (A (Z p)), ?_, fun v u => by
    beta_reduce
    have xe : X (embed v u) = v := Deck.back_val v
    have ye : Y (embed v u) = u.y := Deck.back_val u.y
    unfold Z; rw [xe, ye]; rfl⟩
  by_cases hx : OnDeck s.chart x
  · have fx : ContDiffAt ℝ ∞ (fun p => s.chart.focus (X p)) o :=
      hx.smooth.comp (f := Prod.fst) o contDiffAt_fst
    have hz : ContDiffAt ℝ ∞ Z o :=
      (hy.smooth.comp (f := fun p => p.2.1) o contDiffAt_snd.fst).prodMk contDiffAt_snd.snd
    have hw : ContDiffAt ℝ ∞ (fun p => weight s (X p) (Y p)) o :=
      ((Deck.cd_lift (s.cm_curtain x)).comp (f := Prod.fst) o contDiffAt_fst).mul
        ((Deck.cd_lift (s.cm_curtain w.y)).comp (f := fun p => p.2.1) o contDiffAt_snd.fst)
    let C (p : Param × V 4) := vibrate p.2 (center A (mark s w) p.1)
    have hv : ContDiffAt ℝ ∞ (fun p => C (Z p - mark s w, drift s (X p) (Y p))) o := by
      refine ContDiffAt.comp (g := C) _ ?_
        ((hz.sub contDiffAt_const).prodMk (fx.sub hz.fst))
      have he : Z o = mark s w := by
        have ye : Y o = w.y := Deck.back_val w.y
        unfold Z; rw [ye]; rfl
      simp only [he, sub_self]
      exact h.smooth _
    simp only [C, center, add_sub_cancel] at hv
    exact hw.smul hv
  · have ht : Tendsto X (𝓝 o) (𝓝 x) := by
      have ht := (Deck.cd_back x).continuousAt
      unfold ContinuousAt at ht
      rw [Deck.back_val] at ht
      exact ht.comp continuousAt_fst
    refine contDiffAt_const (c := (0 : F)) |>.congr_of_eventuallyEq ?_
    filter_upwards [ht.eventually (OnDeck.off hx)] with _ h
    exact varnish_off h _ _

variable {u : ℝ → Tip} {t : ℝ}

omit [Period] [LocalGeoAPI] in
private lemma adv_cont (h : Advances u t) : ContinuousAt (fun τ => (u τ).y) t :=
  h.1.continuousAt.prodMk (tendsto_subtype_rng.mpr h.2.1.continuousAt)

private lemma adv (h : Advances u t) (hu : (u t).n 0 = 1) (hd : OnDeck s.chart (u t).y) :
    HasDerivAt (fun τ => s.chart.focus (u τ).y) (velocity s (u t)) t ∧
    HasDerivAt (fun τ => s.curtain (u τ).y) (trimDot s (u t)) t := by
  have hv : HasDerivAt (fun τ => s.chart.focus (u τ).y) (velocity s (u t)) t :=
    hd.velocity (x := fun τ => (u τ).y) (by rw [hu]; exact h.1) h.2.1
  refine ⟨hv, (((s.smooth_trim.differentiable (by simp) _).hasFDerivAt).comp_hasDerivAt t hv
    ).congr_of_eventuallyEq ?_⟩
  exact ((adv_cont h).eventually (s.chart.isOpen_valid.mem_nhds hd.valid)).mono
    fun _ hv => Tile.curtain_eq hv

lemma art_along (hp : Plays (center A (mark s (u t)))) (h : Advances u t)
    (hu : (u t).n 0 = 1) (hy : OnDeck s.chart (u t).y) (x : ESU) :
    HasDerivAt (fun τ => art s A x (u τ))
      (front s A x (u t) +
       varnish s x (u t).y (pulse (center A (mark s (u t))) (velocity s (u t), rate u t)) +
       (s.curtain x * trimDot s (u t)) • vibrate (drift s x (u t).y) (A (mark s (u t)))) t := by
  obtain ⟨hv, hc⟩ := adv h hu hy
  have hd : HasDerivAt (fun τ => drift s x (u τ).y) (-velocity s (u t)) t := hv.const_sub _
  have hz : HasDerivAt (fun τ => mark s (u τ)) (velocity s (u t), rate u t) t :=
    hv.prodMk h.2.2.hasDerivAt
  have hk := hp.move (hz.sub_const (mark s (u t))) (sub_self _) hd
  have hcen (τ) : center A (mark s (u t)) (mark s (u τ) - mark s (u t)) = A (mark s (u τ)) :=
    by simp [center]
  simp only [hcen, center_zero] at hk
  apply ((hc.const_mul (s.curtain x)).smul hk).congr_deriv
  rw [smul_add, add_comm ( _ • vibrate _ (pulse _ _))]; rfl

lemma art_first (hp : Plays (center A (mark s w))) (h : Advances u t)
    (hu : (u t).n 0 = 1) (hy : OnDeck s.chart (u t).y) :
    DifferentiableAt ℝ (fun τ => art s A (u τ).y w) t ∧
    front s A (u t).y w + deriv (fun τ => art s A (u τ).y w) t =
      varnish s (u t).y w.y (tone (A (mark s w)) (velocity s (u t) - velocity s w)) +
      (trimDot s (u t) * s.curtain w.y) • vibrate (drift s (u t).y w.y) (A (mark s w)) := by
  obtain ⟨hv, hc⟩ := adv h hu hy
  have hd : HasDerivAt (fun τ => drift s (u τ).y w.y) (velocity s (u t)) t := hv.sub_const _
  have hk := hp.move (hasDerivAt_const _ _) rfl hd
  simp only [center_zero, pulse_zero, vibrate_zero, zero_add] at hk
  have hh : HasDerivAt (fun τ => art s A (u τ).y w)
      (varnish s (u t).y w.y (tone (A (mark s w)) (velocity s (u t))) +
       (trimDot s (u t) * s.curtain w.y) • vibrate (drift s (u t).y w.y) (A (mark s w))) t :=
    (hc.mul_const (s.curtain w.y)).smul hk
  refine ⟨hh.differentiableAt, ?_⟩
  have hl : BFreq (A (mark s w)) := by simpa only [center_zero] using hp.lit
  rw [hh.deriv, ←add_assoc, front, ←varnish_add _ _ _ (hl.tone _) (hl.tone _)]
  have he : velocity s (u t) - velocity s w = -velocity s w + velocity s (u t) := by abel
  rw [he, show (tone (A (mark s w)) (_+_)) = _ from funext fun _ => tone_add _ _ _]

omit [IsScalarTower ℝ ℂ F] in
lemma art_first_off (h : Advances u t) (hy : ¬ OnDeck s.chart (u t).y) :
    DifferentiableAt ℝ (fun τ => art s A (u τ).y w) t ∧
    front s A (u t).y w + deriv (fun τ => art s A (u τ).y w) t = 0 := by
  have hh : HasDerivAt (fun τ => art s A (u τ).y w) 0 t :=
    (hasDerivAt_const t (0 : F)).congr_of_eventuallyEq
      (((adv_cont h).eventually (OnDeck.off hy)).mono fun _ hx => varnish_off hx _ _)
  exact ⟨hh.differentiableAt, by rw [hh.deriv, front, varnish_off hy, zero_add]⟩

end

/-! ## The majorant -/

variable [Request] [Design] [Scene]

namespace Tick

variable (t : Tick)

lemma Rpos : Ev (0 < t.s.R) := t.shape.mono fun h => h.pos

lemma Rle : Ev (t.s.R ≤ 1) := t.shape.mono fun h => h.hi

/-- Aperture cubed pays for the tile radius. -/
lemma aperture_cube : t.a^3 * t.k * t.s.R ≲ 1 := by
  have h : Ev (t.a^3 = (1 + t.k * t.s.R)⁻¹) := by
    filter_upwards [t.pos, t.Rpos] with i hk hr
    rw [a, Tile.aperture, ← Real.rpow_mul_natCast (by positivity)]
    norm_num
    rw [Real.rpow_neg (by positivity), Real.rpow_one]
  ugrow [t.pos, t.Rpos, h]

end Tick

namespace Site

variable (t : Site)

def d (x : Hy ESU) : Hy (V 4) := drift t.s x t.y

def D (x : Hy ESU) : Hy ℝ := t.k⁻¹ + cdist x t.y

def slit (x : Hy ESU) : Hy ℝ := thin t.s x ⟨t.y, 0, t.π, 0⟩

def wall (x : Hy ESU) : Hy ℝ := 1 + t.k*t.a*t.D x + t.k*t.slit x

def wallChart (v : Hy (V 4)) : Hy ℝ :=
  1 + t.k*t.a*‖v‖ + t.k*|t.axis ⬝ᵥ v|

def H (j : ℕ) (x : Hy ESU) : Hy ℝ := 1 / (t.D x ^ 3 * t.wall x ^ j)

lemma slit_spec (x : Hy ESU) : Ev (0 ≤ t.slit x ∧ t.slit x ≤ |t.axis ⬝ᵥ t.d x| ∧
    (¬ OnDeck t.chart x → t.slit x = 0)) := by
  refine .of_forall ?_
  intro
  unfold slit thin
  split
  next h =>
    rw [dotProduct_comm t.axis]
    exact ⟨abs_nonneg _, le_refl _, fun hx =>
      (hx ⟨h.1, h.2.trans (by norm_num)⟩).elim⟩
  next => exact ⟨le_refl _, abs_nonneg _, fun _ => rfl⟩

lemma slit_nonneg (x : Hy ESU) : Ev (0 ≤ t.slit x) := (t.slit_spec x).mono fun h => h.1

lemma d_le {x : Hy ESU} (hx : Ev (OnDeck t.chart x)) : Ev (‖t.d x‖ ≤ 0.9) :=
  (hx.and t.cube).mono fun q => (norm_sub_le _ _).trans
    ((add_le_add q.1.norm_le q.2).trans (by norm_num))

lemma wallChart_ge (v : Hy (V 4)) : Ev (1 ≤ t.wallChart v) := by
  unfold wallChart
  filter_upwards [t.pos, t.scales.a_pos] with i hk ha
  exact (le_add_of_nonneg_right (by positivity)).trans (le_add_of_nonneg_right (by positivity))

variable [LocalGeoAPI]

lemma floorD (x : Hy ESU) : Ev (t.k⁻¹ ≤ t.D x) :=
  .of_forall (le_add_of_nonneg_right (cdist_nonneg _ _))

lemma Dpos (x : Hy ESU) : Ev (0 < t.D x) := by ugrow [t.floorD x, t.pos]

lemma wall_ge (x : Hy ESU) : Ev (1 ≤ t.wall x) := by
  unfold wall
  filter_upwards [t.pos, t.scales.a_pos, t.Dpos x, t.slit_nonneg x] with i hk ha hd hs
  exact (le_add_of_nonneg_right (by positivity)).trans (le_add_of_nonneg_right (by positivity))

lemma Hpos (j : ℕ) (x : Hy ESU) : Ev (0 < t.H j x) := by
  unfold H
  filter_upwards [t.Dpos x, t.wall_ge x] with i hd hw
  positivity

lemma d_eqv {x : Hy ESU} (hx : Ev (OnDeck t.chart x)) :
    1 + t.k * ‖t.d x‖ ≐ t.k * t.D x := by
  have he : cdist x t.y ≐ ‖t.d x‖ := deck_dist hx t.deck
  unfold D
  have hn : Ev (0 ≤ cdist x t.y) := .of_forall (cdist_nonneg _ _)
  ugrow [t.pos, he, hn]

lemma peak_of (j : ℕ) {v : Hy (V 4)} {x : Hy ESU} {R : Hy ℝ}
    (hd : t.k * t.D x ≲ R * (1 + t.k * ‖v‖))
    (hw : t.wall x ≲ R * t.wallChart v) :
    t.scope.peak j v ≲ t.k * t.H j x * R^(j+3) := by
  have hp := hw.pow j
  simp only [mul_pow] at hp
  have hn : Ev (t.wall x ^ j ≠ 0) := (t.wall_ge x).mono fun h => by positivity
  change t.k^4 / ((1 + t.k * ‖v‖)^3 * t.wallChart v ^ j) ≲ _
  simp only [pow_add, H]
  ugrow [t.Dpos x, t.pos, hp, hd, hn]

omit [LocalGeoAPI] in
lemma wall_of {v : Hy (V 4)} {x : Hy ESU} {R : Hy ℝ}
    (hr : 1 ≲ R)
    (hd : t.k * t.D x ≲ R * (1 + t.k * ‖v‖))
    (hs : t.k * t.slit x ≲ R * (1 + t.k * |t.axis ⬝ᵥ v|)) :
    t.wall x ≲ R * t.wallChart v := by
  unfold wall wallChart
  ugrow [hr, hd, hs, t.pos, t.scales.a_pos, t.scales.a_le]

lemma peak (j : ℕ) {x : Hy ESU} (hx : Ev (OnDeck t.chart x)) :
    t.scope.peak j (t.d x) ≲ t.k * t.H j x := by
  have hd : t.k * t.D x ≲ 1 * (1+t.k*‖t.d x‖) := by simpa only [one_mul] using (t.d_eqv hx).2
  have hw := t.wall_of .rfl hd (by
    ugrow [t.pos, t.slit_nonneg x, (t.slit_spec x).mono fun h => h.2.1])
  simpa only [one_pow, mul_one] using t.peak_of j hd hw

end Site

/-! ## Pricing the primitive -/

structure Stroke extends Bench where
  n : Hy (Bool → V 4)
  time (i : Bool) : Ev (n i 0 = 1)
  nctrl : Ctrl loss δ 1 n

abbrev Stroke.w (t : Stroke) : Hy (Bool → Tip) := fun i => ⟨t.y, t.e i, t.π, t.n i⟩

lemma Stroke.hood_eq (t : Stroke) (j : ℕ) (x : Hy ESU) (i : Bool) :
    Ev (hood j t.s t.k x (t.w i) = t.H j x) := .of_forall rfl

variable [LocalGeoAPI]

namespace Tick

variable (t : Tick)

lemma curtain (x : Hy ESU) : ‖t.s.curtain x‖ ≲ 1 := by
  by_cases hx : Ev (OnDeck t.chart x)
  · have hj := Budget.bound_base.mp (Tile.trim_jet .base t.s (deck_bound hx)).val
    ugrow [hj, hx.mono fun h => Tile.curtain_eq h.valid]
  · ugrow [(ev_not.mpr hx).mono fun h => Tile.curtain_zero h]

lemma wt (x y : Hy ESU) : ‖weight t.s x y‖ ≲[loss] 1 := by
  unfold weight; ugrow [t.curtain x, t.curtain y]

lemma trim_deriv {x : Hy ESU} (hx : Ev (OnDeck t.chart x)) :
    ‖fderiv ℝ t.s.trim (t.chart.focus x)‖ ≲[loss] 1 :=
  (Tile.trim_jet _ t.s (deck_bound hx)).fderiv.val

lemma vel_matrix {x : Hy ESU} (hx : Ev (OnDeck t.chart x)) :
    ‖(t.chart.freq (t.chart.focus x))ᵀ‖ ≲[loss] 1 := by
  simpa only [norm_transpose] using loss.of_bound (Deck.freq t.chart (deck_bound hx))

lemma trimDot_bound {v : Hy Tip} (hx : Ev (OnDeck t.chart v.y)) (hv : ‖v.n‖ ≲[loss] 1) :
    trimDot t.s v ≲[loss] 1 := by
  have hy : ‖velocity t.s v‖ ≲[loss] 1 :=
    (loss.of_bound (Deck.mv _ _)).trans (by ugrow [t.vel_matrix hx, hv])
  have h : ‖trimDot t.s v‖ ≲[loss] 1 := by
    unfold trimDot
    vgrow [t.trim_deriv hx, hy]
  ugrow [h]

end Tick

namespace Stroke

variable (t : Stroke)

lemma vel : Ctrl loss t.δ 1 (fun i => velocity t.s (t.w i)) :=
  ((Ctrl.const (t.vel_matrix t.deck)).bilinear mulVecB t.nctrl).mono (by ugrow [])

lemma trim_ctrl : Ctrl loss t.δ 1 (fun i => trimDot t.s (t.w i)) :=
  ((Ctrl.const (t.trim_deriv t.deck)).ap t.vel).mono (by ugrow [])

lemma vel_sub {v : Hy Tip} (hx : Ev (OnDeck t.chart v.y)) (i : Bool) :
    ‖velocity t.s v - velocity t.s (t.w i)‖ ≲[loss] ‖v.n - t.n i‖ + t.D v.y := by
  let X : Hy (V 4) := t.chart.focus v.y
  have hL : ‖(t.chart.freq X - t.chart.freq t.Y)ᵀ‖ ≲ t.D v.y := by
    simp only [norm_transpose]
    apply (Deck.freq_lip t.chart (deck_bound hx) t.bounded).trans
    change ‖t.d v.y‖ ≲ _
    ugrow [t.pos, t.d_eqv hx]
  have he : Ev (velocity t.s v - velocity t.s (t.w i) =
      (t.chart.freq X)ᵀ *ᵥ (v.n - t.n i) +
      (t.chart.freq X - t.chart.freq t.Y)ᵀ *ᵥ t.n i) :=
    .of_forall (by intro; rw [mulVec_sub, transpose_sub, sub_mulVec, sub_add_sub_cancel];rfl)
  apply Budget.Bound.trans (.norm_ev_eq he)
  exact .norm_add
    ((loss.of_bound (Deck.mv _ _)).trans (by ugrow [t.Dpos v.y, t.vel_matrix hx]))
    ((loss.of_bound (Deck.mv _ _)).trans (by ugrow [t.Dpos v.y, hL, t.nctrl.side i]))

variable [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F]
    [IsScalarTower ℝ ℂ F]
    {B : Hy ℝ} {A : Hy (Glyph F)}

lemma nice (h : t.Coat 0 B A) (x : Hy ESU) (i : Bool) :
    Ev (Nice (art t.s A) x (t.w i)) :=
  (t.deck.and (h.side i).plays).mono fun q => nice_art q.1 q.2

variable [FiniteDimensional ℝ F] [StirAPI]

private lemma vibe (h : t.Coat 0 B A) (j : ℕ) {x : Hy ESU}
    (hx : Ev (OnDeck t.chart x)) :
    Ctrl loss t.δ (B * t.k * t.H j x)
      (fun i => vibrate (t.d x) (A (mark t.s (t.w i)))) := by
  have hb := h.size (t.d_le hx) j
  simp only [center_zero] at hb
  refine hb.mono ?_
  change B * t.scope.peak j (t.d x) ≲[loss] _
  ugrow [t.peak j hx]

lemma art_size (h : t.Coat 0 B A) (j : ℕ) (x : Hy ESU) :
    Ctrl loss t.δ (B * t.k * t.H j x) (fun i => art t.s A x (t.w i)) := by
  by_cases hx : Ev (OnDeck t.chart x)
  · exact ((Ctrl.const (t.wt _ _)).smul (t.vibe h j hx)).mono (by ugrow [])
  · exact Ctrl.zero.congr fun _ => (ev_not.mpr hx).mono fun h => varnish_off h _ _

lemma art_tilt (h : t.Coat 1 B A) (j : ℕ) (x : Hy ESU) :
    Ctrl loss t.δ (B * t.k ^ 2 * t.D x * t.H j x) (fun i => art t.s A x (t.w i)) := by
  by_cases hx : Ev (OnDeck t.chart x)
  · have hb := h.tilt (t.d_le hx) j
    simp only [center_zero] at hb
    refine ((Ctrl.const (t.wt _ _)).smul hb).mono ?_
    change 1 * (B * (1 + t.k * ‖_‖) * _) ≲[loss] _
    ugrow [t.peak j hx, t.d_eqv hx]
  · exact Ctrl.zero.congr fun _ => (ev_not.mpr hx).mono fun h => varnish_off h _ _

private lemma nuisance (h : t.Coat 0 B A) (j : ℕ) (x : Hy ESU)
    {L : Hy ℝ} {v : Hy (Bool → Param)} (hl : 1 ≲[loss] L)
    (hv : Ctrl loss t.δ L v) :
    Ctrl loss t.δ (B * t.k ^ 2 * t.D x * t.H j x * L) (fun i =>
      varnish t.s x t.y (pulse (center A (t.z i)) (v i)) +
      (t.s.curtain x * trimDot t.s (t.w i)) • vibrate (t.d x) (A (t.z i))) := by
  by_cases hx : Ev (OnDeck t.chart x)
  · apply Ctrl.add
    · refine ((Ctrl.const (t.wt _ _)).smul (h.tilt_pulse (t.d_le hx) j hv)).mono ?_
      change 1 * (B * L * (1+t.k*‖_‖) * _) ≲[loss] _
      ugrow [t.peak j hx, t.d_eqv hx]
    · have hc := (Ctrl.const (loss.of_bound (t.curtain x))).smul t.trim_ctrl
      exact (hc.smul (t.vibe h j hx)).mono (by ugrow [hl, t.floorD x, t.pos])
  · refine Ctrl.zero.congr fun i => ?_
    filter_upwards [ev_not.mpr hx] with _ hn
    rw [varnish_off hn, Tile.curtain_zero hn, zero_mul, zero_smul, zero_add]

end Stroke

/-- A pair of advances on which to test the one-ray estimate. The time
and rate cost are common. -/
structure Pass (t : Stroke) (u : Hy (Bool → ℝ → Tip)) (r L : Hy ℝ) : Prop where
  advances (i : Bool) : Ev (Advances (u i) r)
  at_w (i : Bool) : Ev (u i r = t.w i)
  big : 1 ≲[loss] L
  rate_ctrl : Ctrl loss t.δ L (fun i => rate (u i) r)

namespace Stroke

variable [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F]
    [IsScalarTower ℝ ℂ F] [FiniteDimensional ℝ F] [StirAPI]
    (t : Stroke) {B : Hy ℝ} {A : Hy (Glyph F)}

lemma along (h : t.Coat 0 B A) (j : ℕ) (x : Hy ESU)
    {u : Hy (Bool → ℝ → Tip)} {r L : Hy ℝ} (hp : Pass t u r L) :
    (∀ i, Ev (DifferentiableAt ℝ (fun τ => art t.s A x (u i τ)) r)) ∧
    Ctrl loss t.δ (B * t.k ^ 2 * t.D x * t.H j x * L)
      (fun i => front t.s A x (t.w i) - deriv (fun τ => art t.s A x (u i τ)) r) := by
  let v : Hy (Bool → Param) := fun i => (velocity t.s (t.w i), rate (u i) r)
  have hv : Ctrl loss t.δ L v := (t.vel.mono hp.big).prod hp.rate_ctrl
  let rest : Hy (Bool → F) := fun i =>
    varnish t.s x t.y (pulse (center A (t.z i)) (v i)) +
    (t.s.curtain x * trimDot t.s (t.w i)) • vibrate (t.d x) (A (t.z i))
  have he (i) : Ev (HasDerivAt (fun τ => art t.s A x (u i τ))
      (front t.s A x (t.w i) + rest i) r) := by
    filter_upwards [hp.advances i, hp.at_w i, (h.side i).plays, t.time i, t.deck]
      with _ ha he hh ht hd
    have hd := art_along (s := t.s) (A := A)
      (by rw [he]; exact hh) ha (by rw [he]; exact ht) (by rw [he]; exact hd) x
    rw [he, add_assoc] at hd
    exact hd
  refine ⟨fun i => (he i).mono fun h => h.differentiableAt,
    (t.nuisance h j x hp.big hv).neg.congr fun i => ?_⟩
  filter_upwards [he i] with _ hh
  rw [hh.deriv, sub_add_cancel_left]

lemma first (h : t.Coat 0 B A) (j : ℕ) (i : Bool)
    {u : Hy (ℝ → Tip)} {r : Hy ℝ} (ha : Ev (Advances u r))
    (ht : Ev ((u r).n 0 = 1)) (hv : ‖(u r).n‖ ≲[loss] 1) :
    let x : Hy ESU := (u r).y
    Ev (DifferentiableAt ℝ (fun τ => art t.s A (u τ).y (t.w i)) r) ∧
    ‖front t.s A x (t.w i) + deriv (fun τ => art t.s A (u τ).y (t.w i)) r‖ ≲[loss]
      B * t.k ^ 2 * (‖(u r).n - t.n i‖ + t.D x) * t.H j x := by
  intro x
  by_cases hx : Ev (OnDeck t.chart x)
  · let v : Hy (V 4) := velocity t.s (u r) - velocity t.s (t.w i)
    have he := (((ha.and ht).and hx).and (h.side i).plays).mono
      fun q => art_first (s := t.s) (w := t.w i) (A := A) q.2 q.1.1.1 q.1.1.2 q.1.2
    refine ⟨he.mono fun h => h.1,
      Budget.Bound.trans (.norm_ev_eq (he.mono fun h => h.2)) (.norm_add ?_ ?_)⟩
    · have hz := (h.side i).tone_size (t.d_le hx) j v
      simp only [center_zero] at hz
      unfold varnish
      simp only [norm_smul]
      apply ((t.wt x t.y).mul hz).trans
      change 1 * (t.k * ‖v‖ * _ * _) ≲[loss] _
      ugrow [t.vel_sub hx i, t.peak j hx]
    · simp only [norm_smul, norm_mul]
      have hs : ‖trimDot t.s (u r)‖ * ‖t.s.curtain t.y‖ ≲[loss] 1 := by
        ugrow [t.curtain t.y, t.trimDot_bound hx hv]
      apply (hs.mul ((t.vibe h j hx).side i)).trans
      ugrow [t.pos, t.floorD x]
  · have he := (ha.and (ev_not.mpr hx)).mono
      fun q => art_first_off (s := t.s) (w := t.w i) (A := A) q.1 q.2
    exact ⟨he.mono fun h => h.1,
      Budget.Bound.trans (.norm_ev_eq (he.mono fun h => h.2)) .norm_zero_bound⟩

end Stroke

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.Glazier
