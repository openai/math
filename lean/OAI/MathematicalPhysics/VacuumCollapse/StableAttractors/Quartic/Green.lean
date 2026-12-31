module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Quartic.Quartets
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Quartic.Low
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.FifthPlotFine
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Quartic.RadAPI
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcBdRewrite
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobCBounds
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPDiff
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEstSym

/-!
# Cutoff estimates and Green identities through focus [V] K5–6

Localize by a smooth radial cutoff and take the limit. The fields needn't be
absolutely integrable. This file organizes the *remainder* estimates,
where a strict gain makes absolute values suffice; and the radial FTC flux
for principal terms. Only scalar fields here; Scatter will connect this
module and Incident, using V K5–6 conventions (briefly, errors and powers of
radius on an incoming or outgoing closed hemisphere at fixed slow time;
the relevant data from Low are `label` and `Far`).

We express decay as price bounds along an arbitrary escaping sequence
(“ray”; not necessarily straight), with length as scale. In particular,
bounds recover uniform estimates with arbitrarily small power loss.

* `Cut.helm`: outgoing field fits `Resolvent`, from decay.
* `Cut.balance`: Green's identity as a `Closing`.
* `Out2.zero`: outgoing second harmonic with vanishing Green
  current has no radiation.
* `green_limit`: first-harmonic Green pairing through secular growth.
  Move both derivatives to the testing packet, subtract its skew
  pairing against the incident packet times the secular multiplier.
  This last piece of apparent flux costs zero by Plancherel:
  the low beat spectrum of the skew pairing gains two orders,
  so the test is lawful even for this growing multiplier.
* `green_zero`: for nonsecular fields, read absence of outgoing variation
  from the homogeneous equation.

## Localization to the far field
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Quartic

set_option autoImplicit false
@[expose] public section
noncomputable section
open scoped BdRewrite Dominance Est PD Price
open Filter MeasureTheory

open scoped Accelerate Real ComplexConjugate EstAuto Topology

/-- Arbitrary path to infinity (hyperpoint). -/
structure Ray where
  x : ℋ (X 3)
  big [Cur] : 1 < len x
  escape (c : ℝ) : Ev (c ≤ len x)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

namespace Ray

variable (r : Ray)

def K : Scale := ⟨len r.x, r.big, r.escape⟩
abbrev S (p : ℝ) (f : ℋ (X 3 → E)) := r.K.Sym (-1) p f r.x

lemma mag : r.K.Mag 1 (len r.x) := by
  change r.K.Mag 1 r.K.val
  dominance only

lemma pos [Cur] : 0 < len r.x := r.K.pos

lemma uniform {P : X 3 → Prop} (h : ∀ r : Ray, Ev (P r.x)) :
    ∃ L : ℝ, ∀ x, L ≤ len x → P x := by
  by_contra! bad
  choose p a b using bad
  let r : Ray :=
    { x := p (Cur.n + 2)
      big := lt_of_lt_of_le (by price) (a _)
      escape := fun c => by
        obtain ⟨n, hn⟩ := exists_nat_ge c
        evt [Ev.le_n n] with hn'
        exact le_trans (by price) (a _) }
  exact Ev.not_iff.mp (Ev.all (b _)) (h r)

end Ray

/-! ### Closing errors by strict gain

`Closing` records integrability for big parameter and convergence
of totals (against volume here). To justify dominated convergence it
suffices that we agree on each compact for sufficiently large parameter,
and on rays have a strict gain beyond price -3 plus a fixed integrable envelope.
-/

private lemma close_sweep {f : ℝ → X 3 → E} {g : X 3 → E} {H : X 3 → ℝ} {q : ℝ}
    (hc : ∀ R, Continuous (f R)) (hq : q < -3) (hH : Integrable H)
    (hlocal : ∀ L, ∀ᶠ R in atTop, ∀ x, len x ≤ L → f R x = g x)
    (h : ∀ (r : Ray) (R : ℋ ℝ), Ev (‖f R r.x‖ ≤ (1 + ‖r.x‖)^q + |H r.x|)) :
    Closing volume f (∫ x, g x) := by
  obtain ⟨L, hL⟩ : ∃ L, ∀ x, L ≤ len x → ∀ R, ‖f R x‖ ≤ (1 + ‖x‖)^q + |H x| :=
    Ray.uniform fun r => Ev.forall_iff.mpr (h r)
  let S := Metric.closedBall (0 : X 3) L
  obtain ⟨R₀, h₀⟩ := (hlocal L).exists
  let A x := S.indicator (fun y => ‖f R₀ y‖) x
  have hA : Integrable A :=
    ((hc R₀).norm.continuousOn.integrableOn_compact (isCompact_closedBall _ _)).integrable_indicator
      measurableSet_closedBall
  have jap : Integrable (fun x : X 3 => (1 + ‖x‖)^q) := by
    rw [← neg_neg q]
    apply integrable_one_add_norm
    simpa [X, Module.finrank_pi] using (show (3 : ℝ) < -q by price)
  let B x := (1 + ‖x‖)^q + |H x| + A x
  have hB : Integrable B := (jap.add hH.abs).add hA
  have bound : ∀ᶠ R in atTop, ∀ᵐ x ∂volume, ‖f R x‖ ≤ B x := by
    filter_upwards [hlocal L] with R hR
    apply Eventually.of_forall
    intro x
    rcases le_total L (len x) with hx | hx
    · exact (hL x hx R).trans (le_add_of_nonneg_right (Set.indicator_nonneg (fun y _ => norm_nonneg _) _))
    · have hx' : x ∈ S := mem_closedBall_zero_iff.mpr ((norm_le_len x).trans hx)
      rw [hR x hx, ← h₀ x hx]
      unfold B A
      rw [Set.indicator_of_mem hx']
      exact le_add_of_nonneg_left (by positivity)
  exact ⟨bound.mono (fun R hR => hB.mono' (hc R).aestronglyMeasurable hR),
    tendsto_integral_filter_of_dominated_convergence B
      (.of_forall fun R => (hc R).aestronglyMeasurable) bound hB
      (.of_forall fun x => tendsto_const_nhds.congr' ((hlocal _).mono fun R hR => (hR x le_rfl).symm))⟩

omit [NormedSpace ℝ E] in
private lemma japanese (r : Ray) {f : ℋ E} {p q : ℝ} (h : r.K.Bd p f) (lt : p < q) (hq : q ≤ 0) :
    Ev (‖f‖ ≤ (1 + ‖r.x‖)^q) := by
  have hx : Ev (‖r.x‖ ≤ len r.x) := Ev.all (norm_le_len _)
  dominance [r.mag]

private lemma sweep {f : ℝ → X 3 → E} {g : X 3 → E}
    (hc : ∀ R, Continuous (f R))
    (hlocal : ∀ L, ∀ᶠ R in atTop, ∀ x, len x ≤ L → f R x = g x)
    (p : ℝ) (hp : p < -3)
    (h : ∀ (r : Ray) (R : ℋ ℝ), r.K.Bd p (f R r.x)) :
    Closing volume f (∫ x, g x) := by
  obtain ⟨q, pq, q3⟩ := exists_between hp
  apply close_sweep hc q3 (integrable_zero _ _ _) hlocal
  intro r R
  simpa only [Pi.zero_apply, abs_zero, add_zero] using japanese r (h r R) pq (by price)

lemma sweep_zero {f : ℝ → X 3 → E} (p : ℝ) (hp : p < -3)
    (hc : ∀ R, Continuous (f R))
    (hlocal : ∀ L, ∀ᶠ R in atTop, ∀ x, len x ≤ L → f R x = 0)
    (h : ∀ (r : Ray) (R : ℋ ℝ), r.K.Bd p (f R r.x)) :
    Closing volume f 0 := by
  simpa using sweep hc (g := fun _ => 0) hlocal p hp h

attribute [local est_unfold] Ray.S

namespace Ray

variable (r : Ray)

lemma self : r.S 1 (fun x => x) := by
  have hx : Ev (‖r.x‖ ≤ len r.x) := Ev.all (norm_le_len _)
  unfold S; est [r.mag]

lemma radius : r.S 1 len := by
  have h : r.S 2 (fun x => len x ^ 2) := by
    simp only [len_sq]
    unfold S; est [r.self]
  conv => arg 3; ext; ext; rw [← Real.sqrt_sq (len_nonneg _)]
  unfold S; est [r.mag, Ev.all r.pos]
  dominance

lemma smooth {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {f : ℋ (X 3 → F)} {g : F → E} {s : Set F}
    (hf : r.S 0 f) (hg : COn ⊤ g s) (hs : IsCompact s) (h : Ev (f r.x ∈ s)) :
    r.S 0 (fun y => g (f y)) := by
  simp only [S, Scale.Sym, Real.rpow_zero] at *
  exact hf.smooth hg (.of_compact hs h)

end Ray

/-! ### The cutoff. Equals one near zero, each derivative gains one power
uniformly for all parameters. -/

def cut (R : ℝ) (x : X 3) : ℝ :=
  Real.smoothTransition (2 - len x / max 1 R)

namespace Cut
open HasIntegral.Extensions

variable (R : ℝ)

lemma range (x : X 3) : cut R x ∈ Set.Icc 0 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

lemma one {x : X 3} (hx : len x < max 1 R) : cut R =ᶠ[𝓝 x] fun _ => 1 := by
  filter_upwards [continuous_len.continuousAt.eventually (gt_mem_nhds hx)] with y hy
  change len y < _ at hy
  exact Real.smoothTransition.one_of_one_le (by price)

lemma zero {x : X 3} (hx : 2 * max 1 R < len x) : cut R =ᶠ[𝓝 x] fun _ => 0 := by
  filter_upwards [continuous_len.continuousAt.eventually (lt_mem_nhds hx)] with y hy
  change _ < len y at hy
  exact Real.smoothTransition.zero_of_nonpos (by price)

lemma eventually_one (L : ℝ) :
    ∀ᶠ R in atTop, ∀ x, len x ≤ L → cut R =ᶠ[𝓝 x] fun _ => 1 :=
  (eventually_gt_atTop L).mono fun R hR x hx => one R (by price)

lemma compact : HasCompactSupport (cut R) := by
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 (2 * max 1 R))
  intro x hx
  have : len x ≤ 2 * max 1 R := le_of_not_gt fun he => hx (zero R he).self_of_nhds
  exact mem_closedBall_zero_iff.mpr ((norm_le_len x).trans this)

lemma reg (x : X 3) : CAt ⊤ (cut R) x := by
  by_cases hx : x = 0
  · subst x
    exact contDiffAt_const.congr_of_eventuallyEq (one R (by rw [len_zero]; positivity))
  · have h (y) : CAt ⊤ Real.smoothTransition y :=
      Real.smoothTransition.contDiff.contDiffAt
    unfold cut; simp only [div_eq_mul_inv]
    est; exact hx

lemma symbol (r : Ray) (R : ℋ ℝ) : r.S 0 (cut R) := by
  by_cases h : Ev (2 * max 1 R < len r.x)
  · exact (Gauge.Sym.kfixed (0:ℝ)).congr (h.mono fun h' => zero R h')
  rw [← Ev.not_iff] at h
  push Not at h
  unfold cut
  apply r.smooth (s := Set.Icc 0 2) _ (fun y _ => Real.smoothTransition.contDiff.contDiffAt)
    isCompact_Icc
  · evt [h]
    constructor <;> price [r.pos]
  simp only [Ray.S, div_eq_mul_inv]
  est [r.radius, r.mag, Ev.all r.pos]

lemma deriv_compact (i : Fin 3) : HasCompactSupport (pd i (cut R)) :=
  CBd.compact_pds (compact R) [i]

lemma deriv_cont (i : Fin 3) : Continuous (pd i (cut R)) :=
  continuous_iff_continuousAt.mpr fun x => ((reg R x).pd (l := ⊤) i le_top).continuousAt

lemma deriv_price (r : Ray) (R : ℋ ℝ) (i : Fin 3) :
    r.K.Bd (-1) (pd i (cut R) r.x) := by
  simpa using ((symbol r R).kpd i).kval

lemma deriv_zero {R} {x : X 3} (h : cut R =ᶠ[𝓝 x] fun _ => 1) (i : Fin 3) :
    pd i (cut R) =ᶠ[𝓝 x] fun _ => 0 :=
  (pd_congr_ev i h).trans (.of_forall fun _ => pd_const ..)

def lap (x : X 3) : ℝ := ∑ i, pd i (pd i (cut R)) x

lemma lap_cont : Continuous (lap R) := by
  have hr (x) : CAt ⊤ (lap R) x := by unfold lap; est [reg R]
  exact continuous_iff_continuousAt.mpr fun x => (hr x).continuousAt

lemma lap_price (r : Ray) (R : ℋ ℝ) : r.K.Bd (-2) (lap R r.x) := by
  have : r.S (-2) (lap R) := by
    unfold Ray.S lap
    est [symbol r R]
  exact this.kval

lemma lap_zero {R} {x : X 3} (h : cut R =ᶠ[𝓝 x] fun _ => 1) : lap R x = 0 :=
  Finset.sum_eq_zero fun i _ => (pd_congr i (deriv_zero h i)).trans (pd_const ..)

variable {f g F : Profile3}

lemma test (hf : ∀ x, CAt ⊤ f x) : TestFn (shade cut f R) :=
  ⟨contDiff_iff_contDiffAt.mpr fun x => (reg R x).smul (hf x), (compact R).smul_right⟩

lemma shade_full {R} {x : X 3} (h : cut R =ᶠ[𝓝 x] fun _ => 1) :
    shade cut f R =ᶠ[𝓝 x] f :=
  h.mono fun y hy => by simp [shade, hy]

lemma hel_congr {x} (h : f =ᶠ[𝓝 x] g) (k) : hel k f x = hel k g x := by
  simp only [hel, pd_congr _ (pd_congr_ev _ h), h.eq_of_nhds]

lemma hel_shade (hf : ∀ x, CAt ⊤ f x) (k) (x) :
    hel k (shade cut f R) x =
      lap R x • f x + (2 : ℂ) * (∑ i, pd i (cut R) x • pd i f x) +
        cut R x • hel k f x := by
  have hc := reg R
  unfold hel shade lap
  pdiff
  simp only [Complex.real_smul, Finset.sum_add_distrib, Complex.ofReal_sum, mul_add, ← Finset.sum_mul,
    ← Finset.mul_sum]
  ring

/-! ### Energy limits

To get L² convergence to a field f with spectrum, reduce by the L² tail:
it suffices that the error relative to χ_R f has price -15/8 (and escapes
every compact). Main application: multiplying by the Helmholtz symbol on
Fourier side corresponds to cutting off the source in physical space,
up to the commutator in `hel_shade`, where cutoff derivatives gain enough.
-/

private lemma energy_limit {u : ℝ → Profile3} (hc : ∀ R, Continuous (u R))
    (hf : Spec f F)
    (hlocal : ∀ L, ∀ᶠ R in atTop, ∀ x, len x ≤ L → u R x = f x)
    (h : ∀ (r : Ray) (R : ℋ ℝ), r.K.Bd (-15/8) (u R r.x - shade cut f R r.x)) :
    Tendsto (fun R => energy (u R - f)) atTop (𝓝 0) := by
  let H x := 2 * ‖f x‖ ^ 2
  have hH : Integrable H := hf.phys.norm.integrable_sq.const_mul _
  have : Closing volume (fun R x => ‖u R x - f x‖ ^ 2) (∫ _x : X 3, (0 : ℝ)) := by
    apply close_sweep (fun R => ((hc R).sub hf.cont).norm.pow 2)
      (show (-7/2 : ℝ) < -3 by norm_num) hH
    · exact fun L => (hlocal L).mono fun R hr x hx => by simp [hr x hx]
    intro r R
    have p : r.K.Bd (-15/4) (2 * ‖u R r.x - shade cut f R r.x‖ ^ 2) := by
      dominance only [h r R]
    evt [japanese r p (show (-15/4 : ℝ) < -7/2 by norm_num) (by norm_num)] with e
    unfold H
    have e' : ‖shade cut f R r.x - f r.x‖ ≤ ‖f r.x‖ := by
      rw [show shade cut f R r.x - f r.x = (cut R r.x - 1) • f r.x by simp [shade, sub_smul],
        norm_smul]
      obtain ⟨a, b⟩ := range R r.x
      price
    simp only [Pi.pow_apply, Pi.sub_apply]
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have i := (norm_sub_le_norm_sub_add_norm_sub (u R r.x) _ _).trans (add_le_add le_rfl e')
    apply ((pow_le_pow_left₀ (norm_nonneg _) i 2).trans add_sq_le).trans
    rw [mul_add]
    exact add_le_add ((le_abs_self _).trans e) (le_abs_self _)
  simpa [energy] using this.lim

lemma direct (hf : ∀ x, CAt ⊤ f x) (h : Spec f F) :
    Resolvent (shade cut f) (fun _ => 1) F := by
  apply Resolvent.direct (fun R => test R hf) h
  apply energy_limit (fun R => (test R hf).reg.continuous) h
  · exact fun L => (eventually_one L).mono fun R hR x hx => (shade_full (hR x hx)).eq_of_nhds
  · intro r R
    simp only [sub_self]
    exact .zero

lemma helm (s : Channel) (hf : ∀ x, CAt ⊤ f x) (h : Spec (-hel s.k f) F)
    (val : ∀ r : Ray, r.K.Bd (1/8) (f r.x))
    (grad : ∀ (r : Ray) i, r.K.Bd (-7/8) (pd i f r.x)) :
    Resolvent (shade cut f) s.denom F := by
  apply Resolvent.helm s (fun R => test R hf) h
  apply energy_limit (fun R => ((test R hf).spec_hel s.k).cont) h
  · exact fun L => (eventually_one L).mono fun R hR x hx =>
      congrArg Neg.neg (hel_congr (shade_full (hR x hx)) _)
  intro r R
  simp only [Pi.neg_apply, hel_shade _ hf]
  conv =>
    arg 3; ext
    rw [shade, Pi.neg_apply, smul_neg, sub_neg_eq_add, neg_add, neg_add_cancel_right]
  est [lap_price r R, deriv_price r R]

lemma gradient (hf : ∀ x, CAt ⊤ f x)
    (val : ∀ r : Ray, r.K.Bd (-7/8) (f r.x))
    (grad : ∀ (r : Ray) i, r.K.Bd (-15/8) (pd i f r.x)) :
    GradBound (shade cut f) := by
  have one (i) :
      Tendsto (fun R => energy (pd i (shade cut f R))) atTop (𝓝 (energy (pd i f))) := by
    unfold energy
    apply Closing.lim
    apply sweep _ _ (-15/4) (by norm_num)
    · intro r R
      have hc := reg
      unfold shade
      pdiff
      est [deriv_price r R, (symbol r R).kval]
    · exact fun R => ((test R hf).diff i).reg.continuous.norm.pow _
    · exact fun L => (eventually_one L).mono fun R hR x hx => by
        rw [pd_congr i (shade_full (f := f) (hR x hx))]
  exact ⟨_, (tendsto_finsetSum _ (fun i _ => one i)).eventually
    (ge_mem_nhds (lt_add_one _))⟩

/-- For testing apparent growth in the secular flux, using spectral cancellation. -/
lemma btest {b : X 3 → ℝ} (hb : ∀ x, CAt ⊤ b x) (hs : ∀ r : Ray, r.S (9/8) b) (i : Fin 3) :
    Resolvent (fun R x => pd i (cut R) x • (b x : ℂ)) Channel.minus.denom 0 := by
  let u (R : ℝ) (x : X 3) := pd i (cut R) x • (b x : ℂ)
  have hu (R) : TestFn (u R) := by
    refine ⟨contDiff_iff_contDiffAt.mpr ?_, (deriv_compact R i).smul_right⟩
    change ∀ x, CAt ⊤ (u R) x
    intro x; unfold u; est [reg R]
  apply Resolvent.helm _ hu Spec.zero
  norm_num only [Channel.k]
  apply energy_limit (fun R => ((hu R).spec_hel 0).cont) Spec.zero
  · intro L
    filter_upwards [eventually_one L] with R hR
    intro x hx
    have h : u R =ᶠ[𝓝 x] fun _ => 0 :=
      (deriv_zero (hR x hx) i).mono fun y hy => by simp [u, hy]
    rw [Pi.neg_apply, Pi.zero_apply, hel_congr h _, hel]
    pdiff
    simp
  · intro r R
    have su : r.S (1/8) (u R) := by unfold Ray.S u; est [symbol r R]
    have h : r.S (-15/8) (hel 0 (u R)) := by
      unfold Ray.S hel
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_smul, add_zero]
      est
    simpa only [shade, Pi.neg_apply, Pi.zero_apply, smul_zero, sub_zero] using h.kval.neg

/-! ### Integration by parts -/

lemma lap_error {v : X 3 → E} (hc : Continuous v) (p : ℝ) (hp : p < -1)
    (hv : ∀ r : Ray, r.K.Bd p (v r.x)) :
    Closing volume (fun R x => lap R x • v x) 0 := by
  apply sweep_zero (-2 + p) (by price) (fun R => (lap_cont R).smul hc)
  · exact fun L => (eventually_one L).mono fun R hR x hx => by simp [lap_zero (hR x hx)]
  · intro r R; est [lap_price r R]

lemma deriv_error {v : X 3 → E} (p : ℝ) (hp : p < -2)
    (hv : ∀ r : Ray, r.K.Bd p (v r.x)) (i : Fin 3)
    (hc : ∀ R, Continuous (fun x => pd i (cut R) x • v x)) :
    Closing volume (fun R x => pd i (cut R) x • v x) 0 := by
  apply sweep_zero (-1 + p) (by price) hc
  · exact fun L => (eventually_one L).mono fun R hR x hx => by
      simp [(deriv_zero (hR x hx) i).eq_of_nhds]
  · intro r R; est [deriv_price r R]

private lemma divergence {u : ℝ → Profile3} (hu : ∀ R, TestFn (u R)) (i : Fin 3) :
    Closing volume (fun R => pd i (u R)) 0 := by
  refine .of_match tendsto_const_nhds (.of_forall fun R => ⟨((hu R).diff i).integrable, ?_⟩)
  have hn : Torus.cvol 3 ≠ 0 := by unfold Torus.cvol; positivity
  simpa [freq, Torus.ft, Torus.wave, hn] using (hu R).diff_freq i 0

lemma div_error (hf : ∀ x, CAt ⊤ f x) (p : ℝ) (hp : p < -2)
    (h : ∀ r : Ray, r.K.Bd p (f r.x)) (i : Fin 3) :
    Closing volume (shade cut (pd i f)) 0 := by
  have hc := continuous_iff_continuousAt.mpr (fun x => (hf x).continuousAt)
  refine ((divergence (fun R => test R hf) i).sub
    (deriv_error p hp h i (fun R => (deriv_cont R i).smul hc))).same ?_ (sub_zero _)
  intro R x
  have := reg R
  unfold shade
  pdiff
  abel

private lemma adjoint {u : ℝ → Profile3} (hu : ∀ R, TestFn (u R))
    (hg : ∀ x, CAt ⊤ g x) (k : ℝ) :
    Closing volume (fun R x => conj (u R x)*hel k g x - conj (hel k (u R) x)*g x) 0 := by
  have hc (R x) : CAt ⊤ (u R) x := (hu R).reg.contDiffAt
  have hr (x) : CAt ⊤ (starRingEnd ℂ) x := Complex.conjCLE.contDiff.contDiffAt
  have e (x y : ℂ) : fderiv ℝ (starRingEnd ℂ) x y = conj y :=
    DFunLike.congr_fun Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.fderiv y
  have hw i R : TestFn (fun x => conj (u R x)*pd i g x - conj (pd i (u R) x)*g x) := by
    refine ⟨contDiff_iff_contDiffAt.mpr fun x => ?_, ?_⟩
    · change CAt ⊤ _ _
      est
    · exact ((hu R).compact.comp_left (map_zero (starRingEnd ℂ))).mul_right.sub
        (((hu R).diff i).compact.comp_left (map_zero (starRingEnd ℂ))).mul_right
  refine (Closing.sum fun i => divergence (hw i) i).same ?_ (by simp)
  intro R x
  unfold hel
  pdiff
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
    Complex.real_smul, map_add, map_mul, map_sum, Complex.conj_ofReal, e]
  ring

/-- Bookkeeping for Green identities at cutoff χ = cut R. Schematically,
`∫ χ b = ∫ ((Δχ) m + 2∇χ · j)`. "Balance" means the defect closes at zero;
works well for linear combinations even if one doesn't yet know convergence
for their pieces. -/
def Balance (b m : X 3 → ℝ) (j : Fin 3 → X 3 → ℝ) : Prop :=
  Closing volume (fun R x =>
    cut R x * b x - lap R x * m x - 2 * ∑ i, pd i (cut R) x * j i x) 0

namespace Balance

variable {b b' m m' : X 3 → ℝ} {j j' : Fin 3 → X 3 → ℝ}

lemma congr (h : Balance b m j)
    (eb : ∀ x, b x = b' x) (em : ∀ x, m x = m' x) (ej : ∀ i x, j i x = j' i x) :
    Balance b' m' j' := by
  unfold Balance at *
  simpa only [eb, em, ej] using h

lemma add (h : Balance b m j) (h' : Balance b' m' j') :
    Balance (fun x => b x + b' x) (fun x => m x + m' x) (fun i x => j i x + j' i x) := by
  refine (Closing.add h h').same ?_ (add_zero _)
  intro R x
  simp only [mul_add, Finset.sum_add_distrib]
  ring

lemma settle (h : Balance b m j) {a : ℝ}
    (hl : Closing volume (fun R x => lap R x * m x) 0)
    (hf : Closing volume (fun R x => ∑ i, pd i (cut R) x * j i x) a) :
    Closing volume (shade cut b) (2*a) := by
  refine ((Closing.add h hl).add (hf.smul 2)).same ?_ (by simp)
  intro R x
  unfold shade
  simp only [smul_eq_mul]
  ring

end Balance

lemma balance (hf : ∀ x, CAt ⊤ f x) (hg : ∀ x, CAt ⊤ g x)
    (k : ℝ) (L : ℂ →L[ℝ] ℝ) :
    Balance (fun x => L (conj (f x) * hel k g x - conj (hel k f x) * g x))
      (fun x => L (conj (f x) * g x))
      (fun i x => L (conj (pd i f x) * g x)) := by
  refine ((adjoint (fun R => test R hf) hg k).clm L).same ?_ (map_zero L)
  intro R x
  simp only [← smul_eq_mul (α := ℝ), ← map_smul, ← map_sum, ← map_sub]
  congr 1
  rw [hel_shade _ hf, shade]
  simp only [Complex.real_smul, map_add, map_mul, map_sum, Complex.conj_ofReal,
    map_ofNat, ← mul_assoc, ← Finset.sum_mul, Complex.ofReal_ofNat]
  ring

/-! ### Leading radial flux -/

def principal (a : X 3 → ℝ) (i : Fin 3) (x : X 3) : ℝ :=
  ang x i * (len x)⁻¹ ^ 2 * a (ang x)

variable {a : X 3 → ℝ}

private lemma principal_cont (ha : ContinuousOn a (shell 3)) (i : Fin 3) :
    Continuous (fun x => pd i (cut R) x * principal a i x) := by
  apply continuous_iff_continuousAt.mpr; intro x
  by_cases hx : x = 0
  · subst x
    have h := deriv_zero (one R (x := 0) (by rw [len_zero]; positivity)) i
    apply continuousAt_const (y := (0 : ℝ)) |>.congr
    filter_upwards [h] with y hy
    simp [hy]
  · have ha' : ContinuousAt (fun y => a (ang y)) x :=
      Tendsto.comp (ha _ (ang_mem hx)) (tendsto_nhdsWithin_iff.mpr ⟨continuousAt_ang hx,
        (eventually_ne_nhds hx).mono fun _ hy => ang_mem hy⟩)
    exact (deriv_cont R i).continuousAt.mul (((continuousAt_pi.mp (continuousAt_ang hx) i).mul
      ((continuous_len.continuousAt.inv₀ (len_pos.mpr hx).ne').pow 2)).mul ha')

private lemma principal_integral (ha : ContinuousOn a (shell 3)) :
    HasIntegral volume (fun x => ∑ i, pd i (cut R) x * principal a i x)
      (-∫ d, a d ∂area 3) := by
  let F (x) := ∑ i, pd i (cut R) x * principal a i x
  have hF : Integrable F :=
    integrable_finsetSum _ fun i _ =>
      (principal_cont R ha i).integrable_of_hasCompactSupport (deriv_compact R i).mul_right
  refine ⟨hF, ?_⟩
  have hf := hF.hasIntegral.comp (measurePreserving_unpolar (by decide))
  rw [← hf.eq, integral_prod_symm _ hf.int, ← integral_neg]
  apply integral_congr_ae
  filter_upwards [ae_area 3, hf.int.prod_left_ae] with d hd hi
  change Integrable (fun r => F (r • d)) (radVol 3) at hi
  have hd' : len d = 1 := hd
  have h₀ : cut R ((0:ℝ) • d) = 1 :=
    (one R (by rw [zero_smul, len_zero]; positivity)).eq_of_nhds
  rw [integral_radVol, ← show 0 - cut R ((0:ℝ) • d) * a d = -a d by rw [h₀]; ring]
  apply integral_Ioi_of_hasDerivAt_of_tendsto (f := fun r => cut R (r • d) * a d)
  · exact (((reg R _).continuousAt.comp (continuousAt_id.smul continuousAt_const)).mul
      continuousAt_const).continuousWithinAt
  · intro r hr; change 0 < r at hr
    have hh : HasDerivAt (fun r : ℝ => r • d) d r := by simpa using (hasDerivAt_id' r).smul_const d
    refine ((((reg R _).diff le_top).hasFDerivAt.comp_hasDerivAt r hh).mul_const (a d)).congr_deriv ?_
    symm
    change r ^ 2 * F (r • d) = _
    rw [fderiv_eq_sum, Finset.sum_mul]
    unfold F
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro i _
    rw [principal, ang_smul hr, ang_of_mem hd, len_smul, abs_of_pos hr, hd', mul_one]
    change _ = d i * _ * _
    field_simp
  · rw [radVol, integrable_withDensity_iff_integrable_smul' (by fun_prop)
      (.of_forall fun _ => ENNReal.ofReal_lt_top)] at hi
    simpa [IntegrableOn, show 3-1=2 by rfl, ENNReal.toReal_ofReal (sq_nonneg (_ : ℝ))] using hi
  · apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop (2*max 1 R)] with r hr
    rw [(zero R (by rw [len_smul, hd']; price)).eq_of_nhds, zero_mul]

/-- For current asymptotic to a radial flux a, close at minus the total flux,
as follows for the principal part from FTC in radius. -/
lemma radial {j : Fin 3 → X 3 → ℝ} (ha : ContinuousOn a (shell 3))
    (hc : ∀ i, Continuous (j i)) (p : ℝ) (hp : p < -2)
    (hj : ∀ (r : Ray) i, r.K.Bd p (j i r.x - principal a i r.x)) :
    Closing volume (fun R x => ∑ i, pd i (cut R) x * j i x) (-∫ d, a d ∂area 3) := by
  have h (i : Fin 3) :
      Closing volume (fun R x => pd i (cut R) x * (j i x - principal a i x)) 0 := by
    refine deriv_error (v := fun x => j i x - principal a i x) p hp (fun r => hj r i) i ?_
    intro R; simp only [smul_eq_mul, mul_sub]
    exact ((deriv_cont R i).mul (hc i)).sub (principal_cont R ha i)
  refine ((Closing.sum h).add (.of_match tendsto_const_nhds
    (.of_forall fun R => principal_integral R ha))).same ?_ (by simp)
  intro R x; simp [mul_sub, Finset.sum_sub_distrib]

end Cut

/-! ## Branches and angular symbols

Use overlapping explanations of radiation according to sign. The cap
axis ξ is fixed, and for Rays we can select one sign along the ultrafilter.
`label σ x` on the shell denotes the incident direction corresponding
to the observation point x in this explanation.
-/

open Low (label)

abbrev Sign (σ : ℝ) := σ = 1 ∨ σ = -1

structure Branch (ξ : X 3) (r : Ray) (σ : ℝ) : Prop where
  sign : Sign σ
  face : Ev (0 ≤ ((-σ) • ξ) ⬝ᵥ r.x)

lemma branch (ξ : X 3) (r : Ray) : ∃ σ, Branch ξ r σ := by
  rcases Ev.or_iff.mp (Ev.all (le_total 0 (ξ ⬝ᵥ r.x))) with h | h
  · exact ⟨-1, Or.inr rfl, by simpa using h⟩
  · exact ⟨1, Or.inl rfl, by simpa using h⟩

lemma label_dot (σ : ℝ) {x : X 3} (hx : 0 < len x) (ξ : X 3) :
    ((-σ) • ξ) ⬝ᵥ x = len x * (ξ ⬝ᵥ label σ x) := by
  simp only [Low.label, ang, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  field_simp

lemma label_mem {σ} (hs : Sign σ) {x : X 3} (hx : x ≠ 0) :
    label σ x ∈ shell 3 := by
  rcases hs with rfl | rfl <;> simpa [Low.label] using ang_mem hx

namespace Ray

variable (r : Ray)

lemma ne [Cur] : r.x ≠ 0 := len_pos.mp r.pos

lemma direction : r.S 0 ang := by
  unfold S ang
  est [r.self, r.radius, r.mag]
  exact Ev.all r.pos.ne'

lemma labelling (σ : ℝ) : r.S 0 (label σ) := by
  unfold S Low.label
  est [r.direction]

lemma far {u : X 3 → E} {p} {v} (h : Low.Far v p u) (hv : Ev (0 ≤ v ⬝ᵥ r.x)) :
    r.S p u := by
  have h' := h r.x (Ev.and (Ev.all r.big.le) hv)
  simp only [S, Scale.Sym, Real.rpow_neg_one]
  exact h'.of_ordinary

lemma all_far {u : X 3 → E} {p} (h : Low.Far 0 p u) : r.S p u :=
  r.far h (by simp)

end Ray

namespace Branch

variable {ξ : X 3} {r : Ray} {σ : ℝ} (e : Branch ξ r σ)

include e

lemma mem [Cur] : label σ r.x ∈ shell 3 := label_mem e.sign r.ne

lemma front : Ev (0 ≤ ξ ⬝ᵥ label σ r.x) := by
  evt [e.face] with h
  rw [label_dot _ r.pos] at h
  exact nonneg_of_mul_nonneg_right h r.pos

lemma sky {a : X 3 → E} (ha : COn ⊤ a (shell 3)) :
    r.S 0 (fun x => a (label σ x)) :=
  r.smooth (r.labelling σ) ha (isCompact_shell 3) (Ev.all e.mem)

lemma far {u : X 3 → E} {p} (h : Low.Far ((-σ) • ξ) p u) :
    r.S p u :=
  r.far h e.face

end Branch

/-- The shell amplitude is smooth, localized to the chosen cap. -/
structure Cap (ξ : X 3) (a : Profile3) : Prop where
  smooth : COn ⊤ a (shell 3)
  loc : ∀ d ∈ shell 3, ξ ⬝ᵥ d ≤ 1/2 → a d = 0

variable {ξ : X 3} {r : Ray} {σ : ℝ}

lemma Cap.back {a} (ha : Cap ξ a) (e : Branch ξ r σ) :
    Ev (a (-label σ r.x) = 0) := by
  evt [e.front] with h
  exact ha.loc _ (neg_mem_shell.mpr e.mem)
    (by rw [dotProduct_neg]; exact (neg_nonpos.mpr h).trans (by norm_num))

lemma Cap.scale {a : Profile3} (ha : Cap ξ a) {c : Profile3} (hc : COn ⊤ c (shell 3)) :
    Cap ξ (fun d => c d * a d) :=
  ⟨fun d hd => (hc d hd).mul (ha.smooth d hd), fun d hd h => by rw [ha.loc d hd h, mul_zero]⟩

/-! ### Patching a conic symbol

Used for testing with secular phases. `b` only has estimates on its
half of space; patch where needed (near radiation caps), using cutoffs.
-/

private def wall (ξ : X 3) (d) := Real.smoothTransition (4 * (ξ ⬝ᵥ d) - 1)

private lemma wall_reg (d) : CAt ⊤ (wall ξ) d := by
  have h (x) : CAt ⊤ Real.smoothTransition x := Real.smoothTransition.contDiff.contDiffAt
  unfold wall
  est

private lemma wall_zero {d} (hd : ξ ⬝ᵥ d ≤ 0) :
    wall ξ =ᶠ[𝓝 d] fun _ => 0 := by
  have : ContinuousAt (fun z => ξ ⬝ᵥ z) d := by fun_prop
  have h : ξ ⬝ᵥ d < 1/4 := by price
  filter_upwards [this.eventually (gt_mem_nhds h)] with z hz
  change ξ ⬝ᵥ z < _ at hz
  exact Real.smoothTransition.zero_of_nonpos (by price)

lemma label_reg {x : X 3} (hx : 0 < len x) : CAt ⊤ (label σ) x := by
  unfold Low.label ang
  est [hx.ne']
  exact len_pos.mp hx

theorem patch_branch {b : ℝ → X 3 → ℝ} {p : ℝ}
    (hb : ∀ s, Sign s → Low.Far ((-s) • ξ) p (b s)) :
    ∃ B : X 3 → ℝ, (∀ x, CAt ⊤ B x) ∧ (∀ r : Ray, r.S p B) ∧
      ∀ r s, Branch ξ r s → Ev (1 / 2 < ξ ⬝ᵥ label s r.x → B r.x = b s r.x) := by
  let f s x := wall ξ (label s x) * b s x
  let B x := (1 - cut 2 x) * (f 1 x + f (-1) x)
  have germ {x s} (hx : 0 < len x) (hs : Sign s)
      (h : 0 ≤ ξ ⬝ᵥ label s x) :
      B =ᶠ[𝓝 x] fun y => (1 - cut 2 y) * f s y := by
    have back : ξ ⬝ᵥ label (-s) x ≤ 0 := by
      rw [show label (-s) x = -label s x from by simp [Low.label], dotProduct_neg]
      exact neg_nonpos.mpr h
    filter_upwards [(wall_zero back).comp_tendsto (label_reg hx).continuousAt] with y hy
    have hz : f (-s) y = 0 := mul_eq_zero_of_left hy _
    unfold B
    rcases hs with rfl | rfl
    · rw [hz, add_zero]
    · rw [neg_neg] at hz; rw [hz, zero_add]
  refine ⟨B, ?_, ?_, ?_⟩
  · intro x
    by_cases hx : 1 ≤ len x
    · obtain ⟨s, hs, h⟩ : ∃ s, Sign s ∧ 0 ≤ ξ ⬝ᵥ label s x := by
        rcases le_total 0 (ξ ⬝ᵥ ang x) with h | h
        · exact ⟨-1, Or.inr rfl, by simpa [Low.label]⟩
        · exact ⟨1, Or.inl rfl, by simpa [Low.label]⟩
      have hx' : 0 < len x := by price
      have hr : CAt ⊤ (b s) x :=
        contDiffAt_infty.mpr fun n => Ev.const_iff.mp
          ((hb s hs x (Ev.all ⟨hx, by rw [label_dot _ hx']; exact mul_nonneg hx'.le h⟩)).uc n le_top)
      refine CAt.congr ?_ (germ hx' hs h)
      dsimp only [f]
      est [wall_reg (ξ := ξ), Cut.reg 2, label_reg (σ := s) hx']
    · apply contDiffAt_const (c := 0) |>.congr_of_eventuallyEq
      filter_upwards [Cut.one 2 (x := x) (by price)] with y hy
      simp [B, hy]
  · intro r
    obtain ⟨s, e⟩ := branch ξ r
    unfold Ray.S
    refine Gauge.Sym.congr ?_ (e.front.mono fun h => germ r.pos e.sign h)
    dsimp only [f]
    est [Cut.symbol r 2, e.sky (a := wall ξ) (fun d _ => wall_reg d), e.far (hb s e.sign)]
  · intro r s e
    evt [r.escape 5, e.front] with hx h
    intro h'
    rw [(germ r.pos e.sign h).eq_of_nhds, (Cut.zero 2 (by price)).eq_of_nhds]
    unfold f wall
    rw [Real.smoothTransition.one_of_one_le (by price), sub_zero, one_mul, one_mul]

/-! ## The carrier and outgoing waves

Oscillatory factor with inverse-radius attenuation in a given branch.
-/

def carrier (k σ : ℝ) (x : X 3) : ℂ :=
  cis (k*σ*len x) * (len x : ℂ)⁻¹

def remove (k σ : ℝ) (x : X 3) : ℂ :=
  cis (-(k*σ*len x)) * len x

lemma carrier_remove {x : X 3} (hx : 0 < len x) (k σ) :
    carrier k σ x * remove k σ x = 1 := by
  rw [carrier, remove, mul_mul_mul_comm, Globe.cis_cancel, one_mul]
  exact inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hx.ne')

lemma carrier_power (k σ : ℝ) (x : X 3) :
    conj (carrier k σ x) * carrier k σ x = (((len x)⁻¹ ^ 2 : ℝ) : ℂ) := by
  rw [carrier, map_mul, map_inv₀, Complex.conj_ofReal, Globe.conj_cis, mul_mul_mul_comm,
    mul_comm (cis _), Globe.cis_cancel, one_mul, sq]
  push_cast; rfl

lemma Ray.carrier_bd (r : Ray) (k σ : ℝ) :
    r.K.Bd (-1) (carrier k σ r.x) := by
  have h : Ev (‖carrier k σ r.x‖ = (len r.x)⁻¹) :=
    Ev.all (by intro; simp [Globe.norm_cis, carrier, abs_of_pos r.pos])
  dominance [r.mag]

/-- Complex field bounded like (carrier wave) × (conormal symbol of order p). -/
structure Packed (r : Ray) (k σ p : ℝ) (f : Profile3) : Prop where
  symbol : r.S p (fun x => remove k σ x * f x)

section
variable {K : Scale} {p : ℝ} {z : ℋ ℂ} {y : ℋ ℝ}
lemma cast_bd (h : K.Bd p y) : K.Bd p (Complex.ofReal y) := by dominance
lemma conj_bd (h : K.Bd p z) : K.Bd p (conj z) := by dominance
lemma re_bd (h : K.Bd p z) : K.Bd p z.re := by dominance [Ev.all (Complex.abs_re_le_norm z)]
lemma im_bd (h : K.Bd p z) : K.Bd p z.im := by dominance [Ev.all (Complex.abs_im_le_norm z)]
end
attribute [local est] cast_bd conj_bd re_bd im_bd

namespace Packed

variable {k p : ℝ} {f : Profile3}

lemma value (h : Packed r k σ p f) : r.K.Bd (p-1) (f r.x) := by
  have : r.K.Bd (p-1) (carrier k σ r.x * (remove k σ r.x * f r.x)) := by
    dominance only [r.carrier_bd k σ, h.symbol.kval]
  apply this.congr
  evt []
  rw [← mul_assoc, carrier_remove r.pos, one_mul]

private lemma pd_phase (i : Fin 3) {x : X 3} (hx : 0 < len x) {g : Profile3}
    (hg : CAt 1 g x) :
    pd i (fun y => cis (k*σ*len y) * g y) x =
      -Complex.I * k * label σ x i * (cis (k*σ*len x) * g x) +
      cis (k*σ*len x) * pd i g x := by
  unfold cis
  pdiff
  · simp [Low.label, ang]
    ring
  · exact len_pos.mp hx

lemma diff (h : Packed r k σ p f) (i) :
    r.K.Bd (p-2) (pd i f r.x - (-Complex.I * k * label σ r.x i * f r.x)) := by
  let g : Profile3 := fun x => (len x : ℂ)⁻¹ * (remove k σ x * f x)
  have hg : r.S (p-1) g := by
    dsimp only [Ray.S, g]
    est [r.radius, r.mag, h.symbol]
    dominance
  have c : Ev (‖cis (k*σ*len r.x)‖ = 1) := Ev.all (Globe.norm_cis _)
  have : r.K.Bd (p-2) (cis (k*σ*len r.x) * pd i g r.x) := by
    dominance only [c, (hg.kpd i).kval]
  apply this.congr
  evt [hg.uc.ev_one le_top] with hd
  have he : (fun y => cis (k*σ*len y) * g y) =ᶠ[𝓝 r.x] f := by
    filter_upwards [continuous_len.continuousAt.eventually (lt_mem_nhds r.pos)] with y hy
    dsimp only [g]; rw [← mul_assoc, ← carrier, ← mul_assoc, carrier_remove hy, one_mul]
  rw [← pd_congr i he, pd_phase i r.pos hd, he.eq_of_nhds]
  abel

lemma pd_value (h : Packed r k σ p f) (i) : r.K.Bd (p-1) (pd i f r.x) := by
  have : r.K.Bd 0 (-Complex.I * k * label σ r.x i) := by est [(r.labelling σ).kval]
  dominance only [this, h.value, h.diff i]

end Packed

/-- Multiplier selecting outgoing branch. -/
def send (σ : ℝ) : ℂ := if σ = -1 then 1 else 0

lemma restore_bd {k p : ℝ} {u v : ℋ ℂ}
    (h : r.K.Bd p (remove k σ r.x * u - v)) :
    r.K.Bd (p-1) (u - carrier k σ r.x * v) := by
  have : r.K.Bd (p-1) (carrier k σ r.x * (remove k σ r.x * u - v)) := by
    est [r.carrier_bd k σ]
  apply this.congr
  evt []
  rw [mul_sub, ← mul_assoc, carrier_remove r.pos, one_mul]

/-! ### No second harmonic radiation at zero flux -/

structure Out2 (ξ : X 3) (f a : Profile3) : Prop where
  cap : Cap ξ a
  error : ∀ r σ, Branch ξ r σ →
    r.S (-7/8) (fun x => remove 2 σ x * f x - send σ * a (label σ x))

namespace Out2

variable {f a : Profile3}

lemma packed (h : Out2 ξ f a) (e : Branch ξ r σ) : Packed r 2 σ 0 f := by
  constructor
  conv =>
    arg 3; ext; ext x
    rw [← sub_add_cancel (remove 2 σ x * f x) (send σ * a (label σ x))]
  unfold Ray.S; est [e.sky h.cap.smooth, h.error _ _ e]

lemma error_bd (h : Out2 ξ f a) (e : Branch ξ r σ) :
    r.K.Bd (-15/8) (f r.x - carrier 2 σ r.x * (send σ * a (label σ r.x))) :=
  (restore_bd (h.error _ _ e).kval).mono (by norm_num)

lemma value (h : Out2 ξ f a) (r : Ray) : r.K.Bd (-1) (f r.x) := by
  obtain ⟨_, e⟩ := branch ξ r
  simpa using (h.packed e).value

lemma diff (h : Out2 ξ f a) (r : Ray) (i) : r.K.Bd (-1) (pd i f r.x) := by
  obtain ⟨_, e⟩ := branch ξ r
  simpa using (h.packed e).pd_value i

open Cut

private lemma flux (h : Out2 ξ f a) (e : Branch ξ r σ) (i) :
    r.K.Bd (-5/2) (2⁻¹ * (conj (pd i f r.x) * f r.x).im -
      Cut.principal (fun d => ‖a d‖ ^ 2) i r.x) := by
  have hi : r.K.Bd 0 (label σ r.x i) := by est [(r.labelling σ).kval]
  bdrew [(h.packed e).diff i] only [h.value r]
  bdrew [h.error_bd e] only [h.value r, hi, r.carrier_bd 2 σ, (e.sky h.cap.smooth).kval]
  apply Scale.Bd.zero.congr
  evt [h.cap.back e] with hb
  rcases e.sign with rfl | rfl
  · have ha : a (ang r.x) = 0 := by simpa [Low.label] using hb
    norm_num [Cut.principal, send, ha]
  · rw [map_mul, mul_assoc, map_mul (starRingEnd ℂ) (carrier ..), mul_mul_mul_comm _ _ (carrier ..),
      carrier_power, Complex.conj_mul', ← Complex.ofReal_pow]
    simp [Cut.principal, send, Low.label, -Complex.ofReal_pow]
    ring

lemma current (h : Out2 ξ f a) (hf : ∀ x, CAt ⊤ f x) :
    Closing volume (shade cut (fun x => (conj (f x) * hel 2 f x).im))
      (2 * (-∫ d, ‖a d‖ ^ 2 ∂area 3)) := by
  have h1 : Balance (fun x => (conj (f x) * hel 2 f x).im) (fun _ => 0)
      (fun i x => 2⁻¹ * (conj (pd i f x) * f x).im) := by
    apply (balance hf hf 2 ((2:ℝ)⁻¹ • Complex.imCLM)).congr
    · intro x
      simp only [smul_apply, Complex.imCLM_apply, Complex.sub_im, Complex.mul_im, Complex.conj_re,
        Complex.conj_im, smul_eq_mul]
      ring
    · intro x
      rw [smul_apply, Complex.imCLM_apply, Complex.conj_mul', ← Complex.ofReal_pow,
        Complex.ofReal_im, smul_zero]
    · exact fun _ _ => rfl
  refine h1.settle (by simpa using Closing.zero)
    (radial (h.cap.smooth.continuousOn.norm.pow 2) ?_ (-5/2) (by norm_num)
      (fun r i => (branch ξ r).elim fun _ e => h.flux e i))
  intro i
  refine continuous_iff_continuousAt.mpr fun x => continuousAt_const.mul ?_
  exact Complex.continuous_im.continuousAt.comp
    ((((hf x).pd (l := ⊤) i le_top).continuousAt.star).mul (hf x).continuousAt)

end Out2

private lemma Cap.extinct {a} (ha : Cap ξ a) (h : ∫ d, ‖a d‖ ^ 2 ∂area 3 = 0) :
    ∀ d ∈ shell 3, a d = 0 := by
  intro d hd
  have hc := ha.smooth.continuousOn
  have he := (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _)
    (integrable_area (hc.norm.pow 2))).mp h
  by_contra h'
  exact (area_pos_within hd ((hc d hd) (compl_singleton_mem_nhds h'))).ne'
    (show ∀ᵐ x ∂area 3, a x = 0 from he.mono fun _ e => by simpa using e)

theorem Out2.zero {f a : Profile3} (h : Out2 ξ f a) (hf : ∀ x, CAt ⊤ f x)
    (hc : Closing volume (shade cut (fun x => (conj (f x) * hel 2 f x).im)) 0) :
    ∀ d ∈ shell 3, a d = 0 := by
  apply h.cap.extinct
  simpa using (h.current hf).unique hc

/-- Entire homogeneous harmonic, decaying faster than its natural rate. -/
theorem extinct {f : Profile3} {k : ℝ}
    (hf : ∀ x, CAt ⊤ f x) (eqn : ∀ x, hel k f x = 0)
    (p : ℝ) (hp : p < 0) (hp' : k ≠ 0 → p < -1)
    (h : ∀ r : Ray, r.K.Bd p (f r.x)) :
    f = 0 := by
  by_cases hk : k = 0
  · subst k
    apply harmonic_decay (fun x _ => hf x) eqn
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨L, hL⟩ : ∃ L, ∀ x, L ≤ len x → ‖f x‖ < ε :=
      Ray.uniform fun r => by dominance [h r]
    filter_upwards [(isCompact_closedBall 0 L).compl_mem_cocompact] with x hx
    rw [Set.mem_compl_iff, mem_closedBall_zero_iff, not_le] at hx
    rw [dist_zero_right]
    exact hL x (hx.le.trans (norm_le_len x))
  have rad : Radiates k f (fun _ => 0) (fun _ => 0) := by
    intro ε hε
    obtain ⟨L, hL⟩ : ∃ L, ∀ x, L ≤ len x → ‖len x • f x‖ ≤ ε :=
      Ray.uniform fun r => by dominance [h r, r.mag, hp' hk]
    refine ⟨max 0 L, fun r hr d hd => ?_⟩
    have he : len (r • d) = r := by rw [len_smul, show len d = 1 from hd]; ring_nf; price
    simpa [he] using hL (r • d) (by rw [he]; price)
  rw [(radiation hk (fun x _ => hf x) eqn
    (fun _ _ => contDiffAt_const) (fun _ _ => contDiffAt_const) rad).1]
  funext; simp [plane]

/-! ## Green pairing on first harmonic

Recall `Line` consists of value and variation (`false` and `true`). Through this
section the frequency is 1; variations at infinity are measured after subtracting
i y times the field, y the incident phase rate in that direction.
-/

/-- Variation with first-order phase removed. -/
def changeOf (σ : ℝ) (y : X 3 → ℝ) (u : Line) (x : X 3) : ℂ :=
  u true x - Complex.I * y (label σ x) * u false x

/-- Value-and-variation radiation test against the incident directions.
Only the phase-corrected variation has to have a principal coefficient. -/
structure Listen (r : Ray) (σ : ℝ) (y : X 3 → ℝ) (f : Line) (a : Profile3) : Prop where
  quiet : r.K.Bd (-3/4) (f false r.x)
  note : r.K.Bd (-5/4) (changeOf σ y f r.x -
    carrier 1 σ r.x * (send σ * a (label σ r.x)))

/-- Remove leading secular growth in a branch. -/
def residue (b db : X 3 → ℝ) (f u : Line) : Line := fun v x =>
  f v x - Complex.I * b x * u v x - (if v then Complex.I * db x * u false x else 0)

def Secular (ξ : X 3) (y : X 3 → ℝ) (f u : Line) (a : Profile3) : Prop :=
  ∀ σ, Sign σ → ∃ b db : X 3 → ℝ,
    Low.Far ((-σ) • ξ) (9/8) b ∧ Low.Far ((-σ) • ξ) (1/8) db ∧
      ∀ r, Branch ξ r σ → Listen r σ y (residue b db f u) a

/-! ### Plane synthesis and variation -/

def voice (a : Profile3) (d : Dir) := Complex.I / (2*π) * a d

def pitch (y : X 3 → ℝ) (a : Profile3) (v : Bool) (d : X 3) := trem v (y d) * a d

structure Wave (ξ : X 3) (y : X 3 → ℝ) (a : Profile3) (u : Line) : Prop where
  phase : COn ⊤ y (shell 3)
  cap : Cap ξ a
  plays (v) : Plays (voice (pitch y a v)) (u v)

variable {y z : X 3 → ℝ} {a h : Profile3} {u p f : Line}

lemma Cap.pitch (ha : Cap ξ a) (hy : COn ⊤ y (shell 3)) (v) :
    Cap ξ (Quartic.pitch y a v) := by
  apply ha.scale
  cases v
  · exact fun _ _ => contDiffAt_const
  · simp only [trem, ↓reduceIte]
    intro d hd; est [hy d hd]

lemma exists_wave (hy : COn ⊤ y (shell 3)) (ha : Cap ξ a) : ∃ u, Wave ξ y a u :=
  ⟨_, hy, ha, fun v => ⟨continuous_const.mul (ha.pitch hy v).smooth.continuousOn.domRestrict, rfl⟩⟩

private lemma voice_beam (a : Profile3) : beam (voice a) = Globe.incoming 1 a := by
  funext x
  rw [Globe.incoming, plane,
    ← solid_val.integral_comp (MeasurableEmbedding.subtype_coe (isCompact_shell 3).measurableSet)]
  unfold beam
  congr 1; funext d
  simp [voice, Torus.wave, cis, div_eq_mul_inv]

private lemma incoming_bd {g : Profile3} (ha : Cap ξ a) (ht : Plays (voice a) g)
    (e : Branch ξ r σ) :
    r.K.Bd (-15/8) (g r.x - carrier 1 σ r.x * (σ * a (label σ r.x))) := by
  obtain ⟨C, hC⟩ := Globe.incoming_bound ha.smooth 1
  have hv : Ev (‖len r.x • (g r.x - carrier 1 σ r.x * (σ * a (label σ r.x)))‖ ≤
      C * ((1 + Real.log (len r.x)) / len r.x)) := by
    evt [ha.back e] with hb
    specialize hC (len r.x) (by simpa [abs_of_pos r.pos] using r.big.le) _ (ang_mem r.ne)
    rw [smul_sub, @Complex.real_smul (len r.x) (_ * _), carrier]
    rw [← mul_assoc, mul_comm _ ((len r.x : ℂ)⁻¹), mul_inv_cancel_left₀
      (Complex.ofReal_ne_zero.mpr r.pos.ne'), ht.eq, voice_beam]
    rcases e.sign with rfl | rfl <;>
      simp only [Low.label, neg_smul, one_smul, neg_neg] at hb <;>
      simpa [len_smul_ang, abs_of_pos r.pos, Low.label, hb] using hC
  have hlog : Ev (0 ≤ Real.log (len r.x)) := Ev.all (Real.log_nonneg r.big.le)
  have hl : r.K.Bd (1/8) (Real.log (len r.x)) := by
    dominance only [hlog, r.mag, Ev.all r.pos, Ev.all
      (Real.log_le_rpow_div r.pos.le (show (0:ℝ) < 1/8 by norm_num))]
  dominance only [hv, hl, r.mag]

namespace Wave

variable (w : Wave ξ y a u)
include w

lemma reg (v) (x) : CAt ⊤ (u v) x := by
  rw [(w.plays v).eq]; exact beam_reg (w.plays v).cont x

lemma cont (v) : Continuous (u v) :=
  continuous_iff_continuousAt.mpr fun x => (w.reg v x).continuousAt

lemma hel (v) (x) : Quartic.hel 1 (u v) x = 0 := (w.plays v).hel x

lemma radiation (e : Branch ξ r σ) (v) :
    r.K.Bd (-15/8) (u v r.x - carrier 1 σ r.x * (σ * pitch y a v (label σ r.x))) :=
  incoming_bd (w.cap.pitch w.phase v) (w.plays v) e

lemma first (e : Branch ξ r σ) :
    r.K.Bd (-15/8) (u false r.x - carrier 1 σ r.x * (σ * a (label σ r.x))) := by
  simpa [pitch, trem] using w.radiation e false

lemma value (r : Ray) (v) : r.K.Bd (-1) (u v r.x) := by
  obtain ⟨s, e⟩ := branch ξ r
  dominance only [w.radiation e v, r.carrier_bd 1 s,
    (e.sky (w.cap.pitch w.phase v).smooth).kval]

lemma change_bd (e : Branch ξ r σ) :
    r.K.Bd (-15/8) (changeOf σ y u r.x) := by
  unfold changeOf
  bdrew [w.radiation e true, w.first e] only [(e.sky w.phase).kval]
  apply Scale.Bd.zero.congr
  evt []
  simp only [pitch, trem, ↓reduceIte]
  ring

lemma diff (i : Fin 3) :
    Wave ξ y (fun d => -Complex.I * d i * a d) (fun v => pd i (u v)) := by
  refine ⟨w.phase, w.cap.scale (fun d _ => by est), fun v => ?_⟩
  refine ((w.plays v).pd i).congr (fun d => ?_) (fun _ => rfl)
  unfold voice pitch
  ring

end Wave

def probe (z : X 3 → ℝ) (h : Profile3) (d : X 3) := Complex.I * z d * h d

def point (z : X 3 → ℝ) (i : Fin 3) (d : X 3) := d i * z d

lemma Cap.probe (hh : Cap ξ h) (hz : COn ⊤ z (shell 3)) : Cap ξ (Quartic.probe z h) :=
  hh.scale (fun d hd => by est [hz d hd])

lemma point_smooth (hz : COn ⊤ z (shell 3)) (i) : COn ⊤ (point z i) (shell 3) := by
  intro d hd; unfold point; est [hz d hd]

lemma Wave.pointer (wp : Wave ξ y (probe z h) p) (i) :
    Wave ξ y (fun d => point z i d * h d) (fun v => pd i (p v)) := by
  convert wp.diff i using 1
  funext d; unfold probe point; push_cast
  linear_combination (d i : ℂ)*(z d)*h d * Complex.I_sq

/-! ### Variation pairings -/

def duet (p f : Line) (x : X 3) := twine (fun v => p v x) (fun v => f v x)

private def skew (p u : Line) := duet p (fun v x => Complex.I * u v x)

lemma duet_cont (hp : ∀ v, Continuous (p v)) (hf : ∀ v, Continuous (f v)) :
    Continuous (duet p f) :=
  Complex.continuous_re.comp (((hp _).star.mul (hf _)).add ((hp _).star.mul (hf _)))

lemma duet_change (σ y) (p f : Line) (x) :
    duet p f x =
      (conj (p false x) * changeOf σ y f x + conj (changeOf σ y p x) * f false x).re := by
  unfold duet twine changeOf
  simp only [map_sub, map_mul, Complex.conj_I, Complex.conj_ofReal]
  congr 1; ring

private lemma skew_change (σ y) (p u : Line) (x) :
    skew p u x =
      (Complex.I * (conj (p false x) * changeOf σ y u x + conj (changeOf σ y p x) * u false x)).re := by
  rw [skew, duet_change σ y]; unfold changeOf
  congr 1; ring

private lemma duet_residue (b db) (p f u : Line) (x) :
    duet p f x = duet p (residue b db f u) x + b x * skew p u x +
      db x * (Complex.I * (conj (p false x) * u false x)).re := by
  simp [skew, duet, twine, residue]; ring

/-! ### Secular correction via the beat spectrum

`skew p u` between two incident packets with proportional amplitudes
gains *two* low-frequency powers: one from skew cancellation on the
diagonal, and one from variation. This pays for dividing by frequency
length squared, and allows testing against the otherwise costly growing
phase.
-/

namespace Wave

open Channel

private lemma beat (wu : Wave ξ y h u) (wp : Wave ξ y a p) (x : X 3) :
    minus.Emit x
      (tap (minus.phase y) (fun q => voice h q.1 * conj (voice a q.2)))
      (u false x * conj (p true x) + u true x * conj (p false x)) := by
  have m v w := minus.emit_beam (wu.plays v).cont (wp.plays w).cont x
  simp_rw [← (wu.plays _).eq, ← (wp.plays _).eq] at m
  refine ((m false true).add (m true false)).congr (fun q => ?_) rfl
  simp only [tap, Channel.phase, sign, smul_eq_mul, voice, pitch, trem, bar, map_mul,
    Bool.false_eq_true, ↓reduceIte, one_mul]
  push_cast
  simp only [Complex.conj_I, Complex.conj_ofReal]
  ring

private lemma skew_spec (wu : Wave ξ y h u) (hz : COn ⊤ z (shell 3))
    (wp : Wave ξ y (fun d => z d * h d) p) :
    ∃ G : Profile3, Spec (fun x => (skew p u x : ℂ)) G ∧
      MemLp (fun w => G w / minus.denom w) 2 := by
  let amp : Pair → ℂ := fun q => (-1/2) * voice h q.1 * conj (voice h q.2)
  have hc : Continuous (voice h) := continuous_const.mul wu.cap.smooth.continuousOn.domRestrict
  have ha : Continuous amp :=
    (continuous_const.mul (hc.comp continuous_fst)).mul (hc.comp continuous_snd).star
  have hg : minus.Gain minus.denom (tap (minus.phase y) (tap (minus.phase z) amp)) := by
    rw [denom_minus]
    exact (minus_phase_gain wu.phase).tap_mul ((minus_phase_gain hz).tap_left ha)
  refine ⟨_, minus.spec hg.1 (fun x => ?_), hg.mem minus.continuous_denom⟩
  refine (((wu.beat wp x).mul (Complex.I/2)).add ((wp.beat wu x).mul (-Complex.I/2))).congr ?_ ?_
  · intro q
    dsimp only [amp]
    unfold tap voice
    generalize minus.phase y q = t
    rw [Channel.phase]
    simp only [map_mul, Complex.conj_ofReal, sign, smul_eq_mul]
    push_cast; ring
  · rw [skew, duet, twine, Complex.re_eq_add_conj]
    simp only [map_mul, map_add, Complex.conj_I, starRingEnd_self_apply]
    ring

private lemma correction (wu : Wave ξ y h u) (hz : COn ⊤ z (shell 3))
    (wp : Wave ξ y (fun d => z d * h d) p)
    {B : X 3 → ℝ} (hB : ∀ x, CAt ⊤ B x) (hs : ∀ r : Ray, r.S (9/8) B) (i) :
    Closing volume (fun R x => pd i (cut R) x * (B x * skew p u x)) 0 := by
  obtain ⟨_, spec, mem⟩ := wu.skew_spec hz wp
  refine (((Cut.btest hB hs i).pairing_zero spec mem).clm Complex.reCLM).same ?_ (map_zero _)
  intro R x; simp [Complex.real_smul, mul_assoc]

end Wave

/-! ### Local price computations

* `mass_bd`: decay paying the Laplacian-of-cutoff term.
* `trace_bd`: the variation pairing (`duet`) between a plane packet and
  nonsecular radiation measures the outgoing trace at order -2.
* `trace_sec`: if the radiation includes a secular phase b applied to
  the incident wave, choose the packet with incident amplitude proportional
  by a real function to the original incident amplitude; subtract
  b × skew pairing with incident wave (or the patch in place of b).
  The δb contribution drops out: a leading real part is zero (`orth`).
-/

private lemma skew_bd (wu : Wave ξ y h u) (wp : Wave ξ y a p) (e : Branch ξ r σ) :
    r.K.Bd (-23/8) (skew p u r.x) := by
  simp only [skew_change σ y]
  est [wu.value r false, wp.value r false, wu.change_bd e, wp.change_bd e]

private lemma skew_back (wu : Wave ξ y h u) (wp : Wave ξ y a p) (e : Branch ξ r σ)
    (hz : Ev (ξ ⬝ᵥ label σ r.x ≤ 1/2)) :
    r.K.Bd (-30/8) (skew p u r.x) := by
  simp only [skew_change σ y]
  have first {f a} (w : Wave ξ y a f) : r.K.Bd (-15/8) (f false r.x) := by
    apply (w.first e).congr
    evt [hz]
    rw [w.cap.loc _ e.mem hz, mul_zero, mul_zero, sub_zero]
  est [first wu, first wp, wu.change_bd e, wp.change_bd e]

private lemma change_price (hf : Listen r σ y f a) (ha : Cap ξ a) (e : Branch ξ r σ) :
    r.K.Bd (-1) (changeOf σ y f r.x) := by
  dominance only [hf.note, r.carrier_bd 1 σ, (e.sky ha.smooth).kval]

private lemma duet_bd (wp : Wave ξ y h p) (hf : Listen r σ y f a)
    (ha : Cap ξ a) (e : Branch ξ r σ) :
    r.K.Bd (-2) (duet p f r.x) := by
  simp only [duet_change σ y]
  est [wp.value r false, wp.change_bd e, hf.quiet, change_price hf ha e]

private lemma orth (wu : Wave ξ y h u) (wp : Wave ξ y (fun d => z d * h d) p)
    (e : Branch ξ r σ) :
    r.K.Bd (-5/2) (Complex.I * (conj (p false r.x) * u false r.x)).re := by
  bdrew [wu.first e, wp.first e] only
    [wu.value r false, wp.value r false, (e.sky wu.cap.smooth).kval,
      (e.sky wp.cap.smooth).kval, r.carrier_bd 1 σ]
  apply Scale.Bd.zero.congr
  evt []
  simp; ring

private def traceAt (h a : Profile3) (x : X 3) : ℝ :=
  - (len x)⁻¹ ^ 2 * (conj (h (ang x)) * a (ang x)).re

private lemma trace_bd (wp : Wave ξ y h p) (hf : Listen r σ y f a)
    (ha : Cap ξ a) (e : Branch ξ r σ) :
    r.K.Bd (-9/4) (duet p f r.x - traceAt h a r.x) := by
  simp only [duet_change σ y]
  bdrew [wp.change_bd e] only [hf.quiet]
  simp only [map_zero, zero_mul, add_zero]
  bdrew [wp.first e, hf.note] only [wp.value r false, change_price hf ha e,
    (e.sky wp.cap.smooth).kval, (e.sky ha.smooth).kval, r.carrier_bd 1 σ]
  apply Scale.Bd.zero.congr
  evt [ha.back e] with hb
  rw [map_mul, mul_mul_mul_comm, carrier_power]
  rcases e.sign with rfl | rfl
  · simp only [Low.label, neg_smul, one_smul, neg_neg] at hb
    norm_num [send, traceAt, hb]
  · simp [send, traceAt, Low.label, -Complex.ofReal_pow]

private lemma mass_bd (hu : Wave ξ y h u) (ha : Cap ξ a)
    {h' : Profile3} (wp : Wave ξ y h' p)
    (hf : Secular ξ y f u a) (r : Ray) :
    r.K.Bd (-7/4) (duet p f r.x) := by
  obtain ⟨s, e⟩ := branch ξ r
  obtain ⟨b, db, hb, hd, he⟩ := hf s e.sign
  conv => arg 3; ext; rw [duet_residue b db p f u]
  est [(e.far hb).kval, (e.far hd).kval, duet_bd wp (he r e) ha e,
    skew_bd hu wp e, hu.value r false, wp.value r false]

private lemma trace_sec (hu : Wave ξ y h u) (ha : Cap ξ a)
    (wp : Wave ξ y (fun d => z d * h d) p)
    {b db B : X 3 → ℝ} (e : Branch ξ r σ)
    (hf : Listen r σ y (residue b db f u) a)
    (hb : r.K.Bd (9/8) (b r.x)) (hd : r.K.Bd (1/8) (db r.x)) (hB : r.K.Bd (9/8) (B r.x))
    (eqn : Ev (1 / 2 < ξ ⬝ᵥ label σ r.x → B r.x = b r.x)) :
    r.K.Bd (-9/4)
      (duet p f r.x - B r.x * skew p u r.x - traceAt (fun d => z d * h d) a r.x) := by
  have h : r.K.Bd (-9/4) ((b r.x - B r.x) * skew p u r.x) := by
    rcases Ev.or_iff.mp (Ev.all (le_or_gt (ξ ⬝ᵥ label σ r.x) (1/2))) with hz | hz
    · est [skew_back hu wp e hz]
    · apply Scale.Bd.zero.congr
      evt [eqn, hz]; rw [eqn hz, sub_self, zero_mul]
  apply ((h.add (trace_bd wp hf ha e)).add
    ((hd.mul (orth hu wp e)).mono (by norm_num))).congr
  evt []
  rw [duet_residue b db p f u]; ring

/-! ### Green identity

Test with an incident packet of amplitude i z h; its spatial derivatives
are precisely of the form needed for `trace_sec`.
-/

open Cut

private lemma green_balance (wp : Wave ξ y h p) (hf : ∀ v x, CAt ⊤ (f v) x) :
    Balance (duet p (fun v => hel 1 (f v))) (duet p f)
      (fun i => duet (fun v => pd i (p v)) f) := by
  have t (v w) := balance (wp.reg v) (hf w) 1 Complex.reCLM
  apply ((t false true).add (t true false)).congr
  · intro x; simp [duet, twine, wp.hel]
  · intro x; simp [duet, twine]
  · intro i x; simp [duet, twine]

theorem green_limit (wu : Wave ξ y h u) (ha : Cap ξ a)
    (hz : COn ⊤ z (shell 3)) (wp : Wave ξ y (probe z h) p)
    (hf : ∀ v x, CAt ⊤ (f v) x) (hs : Secular ξ y f u a) :
    Integrable (fun d => z d * (conj (h d) * a d).re) (area 3) ∧
    Closing volume (shade cut (duet p (fun v => hel 1 (f v))))
      (2 * ∫ d, z d * (conj (h d) * a d).re ∂area 3) := by
  have hcoef : ContinuousOn (fun d => z d * (conj (h d) * a d).re) (shell 3) :=
    hz.continuousOn.mul (Complex.continuous_re.comp_continuousOn
      (wu.cap.smooth.continuousOn.star.mul ha.smooth.continuousOn))
  refine ⟨integrable_area hcoef, ?_⟩
  have fc (v) : Continuous (f v) :=
    continuous_iff_continuousAt.mpr fun x => (hf v x).continuousAt
  apply (green_balance wp hf).settle
  · exact lap_error (duet_cont wp.cont fc) (-7/4) (by norm_num) (mass_bd wu ha wp hs)
  choose! b db hb hd he using hs
  obtain ⟨B, hB, hprice, hmatch⟩ := patch_branch hb
  let dp i v := pd i (p v)
  let A d := -(z d * (conj (h d) * a d).re)
  let j i x := duet (dp i) f x - B x * skew (dp i) u x
  have hA : ContinuousOn A (shell 3) := hcoef.neg
  have hc (i) : Continuous (j i) :=
    (duet_cont (wp.pointer i).cont fc).sub
      ((continuous_iff_continuousAt.mpr fun x => (hB x).continuousAt).mul
        (duet_cont (wp.pointer i).cont fun v => continuous_const.mul (wu.cont v)))
  have hj (r : Ray) (i) : r.K.Bd (-9/4) (j i r.x - Cut.principal A i r.x) := by
    obtain ⟨s, e⟩ := branch ξ r
    apply (trace_sec wu ha (wp.pointer i) e (he s e.sign r e) (e.far (hb s e.sign)).kval
      (e.far (hd s e.sign)).kval (hprice r).kval (hmatch r s e)).congr
    evt []
    simp [j, dp, Cut.principal, traceAt, A, point]
    ring
  refine ((radial hA hc _ (by norm_num) hj).add
    (Closing.sum fun i => wu.correction (point_smooth hz i) (wp.pointer i) hB hprice i)).same
    ?_ (by simp [A, integral_neg])
  intro R x; simp [j, dp, mul_sub, Finset.sum_sub_distrib]

theorem green_zero (hy : COn ⊤ y (shell 3)) (ha : Cap ξ a)
    (hf : ∀ v x, CAt ⊤ (f v) x) (eqn : ∀ v x, hel 1 (f v) x = 0)
    (hl : ∀ r σ, Branch ξ r σ → Listen r σ y f a) :
    ∀ d ∈ shell 3, a d = 0 := by
  obtain ⟨u, wu⟩ := exists_wave hy ha
  have hz : COn ⊤ (fun _ => (1 : ℝ)) (shell 3) := fun _ _ => contDiffAt_const
  obtain ⟨p, wp⟩ := exists_wave hy (ha.probe hz)
  have hz' (v t) : Low.Far v t (fun _ => (0 : ℝ)) := by intro r h; est
  have hs : Secular ξ y f u a := by
    refine fun s _ => ⟨_, _, hz' _ _, hz' _ _, fun r e => ?_⟩
    unfold residue; simpa using hl r s e
  have h := (green_limit wu ha hz wp hf hs).2.same
    (q := fun _ _ => 0) (by simp [shade, duet, twine, eqn]) rfl
  have e := h.unique Closing.zero
  simp only [Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re, one_mul] at e
  exact ha.extinct (by simpa using e)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Quartic
