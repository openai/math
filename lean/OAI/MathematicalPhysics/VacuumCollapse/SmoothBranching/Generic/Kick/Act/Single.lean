module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Generic.Kick.Act.Synthetic
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Generic.Kick.Act.Tip
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraJetIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDEPrincipalCalc
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Evolution.ManODEEvolution

/-!
# Single-wave variation of the rays

Cd (interaction part).

On a mixing segment we follow both waves along the same background ray
(the background includes the slow metric variation). In preparation for
studying the mixed ray variation, we prove that the single variations:

* are themselves oscillations of exactly the single phases (with specific
  leading-order amplitudes);
* are negligible to all orders at exit.

Key to this calculation are the `Ham` action identities: we can study the
single action by integrating a single wave of the field (on unperturbed
rays), and recover the single variation from that action by launch-point
differentiation. This also lets us give the lead of the momentum variation
in terms of just the instantaneous interaction-state data.

The dynamic hypothesis here will be that both phases are individually
nonstationary along the ray throughout the mixing segment.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Generic.Kick.Act

set_option autoImplicit false

@[expose] public section
noncomputable section

/-!
## Endpoint asymptotics on nonstationary segments

We need single actions not only from end to end (where we will find
they are negligible to all orders), but also partway along the ray,
in the active region, to use as inputs to a mixed computation.
Here we show such integrals themselves have a single-wave description.

We assume the phase and amplitude bounded with all derivatives on the
halo of a fixed standard arc, and the amplitude absent at its start.
We also assume that along this arc, the time derivative of the phase
is away from zero; we state hypotheses in terms of bounded reciprocal
`v` of that derivative.

Integrating by parts, we can factor out the exponential at the moving
endpoint, and `1/(i K)`; the resulting amplitude (`answer` below) is
bounded with all derivatives, and approximated by `v` times the original
amplitude, with error `O(1/K)` to all orders.

If in addition the amplitude is absent at a second time, the original
integral is negligible to all orders there. As well as at single-wave
exit, we use this for the nonstationary integrals in the mixed computation.
-/

section
open Ultra.Extensions

open Ultra Filter Set
open scoped Topology ContDiff
open scoped FastInstances FastInstances.Normed

lemma negligible {x : Hy ℝ} (h : ∀ n : ℕ, x ≲[.base] (K^n)⁻¹) : x ≺[poly] 1 := by
  refine huge_K.strict_poly_iff.mpr fun d hd => ?_
  obtain ⟨e, he⟩ := std_zero_iff.mp hd
  obtain ⟨n, hn⟩ := exists_nat_gt e
  obtain ⟨C, _, hx⟩ := Budget.bound_base.mp (h (n+1))
  filter_upwards [he, hx, huge_K.const_lt C] with _ he hx hC
  rw [he, abs_one]
  calc
    _ ≤ K^(n : ℝ) * |x| :=
      mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le k_one hn.le) (abs_nonneg _)
    _ < _ := by
      have hK := k_pos
      rw [Real.rpow_natCast]
      refine lt_of_mul_lt_mul_right ?_ hK.le
      rw [one_mul, mul_right_comm, ← pow_succ, mul_comm]
      refine lt_of_le_of_lt ((le_div_iff₀ (pow_pos hK _)).mp ?_) hC
      rwa [abs_of_pos (inv_pos.mpr (pow_pos hK _)), ← div_eq_mul_inv] at hx

def pitchK [UIdx] : ℂ := Complex.I * K

lemma pitchK_norm [UIdx] : ‖pitchK‖ = K := by simp [pitchK, k_pos.le]

lemma pitchK_ne [UIdx] : pitchK ≠ 0 := norm_ne_zero_iff.mp (by rw [pitchK_norm]; exact k_pos.ne')

lemma pitchK_cost : ‖pitchK⁻¹‖ ≲[.base] K⁻¹ := by
  simp only [norm_inv, pitchK_norm]
  exact .rfl

lemma inv_cost : K⁻¹ ≲[.base] 1 :=
  .of_le (.of_forall (inv_nonneg.mpr k_pos.le)) (.of_forall (inv_le_one_of_one_le₀ k_one))

lemma fly_cancel [UIdx] (x : ℝ) : fly (-x) * fly x = 1 := by
  rw [fly, fly, ← Complex.exp_add, ← mul_add, ← Complex.ofReal_add]
  simp

private lemma joined {c d t v : ℝ} (ht : t ∈ uIcc c d) (hv : v ∈ Icc (0 : ℝ) 1) :
    c + (t - c) * v ∈ uIcc c d := by
  refine uIcc_subset_uIcc left_mem_uIcc ht ?_
  rw [← segment_eq_uIcc, segment_eq_image', mul_comm]
  exact ⟨v, hv, rfl⟩

lemma through_subarc {c d t : ℝ} {p : Hy (ℝ → Prop)}
    (h : ∀ t ∈ uIcc c d, ∀ x : Hy ℝ, Near (𝓝 t) x → Ev (p x))
    (ht : t ∈ uIcc c d) {x : Hy ℝ} (hx : Near (𝓝 t) x) :
    Ev (∀ s ∈ uIcc c x, p s) := by
  simp only [← segment_eq_uIcc, segment_eq_image', forall_mem_image, smul_eq_mul]
  refine ev_forall.mpr fun v => ev_imp.mpr fun hv => ?_
  obtain ⟨w, hw, hv⟩ := isCompact_Icc.exists_near hv
  have h' := joined ht hw
  rw [mul_comm] at h'
  exact h _ h' _ ((Near.const c).add (hv.mul (hx.sub (.const _))))

variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

open MeasureTheory in
lemma moving_integral {c d t : ℝ} {x : X} {f : Hy (X × ℝ → Y)} {n : ℕ} {A : Hy ℝ}
    (h : ∀ t ∈ uIcc c d, ∀ z : Hy (X × ℝ), Near (𝓝 (x,t)) z → JetAt .base n A f z)
    (ht : t ∈ uIcc c d) {z : Hy (X × ℝ)} (hz : Near (𝓝 (x,t)) z) :
    JetAt .base n A (fun z => ∫ u in c..z.2, f (z.1,u)) z := by
  let g (p : (X × ℝ) × ℝ) := (p.1.1, c + (p.1.2 - c) * p.2)
  have hg : ContDiff ℝ n g :=
    contDiff_fst.fst.prodMk (contDiff_const.add ((contDiff_fst.snd.sub contDiff_const).mul contDiff_snd))
  have H := JetAt.setIntegral_compact (μ := volume)
    (f := fun z u => f (g (z,u))) (K := Icc (0:ℝ) 1) (.of_forall (fun [_] => isCompact_Icc))
    (b := .base) (k := n) (x := z) (A := A) (by
      intro v hv
      obtain ⟨w, hw, hv⟩ := isCompact_Icc.exists_near hv
      have m := hz.prodMk hv
      exact (JetAt.of_near hg.contDiffAt m).comp_left
        (h _ (joined ht hw) _ (m.map hg.continuous.continuousAt)) (.const _))
  have j := (JetAt.of_near (contDiffAt_snd.sub (contDiffAt_const (c := c))) hz).smul H (.const _)
  have m : volume.real (Icc (0:ℝ) 1) = 1 := by simp
  simp only [m, mul_one, one_mul] at j
  refine j.congr (.of_forall (.of_forall fun y => ?_))
  beta_reduce
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  simpa [g] using (intervalIntegral.smul_integral_comp_add_mul (a := 0) (b := 1)
    (fun u => f (y.1,u)) (y.2 - c) c).symm

namespace Endpoint

def raw [UIdx] (c : ℝ) (φ : X × ℝ → ℝ) (a : X × ℝ → ℂ) (y : X × ℝ) :=
  ∫ u in c..y.2, fly (φ (y.1,u)) * a (y.1,u)

def peel [UIdx] (c : ℝ) (φ : X × ℝ → ℝ) (a : X × ℝ → ℂ) (y : X × ℝ) :=
  fly (-(φ y)) * raw c φ a y

def answer [UIdx] (c : ℝ) (φ : X × ℝ → ℝ) (a : X × ℝ → ℂ) (y : X × ℝ) :=
  pitchK * peel c φ a y

def lead (v : X × ℝ → ℝ) (a : X × ℝ → ℂ) (y : X × ℝ) : ℂ :=
  v y • a y

def next (v : X × ℝ → ℝ) (a : X × ℝ → ℂ) (y : X × ℝ) : ℂ :=
  fderiv ℝ (lead v a) y (0,1)

section Standard

variable [UIdx] {c : ℝ} {φ v : X × ℝ → ℝ} {a : X × ℝ → ℂ} {y : X × ℝ}

omit [NormedAddCommGroup X] [NormedSpace ℝ X] in
lemma raw_peel : raw c φ a y = fly (φ y) * peel c φ a y := by
  rw [peel, ← mul_assoc, mul_comm (fly _), fly_cancel, one_mul]

omit [NormedAddCommGroup X] [NormedSpace ℝ X] in
lemma raw_answer : raw c φ a y = fly (φ y) * (pitchK⁻¹ * answer c φ a y) := by
  rw [answer, inv_mul_cancel_left₀ pitchK_ne, ← raw_peel]

structure Pointwise (φ v : X × ℝ → ℝ) (a : X × ℝ → ℂ) (y : X × ℝ) : Prop where
  phase : ∃ w : ℝ, HasDerivAt (fun u => φ (y.1,u)) w y.2 ∧ w * v y = 1
  amp : ContinuousAt a y
  lead : DifferentiableAt ℝ (lead v a) y
  next : ContinuousAt (next v a) y

lemma ibp_one (h : ∀ u ∈ uIcc c y.2, Pointwise φ v a (y.1,u)) (hc : a (y.1,c) = 0) :
    answer c φ a y = lead v a y - peel c φ (next v a) y := by
  have hp {u} (hu : u ∈ uIcc c y.2) : ContinuousAt (fun u => fly (φ (y.1,u))) u :=
    (fly_deriv _).continuousAt.comp (h _ hu).phase.choose_spec.1.continuousAt
  have hp' : ContinuousOn (fun u => pitchK * (fly (φ (y.1,u)) * a (y.1,u))) (uIcc c y.2) :=
    continuousOn_const.mul fun u hu => ((hp hu).mul
      ((h u hu).amp.comp (continuousAt_const.prodMk continuousAt_id))).continuousWithinAt
  have hp'' : ContinuousOn (fun u => fly (φ (y.1,u)) * next v a (y.1,u)) (uIcc c y.2) :=
    fun u hu => ((hp hu).mul
      ((h u hu).next.comp (continuousAt_const.prodMk continuousAt_id))).continuousWithinAt
  rw [eq_sub_iff_add_eq, answer, peel, peel, raw, raw, mul_left_comm pitchK,
    ← mul_add, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add
      hp'.intervalIntegrable hp''.intervalIntegrable,
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun u => fly (φ (y.1,u)) * lead v a (y.1,u)) _
      (hp'.intervalIntegrable.add hp''.intervalIntegrable)]
  · have hc' : lead v a (y.1,c) = 0 := by rw [lead, hc, smul_zero]
    rw [hc', mul_zero, sub_zero, Prod.mk.eta, ← mul_assoc, fly_cancel, one_mul]
  intro u hu
  obtain ⟨w,dw,hw⟩ := (h _ hu).phase
  have hn : HasDerivAt (fun u => lead v a (y.1,u)) (next v a (y.1,u)) u :=
    (h _ hu).lead.hasFDerivAt.comp_hasDerivAt _ ((hasDerivAt_const _ _).prodMk (hasDerivAt_id' u))
  have hf : HasDerivAt (fun u => fly (φ (y.1,u))) (w • (pitchK * fly (φ (y.1,u)))) u :=
    (fly_deriv _).scomp _ dw
  refine (hf.mul hn).congr_deriv ?_
  rw [lead, smul_mul_assoc, mul_smul_comm, smul_smul, hw, one_smul, mul_assoc]

end Standard

def Tempered (x : X) (c d : ℝ) (f : Hy (X × ℝ → Y)) : Prop :=
  ∀ ⦃t⦄, t ∈ uIcc c d → ∀ ⦃z : Hy (X × ℝ)⦄, Near (𝓝 (x,t)) z → AllJetAt .base 1 f z

def Away (x : X) (t : ℝ) (a : Hy (X × ℝ → ℂ)) : Prop :=
  ∀ z : Hy (X × ℝ), Near (𝓝 (x,t)) z → Ev (a z = 0)

structure Open (x : X) (c d : ℝ) (φ v : Hy (X × ℝ → ℝ)) : Prop where
  wave : Tempered x c d φ
  inv : Tempered x c d v
  rule {t} : t ∈ uIcc c d → ∀ {z : Hy (X × ℝ)}, Near (𝓝 (x,t)) z →
    Ev (∃ w : ℝ, HasDerivAt (fun u => φ (z.1,u)) w z.2 ∧ w * v z = 1)

structure Valid (x : X) (c d : ℝ) (a : Hy (X × ℝ → ℂ)) : Prop where
  amp : Tempered x c d a
  away : Away x c a

variable {x : X} {c d t : ℝ} {φ v : Hy (X × ℝ → ℝ)} {a : Hy (X × ℝ → ℂ)}
  {z : Hy (X × ℝ)}

omit [NormedSpace ℝ X] in
lemma Away.gone (h : Away x t a) (hz : Near (𝓝 (x,t)) z) :
    Ev (lead v a =ᶠ[𝓝 z] 0) := by
  filter_upwards [germ (p := fun z => a z = 0) h hz] with _ e
  filter_upwards [e] with y hy
  rw [lead, hy, smul_zero, Pi.zero_apply]

lemma Away.next_away (h : Away x t a) : Away x t (next v a) := by
  intro z hz
  filter_upwards [h.gone (v := v) hz] with _ e
  rw [next, e.fderiv_eq]
  simp

namespace Open

variable (h : Open x c d φ v) (ha : Valid x c d a)
include h ha

lemma leading : Tempered x c d (lead v a) := by
  intro t ht z hz
  have H := (h.inv ht hz).smul (ha.amp ht hz)
  simp only [one_mul] at H
  exact H

lemma next_valid : Valid x c d (next v a) :=
  ⟨fun _ ht _ hz => (h.leading ha ht hz).fderiv.map (ContinuousLinearMap.apply ℝ ℂ (0,1)),
    ha.away.next_away⟩

lemma point (ht : t ∈ uIcc c d) (hz : Near (𝓝 (x,t)) z) :
    Ev (Pointwise φ v a z) := by
  filter_upwards [h.rule ht hz, (ha.amp ht hz 0).cd, (h.leading ha ht hz 1).cd,
    ((h.next_valid ha).amp ht hz 0).cd]
  exact fun _ q g m n => ⟨q, g.continuousAt, m.differentiableAt (by simp), n.continuousAt⟩

lemma ibp (ht : t ∈ uIcc c d) (hz : Near (𝓝 (x,t)) z) :
    Ev (answer c φ a =ᶠ[𝓝 z] fun y => lead v a y - peel c φ (next v a) y) := by
  refine germ (p := fun y => answer c φ a y = lead v a y - peel c φ (next v a) y) ?_ hz
  intro z hz
  have i : Ev (∀ u ∈ uIcc c z.2, Pointwise φ v a (z.1,u)) :=
    through_subarc (p := fun u => Pointwise φ v a (z.1,u))
      (fun _ hw _ hu => h.point ha hw (hz.fst.prodMk hu)) ht hz.snd
  filter_upwards [i, ha.away _ (hz.fst.prodMk (.const _))]
  exact fun _ i hc => ibp_one i hc

lemma coarse (ht : t ∈ uIcc c d) (hz : Near (𝓝 (x,t)) z) (n : ℕ) :
    JetAt .base n (K^(n+n)) (peel c φ a) z := by
  simp only [pow_add]
  refine ((h.wave ht hz n).neg.comp_left (fly_jet n _) (.const _)).mul
    (g := raw c φ a) ?_ (.const _)
  refine moving_integral (f := fun y => fly (φ y) * a y) ?_ ht hz
  intro t ht z hz
  have j := (h.wave ht hz n).comp_left (fly_jet n _) (.const _)
  simpa only [mul_one] using j.mul (ha.amp ht hz n) (.const _)

omit h ha in
lemma save {n : ℕ} {A : Hy ℝ} (h : JetAt .base n A (answer c φ a) z) :
    JetAt .base n (K⁻¹ * A) (peel c φ a) z := by
  refine ((JetAt.const pitchK_cost).mul h (.const _)).congr ?_
  exact .of_forall (.of_forall fun _ => (inv_mul_cancel_left₀ pitchK_ne _).symm)

lemma improve (ht : t ∈ uIcc c d) (hz : Near (𝓝 (x,t)) z) (n : ℕ) {m : ℕ} (hm : m ≤ n+n) :
    JetAt .base n (K^m) (peel c φ a) z := by
  induction hm using Nat.decreasingInduction generalizing a with
  | self => exact h.coarse ha ht hz n
  | of_succ k _ ih =>
    have j := (h.leading ha ht hz n).mono (B := K^(k+1))
      (.of_le (.of_forall zero_le_one) (.of_forall (one_le_pow₀ k_one)))
    have b := save ((j.sub (ih (h.next_valid ha))).congr (h.ibp ha ht hz))
    have e [UIdx] : K⁻¹ * K^(k+1) = K^k := by rw [pow_succ', inv_mul_cancel_left₀ k_pos.ne']
    simpa only [e] using b

lemma peel_bounded : Tempered x c d (peel c φ a) := by
  intro t ht z hz n
  simpa only [pow_zero] using h.improve ha ht hz n (Nat.zero_le _)

lemma answer_bounded : Tempered x c d (answer c φ a) := by
  intro t ht z hz
  exact ((h.leading ha ht hz).sub (h.peel_bounded (h.next_valid ha) ht hz)).congr
    (h.ibp ha ht hz)

lemma error (ht : t ∈ uIcc c d) (hz : Near (𝓝 (x,t)) z) :
    AllJetAt .base K⁻¹ (fun y => answer c φ a y - lead v a y) z := by
  intro n
  have j := (save (h.answer_bounded (h.next_valid ha) ht hz n)).neg
  simp only [mul_one] at j
  apply j.congr
  filter_upwards [h.ibp ha ht hz] with _ e
  filter_upwards [e] with y hy
  rw [hy, sub_right_comm, sub_self, zero_sub]

lemma muted (ht : t ∈ uIcc c d) (hz : Near (𝓝 (x,t)) z) (hb : Away x t a) (m n : ℕ) :
    JetAt .base n (K^m)⁻¹ (peel c φ a) z := by
  induction m generalizing a with
  | zero => simpa using h.peel_bounded ha ht hz n
  | succ m ih =>
    simp only [pow_succ', mul_inv]
    refine save (((JetAt.zero.congr (hb.gone hz)).sub ?_).congr (h.ibp ha ht hz))
    exact ih (h.next_valid ha) hb.next_away

lemma small (ht : t ∈ uIcc c d) (hz : Near (𝓝 (x,t)) z) (hb : Away x t a) (n : ℕ) :
    JSmall n (raw c φ a) z := by
  have j (m : ℕ) : JetAt .base n (K^m)⁻¹ (raw c φ a) z := by
    have f := ((h.wave ht hz n).comp_left (fly_jet n _) (.const _)).mul
      (h.muted ha ht hz hb (n+m) n) (.const _)
    have e [UIdx] : K^n * (K^(n+m))⁻¹ = (K^m)⁻¹ := by
      rw [pow_add, mul_inv, mul_inv_cancel_left₀ (pow_ne_zero _ k_pos.ne')]
    simp only [e] at f
    exact f.congr (.of_forall (.of_forall fun _ => raw_peel))
  exact JAt.of_small (j 0).cd (negligible fun m => (j m).bound)

lemma exit (hb : Away x d a) (n : ℕ) : JSmall n (fun w => raw c φ a (w,d)) x :=
  (h.small ha right_mem_uIcc (.const _) hb n).comp (f := fun w => (w,d))
    (JetAt.of_near (contDiffAt_id.prodMk contDiffAt_const) (.const _))

end Open

end Endpoint
end

open SmoothBranching.Extensions

open Bichar EAlg EAlg.Reduced EAlg.Reduced.Interaction Waves
open Ultra _root_.Filter _root_.Set
open scoped Topology _root_.ContDiff Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Normed FastInstances.Elementwise

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

lemma k_cd {c : Carrier} {y : Sample} (h : ContDiffAt ℝ ∞ c.phase y) :
    ContDiffAt ℝ ∞ c.k y := by
  have j : ContDiffAt ℝ ∞ (fun y : Sample => fderiv ℝ (fun z => c.phase (y.1,z)) y.2) y :=
    ContDiffAt.fderiv (n := ∞) (by
      exact h.comp (y,y.2) (contDiffAt_fst.fst.prodMk contDiffAt_snd))
      contDiffAt_snd (by simp)
  exact contDiffAt_pi.mpr fun i => j.clm_apply contDiffAt_const

/-- Slow parameter, launch, trajectory time (grouped as `(beam,time)`). -/
abbrev Scan := Beam × ℝ

def readColor (s : Bool) (i : Color) := if s then i.2 else i.1

/-! ## Follow the background ray
Ordinary geometry here uses the unscaled slow parameter, i.e. the parameter
entering the metric. -/

namespace Rig

variable (r : Rig)

def shell (t : ℝ) : Scan := (r.base,t)

def roll (x : Scan) := ray (r.slow x.1.1) r.A x.1.2 x.2

def heal (x : Scan) := recover (phaseD (ray (r.slow x.1.1)) r.A x.1.2 x.2)

def view (x : Scan) : Sample := (x.1.1, tx x.2 (r.roll x).1)

def state (x : Scan) : State := (background r.g r.m (r.view x), (r.roll x).2)

/- Singles are distinguished by a Bool (`true` the second wave).
`note` and `key` are phase and event gradient of phase evaluated on the ray;
the along-ray frequency `rate` is given algebraically as `freq`. -/

def side (s : Bool) := if s then r.h else r.l
def note (s : Bool) := (r.side s).phase ∘ r.view
def key (s : Bool) := (r.side s).k ∘ r.view

def rate (s : Bool) (x : Scan) := freq (r.state x) (r.key s x)

@[simp] lemma view_here (t : ℝ) : r.view (r.shell t) = (0, r.event t) := by
  simp [view, roll, shell, base, event]

structure Fit (x : Scan) : Prop where
  lives : Lives (r.slow x.1.1) r.A x.1.2 x.2
  along : Along (r.slow x.1.1) r.A x.1.2 x.2 (fun z => FamilyAt ∞ r.slow (x.1.1,z))

def Audible : Prop := ∀ s, ∀ t ∈ r.span, r.rate s (r.shell t) ≠ 0

namespace Fit

variable {r} {x : Scan} (h : r.Fit x)
include h

lemma valid : Valid r.slow r.A x.1.1 x.1.2 x.2 :=
  ⟨h.lives, fun t ht => ⟨(h.along t ht).cd.of_le (by decide), (h.along t ht).sliced_near⟩⟩

lemma family : FamilyAt ∞ r.slow (r.view x) := h.along.finish

lemma sliced : Sliced (r.slowEval (r.view x)) := h.lives.finish.1.sliced

lemma decode_eq : decode (r.state x).1 = r.slowEval (r.view x) := decode_encode_sliced h.sliced

lemma test : Test (r.state x) := ⟨good_encode h.sliced, h.lives.finish.2⟩

lemma roll_cd : ContDiffAt ℝ ∞ r.roll x :=
  (h.lives.cd_param (k := ∞) (by decide) (by decide) (by simpa using h.along)).comp
    (f := fun x => (x.1.1,r.A,x.1.2,x.2)) x (contDiffAt_fst.fst.prodMk
      (contDiffAt_const.prodMk (contDiffAt_fst.snd.prodMk contDiffAt_snd)))

lemma view_cd : ContDiffAt ℝ ∞ r.view x :=
  contDiffAt_fst.fst.prodMk ((txCLE 3).contDiff.comp_contDiffAt _
    (contDiffAt_snd.prodMk h.roll_cd.fst))

lemma state_cd : ContDiffAt ℝ ∞ r.state x :=
  (encode_cd (h.family.cd.comp _ h.view_cd) (sliced_entry h.sliced).ne').prodMk h.roll_cd.snd

lemma heal_cd : ContDiffAt ℝ ∞ r.heal x := by
  have D : ContDiffAt ℝ ∞ (fun x : Scan => fderiv ℝ (fun z => r.roll ((x.1.1,z),x.2)) x.1.2) x :=
    ContDiffAt.fderiv (n := ∞) (by
      exact h.roll_cd.comp (x,x.1.2)
        ((contDiffAt_fst.fst.fst.prodMk contDiffAt_snd).prodMk contDiffAt_fst.snd))
      contDiffAt_fst.snd (by simp)
  exact D.clm_comp (contDiffAt_const (c := untaut))

lemma rate_cd (s : Bool) (g : ContDiffAt ℝ ∞ (r.side s).phase (r.view x)) :
    ContDiffAt ℝ ∞ (r.rate s) x :=
  freq_cd h.state_cd ((k_cd g).comp _ h.view_cd) h.test

lemma T_eq : tang (r.slowEval (r.view x)) (r.roll x).2 = Interaction.T (r.state x) := by
  rw [← h.decode_eq]
  exact tang_scale (Real.exp_pos _)

lemma note_time (s : Bool) (g : ContDiffAt ℝ ∞ (r.side s).phase (r.view x)) :
    HasDerivAt (fun u => r.note s (x.1,u)) (r.rate s x) x.2 := by
  have a : DifferentiableAt ℝ (fun z => (r.side s).phase (x.1.1,z)) (r.view x).2 :=
    (g.differentiableAt (by simp)).comp (f := fun z => (x.1.1,z)) (r.view x).2
      ((differentiableAt_const _).prodMk differentiableAt_id)
  unfold rate freq key
  rw [← h.T_eq, Function.comp_apply, Carrier.k, grad_dot]
  exact a.hasFDerivAt.comp_hasDerivAt _ h.lives.base_deriv

lemma heal_note (s : Bool) (g : ContDiffAt ℝ ∞ (r.side s).phase (r.view x)) :
    r.heal x (fderiv ℝ (fun z => r.note s ((x.1.1,z),x.2)) x.1.2) =
      (0, -sp (r.key s x)) := by
  refine recover_apply h.lives fun v => ?_
  have a : DifferentiableAt ℝ (fun z => (r.side s).phase (x.1.1,z)) (r.view x).2 :=
    (g.differentiableAt (by simp)).comp (f := fun z => (x.1.1,z)) (r.view x).2
      ((differentiableAt_const _).prodMk differentiableAt_id)
  let D := phaseD (ray (r.slow x.1.1)) r.A x.1.2 x.2
  have b := (phaseD_deriv h.lives.cd1)
  have e : fderiv ℝ (fun z => r.note s ((x.1.1,z),x.2)) x.1.2 v =
      fderiv ℝ (fun z => (r.side s).phase (x.1.1,z)) (r.view x).2 (tx 0 (D v).1) := by
    have c := (txCLE 3).hasFDerivAt.comp _ ((hasFDerivAt_const x.2 x.1.2).prodMk b.fst)
    exact DFunLike.congr_fun (a.hasFDerivAt.comp
      (f := fun z => (r.view ((x.1.1,z),x.2)).2) x.1.2 c).fderiv v
  rw [e, ← grad_dot, dot_tx, mul_zero, zero_add]
  change sp (r.key s x) ⬝ᵥ (D v).1 = dtaut (D v) _
  simp [dtaut, taut]

end Fit
namespace Ready

variable {r} (h : r.Ready) {t : ℝ}
include h

lemma fit (ht : t ∈ r.times) : r.Fit (r.shell t) := by
  constructor
  · simpa [shell, base] using h.lives.sub ht
  · simp only [shell, base, slow_zero]
    exact fun _ hu => (h.family (uIcc_subset_uIcc left_mem_uIcc ht hu)).self_of_nhds

lemma fits (ht : t ∈ r.times) : ∀ᶠ x in 𝓝 (r.shell t), r.Fit x := by
  have e : ∀ᶠ x in 𝓝 (r.shell t),
      Along (r.slow x.1.1) r.A x.1.2 x.2 (fun z => FamilyAt ∞ r.slow (x.1.1,z)) := by
    refine Evolution.eventually_uIcc tendsto_const_nhds (continuous_snd.tendsto _) fun u hu => ?_
    have hu' := uIcc_subset_uIcc left_mem_uIcc ht hu
    have d : Tendsto (fun x => r.view (x.1.1,x.2)) (𝓝 (r.shell t) ×ˢ 𝓝 u)
        (𝓝 (r.view (r.shell u))) :=
      (h.fit hu').view_cd.continuousAt.tendsto.comp
        ((continuous_fst.tendsto _ |>.comp tendsto_fst).prodMk_nhds tendsto_snd)
    rw [view_here] at d
    exact d.eventually (h.family hu')
  have f : Continuous (fun x : Scan => (x.1.1,x.1.2,x.2)) :=
    continuous_fst.fst.prodMk (continuous_fst.snd.prodMk continuous_snd)
  filter_upwards [e, (f.tendsto _).eventually (h.fit ht).valid.eventually_lives]
  exact fun _ a b => ⟨b,a⟩

lemma active_side (ht : t ∈ r.span) (s : Bool) : (r.side s).Active (r.event t) := by
  cases s
  · exact (h.active ht).1
  · exact (h.active ht).2.1

lemma mute_side (ht : t ∈ r.span) (e : ¬r.test t) (s : Bool) :
    (r.side s).Muted (r.event t) := by
  cases s
  · exact (h.mute ht e).1
  · exact (h.mute ht e).2.1

lemma pitch_cd (ht : t ∈ r.span) (s : Bool) :
    ∀ᶠ x in 𝓝 (r.shell t), ContDiffAt ℝ ∞ (r.side s).phase (r.view x) := by
  apply (h.fit (h.sub ht)).view_cd.continuousAt.eventually
  rw [view_here]
  exact (h.active_side ht s).phase

lemma notes (ht : t ∈ r.span) (s : Bool) :
    ∀ᶠ x in 𝓝 (r.shell t),
      ContDiffAt ℝ ∞ (r.note s) x ∧
      HasDerivAt (fun u => r.note s (x.1,u)) (r.rate s x) x.2 := by
  filter_upwards [h.pitch_cd ht s, h.fits (h.sub ht)]
  exact fun _ g f => ⟨g.comp _ f.view_cd, f.note_time _ g⟩

lemma rate_cd (ht : t ∈ r.span) (s : Bool) :
    ContDiffAt ℝ ∞ (r.rate s) (r.shell t) :=
  (h.fit (h.sub ht)).rate_cd s (h.pitch_cd ht s).self_of_nhds

lemma key_cd (ht : t ∈ r.span) (s : Bool) :
    ContDiffAt ℝ ∞ (r.key s) (r.shell t) :=
  (k_cd (h.pitch_cd ht s).self_of_nhds).comp _ (h.fit (h.sub ht)).view_cd

lemma quiet_c : ¬r.test r.c := fun e =>
  one_ne_zero (e.symm.trans (h.window.early right_mem_uIcc)).eq_of_nhds

lemma quiet_d : ¬r.test r.d := fun e =>
  one_ne_zero (e.symm.trans (h.window.late left_mem_uIcc)).eq_of_nhds

end Ready

/-! ## Bring this geometry onto the scaled axis -/

def down [UIdx] (x : Scan) : Scan := (resize r.r x.1, x.2)
def iceScan (x : Scan) : Scan := (ice r.r x.1, x.2)

@[simp] lemma down_shell [UIdx] (t : ℝ) : r.down (r.shell t) = r.shell t := by
  simp [down, shell, base, base_resize]

@[simp] lemma iceScan_shell (t : ℝ) : r.iceScan (r.shell t) = r.shell t := by
  simp [iceScan, shell, base]

lemma tip_down (t : ℝ) : Tip (r.shell t) r.down r.iceScan :=
  ((tip_resize _ _).comp (Tip.id' _).fst (.of_forall rfl)).prodMk (Tip.id' _).snd

/-- For amplitude evaluation, use the scaled slow input, but as event,
the actual event along a ray in geometry based on the unscaled input. -/
def pane [UIdx] (x : Scan) : Sample := (x.1.1, (r.view (r.down x)).2)
def paneIce (x : Scan) : Sample := (x.1.1, (r.view (r.iceScan x)).2)

def tune (s : Bool) : Hy (Scan → ℝ) := r.note s ∘ r.down

@[simp] lemma pane_shell [UIdx] (t : ℝ) : r.pane (r.shell t) = (0, r.event t) := by
  simp [pane]; rfl

variable {r} {t : ℝ} {x : Hy Scan}

lemma near_down (hx : Near (𝓝 (r.shell t)) x) : Near (𝓝 (r.shell t)) (r.down x) := by
  have e : ice r.r (r.shell t).1 = _ := base_ice _ _
  have m := lim_resize r.r hx.fst
  rw [e] at m
  exact m.near.prodMk hx.snd

lemma amp_down (hx : Near (𝓝 (r.shell t)) x) : AllJetAt .base 1 r.down x :=
  ((AllJetAt.of_near contDiffAt_fst hx).comp_left (amp_resize r.r hx.fst)).prodMk
    (AllJetAt.of_near contDiffAt_snd hx)

lemma amp {f : Scan → E} (hx : Near (𝓝 (r.shell t)) x)
    (hf : ContDiffAt ℝ ∞ f (r.shell t)) : AllJetAt .base 1 (f ∘ r.down) x :=
  (amp_down hx).comp_left (.of_near hf (near_down hx))

lemma tipped {f : Scan → E} (hf : ContDiffAt ℝ ∞ f (r.shell t)) :
    Tip (r.shell t) (f ∘ r.down) (f ∘ r.iceScan) :=
  (Tip.fixed (hf.differentiableAt (by simp))).comp (r.tip_down t) (.of_forall (r.down_shell t))

lemma opened {f v : Scan → ℝ}
    (h : ∀ t ∈ r.span,
      ContDiffAt ℝ ∞ f (r.shell t) ∧ ContDiffAt ℝ ∞ v (r.shell t) ∧ v (r.shell t) ≠ 0 ∧
        ∀ᶠ x in 𝓝 (r.shell t), HasDerivAt (fun u => f (x.1,u)) (v x) x.2) :
    Endpoint.Open r.base r.c r.d (f ∘ r.down) (fun x => (v (r.down x))⁻¹) where
  wave _ ht _ hx := amp hx (h _ ht).1
  inv _ ht _ hx := amp hx ((h _ ht).2.1.inv (h _ ht).2.2.1)
  rule ht _ hx := by
    obtain ⟨-, d, e, m⟩ := h _ ht
    filter_upwards [near_down hx m, near_down hx (d.continuousAt.eventually_ne e)]
    exact fun _ hm he => ⟨_, hm, mul_inv_cancel₀ he⟩

namespace Ready
variable (h : r.Ready)
include h

lemma open_single (ha : r.Audible) (s : Bool) :
    Endpoint.Open r.base r.c r.d (r.tune s) (fun x => (r.rate s (r.down x))⁻¹) :=
  opened fun _ ht => ⟨(h.notes ht s).self_of_nhds.1, h.rate_cd ht s,
    ha s _ ht, (h.notes ht s).mono fun _ => And.right⟩

lemma near_pane (ht : t ∈ r.times) (hx : Near (𝓝 (r.shell t)) x) :
    Near (𝓝 (0, r.event t)) (r.pane x) := by
  have e := (near_down hx).map (h.fit ht).view_cd.continuousAt
  rw [view_here] at e
  exact hx.fst.fst.prodMk e.snd

lemma amp_pane (ht : t ∈ r.times) (hx : Near (𝓝 (r.shell t)) x) :
    AllJetAt .base 1 r.pane x :=
  (AllJetAt.of_near contDiffAt_fst.fst hx).prodMk (amp hx (h.fit ht).view_cd).snd

lemma tip_pane (ht : t ∈ r.times) : Tip (r.shell t) r.pane r.paneIce :=
  (Tip.id' _).fst.fst.prodMk (tipped (h.fit ht).view_cd).snd

end Ready
end Rig

open ContinuousLinearMap

abbrev TPair := Ten ℝ × Ten ℝ

def halves : Ten ℂ →L[ℝ] TPair :=
  (ContinuousLinearMap.pi fun i => Complex.reCLM.comp (ContinuousLinearMap.proj i)).prod
    (ContinuousLinearMap.pi fun i => Complex.imCLM.comp (ContinuousLinearMap.proj i))

def sound (s : State) := solo (fieldD s)

lemma sound_zero (s : State) : sound s 0 = 0 := by apply Complex.ext <;> simp [sound, solo]

lemma sound_cd {s : E → State} {b : E → TPair} {x : E} {n : ℕ∞ω}
    (ds : ContDiffAt ℝ n s x) (db : ContDiffAt ℝ n b x) (h : Test (s x)) :
    ContDiffAt ℝ n (fun y => sound (s y) (b y)) x := by
  have d := (droot_cd h).comp x ds
  have a := d.clm_apply (db.fst.prodMk (contDiffAt_const (c := 0)))
  have c := d.clm_apply (db.snd.prodMk (contDiffAt_const (c := 0)))
  exact Complex.equivRealProdCLM.symm.contDiff.comp_contDiffAt _ (a.prodMk c)

lemma signal_wave [UIdx] (r : ℕ) (φ : Sample → ℝ) (a : Hy (Sample → Ten ℂ)) (y : Sample) :
    realWave r φ a y = play (fly (φ (resize r y))) (halves (a y)) := by
  funext i
  exact Complex.mul_re (fly (φ (resize r y))) (a y i)

namespace Rig
variable {r : Rig} {t : ℝ} {x : Hy Scan}

lemma compose [FiniteDimensional ℝ E] {b : Hy (Scan → E)} {f : Scan → E → F}
    (hx : Near (𝓝 (r.shell t)) x) (hb : AllJetAt .base 1 b x)
    (hf : ∀ z, ContDiffAt ℝ ∞ (Function.uncurry f) (r.shell t,z)) :
    AllJetAt .base 1 (fun y => f (r.down y) (b y)) x := by
  let := FiniteDimensional.proper_real E
  obtain ⟨C, -, e⟩ := Budget.bound_base.mp hb.val
  simp only [abs_one, mul_one, abs_norm] at e
  obtain ⟨z,hz⟩ := exists_near_of_norm_le e
  exact ((amp_down hx).prodMk hb).comp_left (.of_near (hf z) ((near_down hx).prodMk hz))

variable (r)

def pack (a : Hy (Sample → Ten ℂ)) : Hy (Scan → TPair) :=
  fun x => halves (a (r.pane x))

lemma Ready.amp_pack {r : Rig} (h : r.Ready) (ht : t ∈ r.times) (hx : Near (𝓝 (r.shell t)) x)
    {a : Hy (Sample → Ten ℂ)} (ha : ActiveAmp a (r.event t)) :
    AllJetAt .base 1 (r.pack a) x := by
  obtain ⟨_,hw,d⟩ := ha
  exact ((h.amp_pane ht hx).comp_left (d _ (h.near_pane ht hx hw))).map halves

def painting (s : Bool) (i : Color) : Hy (Scan → TPair) :=
  r.pack ((r.side s).amp (readColor s i))

def lit (s : Bool) (i : Color) : Hy (Scan → Ten ℝ) :=
  fun x => (r.side s).signal r.r (readColor s i) (r.pane x)

def music (s : Bool) (i : Color) : Hy (Scan → ℂ) :=
  fun x => sound (r.state (r.down x)) (r.painting s i x)

/-- Demodulated endpoint integral amplitude of the single action,
including the large prefactor iK. -/
def tuneUp (s : Bool) (i : Color) : Hy (Scan → ℂ) :=
  Endpoint.answer r.c (r.tune s) (r.music s i)

lemma lit_play [UIdx] (s : Bool) (i : Color) (x : Scan) :
    r.lit s i x = Act.play (fly (r.tune s x)) (r.painting s i x) :=
  signal_wave ..

namespace Ready

variable {r} (h : r.Ready) (s : Bool) (i : Color)
include h

lemma paint_bound : Endpoint.Tempered r.base r.c r.d (r.painting s i) :=
  fun _ ht _ hx => h.amp_pack (h.sub ht) hx ((h.active_side ht s).amp _)

lemma away_music (ht : t ∈ r.span) (e : ¬r.test t) : Endpoint.Away r.base t (r.music s i) := by
  obtain ⟨_,hw,d⟩ := h.mute_side ht e s (readColor s i)
  intro x hx
  filter_upwards [h.near_pane (h.sub ht) hx hw, d] with _ hx d
  rw [music, painting, pack, d _ hx, map_zero, sound_zero]

lemma music_valid : Endpoint.Valid r.base r.c r.d (r.music s i) where
  amp t ht _ hx :=
    compose (f := fun x => sound (r.state x)) hx (h.paint_bound s i ht hx) fun z =>
      let fit := h.fit (h.sub ht)
      sound_cd (fit.state_cd.comp (r.shell t, z) contDiffAt_fst) contDiffAt_snd fit.test
  away := h.away_music s i left_mem_uIcc h.quiet_c

lemma up_bound (ha : r.Audible) : Endpoint.Tempered r.base r.c r.d (r.tuneUp s i) :=
  (h.open_single ha s).answer_bounded (h.music_valid s i)

end Ready

/-! ## Exact action identities in the experiment -/

def cost (s : Bool) (i : Color) : Hy (Scan → ℝ) :=
  fun x => single (r.G i) r.A (lever s) (line x.2 0 x.1)

def raw (s : Bool) (i : Color) : Hy (Scan → ℂ) :=
  Endpoint.raw r.c (r.tune s) (r.music s i)

def litPair (i : Color) : Hy (Scan → Ten ℝ) :=
  fun x => r.p.signal r.r r.l r.h i.1 i.2 (r.pane x)

section Run

variable [UIdx]

lemma orbit_line (i : Color) (x : Scan) :
    orbit (r.G i) r.A (line x.2 0 x.1) = r.roll (r.down x) := by
  unfold orbit line
  dsimp only
  rw [r.G_zero]
  rfl

structure Snap (i : Color) (x : Scan) : Prop where
  fit : r.Fit (r.down x)
  model (a : Intensity) : r.G i (a,x.1.1) (r.pane x).2 = r.model i a (r.pane x)
  smooth (s : Bool) : ContDiffAt ℝ ∞ (r.side s).phase (r.view (r.down x))
  music (s : Bool) : ContinuousAt (r.music s i) x

structure Run (i : Color) (y : Beam) : Prop where
  valid : Valid (r.G i) r.A (0,y.1) y.2 r.B
  window (s : Bool) : Windowed (r.G i) r.A (0,y.1) y.2 r.B r.χ (lever s)
  snap {t : ℝ} : t ∈ r.span → Snap r i (y,t)

/-- With event position fixed, the stage Hamiltonian is computed on the
exactly perturbed field at the snap. -/
lemma Snap.ham_shift {r : Rig} {i : Color} {x : Scan} (e : Snap r i x)
    (a b : ℝ) (p : V 3) :
    stage (r.G i) (line x.2 (a,b) x.1, ((r.roll (r.down x)).1,p)) =
      Interaction.root ((r.state (r.down x)).1 + a • r.lit false i x +
        b • r.lit true i x + (a*b) • r.litPair i x, p) := by
  change ham (r.G i ((a,b),x.1.1) (r.pane x).2) p = _
  rw [e.model]
  rfl

namespace Run

variable {r} {y : Beam} {i : Color}
variable (e : r.Run i y) (h : r.Ready)
include e h

lemma stage_cd (ht : t ∈ r.span) :
    ContDiffAt ℝ 2 (stage (r.G i)) (line t 0 y, r.roll (r.down (y,t))) := by
  rw [← r.orbit_line i]
  exact (e.valid.sub (h.sub ht)).stage_cd

lemma speed (ht : t ∈ r.span) (s : Bool) :
    δ (axis (lever s),0) (stage (r.G i))
      (line t 0 y, orbit (r.G i) r.A (line t 0 y)) =
      (fly (r.tune s (y,t)) * r.music s i (y,t)).re := by
  let x := (y,t)
  let z := r.down x
  rw [r.orbit_line i (y,t), music, sound, solo_play, ← lit_play]
  refine δ_compare (y := r.state z) (b := (r.lit s i x,0)) (g := Interaction.root)
    ((e.stage_cd h ht).differentiableAt (by decide))
    ((root_cd (n := 1) (e.snap ht).fit.test).differentiableAt (by simp)) (.of_forall fun v => ?_)
  have eq : (line t 0 y, r.roll z) + v • (axis (lever s),0) =
      (line t (v • knob s) y, r.roll z) := by
    simp [line, axis, lever]
  rw [eq]
  have g := (e.snap ht).ham_shift (v • knob s).1 (v • knob s).2 (r.roll z).2
  refine g.trans (congrArg Interaction.root (Prod.ext ?_ ?_))
  · cases s <;> simp [knob, x, z]
  · simp [state]

lemma action_eq (s : Bool) :
    (∀ t ∈ r.span, r.cost s i (y,t) = (r.raw s i (y,t)).re) ∧
      r.cost s i (y,r.B) = (r.raw s i (y,r.d)).re := by
  let f u := fly (r.tune s (y,u)) * r.music s i (y,u)
  have m t (ht : t ∈ r.span) : (∫ u in r.c..t, (f u).re) = (r.raw s i (y,t)).re := by
    apply Complex.reCLM.intervalIntegral_comp_comm (f := f)
    apply ContinuousOn.intervalIntegrable
    intro u hu
    have a := e.snap (uIcc_subset_uIcc left_mem_uIcc ht hu)
    have d : ContinuousAt (fun u => r.tune s (y,u)) u := (a.fit.note_time s (a.smooth s)).continuousAt
    exact (((fly_deriv _).continuousAt.comp d).mul
      ((a.music s).comp (continuousAt_const.prodMk continuousAt_id))).continuousWithinAt
  obtain ⟨j,g⟩ := e.valid.single_formula h.window (e.window s) (fun u => (f u).re)
    (fun _ ht => e.speed h ht s)
  exact ⟨fun t ht => (j t ht).trans (m t ht), g.trans (m _ right_mem_uIcc)⟩

omit h in
lemma recover_one (s : Bool) (ht : t ∈ r.times) :
    r.heal (r.down (y,t)) (fderiv ℝ (fun z => r.cost s i ((y.1,z),t)) y.2) =
      r.one i s t y := by
  have a := (e.valid.sub ht).recover_act (lever s)
  rw [r.G_zero] at a
  exact a

end Run
end Run

namespace Ready

variable {r} (h : r.Ready) (i : Color)
include h

lemma snap (ht : t ∈ r.span) (hx : Near (𝓝 (r.shell t)) x) : Ev (Snap r i x) := by
  have hy := near_down hx
  have p : Ev (∀ s, ContDiffAt ℝ ∞ (r.side s).phase (r.view (r.down x)) ∧
      ContinuousAt (r.music s i) x) := by
    refine eventually_all.mpr fun s => ?_
    filter_upwards [hy (h.pitch_cd ht s), ((h.music_valid s i).amp ht hx 0).cd]
    exact fun _ d c => ⟨d,c.continuousAt⟩
  filter_upwards [p, hy (h.fits (h.sub ht)), h.model_G ht (h.near_pane (h.sub ht) hx) i]
  exact fun _ p f m => ⟨f, m.self_of_nhds, fun s => (p s).1, fun s => (p s).2⟩

lemma run {y : Hy Beam} (hy : Near (𝓝 r.base) y) : Ev (∀ᶠ z in 𝓝 y, Run r i z) := by
  refine germ (p := fun y => Run r i y) (fun y hy => ?_) hy
  have b : Near (𝓝 (0 : Controls)) (0,y.1) := (Near.const _).prodMk hy.fst
  have w : Ev (∀ s, Windowed (r.G i) r.A (0,y.1) y.2 r.B r.χ (lever s)) :=
    eventually_all.mpr fun s => h.windowed i (knob s) b .rfl hy.snd
  have p : Ev (∀ t ∈ r.span, Snap r i (y,t)) :=
    through (p := fun t => Snap r i (y,t)) fun _ ht _ hx _ => h.snap i ht (hy.prodMk hx)
  filter_upwards [h.valid i b .rfl hy.snd, w, p]
  exact fun _ v w p => ⟨v,w,p _⟩

/-- The single ray variations are negligible at exit. Indeed, we already
have negligibility of single actions there by the nonstationary phase
bound; we can just use `recover_one` with its smooth background
operator, as a germ in launch and scaled slow variables. -/
lemma single_exit (ha : r.Audible) (s : Bool) (n : ℕ) :
    JSmall n (r.one i s r.B) r.base := by
  let f : Hy (Beam → ℝ) := fun y => r.cost s i (y,r.B)
  have e := h.run i (.const _)
  have j : JSmall (n+1) f r.base := by
    have p := (h.open_single ha s).exit (h.music_valid s i)
      (h.away_music s i right_mem_uIcc h.quiet_d) (n+1)
    refine (p.map Complex.reCLM).congr ?_
    filter_upwards [e] with _ e
    exact e.mono fun _ a => (a.action_eq h s).2
  have k : JAt False n (fun y => r.heal (r.down (y,r.B))) r.base := by
    apply JAt.of_jet
    have a := (amp (.const _) (h.fit right_mem_uIcc).heal_cd).mono_budget poly.base_le
    exact ((AllJetAt.of_near (contDiffAt_id.prodMk (contDiffAt_const (c := r.B)))
      (.const r.base)).comp_left a) n
  let p := (compL ℝ Phase Beam ℝ).flip (inr ℝ ℝ Phase)
  refine ((k.app (j.deriv.map p)).weaken (fun _ => .inr trivial)).congr ?_
  filter_upwards [j.cd,e] with _ d e
  filter_upwards [d.eventually (by simp),e] with y d a
  refine (a.recover_one s right_mem_uIcc).symm.trans (congrArg (r.heal (r.down (y,r.B))) ?_)
  exact ((d.differentiableAt (by simp)).hasFDerivAt.comp (f := fun z => (y.1,z)) y.2
    ((hasFDerivAt_const _ _).prodMk (hasFDerivAt_id _))).fderiv

end Ready
end Rig

/-! ## Differentiate an endpoint oscillation in the launch variable -/

def pureBeat (ξ : V 4) (B : ℂ) : Phase × Phase :=
  (B.re • (0, -sp ξ), B.im • (0, -sp ξ))

def afterBeat (R : DualP →L[ℝ] Phase) (D : Phase →L[ℝ] ℂ) : Phase × Phase :=
  (R (Complex.imCLM.comp D), - R (Complex.reCLM.comp D))

private lemma spin_re [UIdx] (z d b : ℂ) (v : ℝ) :
    (z * (pitchK⁻¹ * d) + (pitchK⁻¹ * b) * (v • (pitchK * z))).re =
      z.re * (b.re * v + K⁻¹ * d.im) - z.im * (b.im * v + K⁻¹ * -d.re) := by
  rw [mul_smul_comm, ← mul_assoc (_ * b), mul_right_comm pitchK⁻¹, inv_mul_cancel₀ pitchK_ne]
  rw [pitchK, mul_inv, Complex.inv_I, ← Complex.ofReal_inv]
  simp
  ring

lemma derive_beat [UIdx] {φ : Phase → ℝ} {B : Phase → ℂ} {z : Phase}
    {R : DualP →L[ℝ] Phase} {ξ : V 4} {D : Phase →L[ℝ] ℂ}
    (hp : DifferentiableAt ℝ φ z) (hb : HasFDerivAt B D z)
    (hr : R (fderiv ℝ φ z) = (0, -sp ξ)) :
    R (fderiv ℝ (fun y => (fly (φ y) * (pitchK⁻¹ * B y)).re) z) =
      play (fly (φ z)) (pureBeat ξ (B z) + K⁻¹ • afterBeat R D) := by
  have h := Complex.reCLM.hasFDerivAt.comp z
    (((fly_deriv _).hasFDerivAt.comp _ hp.hasFDerivAt).mul (hb.const_mul pitchK⁻¹))
  have e : fderiv ℝ (fun y => (fly (φ y) * (pitchK⁻¹ * B y)).re) z =
      (fly (φ z)).re • ((B z).re • fderiv ℝ φ z + K⁻¹ • Complex.imCLM.comp D)
      - (fly (φ z)).im • ((B z).im • fderiv ℝ φ z + K⁻¹ • -(Complex.reCLM.comp D)) := by
    refine h.fderiv.trans ?_
    apply ContinuousLinearMap.ext
    intro v
    exact spin_re _ (D v) (B z) (fderiv ℝ φ z v)
  rw [e]
  simp only [map_sub, map_neg, map_add, map_smul, hr]
  rfl

lemma pure_cd {ξ : E → V 4} {B : E → ℂ} {x : E} {n : ℕ∞ω}
    (h : ContDiffAt ℝ n ξ x) (b : ContDiffAt ℝ n B x) :
    ContDiffAt ℝ n (fun y => pureBeat (ξ y) (B y)) x := by
  have d := (contDiffAt_const (c := (0 : V 3))).prodMk h.sp.neg
  exact ((Complex.reCLM.contDiff.comp_contDiffAt _ b).smul d).prodMk
    ((Complex.imCLM.contDiff.comp_contDiffAt _ b).smul d)

lemma after_cd {R : E → DualP →L[ℝ] Phase} {D : E → Phase →L[ℝ] ℂ} {x : E} {n : ℕ∞ω}
    (h : ContDiffAt ℝ n R x) (b : ContDiffAt ℝ n D x) :
    ContDiffAt ℝ n (fun y => afterBeat (R y) (D y)) x :=
  (h.clm_apply ((contDiffAt_const (c := Complex.imCLM)).clm_comp b)).prodMk
    (h.clm_apply ((contDiffAt_const (c := Complex.reCLM)).clm_comp b)).neg

def stem : (Scan →L[ℝ] ℂ) →L[ℝ] (Phase →L[ℝ] ℂ) :=
  (compL ℝ Phase Scan ℂ).flip ((inr ℝ ℝ Phase).prod 0)

namespace Rig

variable (r : Rig)

def coda (s : Bool) (i : Color) : Hy (Scan → Phase × Phase) :=
  fun x => afterBeat (r.heal (r.down x)) (stem (fderiv ℝ (r.tuneUp s i) x))

/-- Amplitude (real and imaginary parts) for a single ray variation.
This formula comes directly from differentiating the single action
representation and using `recover`:

* on the differentiated-phase term, `heal_note` gives a contribution
  purely to the momentum, yielding the first term here;
* the differentiated-amplitude term gives the second term, not needed
  for the lead.

`Ready.one_eq` gives the exact representation with this amplitude;
`Ready.beat_tip` derives the lead in terms of the field amplitude. -/
def beat (s : Bool) (i : Color) : Hy (Scan → Phase × Phase) :=
  fun x => pureBeat (r.key s (r.down x)) (r.tuneUp s i x) + K⁻¹ • r.coda s i x

lemma Run.one_eq [UIdx] {r : Rig} {i : Color} {y : Beam} (he : ∀ᶠ w in 𝓝 y, r.Run i w)
    (h : r.Ready) {t : ℝ} (ht : t ∈ r.span) (s : Bool)
    (hu : DifferentiableAt ℝ (r.tuneUp s i) (y,t)) :
    r.one i s t y = Act.play (fly (r.tune s (y,t))) (r.beat s i (y,t)) := by
  let f (z : Phase) : Scan := ((y.1,z),t)
  let φ z := r.tune s (f z)
  let B z := r.tuneUp s i (f z)
  have m : (fun z => r.cost s i (f z)) =ᶠ[𝓝 y.2] fun z =>
      (fly (φ z) * (pitchK⁻¹ * B z)).re := by
    have c : Tendsto (fun z => (y.1,z)) (𝓝 y.2) (𝓝 y) := continuousAt_const.prodMk continuousAt_id
    filter_upwards [c.eventually he] with z hz
    exact ((hz.action_eq h s).1 t ht).trans (congrArg Complex.re Endpoint.raw_answer)
  have j := he.self_of_nhds
  have e := j.snap ht
  have d : DifferentiableAt ℝ φ y.2 :=
    (((e.smooth s).comp _ e.fit.view_cd).differentiableAt (by simp)).comp
      (f := fun z => (((r.down (y,t)).1.1,z),t)) y.2
      (((differentiableAt_const _).prodMk differentiableAt_id).prodMk (differentiableAt_const _))
  rw [← j.recover_one s (h.sub ht), m.fderiv_eq]
  exact derive_beat d (hu.hasFDerivAt.comp (f := f) y.2
    (((hasFDerivAt_const _ _).prodMk (hasFDerivAt_id _)).prodMk (hasFDerivAt_const _ _)))
    (e.fit.heal_note _ (e.smooth s))

namespace Ready

variable {r} (h : r.Ready) (ha : r.Audible) (s : Bool) (i : Color)
include h ha

lemma one_eq {t : ℝ} (ht : t ∈ r.span) {x : Hy Scan} (hx : Near (𝓝 (r.shell t)) x)
    (ht' : Ev (x.2 ∈ r.span)) :
    Ev (r.one i s x.2 x.1 = Act.play (fly (r.tune s x)) (r.beat s i x)) := by
  filter_upwards [h.run i hx.fst, ht', (h.up_bound s i ha ht hx 1).cd]
  exact fun _ e ht d => Run.one_eq e h ht s (d.differentiableAt (by simp))

lemma coda_bound : Endpoint.Tempered r.base r.c r.d (r.coda s i) := by
  intro t ht x hx
  exact compose (f := fun z D => afterBeat (r.heal z) D)
    hx ((h.up_bound s i ha ht hx).fderiv.map stem) fun D =>
      after_cd ((h.fit (h.sub ht)).heal_cd.comp (f := Prod.fst) (r.shell t,D) contDiffAt_fst) contDiffAt_snd

lemma beat_bound : Endpoint.Tempered r.base r.c r.d (r.beat s i) := by
  intro t ht x hx
  have j := compose (f := fun z B => pureBeat (r.key s z) B) hx (h.up_bound s i ha ht hx)
    (fun B => pure_cd ((h.key_cd ht s).comp (f := Prod.fst) (r.shell t,B) contDiffAt_fst) contDiffAt_snd)
  have b := (h.coda_bound ha s i ht hx).const_smul inv_cost
  simp only [one_mul] at b
  exact j.add b

end Ready
end Rig

def recoil (s : State) (ξ : V 4) (b : TPair) : Phase × Phase :=
  ((0, (corrected s ξ b.1).2), (0, (corrected s ξ b.2).2))

lemma pure_eq (s : State) (ξ : V 4) (b : TPair) :
    pureBeat ξ ((freq s ξ)⁻¹ • sound s b) = recoil s ξ b := by
  rw [pureBeat, Complex.smul_re, Complex.smul_im]
  simp [sound, solo, recoil, corrected, Interaction.ratio, fieldD, div_eq_inv_mul]

lemma corrected_neg (s : State) (ξ : V 4) (g : Ten ℝ) :
    corrected s (-ξ) g = corrected s ξ g := by
  have q : sp (-ξ) = -sp ξ := rfl
  simp [corrected, Interaction.ratio, freq_neg, q, div_neg]

namespace Rig.Ready

variable {r : Rig} (h : r.Ready) (ha : r.Audible)
include h ha

lemma beat_tip {s : Bool} {i : Color} {t : ℝ} (ht : t ∈ r.span)
    {b : Scan → TPair} (hb : Tip (r.shell t) (r.painting s i) b) :
    Tip (r.shell t) (r.beat s i)
      (fun x => recoil (r.state (r.iceScan x)) (r.key s (r.iceScan x)) (b x)) := by
  have v := tipped ((h.rate_cd ht s).inv (ha s _ ht))
  have f := h.fit (h.sub ht)
  have m := ((tipped f.state_cd).prodMk hb).post (g := Function.uncurry sound)
    (sound_cd contDiffAt_fst contDiffAt_snd (by simpa using f.test))
  have j : Tip (r.shell t) (r.tuneUp s i)
      (fun x => (r.rate s (r.iceScan x))⁻¹ • sound (r.state (r.iceScan x)) (b x)) := by
    have e := (h.open_single ha s).error (h.music_valid s i) ht (.const _) 1
    exact (v.smul m).of_sub ((h.up_bound s i ha ht (.const _) 1).cd.mono fun d =>
      d.differentiableAt (by simp))
      ((Budget.bound_base.mp e.bound).trans_strict ((abs_same _).2.trans_strict k_large.tiny))
  have p := ((tipped (h.key_cd ht s)).prodMk j).post (g := Function.uncurry pureBeat)
    (pure_cd contDiffAt_fst contDiffAt_snd)
  have q := Tip.tiny_smul k_large (h.coda_bound ha s i ht (.const _))
  refine (p.add q).change (.of_forall fun x => ?_)
  beta_reduce
  rw [add_zero]
  exact pure_eq ..

end Rig.Ready

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Generic.Kick.Act
