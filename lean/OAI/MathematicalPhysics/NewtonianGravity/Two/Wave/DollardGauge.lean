module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.Wave.Dollard
import OAI.MathematicalPhysics.NewtonianGravity.Est
import OAI.MathematicalPhysics.NewtonianGravity.AutoDiffSpecial
import OAI.MathematicalPhysics.NewtonianGravity.Symp.Basic
import OAI.MathematicalPhysics.NewtonianGravity.NC.At
import OAI.MathematicalPhysics.NewtonianGravity.NC.Elementary
import OAI.MathematicalPhysics.NewtonianGravity.Two.Peel.PeelBasic

@[expose] public section

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Wave
open Osc ReturnMap
open Set Filter Triple Geographic Symp NC
open scoped Topology Real FastNormed FastBox FastCoord FastExterior

set_option maxSynthPendingDepth 3

-- Treat several substantial formulas through their API; avoid unfolding
-- them when comparing by definitional equality during elaboration.
attribute [local irreducible] Osc.rays Kepler.osc Kepler.Point.dilate RegSys.join
attribute [local irreducible] Radial.solve Core.K rootNear

/-! ## Unscaled radial relation -/

/-- Radial Dollard coordinate. Use r > ℓ > 0. -/
def Q (ℓ r : ℝ) := r - ℓ * Real.log (r / ℓ)

lemma Q_mono {ℓ : ℝ} (hl : 0 < ℓ) : StrictMonoOn (Q ℓ) (Ioi ℓ) := by
  have hd {r} (hr : ℓ < r) : HasDerivAt (Q ℓ) (1 - ℓ / r) r := by
    have h := hasDerivAt_id' r
    refine (h.sub (((h.div_const ℓ).log (div_pos (hl.trans hr) hl).ne').const_mul ℓ)).congr_deriv ?_
    est [hl, hr]
  refine strictMonoOn_of_deriv_pos (convex_Ioi _)
    (fun r hr => (hd hr).continuousAt.continuousWithinAt) ?_
  intro r hr
  have hp : ℓ < r := interior_subset hr
  rw [(hd hp).deriv]
  est [hl, hp]

/-! ### Dollard two-form calculation -/

section

variable {E : Type} [FastBox E] {x : E}

-- (df ∧ dg)(u,v)
private def wedge (x u v : E) (f g : E → ℝ) :=
  fderiv ℝ f x u * fderiv ℝ g x v - fderiv ℝ f x v * fderiv ℝ g x u

private lemma radial_pull {r p w q : E → ℝ} {κ : ℝ}
    (hr : DifferentiableAt ℝ r x) (hw : DifferentiableAt ℝ w x)
    (hκ : 0 < κ) (hr0 : 0 < r x) (hw0 : 0 < w x)
    (hp : p =ᶠ[𝓝 x] fun y => w y + (r y)⁻¹ * (κ / w y))
    (hq : (fun y => Q (κ / (w y) ^ 2) (r y)) =ᶠ[𝓝 x] q)
    (u v : E) :
    wedge x u v r p = wedge x u v q w := by
  unfold wedge
  rw [hp.fderiv_eq, ← hq.fderiv_eq]
  unfold Q
  fd [hr, hw]
  · field_simp; ring
  all_goals est [hr0, hw0, hκ]

-- Here τ is the delay, α = θ + β.
private lemma dollard_pull {r p w τ j b α : E → ℝ} {e Ω : ℝ → ℝ} {κ : ℝ}
    (hr : DifferentiableAt ℝ r x) (hw : DifferentiableAt ℝ w x)
    (hτ : DifferentiableAt ℝ τ x) (hj : DifferentiableAt ℝ j x)
    (he : HasDerivAt e (Ω (j x)) (j x)) (hΩ : DifferentiableAt ℝ Ω (j x))
    (hκ : 0 < κ) (hr0 : 0 < r x) (hw0 : 0 < w x)
    (hp : p =ᶠ[𝓝 x] fun y => w y + (r y)⁻¹ * (κ / w y))
    (hq : (fun y => Q (κ / (w y) ^ 2) (r y)) =ᶠ[𝓝 x] fun y => w y * τ y)
    (hb : b =ᶠ[𝓝 x] fun y => -(w y) ^ 2 / 2 - e (j y))
    (hα : α =ᶠ[𝓝 x] fun y => Ω (j y) * τ y)
    (u v : E) :
    wedge x u v r p + wedge x u v τ b = wedge x u v j α := by
  rw [radial_pull hr hw hκ hr0 hw0 hp hq]
  unfold wedge
  rw [hb.fderiv_eq, hα.fderiv_eq]
  fd [hw, hτ, hj, he, hΩ.hasDerivAt]
  norm_num only [smul_eq_mul]
  est

end

/-! ## Cycle specialization and lift -/

def phase (n : ℕ) (u : ℝ) := u + n * period

def visit (n : ℕ) (u : ℝ) (x : State) : Chart := packet (small n) u x

def delay (s : Split) (n : ℕ) (u : ℝ) (x : State) :=
  (phase n u + x.β) / x.freq s

/-- Oscillator radius (at apocenters also actual outer radius). -/
def radius (s : Split) (n : ℕ) (u : ℝ) (x : State) :=
  (n : ℝ) * (visit n u x).R s

/-- Lift, analytically giving the decode on each cycle. -/
def lift (s : Split) (n : ℕ) (u : ℝ) (x : State) : Raw :=
  let a := visit n u x
  ((radius s n u x, a.p s),
    ((phase n u, a.L s), x.z), (x.T + delay s n u x, x.b))

/-- Regular locus on the cycle. -/
structure Here (s : Split) (n : ℕ) (u : ℝ) (x : State) : Prop where
  pos : 0 < n
  good : (visit n u x).Good s

lemma trig_phase (n : ℕ) (u : ℝ) : trig (phase n u) = trig u :=
  Prod.ext (Real.cos_add_nat_mul_two_pi ..) (Real.sin_add_nat_mul_two_pi ..)

lemma phase_succ (n : ℕ) : phase (n + 1) 0 = phase n period := by
  rw [phase, phase, zero_add, Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm]

lemma cos_lift (s) (n) (x) : Real.cos (lift s n 0 x).θ = 1 :=
  (Real.cos_add_nat_mul_two_pi ..).trans Real.cos_zero

lemma inv_radius (s) (n) (u) (x) :
    (radius s n u x)⁻¹ = (visit n u x).σ s := by
  rw [radius, mul_inv, Chart.σ, div_eq_mul_inv]
  rfl

lemma lift_core (s) (n) (u) (x) :
    (lift s n u x).toCore x.m = (visit n u x).point s :=
  Prod.ext (inv_radius ..) (Prod.ext rfl (trig_phase ..))

lemma lift_map (s) (n) (u) (x : State) {R : V 3 →L[ℝ] V 3} {f : Z → Z}
    (h : Acts R f x.z) :
    lift s n u (x.mapZ f) = (lift s n u x).mapZ f :=
  congrArg (fun l => ((radius s n u x, (visit n u x).p s),
    ((phase n u, l), f x.z), (x.T + delay s n u x, x.b)))
    ((visit n u x).L_map s h)

variable {s : Split} {n : ℕ} {u : ℝ} {x : State}

lemma nc_phase : NCAt (phase n) u := by
  unfold phase
  have hp := nc_period
  nc [hp]

lemma nc_visit : NCAt (Function.uncurry (visit n)) (u, x) := by
  have hp : NCConst (small n) := by unfold small; nc
  have h := NCAt.id (x := (u, x))
  exact ((NCAt.const hp).oscPair (h.oscFst.oscPair h.oscSnd.oscFst)).oscPair h.oscSnd.oscSnd

lemma momentum (s) (n) (u) (x) :
    (visit n u x).p s = x.w s + (radius s n u x)⁻¹ * (x.κ s / x.w s) := by
  rw [inv_radius]; rfl

lemma temp_eq (s) (n) (u) (x) (l) :
    Chart.temp s (l, visit n u x) =
      ((radius s n u x)⁻¹, (x.m, (visit n u x).p s, l, x.z, x.b), trig (phase n u)) := by
  rw [inv_radius, trig_phase]
  rfl

namespace Here
variable (hx : Here s n u x)
include hx

lemma valid : x.Valid s := hx.good.valid

lemma n_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr hx.pos

lemma eventually : ∀ᶠ p in 𝓝 (u, x), Here s n p.1 p.2 :=
  (nc_visit.continuousAt.eventually hx.good.eventually).mono fun _ => Here.mk hx.pos

lemma nc_delay : NCAt (Function.uncurry (delay s n)) (u, x) :=
  ((NCAt.id.oscFst.oscPost nc_phase).add (NCAt.id.oscSnd.oscPost State.nc_β)).div
    (NCAt.id.oscSnd.oscPost hx.valid.nc_freq) hx.valid.freq.ne'

lemma nc_radius : NCAt (Function.uncurry (radius s n)) (u, x) :=
  (NCAt.const (by nc)).mul (nc_visit.oscPost hx.good.nc_R)

lemma nc_lift : NCAt (Function.uncurry (lift s n)) (u, x) := by
  have h := NCAt.id (x := (u, x))
  have hu := (h.oscFst.oscPost (nc_phase (n := n))).oscPair (nc_visit.oscPost hx.good.nc_L)
  have ht := (h.oscSnd.oscPost State.nc_T).add hx.nc_delay
  exact (hx.nc_radius.oscPair (nc_visit.oscPost hx.good.nc_p)).oscPair
    ((hu.oscPair (h.oscSnd.oscPost State.nc_z)).oscPair
      (ht.oscPair (h.oscSnd.oscPost State.nc_b)))

lemma radius_pos : 0 < radius s n u x := mul_pos hx.n_pos hx.good.pos

lemma large : x.ℓ s < radius s n u x := by
  have h : (n : ℝ)⁻¹ * x.ℓ s < (visit n u x).R s := hx.good.large
  rw [radius]
  est [hx.n_pos, h]

lemma shell : Raw.Shell s x.m (-x.b) (lift s n u x) where
  good := ⟨hx.radius_pos, by rw [lift_core]; exact hx.good.nice⟩
  constraint := by rw [Raw.K, lift_core]; exact hx.good.K
  energy := rfl

lemma delay_phase :
    phase n u + x.β = x.freq s * delay s n u x := by
  rw [delay]
  est [hx.valid.freq]

/-- Recover the unscaled Dollard relation. -/
lemma relation :
    Q (x.ℓ s) (radius s n u x) = x.w s * delay s n u x := by
  let R := (visit n u x).R s
  have he : R - (period + (n : ℝ)⁻¹ * (u + x.β)) * (x.w s / x.freq s)
      - x.ℓ s * (Real.log n / n + (n : ℝ)⁻¹ * Real.log (R / x.ℓ s)) = 0 :=
    hx.good.radial.eqn.self_of_nhds
  rw [Q, radius, mul_div_assoc, Real.log_mul hx.n_pos.ne' (div_pos hx.good.pos hx.valid.ℓ).ne',
    delay, phase]
  dsimp [R] at he
  est [he, hx.n_pos]

/-- Overlap: no ambiguity in using two cycles. -/
lemma compatible {m v} (hx' : Here s m v x)
    (he : phase n u = phase m v) :
    lift s n u x = lift s m v x := by
  have hd : delay s n u x = delay s m v x := by rw [delay, delay, he]
  have hr : radius s n u x = radius s m v x :=
    (Q_mono hx.valid.ℓ).injOn hx.large hx'.large (by rw [hx.relation, hx'.relation, hd])
  have hp : (visit n u x).p s = (visit m v x).p s := by rw [momentum, momentum, hr]
  have hc : (fun l => Chart.constraint s (l, visit n u x)) =
      (fun l => Chart.constraint s (l, visit m v x)) := by
    funext l
    rw [Chart.constraint, Chart.constraint, temp_eq, temp_eq, he, hr, hp]
  have hl : (visit n u x).L s = (visit m v x).L s :=
    congrArg (fun f => rootNear f x.j) hc
  simp only [lift, he, hr, hp, hl, hd]

end Here

/-! ### Gauge criterion applied to the lift -/

namespace Frame

-- Work on the domain of the gauge.
abbrev U := ℝ × Y
private abbrev j (q : U) := q.2.1.1.1
private abbrev β (q : U) := q.2.1.1.2
private abbrev z (q : U) := q.2.1.2
private abbrev T (q : U) := q.2.2.1
private abbrev b (q : U) := q.2.2.2

private def frame (r p L τ : U → ℝ) (c : ℝ) (q : U) : Raw :=
  ((r q, p q), ((q.1 + c, L q), z q), (T q + τ q, b q))

private lemma gauge_test {q : U} {r p L τ : U → ℝ}
    (hr : DifferentiableAt ℝ r q) (hp : DifferentiableAt ℝ p q)
    (hL : DifferentiableAt ℝ L q) (hτ : DifferentiableAt ℝ τ q)
    (c : ℝ) (v : Y) (K : Raw → ℝ)
    (hc : ∀ᶠ y in 𝓝 q, K (frame r p L τ c y) = 0)
    (ha : HasFDerivAt (fun y => j (q.1, y) - L (q.1, y))
      (Peel.extForm Osc.form v) q.2)
    (hw : ∀ u w, wedge q u w r p + wedge q u w τ b =
      wedge q u w j (fun y => y.1 + c + β y)) :
    Gauge (Peel.extForm Osc.form) Raw.form K Raw.θ (frame r p L τ c) q v := by
  have he (u) : fderiv ℝ (frame r p L τ c) q u =
      ((fderiv ℝ r q u, fderiv ℝ p q u), ((u.1, fderiv ℝ L q u), z u),
        (T u + fderiv ℝ τ q u, b u)) := by
    unfold frame z T b
    fd [hr, hp, hL, hτ]
  refine ⟨?_, hc, fun u => by rw [he], fun u w => ?_⟩
  · unfold frame z T b
    cd [hr, hp, hL, hτ]
  have hew : Peel.extForm Osc.form v w = j (0, w) - fderiv ℝ L q (0, w) := by
    rw [← ha.fderiv]
    unfold j
    fd [hL]
  rw [he, he, hew]
  have h := hw u (0, w)
  unfold wedge j β b at h
  fd [hr, hp, hτ] at h
  simp only [Raw.form, Peel.extForm, Peel.stateForm, prodForm_apply, canon_real_apply,
    j, T, b, z]
  est [h]

end Frame

namespace Here

private lemma slice_diff :
    DifferentiableAt ℝ (fun a => (a.1, x.m, a.2)) (u, x.2) := by cd

@[elab_without_expected_type]
private lemma disc {f : ℝ × State → ℝ} (h : NCAt f (u, x)) :
    DifferentiableAt ℝ (fun a => f (a.1, x.m, a.2)) (u, x.2) :=
  h.oscDiff.comp (f := fun a => (a.1, x.m, a.2)) (u, x.2) slice_diff

private lemma e_b (hx : Here s n u x) :
    x.b = -(x.w s) ^ 2 / 2 - (pole s).e x.m x.j := by
  rw [hx.valid.w_sq, State.e]
  est

/-- Pullback from raw variables, with time cross terms from our Hamiltonian. -/
lemma gauge (hx : Here s n u x) :
    Gauge (cycle s).form Raw.form (Raw.K s x.m) Raw.θ
      (fun a => lift s n a.1 (x.m, a.2)) (u, x.2)
      ((cycle s).scaledField (visit n u x)) := by
  let hh := NCAt.id (x := (u, x))
  have hr := disc hx.nc_radius
  have hτ := disc hx.nc_delay
  have ha := nc_visit (n := n) (u := u) (x := x)
  have he : ∀ᶠ a in 𝓝 (u, x.2), Here s n a.1 (x.m, a.2) :=
    slice_diff.continuousAt.eventually hx.eventually
  refine Frame.gauge_test hr (disc (ha.oscPost hx.good.nc_p))
    (disc (ha.oscPost hx.good.nc_L)) hτ (n * period) _ _
    (he.mono fun _ h => h.shell.constraint) ?_ ?_
  · refine hx.good.cycle_good.hasFDerivAt.congr_of_eventuallyEq ?_
    have hi : Tendsto (fun y => (u, y)) (𝓝 x.2) (𝓝 (u, x.2)) :=
      tendsto_const_nhds.prodMk_nhds tendsto_id
    exact (hi.eventually he).mono fun _ h => h.good.action.symm
  · have hj := disc (hh.oscSnd.oscPost State.nc_j)
    have hΩ : DifferentiableAt ℝ ((pole s).freq x.m) x.j := by
      unfold Peel.Pole.freq
      exact (differentiableAt_const _).div (differentiableAt_id.pow 3)
        (pow_ne_zero _ hx.valid.j.ne')
    exact dollard_pull hr (disc (hh.oscSnd.oscPost hx.valid.nc_w)) hτ hj
      ((pole s).hasDerivAt_e hx.valid.j.ne') hΩ hx.valid.κ hx.radius_pos hx.valid.speed
      (.of_forall fun _ => momentum ..) (he.mono fun _ h => h.relation)
      (he.mono fun _ h => h.e_b) (he.mono fun _ h => h.delay_phase)

end Here

/-! ## Phase derivative of radius

This calculation detects the bounded phase label at arbitrarily late
cuts. We differentiate `radius` through the limiting-data solver. Simply
using derivative convergence to identity would be too weak due to the
factor n, but in the phase direction we have the better rate `fast`.

For the calculation we expose the contribution δ β to the scaled
radial target, allowing addition of an independent variable t there.
At local phase zero the radius thus has the form

    r = n R(δ,η,δt,x−t·e)

for x the cycle state, e the unit β vector and t arbitrary.
So along a curve, taking t zero at the point and moving with derivative
one, we get

    r' = dR(0,0,1,n(x'−e)).

As the last tangent component tends to zero we are left with the simple
edge derivative in the extra variable. -/

lemma State.setβ_deriv (x : State) :
    HasDerivAt (fun b => x.setβ b) (0, unitβ) x.β :=
  HasDerivAt.oscPair (hasDerivAt_const ..)
    (HasDerivAt.oscPair (HasDerivAt.oscPair (HasDerivAt.oscPair (hasDerivAt_const ..) (hasDerivAt_id' _))
      (hasDerivAt_const ..)) (hasDerivAt_const ..))

namespace Transverse

private def wide (s : Split) (p : Small × ℝ × State) :=
  let x := p.2.2
  Radial.solve (p.1, x.ℓ s,
    (period + (p.1.1 * x.β + p.2.1)) * (x.w s / x.freq s))

private lemma nc_wide (hx : x.Valid s) : NCAt (wide s) (0, 0, x) := by
  have h := NCAt.id (x := ((0 : Small), (0 : ℝ), x))
  have g := h.oscSnd.oscSnd
  have hk := g.oscPost (hx.nc_w.div hx.nc_freq hx.freq.ne')
  have ht := (NCAt.const nc_period).add
    ((h.oscFst.oscFst.mul (g.oscPost State.nc_β)).add h.oscSnd.oscFst)
  refine (h.oscFst.oscPair ((g.oscPost hx.nc_ℓ).oscPair (ht.mul hk))).oscPost ?_
  dsimp only [Prod.fst_zero]
  rw [zero_mul, add_zero, add_zero]
  exact (Radial.solves hx.ℓ hx.target_pos).nc

private lemma wide_lead (hx : x.Valid s) :
    fderiv ℝ (wide s) (0, 0, x) (0, 1, 0) = x.w s / x.freq s := by
  have h := deriv_post
    (HasDerivAt.oscPair (hasDerivAt_const _ _) (HasDerivAt.oscPair (hasDerivAt_id' _)
      (hasDerivAt_const _ _)))
    (nc_wide hx).oscDiff rfl
  refine h.unique ?_
  have hd := ((hasDerivAt_id' 0).const_add period).mul_const (x.w s / x.freq s)
  rw [one_mul] at hd
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [lt_mem_nhds (neg_lt_zero.mpr period_pos)] with t ht
  change Radial.solve (0, x.ℓ s, (period + (0 * x.β + t)) * _) = _
  rw [zero_mul, zero_add]
  have hp : 0 < period + t := by est [ht]
  exact (Radial.solves hx.ℓ (mul_pos hp (div_pos hx.speed hx.freq))).center

private lemma wide_shift (s : Split) (n : ℕ) (x : State) (t : ℝ) :
    n * wide s (small n, (n : ℝ)⁻¹ * t, x + (-t) • (0, unitβ)) = radius s n 0 x := by
  have he : x + (-t) • (0, unitβ) = x.setβ (x.β + -t) :=
    Prod.ext ((congrArg _ (smul_zero _)).trans (add_zero _))
      (without_expected_type congrArg Prod.snd (add_unitβ x (-t)))
  rw [he]
  change _ * Radial.solve (_, _, (period + ((n : ℝ)⁻¹ * (x.β + -t) + _)) * _) =
    _ * Radial.solve (_, _, (period + _ * (0 + x.β)) * _)
  rw [zero_add, mul_add, mul_neg, neg_add_cancel_right]
  rfl

private lemma wide_curve (hn : 0 < n)
    {f : ℝ → State} {c : ℝ} {d : State} (hf : HasDerivAt f d c)
    (hp : DifferentiableAt ℝ (wide s) (small n, 0, f c)) :
    HasDerivAt (fun t => radius s n 0 (f t))
      (fderiv ℝ (wide s) (small n, 0, f c) (0, 1, (n : ℝ) • (d - (0, unitβ)))) c := by
  have ht := (hasDerivAt_id' c).sub_const c
  have hg := hf.add (ht.neg.smul_const (0, unitβ))
  rw [neg_one_smul, ← sub_eq_add_neg] at hg
  have h := deriv_post (HasDerivAt.oscPair (hasDerivAt_const _ (small n))
    (HasDerivAt.oscPair (ht.const_mul (n : ℝ)⁻¹) hg)) hp (by
      dsimp only [Pi.add_apply, Pi.neg_apply]
      rw [sub_self, neg_zero, zero_smul, mul_zero, add_zero])
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  refine (((h.const_mul (n : ℝ)).congr_deriv ?_).congr_of_eventuallyEq
    (.of_forall fun t => (wide_shift s n (f t) (t - c)).symm))
  rw [mul_one, ← smul_eq_mul, ← map_smul]
  refine congrArg _ (Prod.ext (smul_zero _) (Prod.ext ?_ rfl))
  exact mul_inv_cancel₀ hn'.ne'

end Transverse

open Transverse in
/-- Phase variation detects the label via outer radius at apocenter cuts. -/
lemma State.Valid.phase_derivative (hx : x.Valid s) (S : Solver s) :
    Tendsto (fun p : ℕ × State =>
      deriv (fun b => radius s p.1 0 (S.B p.1 (p.2.setβ b))) p.2.β)
      (late x) (𝓝 (x.w s / x.freq s)) := by
  have h := hx.laws S
  have ht : Tendsto (fun p => (small p.1, (0 : ℝ), S.B p.1 p.2)) (late x) (𝓝 (0, 0, x)) :=
    (tendsto_small.comp (late_top x)).prodMk_nhds
      (tendsto_const_nhds.prodMk_nhds h.limit_B)
  have hf := S.fast hx.base.nc_coeff (0, unitβ) hx.invisible
  have hp := nc_wide hx
  have hc := hp.analyticAt.fderiv.continuousAt.tendsto.comp ht
  have hl := tendsto_clm hc
    ((tendsto_const_nhds (x := (0 : Small))).prodMk_nhds
      ((tendsto_const_nhds (x := (1 : ℝ))).prodMk_nhds hf))
  rw [wide_lead hx] at hl
  refine hl.congr' ?_
  filter_upwards [h.laws, ht.eventually hp.eventually,
    (late_top x).eventually (eventually_gt_atTop 0)] with p hb hp hn
  have hd := deriv_post (p.2.setβ_deriv) hb.nc_B.oscDiff rfl
  exact (wide_curve hn hd hp.oscDiff).deriv.symm

/-! ## Lifted chains

For a limiting state x and late cycle n, the return-map solution gives us
the start state of the cycle. We can run that cycle, lift it and get a raw
path; it has the fixed mass and energy, and joins with the next one.
`Solver.Valid` is sufficient for all this; late validity is
`State.Valid.live`. For an entire tail we have `State.Valid.chain`. -/

namespace Solver

variable (S : Solver s)

/-- Start state. Carry mass explicitly (also preserved by B in our domain). -/
def start (n : ℕ) (x : State) : State := (x.m, (S.B n x).2)

/-- Start point, lifted. -/
def mark (n : ℕ) (x : State) : Raw := lift s n 0 (S.start n x)

def data (n : ℕ) (x : State) := (small n, S.start n x)

def move (n : ℕ) (x : State) (u : ℝ) : State :=
  (x.m, (cycle s).path (S.data n x) u)

/-- Raw arc for cycle n. -/
def arc (n : ℕ) (x : State) (u : ℝ) : Raw :=
  lift s n u (S.move n x u)

structure Valid (n : ℕ) (x : State) : Prop where
  energy : (S.start n x).b = x.b
  time : (cycle s).Time (S.data n x) period
  live (u : ℝ) : u ∈ band → Here s n u (S.move n x u)
  next : S.move n x period = S.start (n + 1) x

lemma move_zero : S.move n x 0 = S.start n x :=
  Prod.ext rfl ((cycle s).path_zero _)

lemma arc_zero : S.arc n x 0 = S.mark n x :=
  congrArg _ S.move_zero

lemma cos_mark : Real.cos (S.mark n x).θ = 1 :=
  cos_lift ..

namespace Valid
variable {S} (h : S.Valid n x)
include h

lemma here : Here s n 0 (S.start n x) :=
  S.move_zero ▸ h.live 0 band_zero

lemma shell : Raw.Shell s x.m (-x.b) (S.mark n x) :=
  h.energy ▸ h.here.shell

lemma join (h' : S.Valid (n + 1) x) : S.arc n x period = S.arc (n + 1) x 0 := by
  have he := h.live _ band_end
  rw [h.next] at he
  rw [arc_zero, arc, h.next]
  exact he.compatible h'.here (phase_succ n).symm

lemma path : Raw.Path s x.m (-x.b) 1 band (S.arc n x) := by
  refine ⟨ordConnected_Icc, fun u hu => ?_, fun u hu => ?_⟩
  · have he : (S.move n x u).b = x.b := (h.time.band hu).energy.trans h.energy
    exact he ▸ (h.live _ hu).shell
  · have hg := h.live u hu
    have hr := hg.shell.good.θ_pos
    have hd := deriv_post (HasDerivAt.oscPair (hasDerivAt_id' u) (h.time.band hu).deriv)
      hg.gauge.diff rfl
    have hl := hg.gauge.raw_lift hg.shell.good hr.ne'
    exact ⟨_, mul_pos zero_lt_one (inv_pos.mpr hr), hd.congr_deriv hl⟩

end Valid

lemma clock_mark :
    (S.mark n x).clock s x.m = (S.start n x).T + delay s n 0 (S.start n x) := by
  have hd : ((S.mark n x).toCore x.m).d = 0 := Raw.Good.sin_eq_zero S.cos_mark
  rw [Raw.clock, Core.tau, hd, mul_zero, zero_div, add_zero]
  rfl

end Solver

namespace State.Valid
variable (hx : x.Valid s) (S : Solver s)
include hx

lemma late_start_eq : ∀ᶠ p in late x, S.start p.1 p.2 = S.B p.1 p.2 :=
  (hx.B_m S).mono fun _ h => Prod.ext h.symm rfl

lemma limit_start : Tendsto (fun p => S.start p.1 p.2) (late x) (𝓝 x) :=
  (hx.laws S).limit_B.congr' (.mono (hx.late_start_eq S) fun _ h => h.symm)

lemma limit_data : Tendsto (fun p => S.data p.1 p.2) (late x) (𝓝 (0, x)) :=
  (tendsto_small.comp (late_top x)).prodMk_nhds (hx.limit_start S)

private lemma band_late {P : Chart → Prop}
    (hp : ∀ u ∈ band, ∀ᶠ a in 𝓝 (edge u x), P a) :
    ∀ᶠ p in late x, ∀ u ∈ band, P (visit p.1 u (S.move p.1 p.2 u)) := by
  have h : ∀ᶠ d in 𝓝 (0, x), ∀ u ∈ band, P ((cycle s).atPath d u) :=
    band_compact.eventually_forall_of_forall_eventually fun u hu =>
      (hx.base.limit_atPath hu).eventually (hp u hu)
  exact (hx.limit_data S).eventually h

lemma live : ∀ᶠ p in late x, S.Valid p.1 p.2 := by
  have hv := hx.band_late S (fun u _ => (hx.good u).eventually)
  filter_upwards [hx.B_b S, (hx.limit_data S).eventually hx.base.eventually_time,
    hv, (late_top x).eventually (eventually_gt_atTop 0),
    hx.late_start_eq S, (late_succ x).eventually (hx.late_start_eq S), (hx.laws S).laws]
    with p hb ht hy hn h₀ h₁ hl
  refine ⟨hb, ht, fun u hu => ⟨hn, hy u hu⟩, ?_⟩
  have he : step (cycle s).coeff p.1 (S.start p.1 p.2) = S.start (p.1 + 1) p.2 :=
    (congrArg _ h₀).trans (hl.conjugate.trans h₁.symm)
  rw [Cycle.step_eq] at he
  exact he

lemma limit_clock :
    Tendsto (fun p => (S.mark p.1 p.2).clock s p.2.m) (late x) atTop := by
  have ht := hx.limit_start S
  have h : Tendsto (fun p => phase p.1 0) (late x) atTop :=
    tendsto_const_nhds.add_atTop
      ((tendsto_natCast_atTop_atTop.comp (late_top x)).atTop_mul_pos
        period_pos tendsto_const_nhds)
  simp only [S.clock_mark, delay, div_eq_mul_inv]
  exact (nc_T.continuousAt.tendsto.comp ht).add_atTop
    ((h.atTop_add (nc_β.continuousAt.tendsto.comp ht)).atTop_mul_pos (inv_pos.mpr hx.freq)
      ((hx.nc_freq.continuousAt.tendsto.comp ht).inv₀ hx.freq.ne'))

variable (N : ℕ)

omit hx in
private lemma shift_late : Tendsto (fun i => (N + i, x)) atTop (late x) :=
  (late_fixed x).comp (tendsto_atTop_mono (fun _ => Nat.le_add_left _ N) tendsto_id)

private lemma limit_arc :
    Tendsto (fun p => ((S.arc (N + p.1) x p.2).r⁻¹, (S.arc (N + p.1) x p.2).shape x.m))
      (atTop ×ˢ 𝓟 band) (𝓝 (0, x.shape s)) := by
  let f : Core → ℝ × Shape := fun a => (a.1, a.2.1)
  have hf : Continuous f := continuous_fst.prodMk continuous_snd.fst
  have ht (u) : Tendsto (fun a => f (a.point s)) (𝓝 (edge u x)) (𝓝 (0, x.shape s)) := by
    have h := (hf.tendsto _).comp (hx.good u).nc_point.continuousAt
    rw [hx.point_edge] at h
    exact h
  intro W hW
  have h := hx.band_late S (P := fun a => f (a.point s) ∈ W) (fun u _ => ht u hW)
  refine eventually_prod_principal_iff.mpr ?_
  refine ((shift_late N).eventually h).mono fun i hi u hu => ?_
  change f ((lift s (N + i) u (S.move (N + i) x u)).toCore (S.move (N + i) x u).m) ∈ W
  rw [lift_core]
  exact hi u hu

/-- The lifted paths from cycle N on give an actual escaping tail. -/
lemma chain (hl : ∀ n, S.Valid (N + n) x) :
    Raw.Chain s (x.shape s) period (fun n => S.arc (N + n) x) where
  edge := hx.limit
  nonneg := hx.speed.le
  pos := period_pos
  path n := (hl n).path
  next n := (hl n).join (hl (n + 1))
  apse n := by rw [Solver.arc_zero]; exact S.cos_mark
  shape := (hx.limit_arc S N).snd_nhds
  sigma := (hx.limit_arc S N).fst_nhds
  late := by
    simp only [S.arc_zero]
    exact without_expected_type (hx.limit_clock S).comp (shift_late N)

end State.Valid
end OAI.MathematicalPhysics.NewtonianGravity.Two.Wave
