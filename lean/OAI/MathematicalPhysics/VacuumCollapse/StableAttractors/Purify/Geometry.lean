module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Purify.Lens.Freeze
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.TransportPoint
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcChord
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEstCLM
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEstPi
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEstSym
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEvRW
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcMoves
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.CalcSymShort
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzCone
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Algebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseCalc
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.TensRing.GeoTensorTactic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.WaveTransportMetric

/-!
# Lens geometry

`V`: normalized flow for p in residual lens coordinates. We work on a sheet near
the characteristic and project to the characteristic by solving a quadratic.
On the sheet we have good regularity, with projection errors controlled by p;
along V the derivative of this correction is similarly controlled.
Then we identify how the flow transforms under changes of frequency, in
particular to the full flow (for `ζ`) used in wave transport.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Purify

set_option autoImplicit false
open scoped Accelerate FastAdditive EstAuto
open Filter Topology

open scoped Est Price
open FBI
open scoped Matrix Matrix.Norms.Elementwise

namespace Lens
open scoped Dominance EvRW
variable {α ι : Type} [Fintype ι] [DecidableEq ι] (L : Lens α ι)

local notation "d" => L.m.d

abbrev p : ℋ (Phase → ℝ) := L.R.symbol

def H : ℋ (Phase → Phase) := Ray.hamil L.p

/-- Time speed of the Hamilton field. -/
def μ : ℋ (Phase → ℝ) :=
  fun z => -2 * (L.ℓ z.1).mv (L.ζ z) 0

/-- Normalized velocity, time speed 1. -/
def V : ℋ (Phase → Phase) :=
  fun z => (L.μ z)⁻¹ • L.H z

/-- A wide sheet around the characteristic. -/
structure Sheet (z : ℋ Phase) : Prop extends L.Zone z where
  small : L.K.Bd (-0.0095) (L.p z)

variable {L} {z z' : ℋ Phase}

open scoped SymbolEst.Linear

namespace Zone
variable (h : L.Zone z)
include h

private theorem second : L.K.Sym 1e-10 5e-7 (fun u => u.2) z :=
  Gauge.Drift.sym (by est) h.ann.hi.dom

theorem zeta : L.K.Sym 1e-10 5e-7 L.ζ z := by
  unfold ζ
  est [h.safe.theta, h.second, L.full_cost]

theorem zeta_lo : L.K.Lo (-5e-7) (L.ζ z) := by
  unfold ζ
  by_cases hl : L.Low
  · evrw [L.theta_low hl]
    simp only [Pi.zero_apply, zero_add]
    dominance [h.ann.lo, show L.e = L.a by simp [e, hl]]
  · dominance [h.safe.theta_lo hl, h.ann.hi, L.high hl]

theorem speed : L.K.Sym 1e-10 6e-7 L.μ z := by
  unfold μ
  est [h.safe.ell, h.zeta]

private theorem frequency (i) : L.K.Sym 1e-10 5e-7 (fun u => freq i u.2) z := by
  cases i <;> dsimp only [freq] <;> est [h.second]

theorem symbol : L.K.Sym 1e-10 2e-6 L.p z := by
  unfold p Op.symbol
  est [h.inner.tuning.a, L.extra_zero, h.frequency]

theorem drift : L.K.Sym 1e-10 1e-6 L.R.drift z := by
  unfold Op.drift
  est [h.inner.tuning.b, h.frequency]

theorem hamil : L.K.Sym 1e-10 3e-6 L.H z := by
  unfold H Ray.hamil
  est [h.symbol]

theorem change_p {a : ℝ} (ha : a ≤ -d-0.0001) (e : L.K.Bd a (z'-z)) :
    L.K.Bd (a+3e-6) (L.p z'-L.p z) :=
  (e.wander_lip (fun _ e => (h.near (e.mono ha)).symbol.drift)).mono (by price)

end Zone

namespace Sheet

theorem near (h : L.Sheet z) (e : L.Near z' z) : L.Sheet z' :=
  ⟨h.toZone.near e, by dominance [h.small, h.change_p le_rfl e, L.numbers]⟩

variable (h : L.Sheet z)
include h

private theorem square :
    Ev ((L.μ z)^2 = 4*((L.P z.1).p.quad (X.tail (L.ζ z)) - L.ρ*L.p z)) := by
  evt [h.inner.symbol, L.ρ_pos] with e hρ
  simp only [μ, p, e, ℓ, Patch.ell, Wave.WP.mv_zero, Wave.WP.bil_ell]
  rw [neg_mul (L.ρ⁻¹), mul_neg, mul_inv_cancel_left₀ hρ.ne']
  ring

/-- Nonvanishing of the speed by temporal coercivity. -/
private theorem speed_lo : L.K.Lo (-6e-7) (L.μ z) := by
  by_contra hn
  have hc : Ev (‖X.tail (L.ζ z)‖^2 ≤ temporalSize (L.g z.1)^2 *
      (L.P z.1).p.quad (X.tail (L.ζ z))) := by
    evt [L.temporal z.1, L.principal z.1] with ht hp
    rw [hp]
    exact ht.wpOf_quad_lo _
  have hs : L.K.Bd (-6e-7) (X.tail (L.ζ z)) := by
    dominance [h.square, h.small, L.full_cost, L.size z.1]
  have hb : L.K.Bd (-5.5e-7) (L.ζ z 0) := by
    have hd : L.K.Bd 1e-10 (L.P z.1).p.d := h.safe.wave.kval.fst.snd
    simp only [μ, ℓ, Patch.ell, Wave.WP.mv_zero] at hn
    have he : L.K.Bd _ ((L.P z.1).p.d ⬝ᵥ X.tail (L.ζ z)) := hd.dot hs
    dominance only [hn, he]
  have : L.K.Bd (-5.5e-7) (L.ζ z) := by
    simpa only [X.cons_tail] using hb.cons (hs.mono (by price))
  dominance only [this, h.zeta_lo]

theorem tail_lo : L.K.Lo (-1e-6) (X.tail (L.ζ z)) := by
  by_contra hn
  have hb : L.K.Bd (-1e-6) (X.tail (L.ζ z)) := by dominance
  have : L.K.Bd (-1.5e-6) ((L.P z.1).p.quad (X.tail (L.ζ z))) := by
    unfold Wave.WP.quad Wave.WP.a Wave.Coeff.p Wave.WP.d Wave.WP.c
    est [h.safe.wave.kval]
  dominance only [h.square, h.small, L.full_cost, this, h.speed_lo]

theorem nonzero : Ev (L.μ z ≠ 0) := h.speed_lo.ne_zero

theorem inv : L.K.Sym 2e-6 6e-7 (fun u => (L.μ u)⁻¹) z := by
  have hd : L.K.Wander 2e-6 (-6e-7) L.μ z := h.speed.drift.kpay (by price) (by price)
  have hs := (hd.mono h.speed_lo.dom).sym .self_norm
  exact (hs.inv .refl h.nonzero).mono (by dominance [h.speed_lo])

theorem velocity : L.K.Sym 2e-6 4e-6 L.V z := by
  unfold V
  est [h.inv, h.hamil]

theorem change_vel {a : ℝ} (ha : a ≤ -d-0.0001) (e : L.K.Bd a (z'-z)) :
    L.K.Bd (a+6e-6) (L.V z'-L.V z) :=
  (e.wander_lip (fun _ e => (h.near (e.mono ha)).velocity.drift)).mono (by price)

end Sheet

theorem annihilate (L : Lens α ι) (z : ℋ Phase) :
    Ev (fderiv ℝ L.p z (L.V z) = 0) := by
  evt []
  unfold V H
  rw [map_smul, ← Ray.omega_hamil, Ray.omega_self, smul_zero]

/-! ## Projection -/

variable (L)

def discr : ℋ (Phase → ℝ) := fun z => 1 + 4*L.ρ*L.p z*(L.μ z)⁻¹^2

def factor : ℋ (Phase → ℝ) :=
  fun z => -2*(L.μ z)⁻¹ / (1+√(L.discr z))

abbrev vertical : Phase := (0, X.cons 1 0)

/-- Slide the frequency vertically to a root (rationalizing the small correction). -/
def project : ℋ (Phase → Phase) :=
  fun z => z + (L.p z * L.factor z) • vertical

theorem horizontal [Cur] (z : Phase) : (L.project z).1 = z.1 := by
  simp [project, vertical]

structure Null (z : ℋ Phase) : Prop extends L.Zone z where
  characteristic : Ev (L.p z = 0)

variable {L}

theorem Null.sheet (h : L.Null z) : L.Sheet z :=
  ⟨h.toZone, by dominance [h.characteristic]⟩

namespace Sheet

private theorem root {ρ u s : ℝ} (hu : u ≠ 0) (hs : 0 < 1+4*ρ*s*u⁻¹^2) :
    let t := s * (-2*u⁻¹ / (1 + √(1+4*ρ*s*u⁻¹^2)))
    s + u*t - ρ*t^2 = 0 := by
  generalize ha : 1+4*ρ*s*u⁻¹^2 = a at hs ⊢
  have ha' : √a^2 = 1+4*ρ*s*u⁻¹^2 := (Real.sq_sqrt hs.le).trans ha.symm
  field_simp at ha'
  dsimp
  field_simp
  linear_combination s*ha'

variable (h : L.Sheet z)
include h

private theorem radicand :
    Ev (0 < L.discr z) ∧ L.K.Mag 0 (L.discr z) ∧
    L.K.Sym 5e-6 0 L.discr z := by
  have hp : L.K.Sym 5e-6 (-2e-6) L.p z :=
    (h.symbol.drift.kpay (by price) (by price)).ksym (h.small.mono (by price))
  unfold discr
  refine ⟨?_, ?_, ?_⟩
  · simp only [← neg_lt_iff_pos_add]
    dominance [h.speed_lo, h.small, L.full_cost]
  · dominance [h.speed_lo, h.small, L.full_cost]
  · est [h.inv, L.full_cost]

private theorem coefficient : L.K.Sym 5e-6 1e-6 L.factor z := by
  obtain ⟨hp, hm, hs⟩ := h.radicand
  unfold factor
  est [h.inv]
  dominance

private theorem change_project {a : ℝ} (hp : L.K.Bd a (L.p z)) :
    L.K.Bd (a+1e-6) (L.project z - z) := by
  simp only [project, add_sub_cancel_left]
  dominance [h.coefficient.kval]

private theorem quadratic (t : ℋ ℝ) :
    Ev (L.p (z + t • vertical) = L.p z + L.μ z * t - L.ρ*t^2) := by
  have hx : L.Inner (z + t • vertical).1 := by simpa [vertical] using h.inner
  evt [h.inner.symbol, hx.symbol, L.ρ_pos] with h₁ h₂ hρ
  simp only [p, h₁, h₂, ℓ, Patch.ell, μ, Wave.WP.mv_zero, Wave.WP.bil_ell]
  have e : L.ζ (z + t • vertical) = L.ζ z + (L.ρ*t) • X.cons 1 0 := by
    simp [ζ, vertical, smul_add, smul_smul, add_assoc]
  rw [e]
  generalize L.ρ = s at hρ ⊢
  simp only [Pi.add_apply, Pi.smul_apply, X.cons_zero, smul_eq_mul, mul_one,
    vertical, Prod.smul_mk, smul_zero, Prod.fst_add, add_zero, X.tail_add, X.tail_smul,
    X.tail_cons]
  field_simp; ring

theorem projection : L.Null (L.project z) := by
  refine ⟨h.stable ((h.change_project h.small).mono (by price)), ?_⟩
  evt [h.quadratic (L.p z * L.factor z), h.nonzero, h.radicand.1] with e hn hp
  exact e.trans (root hn hp)

theorem zeta_project : L.K.Bd (-0.009) (L.ζ (L.project z)-L.ζ z) := by
  have hb : L.K.Bd _ ((L.project z).2-z.2) := (h.change_project h.small).snd
  simp only [ζ, horizontal, add_sub_add_left_eq_sub, ← smul_sub]
  dominance [L.full_cost]

theorem regular_project : L.K.Wander 5e-6 5e-6 L.project z := by
  unfold Lens.project
  est [h.symbol, h.coefficient]

/-- Derivative of projection preserves the velocity to good accuracy,
since the correction has a factor p and p is preserved infinitesimally. -/
theorem push_velocity {a : ℝ} (hp : L.K.Bd a (L.p z)) :
    L.K.Bd (a+2e-5) (fderiv ℝ L.project z (L.V z) - L.V z) := by
  have : Ev (fderiv ℝ L.project z (L.V z) =
      L.V z + (L.p z * (fderiv ℝ L.factor z (L.V z))) • vertical) := by
    evt [sym_diff h.symbol, sym_diff h.coefficient, L.annihilate z] with hp hf hv
    refine Moves.velocity (y := L.project z) ?_
    unfold Lens.project
    est <;> simp [hv]
  evrw [this]
  simp only [add_sub_cancel_left]
  est [(Gauge.Sym.fderiv_of_pd h.coefficient.kpd).kval, h.velocity.kval]

end Sheet

variable (L)

/-- A thinner sheet; now the projection step is within the `Near` tolerance. -/
structure Thin (z : ℋ Phase) : Prop extends L.Zone z where
  small : L.K.Bd (-d-0.0002) (L.p z)

namespace Thin
variable {L}
variable (h : L.Thin z)
include h

theorem sheet : L.Sheet z :=
  ⟨h.toZone, h.small.mono (by price [L.numbers])⟩

theorem close : L.K.Bd (-d-0.00019) (L.project z - z) :=
  (h.sheet.change_project h.small).mono (by price)

theorem near_project : L.Near (L.project z) z := h.close.mono (by price)

end Thin
end Lens

/-! ## Frequency changes

We track the change of Hamiltonian along with the symplectic form, to
compute the image of a Hamilton field by such a change.
-/

open Ray (hamil omega omega_smul_R omega_hamil dil)

section
open scoped TensRing
variable {z : Phase}

/-- Certificate for a change of phase variables A at z,
fixing the base and conformally symplectic. -/
private structure Chart (z : Phase) (A : Phase → Phase) (a : ℝ) (T : Phase → Phase) : Prop where
  ne : a ≠ 0
  base u : (A u).1 = u.1
  first v : (T v).1 = v.1
  moves v : Moves A z v (A z) (T v)
  onto : Function.Surjective T
  conformal u v : omega (T u) (T v) = a * omega u v

namespace Chart
variable {A B T U : Phase → Phase} {a b : ℝ}

private theorem comp (g : Chart (A z) B b U) (h : Chart z A a T) :
    Chart z (B ∘ A) (b*a) (U ∘ T) where
  ne := mul_ne_zero g.ne h.ne
  base u := (g.base _).trans (h.base u)
  first v := (g.first _).trans (h.first v)
  moves v := (h.moves v).comp (g.moves (T v))
  onto := g.onto.comp h.onto
  conformal u v := by simp [g.conformal, h.conformal, mul_assoc]

private theorem canonical (h : Chart z A a T) : Chart z A a (fderiv ℝ A z) := by
  rwa [show ⇑(fderiv ℝ A z) = T from funext fun v => (h.moves v).velocity]

private theorem scale (ha : a ≠ 0) : Chart z (dil a) a (dil a) := by
  refine ⟨ha, fun _ => rfl, fun _ => rfl, ?_, ?_, ?_⟩
  · intro; unfold dil; est <;> simp
  · exact fun v => ⟨dil a⁻¹ v, by simp [dil, smul_inv_smul₀ ha]⟩
  · simp [Ray.omega, Ray.taut, dil, mul_sub]

private theorem shift (s : ℝ) {β : X 4 → X 4} (hd : DifferentiableAt ℝ β z.1)
    (hs : ∀ u v, fderiv ℝ β z.1 u ⬝ᵥ v = fderiv ℝ β z.1 v ⬝ᵥ u) :
    Chart z (fun w => (w.1, s • β w.1 + w.2)) 1
      (fun v => (v.1, s • fderiv ℝ β z.1 v.1 + v.2)) := by
  refine ⟨one_ne_zero, fun _ => rfl, fun _ => rfl, ?_, ?_, ?_⟩
  · intro v; est [Moves.of_diff (v := v.1) hd] <;> simp
  · rintro ⟨u, v⟩; exact ⟨(u, v - s • fderiv ℝ β z.1 u), by simp⟩
  · simp [Ray.omega, Ray.taut, add_dotProduct, hs]

variable {p g k : Phase → ℝ} {c μ : ℝ} {v : Phase}

/-- Transport a Hamilton vector field, allowing also a scalar
change in Hamiltonian (possibly variable on the characteristic). -/
private theorem covariance (h : Chart z A a T)
    (hp : DifferentiableAt ℝ p z) (hv : hamil p z = μ • v)
    (hg : DifferentiableAt ℝ g (A z)) (hk : DifferentiableAt ℝ k z)
    (e : g ∘ A =ᶠ[𝓝 z] fun y => k y * p y)
    (hn : p z = 0 ∨ fderiv ℝ k z = 0)
    (hc : c * a = k z * μ) :
    hamil g (A z) = c • T v := by
  apply Ray.omega_ext
  intro u
  obtain ⟨w, rfl⟩ := h.onto u
  rw [omega_hamil, omega_smul_R, h.conformal, ← mul_assoc, hc, mul_assoc,
      ← omega_smul_R, ← hv, omega_hamil,
      ((h.moves w).comp (Moves.of_diff hg)).eq ((Moves.of_diff hk).mul (.of_diff hp)) e]
  rcases hn with hn | hn <;> simp [hn]

end Chart

/-- Wave transport velocity in symplectic notation. -/
private theorem wave_field {q : X 4 → Wave.WP} {x ζ : X 4}
    (hd : DifferentiableAt ℝ q x) (hg : (q x).Good)
    (hn : (q x).ell.mv ζ 0 ≠ 0) :
    hamil (Wave.fullQuadratic q) (x, ζ) = (2 * (q x).ell.mv ζ 0) • Wave.hamVec q x ζ := by
  apply Ray.omega_ext
  intro
  rw [omega_hamil, omega_smul_R, Wave.fderiv_fullQuadratic hd hg hn]

private theorem gradient {φ : X 4 → ℝ} {x : X 4} (h : CAt 2 φ x) :
    let β := fun y i => pd i φ y
    CAt 1 β x ∧ ∀ u v, fderiv ℝ β x u ⬝ᵥ v = fderiv ℝ β x v ⬝ᵥ u := by
  have hd (i : Fin 4) : CAt 1 (pd i φ) x := h.pd i (by decide)
  refine ⟨contDiffAt_pi.mpr hd, fun u v => ?_⟩
  simp only [dotProduct, fderiv_pi (fun i => (hd i).diff1), ContinuousLinearMap.coe_pi']
  simp only [fderiv_eq_sum, Axes.coord_pi, smul_eq_mul]
  tens_ring [fun (i j : Fin 4) => pd_comm i j h]

end

/-! ## Lifting the flow

Three identities lifting V first to `Wave.hamVec`, then to the two flows
used in `Game` at full and residual frequencies.
-/

namespace Lens
variable {α ι : Type} [Fintype ι] [DecidableEq ι] (L : Lens α ι)
local notation "q" => L.target.q

/-- Change to the full frequency at unit scale. -/
def F : ℋ (Phase → Phase) := fun z => (z.1, L.ζ z)

theorem actual [Cur] (y : Phase) :
    L.r • y.2 + L.c.grad q y.1 = L.s • L.ζ y := by
  have hs : L.s ≠ 0 := (Real.rpow_pos_of_pos L.K.pos _).ne'
  rw [ζ, θ, smul_add, smul_inv_smul₀ hs, smul_smul, ρ, mul_comm L.r, mul_inv_cancel_left₀ hs,
    add_comm]

variable {L} {z : ℋ Phase}

namespace Zone
variable (h : L.Zone z)
include h

open scoped SymbolEst.Linear in
theorem change_F : L.K.Wander 2e-5 (-1e-5) L.F z := by
  have hzeta : L.K.Wander 2e-5 (-1e-5) L.ζ z :=
    h.zeta.drift.kpay (by price) (by price)
  unfold F
  est

private theorem chart : Ev (Chart z L.F L.ρ (fderiv ℝ L.F z)) := by
  evt [h.safe.phase, L.ρ_pos] with hp hr
  obtain ⟨dg, hs⟩ := gradient hp
  rw [← one_mul L.ρ]
  exact ((Chart.shift (z := dil L.ρ z) L.s⁻¹ dg.diff1 hs).comp (.scale hr.ne')).canonical

theorem principal_diff : Ev (DifferentiableAt ℝ L.P.prin z.1) :=
  (sym_diff h.safe.wave).mono fun hd => hd.fst

private theorem phase :
    Ev (∀ᶠ y in 𝓝 z, ∀ t : ℝ, (L.ℓ y.1).bil (t • L.ζ y) (t • L.ζ y)
      = (-t * (t*L.ρ)) * L.p y) := by
  evt [h.inner.cut, L.ρ_pos] with hc hp
  filter_upwards [continuous_fst.continuousAt hc] with y hy t
  have e : L.p y = -L.ρ⁻¹ * (L.ℓ y.1).bil (L.ζ y) (L.ζ y) :=
    Patch.op_symbol hy hp.ne'
  simp only [Mat.bil_smul_left, Mat.bil_smul_right, e, smul_eq_mul, neg_mul, mul_neg, neg_neg,
    mul_assoc, mul_inv_cancel_left₀ hp.ne']

end Zone

namespace Sheet
variable (h : L.Sheet z)
include h

theorem flow : Ev (L.H z = L.μ z • L.V z) := by
  evt [h.nonzero] with hn
  exact (smul_inv_smul₀ hn _).symm

/-- The flow lifts to the one used in wave transport. In particular
this holds even off the characteristic, since the change of Hamiltonian
besides the change of variables is just by a constant factor.
We get the time normalization `V time = 1` at the same time.
-/
theorem transport_push :
    Ev (∀ t : ℝ, t ≠ 0 →
      dil t (fderiv ℝ L.F z (L.V z)) = Wave.hamVec L.P.prin z.1 (t • L.ζ z) ∧
      (L.V z).1 0 = 1) := by
  evt [h.chart, sym_diff h.symbol, h.principal_diff, L.principal z.1, L.temporal z.1, h.flow,
    h.nonzero, h.phase] with hF dp dq hp hg hv hn e
  intro t ht
  have chart := (Chart.scale ht).comp hF
  -- Compare the two Hamilton fields.
  have push : hamil (Wave.fullQuadratic L.P.prin) (z.1, t • L.ζ z) =
      (-t * L.μ z) • dil t (fderiv ℝ L.F z (L.V z)) :=
    chart.covariance dp hv (g := Wave.fullQuadratic L.P.prin)
      (Wave.diff_fullQuadratic dq) (differentiableAt_const (-t * (t*L.ρ)))
      (e.mono fun _ hy => hy t) (.inr (by simp)) (by ring)
  have good : (L.P z.1).p.Good := hp ▸ hg.wpOf_good
  have scalar : 2 * (L.P.prin z.1).ell.mv (t • L.ζ z) 0 = -t * L.μ z := by
    change 2 * (L.ℓ z.1).mv _ 0 = _
    rw [Mat.mv_smul, μ, Pi.smul_apply, smul_eq_mul]
    ring
  have hs := mul_ne_zero (neg_ne_zero.mpr ht) hn
  have ne := right_ne_zero_of_mul (scalar.symm ▸ hs)
  rw [wave_field dq good ne, scalar] at push
  have eq := smul_right_injective _ hs push.symm
  refine ⟨eq, ?_⟩
  rw [← hF.first (L.V z)]
  exact (congrArg (fun w => w.1 0) eq).trans (Wave.hamVec_time ne)

theorem time : Ev ((L.V z).1 0 = 1) :=
  h.transport_push.mono fun hp => (hp 1 one_ne_zero).2

end Sheet

namespace Null
variable (h : L.Null z)
include h

private theorem metric_phase :
    Ev (∀ᶠ y in 𝓝 z, ∀ t : ℝ, (L.g y.1).inv.bil (t • L.ζ y) (t • L.ζ y)
      = (L.g00 y.1 * (-t * (t*L.ρ))) * L.p y) := by
  have hg : Ev (∀ x, (L.g x).inv = L.g00 x • L.ℓ x) :=
    Ev.forall_iff.mpr L.conformal
  evt [h.phase, hg] with e hg
  filter_upwards [e] with y hy t
  rw [hg, Mat.smul_bil, smul_eq_mul, hy, ← mul_assoc]

theorem null : Ev (∀ t : ℝ, (L.g z.1).inv.bil (t • L.ζ z) (t • L.ζ z) = 0) := by
  evt [h.metric_phase, h.characteristic] with e hp
  intro t
  rw [e.self_of_nhds, hp, mul_zero]

/-- Transport normalized velocity to a (possibly shifted) metric Hamiltonian.
This one's only on the characteristic, as the factor `k` is variable. -/
private theorem metric_push :
    Ev (∀ (t : ℝ) (_ : t ≠ 0) (A : Phase → Phase) a T, Chart z A a T →
      ∀ ψ : X 4 → X 4, CAt 1 ψ z.1 → (∀ u, (A u).2 + ψ u.1 = t • L.ζ u) →
        normalized (qwave L.g ψ) (A z) = T (L.V z)) := by
  evt [h.metric_phase, sym_diff h.symbol, h.sheet.flow, h.characteristic, h.safe.metric.uc 1 le_top,
    L.temporal z.1, L.negative z.1, L.ρ_pos, h.sheet.nonzero, h.sheet.time]
    with e dp hv hp dg hg hn hρ hm ht₀
  intro t ht A a T hc ψ dψ he
  let k (y : Phase) := L.g00 y.1 * (-t * (t*L.ρ))
  have eq : qwave L.g ψ ∘ A =ᶠ[𝓝 z] fun y => k y * L.p y := by
    filter_upwards [e] with y hy
    rw [Function.comp_apply, qwave, hc.base, he, hy]
  have di := dg.matInv hg.lorentz.det
  have dk : CAt 1 k z := ((di.entry 0 0).comp z contDiffAt_fst).mul contDiffAt_const
  have dw : CAt 1 (qwave L.g ψ) (A z) := by
    rw [← hc.base z] at dψ di
    have dζ := contDiffAt_snd.add (dψ.comp (A z) contDiffAt_fst)
    exact CAt.bil (di.comp (A z) contDiffAt_fst) dζ dζ
  have kn : k z ≠ 0 :=
    mul_ne_zero hn.ne (mul_ne_zero (neg_ne_zero.mpr ht) (mul_ne_zero ht hρ.ne'))
  have push := hc.covariance dp hv dw.diff1 dk.diff1 eq (.inl hp) (div_mul_cancel₀ _ hc.ne)
  unfold normalized
  rw [push]
  simp only [Prod.smul_fst, hc.first, Pi.smul_apply, ht₀, smul_eq_mul, mul_one,
    inv_smul_smul₀ (div_ne_zero (mul_ne_zero kn hm) hc.ne)]

/-- Lift to full metric frequency. -/
theorem full_lift :
    Ev (∀ t : ℝ, t ≠ 0 → normalized (qwave L.g 0) (dil t (L.F z))
      = dil t (fderiv ℝ L.F z (L.V z))) := by
  evt [h.metric_push, h.chart] with e hF
  intro t ht
  exact e t ht _ _ _ ((Chart.scale ht).comp hF) _ contDiffAt_const (fun _ => add_zero _)

/-- Lift to residual metric frequency. -/
theorem residual_lift :
    Ev (normalized (qwave L.g (L.c.grad q)) (dil L.r z) = dil L.r (L.V z)) := by
  evt [h.metric_push, h.safe.phase, L.r_pos, L.s_pos] with e hp hr hs
  exact e _ hs.ne' _ _ _ (.scale hr.ne') _ (gradient hp).1 L.actual

end Null
end Lens

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Purify
