module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Steer.Flight
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.SpecificCodomains.Pi
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.DecArith
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsIntegral

/-!
# Steering: packets and duality criterion

Finish the computation of the steering probe's forcing in EF
frames, taking polar averages. We isolate a smooth payload
(depending on the transfer costs) for the radial integral giving
the tensor `Paint` emits. This verifies the `Receives` requirement
for firing at each horizon.

Of special interest are the radial-angular slots of the payload at
the corner: after dividing out one power of z they read a circle
moment of the angular launch test multiplied by a nonzero constant.

We also put together these ingredients to prove full rank in
`Access.full`, modulo a linear solver comparison contract.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Steer

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped VacuumCollapse.Extensions.Matrix

open Set Filter Matrix
open scoped Topology ContDiff Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise
sb_fix_matrix

section Packets
open scoped RealArith

open Sphere.Radial (energy)

open Sphere Cyl Render Render.Gas MeasureTheory
open Real (exp)
open scoped Real Matrix

/-! ## Payload as a second moment

Fix energy and z (`e,z`) at a given radius; vary the momentum
angle θ. `pennon` is the ray covector for polar integration.
Besides a scalar independent of θ, reduced brightness is
the angular launch polynomial evaluated after

1. rotating the observation frame by phase θ,
2. the right shift `shift` from the ray arc and sign.

So stress uses `packet`: integrate that angular factor times
the covector square, and include regularized `gain`.
Packets are angular polynomials of the same degree as the launch.
`spoke_eq` below confirms this formula, keeping the remaining
scalar (power of z times energy profile).

To factor out z in some slots we allow an artificial z value
in `pennon` alone; the rest always uses the z value in `Keys`.
-/

/-- Arc covector as a function of energy, angle and z. -/
def pennon (e z θ : ℝ) := pack4 (-z * e) (-1) (polarW θ z)

def square (v : V 4) := vecMulVec v v

theorem pennon_arc {x e z} (hz : z ≠ 0) (h : energy x z = e) (θ) :
    arcCov x (polarW θ z) = pennon e z θ := by
  subst e
  rw [arcCov, dot_polarW, pennon, energy]
  congr 1
  field_simp
  ring

section Calculus
open Sphere.Extensions
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {e z θ : E → ℝ} {x : E}

theorem cd_polarW (ht : ContDiffAt ℝ ∞ θ x) (hz : ContDiffAt ℝ ∞ z x) :
    ContDiffAt ℝ ∞ (fun t => polarW (θ t) (z t)) x := by
  refine contDiffAt_pi.mpr (fun i => ?_)
  revert i
  refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
  · simp_rw [polarW_zero_slot]
    exact ht.cos.mul hz
  · simp_rw [polarW_one_slot]
    exact ht.sin.mul hz

theorem cd_pennon (he : ContDiffAt ℝ ∞ e x)
    (hz : ContDiffAt ℝ ∞ z x) (ht : ContDiffAt ℝ ∞ θ x) :
    ContDiffAt ℝ ∞ (fun t => pennon (e t) (z t) (θ t)) x :=
  (hz.neg.mul he).pack4 contDiffAt_const (cd_polarW ht hz)

theorem cd_square {v : E → V 4} (hv : ContDiffAt ℝ ∞ v x) :
    ContDiffAt ℝ ∞ (fun t => square (v t)) x :=
  contDiffAt_matrix.mpr (fun i j => (contDiffAt_pi.mp hv i).mul (contDiffAt_pi.mp hv j))

end Calculus

namespace Lane
open SmoothBranching.Extensions
open scoped DecArith

variable (L : Lane)

/-- Right shift in the payload. -/
def shift (k : Keys) := L.twist k.2.1 k.2.2.1 k.2.2.2

/-- Scalar gain in the payload. -/
def gain (k : Keys) := k.1 ^ 2 * L.multiplier k.2.1 k.2.2.2

/-- Integrand before multiplying by gain. -/
def swirl (a : SO → ℝ) (k : Keys) (z : ℝ) (g : SO) (θ : ℝ) :=
  a (g * SO.phase θ * L.shift k) • square (pennon k.2.1 z θ)

/-- Payload, with separate z argument to allow changing z in the
algebraic prefactors of the stress slots coming from the covectors. -/
def packet (a : SO → ℝ) (k : Keys) (z : ℝ) (g : SO) : Mat 4 4 :=
  L.gain k • ∫ θ in (-π)..π, L.swirl a k z g θ

section Calculus
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {k : E → Keys} {x : E}

lemma cd_zL {e : E → ℝ} (he : ContDiffAt ℝ ∞ e x) :
    ContDiffAt ℝ ∞ (fun t => L.zL (e t)) x :=
  cd_plus contDiffAt_const he (L.q_pos L.m_in)

lemma cd_shift (hk : ContDiffAt ℝ ∞ k x) :
    ContDiffAt ℝ ∞ (fun t => (L.shift (k t)).val) x := by
  simp only [shift, twist, SO.val_mul]
  exact (cdComp ((contDiffAt_const.mul
    ((L.cd_zL hk.snd.fst).sub hk.snd.snd.fst)).add hk.snd.snd.snd.snd)
      SO.contDiff_arc.contDiffAt).matrix_mul contDiffAt_const

lemma cd_gain (hk : ContDiffAt ℝ ∞ k x) :
    ContDiffAt ℝ ∞ (fun t => L.gain (k t)) x := by
  unfold gain multiplier
  exact (hk.fst.pow 2).mul ((hk.snd.snd.snd.fst.exp.mul
    ((L.cd_zL hk.snd.fst).rpow contDiffAt_const (L.zL_pos _).ne')).mul
      (contDiffAt_const.div ((contDiffAt_const.add (hk.snd.fst.pow 2)).pow 2)
        (by dsimp; positivity)))

lemma cd_swirl {n} {a : SO → ℝ} (ha : APoly n a)
    (hk : ContDiffAt ℝ ∞ k x) {z θ : E → ℝ} (hz : ContDiffAt ℝ ∞ z x)
    (ht : ContDiffAt ℝ ∞ θ x) (g) :
    ContDiffAt ℝ ∞ (fun t => L.swirl a (k t) (z t) g (θ t)) x := by
  suffices h : ContDiffAt ℝ ∞ (fun t => a (g * SO.phase (θ t) * L.shift (k t))) x from
    h.smul (cd_square (cd_pennon hk.snd.fst hz ht))
  apply ha.contDiffAt
  intro i
  simp only [rotCoord, SO.val_mul]
  exact ((contDiffAt_const.matrix_mul (cdComp ht SO.contDiff_phase.contDiffAt)).matrix_mul
    (L.cd_shift hk)).matrix_elem _ _

theorem cd_packet {n} {a : SO → ℝ} (ha : APoly n a)
    (hk : ContDiffAt ℝ ∞ k x) {z : E → ℝ} (hz : ContDiffAt ℝ ∞ z x) (g) :
    ContDiffAt ℝ ∞ (fun t => L.packet a (k t) (z t) g) x := by
  refine ((L.cd_gain hk).smul (ContDiffAt.integral
    (r₀ := fun v => L.swirl a (k v.1) (z v.1) g v.2)
    (a₀ := fun _ => -π) (b₀ := fun _ => π)
    contDiffAt_const contDiffAt_const ?_ (by decide)) :)
  intro t _
  exact L.cd_swirl ha (cdComp contDiffAt_fst hk) (cdComp contDiffAt_fst hz) contDiffAt_snd _

end Calculus

variable {n : ℕ} {a : SO → ℝ}

lemma cont_swirl (ha : APoly n a) (k z g) : Continuous (L.swirl a k z g) :=
  continuous_iff_continuousAt.mpr (fun _ =>
    (L.cd_swirl ha contDiffAt_const contDiffAt_const contDiffAt_id g).continuousAt)

lemma np : -π ≤ π := neg_le_self Real.pi_pos.le

theorem poly_packet (ha : APoly n a) (k z) : APoly n (L.packet a k z) := by
  unfold packet
  simp_rw [intervalIntegral.integral_of_le np]
  apply IsPoly.const_smul
  exact IsPoly.integral (a := fun θ g => L.swirl a k z g θ) (Eventually.of_forall fun θ =>
    ((ha.rot_right (L.shift k)).rot_right (SO.phase θ)).smul_const _)
    (fun g => (L.cont_swirl ha _ _ g).integrableOn_Ioc)

lemma packet_apply (ha : APoly n a) (k z g i j) :
    L.packet a k z g i j = L.gain k *
      ∫ θ in (-π)..π, a (g * SO.phase θ * L.shift k) *
        (pennon k.2.1 z θ i * pennon k.2.1 z θ j) := by
  rw [packet, Matrix.smul_apply, smul_eq_mul]
  congr 1
  exact ((entryLinearMap ℝ ℝ i j).toContinuousLinearMap.intervalIntegral_comp_comm
    ((L.cont_swirl ha k z g).intervalIntegrable _ _)).symm

/-! The slots that drive the sensor. -/

lemma transverse (θ z : ℝ) (i : Fin 2) :
    polarW θ z i = z * polarW θ 1 i := by
  revert i
  refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
  · rw [polarW_zero_slot, polarW_zero_slot]; rarith
  · rw [polarW_one_slot, polarW_one_slot]; rarith

theorem packet_sy (ha : APoly n a) (k z g) :
    L.packet a k z g 0 1 = (k.2.1 * z) * L.packet a k z g 1 1 := by
  rw [L.packet_apply ha, L.packet_apply ha, mul_left_comm (k.2.1 * z),
    ← intervalIntegral.integral_const_mul (k.2.1 * z)]
  congr 1
  refine intervalIntegral.integral_congr fun θ _ => ?_
  simp only [pennon, pack4_zero, pack4_one]
  ring

theorem packet_yA (ha : APoly n a) (k z g) (i : Fin 2) :
    L.packet a k z g 1 i.succ.succ = z * L.packet a k 1 g 1 i.succ.succ := by
  rw [L.packet_apply ha, L.packet_apply ha, mul_left_comm z,
    ← intervalIntegral.integral_const_mul z]
  congr 1
  refine intervalIntegral.integral_congr fun θ _ => ?_
  simp only [pennon, pack4_succ_succ, pack4_one]
  rw [transverse θ z]
  ring

theorem packet_AB (ha : APoly n a) (k z g) (i j : Fin 2) :
    L.packet a k z g i.succ.succ j.succ.succ = z^2 * L.packet a k 1 g i.succ.succ j.succ.succ := by
  rw [L.packet_apply ha, L.packet_apply ha, mul_left_comm (z^2),
    ← intervalIntegral.integral_const_mul (z^2)]
  congr 1
  refine intervalIntegral.integral_congr fun θ _ => ?_
  simp only [pennon, pack4_succ_succ]
  rw [transverse θ z, transverse θ z]
  ring

def corner := L.key (0, 0)

theorem corner_yy (ha : APoly n a) (g) (v : ℝ)
    (h : ∀ θ, a (g * SO.phase θ * L.shift L.corner) = v) :
    L.packet a L.corner 0 g 1 1 = (L.gain L.corner * (2 * π)) * v := by
  rw [L.packet_apply ha]
  simp [h, pennon]
  rarith

theorem gain_pos : 0 < L.gain L.corner := by
  have hc : L.corner.1 = L.R L.c := by simp [corner, key, back, L.Y_zero]
  have hr := L.H.R_pos (L.c_lt.trans L.m_lt)
  unfold gain multiplier
  rw [hc, show L.corner.2.1 = 0 by rfl]
  have hm := Real.rpow_pos_of_pos (L.zL_pos 0) (-L.weight)
  have hp := L.seam.pos
  exact mul_pos (sq_pos_of_pos hr) (by positivity)

open intervalIntegral in
theorem corner_yA (ha : APoly n a) (g) (v : V 2)
    (h : ∀ θ, a (g * SO.phase θ * L.shift L.corner) =
      Real.cos θ * v 0 + Real.sin θ * v 1) (i : Fin 2) :
    L.packet a L.corner 1 g 1 i.succ.succ = -(L.gain L.corner * π) * v i := by
  rw [L.packet_apply ha]
  simp only [h, pennon, pack4_one, pack4_succ_succ]
  revert i
  refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
  · simp_rw [polarW_zero_slot]
    have e (c s : ℝ) : (c * v 0 + s * v 1) * (-1 * (c * 1)) =
        -v 0 * c ^ 2 + -v 1 * (s * c) := by ring
    simp_rw [e]
    rw [intervalIntegral.integral_add, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, integral_cos_sq,
      integral_sin_mul_cos₁, Real.sin_neg, Real.sin_pi]
    · ring
    all_goals apply Continuous.intervalIntegrable; fun_prop
  · simp_rw [polarW_one_slot]
    have e (c s : ℝ) : (c * v 0 + s * v 1) * (-1 * (s * 1)) =
        -v 0 * (s * c) + -v 1 * s ^ 2 := by ring
    simp_rw [e]
    rw [intervalIntegral.integral_add, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, integral_sin_sq,
      integral_sin_mul_cos₁, Real.sin_neg, Real.sin_pi]
    · ring
    all_goals apply Continuous.intervalIntegrable; fun_prop

/-! ## Polar average -/

-- Work with the original polar integrand to get continuity
-- in z through z=0 before the energy substitution.

lemma continuous_polar {G A q r σ} {B : V 3 → ℝ}
    (hv : View G A q r σ) (hc : ∀ p, p ≠ 0 → ContinuousAt B p) :
    Continuous (fun z => ∫ θ in Ioc (-π) π, polarKernel A q σ B θ z) := by
  have cd : ContDiff ℝ 0 (fun x : ℝ × ℝ => polarKernel A q σ B x.2 x.1) := by
    refine contDiff_zero.mpr (continuous_iff_continuousAt.mpr fun x => ?_)
    have cw := cd_polarW (x := x) contDiffAt_snd contDiffAt_fst
    have cp := cd_momentum contDiffAt_const hv.det (contDiffAt_const (c := q))
      (contDiffAt_const (c := σ)) cw
    exact (continuousAt_fst.smul (((hc _ (hv.momentum_ne _)).comp
      (f := fun u : ℝ × ℝ => momentum A q σ (polarW u.2 u.1)) cp.continuousAt).smul
      (cd_square (cd_arcCov (contDiffAt_const (c := q)) cw)).continuousAt) :)
  simp_rw [← intervalIntegral.integral_of_le np]
  exact continuous_iff_continuousAt.mpr fun _ =>
    (ContDiffAt.integral (a₀ := fun _ => -π) (b₀ := fun _ => π)
      contDiffAt_const contDiffAt_const (fun _ _ => cd.contDiffAt) (by decide)).continuousAt

/-- Unintegrated frame stress, the radial-momentum density. -/
def spoke (U : Light) (y z : ℝ) (g : SO) : Mat 4 4 :=
  (L.R y) ^ 2 • ∫ θ in Ioc (-π) π, polarKernel (L.panel.frame (0, y) g)
    (L.q y) L.σ (phys U (L.panel.atFrame (0, y) g)) θ z

variable {d : ℝ → ℝ} {U : Light} {T : V 4 → Mat 4 4} {y e z : ℝ}

theorem continuous_spoke (h : Paint L.S d a U T) (hy : y < L.top) (g) :
    Continuous (fun z => L.spoke U y z g) :=
  (continuous_const (y := (L.R y) ^ 2)).smul (continuous_polar
    (L.H.view L.i (t := (0, y)) hy g)
    (h.continuous _ (L.S.atFrame_ne L.i (0, y) g)))

variable [PlayAPI]

theorem integrate (h : Paint L.S d a U T) (hy : y < L.top) (g) :
    IntegrableOn (fun z => L.spoke U y z g) (Ioi 0) ∧
    L.panel.read T (0, y) g = ∫ z in Ioi (0 : ℝ), L.spoke U y z g := by
  have hx := L.S.atFrame_ne L.i (0, y) g
  have p := (L.H.view L.i (t := (0, y)) hy g).polar (h.homo _ hx) (h.continuous _ hx)
  constructor
  · have hp := p.polar_integrable
    rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at hp
    exact hp.integral_prod_right.smul ((L.R y) ^ 2)
  · unfold spoke
    rw [Panel.read, h.tensor _ hx, integral_smul, p.tensor_polar']
    simp [Box.a]; rfl

theorem spoke_eq (h : Paint L.S d a U T) (hy : y < L.top) {C}
    (hz : 0 < z) (he : energy (L.q y) z = e) (hc : L.Route y e z C) (g) :
    L.spoke U y z g = (z ^ (L.weight - 3) * d (L.turn * e)) •
      L.packet a (L.R y, e, z, C) z g := by
  rw [spoke, packet, gain, mul_smul ((L.R y) ^ 2), smul_comm _ ((L.R y) ^ 2)]
  congr 1
  rw [smul_smul, intervalIntegral.integral_of_le np, ← integral_smul]
  refine integral_congr_ae (Eventually.of_forall fun θ => ?_)
  have hp : L.panel.RegularAt 1 (0, y) g := L.H.regular_one hy g
  have ht := L.payoff h hz hc (g * SO.phase θ)
  rw [reduced] at ht
  dsimp only
  rw [hp.polarKernel_reduced L.q, ht, pennon_arc hz.ne' he, swirl, shift, square, smul_smul]
  congr 1
  rw [Real.rpow_sub hz, Real.rpow_ofNat]
  ring

/-! ## Wave source properties

Need angular polynomiality in the Cartesian spin convention and
vanishing on the core. The latter is due to low-energy support,
then extension to the axis by continuity. -/

theorem poly_start (h : Paint L.S d a U T) (ha : APoly n a) (hy : y < L.top) :
    APoly n (L.panel.read T (0, y)) := by
  refine (IsPoly.integral (a := L.spoke U y) ?_
    (fun g => (L.integrate h hy g).1)).congr (fun g => (L.integrate h hy g).2.symm)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
  obtain ⟨C, hc⟩ := L.exists_route hy hz rfl
  exact ((L.poly_packet ha _ _).const_smul _).congr (fun g => (L.spoke_eq h hy hz rfl hc g).symm)

variable {t : ℝ × ℝ}

omit [PlayAPI] in
lemma spin_value (h : Paint L.S d a U T) (hy : t.2 < L.top) (g f : SO) :
    pull (T (SO.spin f *ᵥ L.panel.atFrame t g)) (SO.spin f) =
      pull (L.panel.read T (0, t.2) (f * g)) (L.panel.frame t g)⁻¹ := by
  have sh : L.panel.atFrame t (f * g) =
      exp (-t.1) • L.panel.atFrame (0, t.2) (f * g) := by
    simpa only [zero_add] using L.H.similar L.i (0, t.2) t.1 (f * g)
  have sf : L.panel.frame t (f * g) =
      exp (-t.1) • L.panel.frame (0, t.2) (f * g) := by
    simpa only [zero_add] using L.H.frame_shift (t := (0, t.2)) hy t.1 (f * g)
  have e : L.panel.read T t (f * g) = L.panel.read T (0, t.2) (f * g) := by
    rw [Panel.read, sh, sf, h.scale _ (Real.exp_pos _) _ (L.S.atFrame_ne _ _ _),
      pull_smul, smul_pull, smul_inv_smul₀ (pow_ne_zero _ (Real.exp_pos _).ne')]
    rfl
  rw [← e, Panel.read, L.S.radial, L.H.frame_spin hy, pull_mul, ← pull_mul _ (L.panel.frame t g),
    mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (L.H.regular hy g).det), pull_one]

theorem poly_spin (h : Paint L.S d a U T) (ha : APoly n a) (hy : t.2 < L.top) (g) :
    APoly n (fun f : SO => pull (T (SO.spin f *ᵥ L.panel.atFrame t g)) (SO.spin f)) := by
  let J : Mat 4 4 →ₗ[ℝ] Mat 4 4 :=
    { toFun := fun M => pull M (L.panel.frame t g)⁻¹
      map_add' := fun _ _ => add_pull ..
      map_smul' := fun _ _ => smul_pull .. }
  exact (((L.poly_start h ha hy).rot_right g).map J).congr
    (fun f => (L.spin_value h hy g f).symm)

omit [PlayAPI] in
theorem core_energy (hy : y ≤ -3.9) (hz : 0 < z) :
    1 < |L.turn * energy (L.q y) z| := by
  have h : y ≤ -3.5 := by darith [hy]
  have hq : L.q y = -(y ^ 2 + 2 * y) / 2 := (L.H.pair.core _ _ h).q
  rw [abs_mul, L.abs_turn, one_mul]
  apply lt_of_lt_of_le _ (le_abs_self _)
  rw [energy, hq, lt_div_iff₀ hz]
  have hy' : y ≤ -3 := by darith [hy]
  rarith [hy', hy' * hy', sq_nonneg (z - 1)]

theorem core_y (h : Paint L.S d a U T) (hd : ∀ e, 1 < |e| → d e = 0)
    (hc : t.2 ≤ -3.9) (g) : T (L.panel.atFrame t g) = 0 := by
  have hy : t.2 < L.top := hc.trans_lt (lt_trans (by norm_num) (L.H.core_lt_top L.i))
  have h0 : L.panel.read T (0, t.2) g = 0 := by
    rw [(L.integrate h hy g).2]
    refine setIntegral_eq_zero_of_forall_eq_zero fun z hz => ?_
    obtain ⟨C, hC⟩ := L.exists_route hy hz rfl
    rw [L.spoke_eq h hy hz rfl hC, hd _ (L.core_energy hc hz), mul_zero, zero_smul]
  simpa only [SO.spin_one, Matrix.one_mulVec, pull_one, one_mul, h0, zero_pull]
    using L.spin_value h hy g 1

theorem core (h : Paint L.S d a U T) (hd : ∀ e, 1 < |e| → d e = 0)
    {x : V 4} (hx : x ∈ L.S.Core L.i (-3.9)) : T x = 0 := by
  suffices off : ∀ y ∈ L.S.Core L.i (-3.9), sp y ≠ 0 → T y = 0 by
    rcases ne_or_eq (sp x) 0 with hn | hz
    · exact off x hx hn
    have hne : x ≠ 0 := by
      have e := into_ne L.i (outof L.i x)
      rwa [into_outof hx.1] at e
    let f (v : V 3) := tx (x 0) v
    have tf : Tendsto f (𝓝[≠] 0) (𝓝 x) := by
      have f0 : f 0 = x := by unfold f; rw [← hz, tx_sp]
      rw [← f0]
      exact ContinuousAt.continuousWithinAt (continuousAt_const.tx continuousAt_id)
    apply tendsto_nhds_unique ((h.cont _ hne).tendsto.comp tf)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin, tf.eventually ((L.S.isOpen_core _ _).mem_nhds hx)]
      with v hv hm
    exact (off _ hm (by simpa [f] using hv)).symm
  intro y hyv hn
  obtain ⟨t, ht, g, rfl⟩ := (L.H.core_domain _ _ hn).mp hyv
  exact L.core_y h hd (le_of_lt ht) g

end Lane

section
variable {d : ℝ → ℝ} {a : SO → ℝ} {U : Light} {S : Box}
  {T : V 4 → Mat 4 4} {n : ℕ}

theorem Paint.poly [PlayAPI] (h : Paint S d a U T) (H : S.High 6) (ha : APoly n a)
    (hd : ∀ e, 1 < |e| → d e = 0) {x : V 4} (hx : x ≠ 0) :
    APoly n (fun g : SO => pull (T (SO.spin g *ᵥ x)) (SO.spin g)) := by
  rcases eq_or_ne (sp x) 0 with hx0 | hx0
  · obtain ⟨i, hi⟩ := H.cover_axis hx hx0
    have tx0 : T x = 0 := Lane.core ⟨S, H, i⟩ h hd (hi _)
    refine (IsPoly.const 0).congr (fun g => ?_)
    have e : SO.spin g *ᵥ x = x := by
      rw [SO.spin_mulVec, hx0, mulVec_zero, ← hx0, tx_sp]
    rw [e, tx0, zero_pull]
  · obtain ⟨i, hi⟩ := H.cover hx
    obtain ⟨t, ht, g, rfl⟩ := (H.core_domain _ _ hx0).mp hi
    exact Lane.poly_spin ⟨S, H, i⟩ h ha ht g

end

/-! ## Projection

The solver operates on a pair of real stresses (for real
and imaginary parts), projecting to its abstract source space.
We need only that this is a continuous linear operation on
frame functions, hence depends on finitely many frames. -/

section Finite
variable {E F I : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] (L : (I → E) →L[ℝ] F)

lemma finite_dep :
    ∃ S : Set I, S.Finite ∧ ∃ P : (S → E) →L[ℝ] F, ∀ f, L f = P (fun i => f i) := by
  classical
  have h : {x | ‖L x‖ < 1} ∈ 𝓝 (0 : I → E) :=
    L.continuous.continuousAt.norm.eventually (gt_mem_nhds (by simp))
  rw [nhds_pi] at h
  obtain ⟨S, hS, t, ht, sub⟩ := Filter.mem_pi.mp h
  have ker (x) (hx : ∀ i ∈ S, x i = 0) : L x = 0 := by
    by_contra hn
    have hp := norm_pos_iff.mpr hn
    have hm : ‖L (‖L x‖⁻¹ • x)‖ < 1 := sub fun i hi => by
      rw [Pi.smul_apply, hx i hi, smul_zero]
      exact mem_of_mem_nhds (ht i)
    rw [map_smul, norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_cancel₀ hp.ne'] at hm
    exact lt_irrefl _ hm
  let P : (S → E) →L[ℝ] (I → E) := .pi fun i => if h : i ∈ S then .proj ⟨i, h⟩ else 0
  refine ⟨S, hS, L.comp P, fun f => ?_⟩
  rw [ContinuousLinearMap.comp_apply, ← sub_eq_zero, ← map_sub]
  exact ker _ fun i hi => by simp [P, hi]

lemma cd_project {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {f : X → I → E} (hf : ∀ i, ContDiff ℝ ∞ (fun x => f x i)) :
    ContDiff ℝ ∞ (fun x => L (f x)) := by
  obtain ⟨S, hS, P, hP⟩ := finite_dep L
  let := hS.fintype
  simp_rw [hP]
  exact P.contDiff.comp (contDiff_pi.mpr fun _ => hf _)

lemma integral_project [CompleteSpace E] [CompleteSpace F]
    {f : ℝ → I → E} {μ : Measure ℝ}
    (hf : ∀ i, Integrable (fun x => f x i) μ) :
    L (fun i => ∫ x, f x i ∂μ) = ∫ x, L (f x) ∂μ := by
  obtain ⟨S, hS, P, hP⟩ := finite_dep L
  let := hS.fintype
  simp_rw [hP]
  rw [P.integral_comp_comm (integrable_pi_iff.mpr fun _ => hf _)]
  exact congrArg P (funext fun i => (eval_integral (fun j => hf _) i).symm)

end Finite

namespace Lane

variable (L : Lane) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (P : (SO → Fin 2 → Mat 4 4) →L[ℝ] E)

def packetProjection (a : Fin 2 → SO → ℝ) (k : Keys) (z : ℝ) :=
  P (fun g i => L.packet (a i) k z g)

/-- Projected packet at true z argument. -/
def delivery (a : Fin 2 → SO → ℝ) (k : Keys) :=
  L.packetProjection P a k k.2.2.1

def reading (T : Fin 2 → V 4 → Mat 4 4) (y : ℝ) :=
  P (fun g i => L.panel.read (T i) (0, y) g)

variable {a : Fin 2 → SO → ℝ} {n : ℕ}

theorem cd_packetProjection (ha : ∀ i, APoly n (a i)) {z : Keys → ℝ}
    (hz : ContDiff ℝ ∞ z) :
    ContDiff ℝ ∞ (fun k => L.packetProjection P a k (z k)) := by
  refine cd_project _ (fun g => contDiff_pi.mpr (fun i => contDiff_iff_contDiffAt.mpr
    (fun k => L.cd_packet (ha i) contDiffAt_id hz.contDiffAt g)))

theorem receives [PlayAPI] [CompleteSpace E] {d : ℝ → ℝ} {T : Fin 2 → V 4 → Mat 4 4}
    (h : ∀ i, ∃ U, Paint L.S d (a i) U (T i))
    (ht : ContinuousOn (L.reading P T) L.track)
    {s : Steer.Pulse} (hp : s.p = L.weight)
    {t} (hd : ∀ e, d (L.turn * e) = s.d (e / s.w t)) :
    L.Receives s t (fun k => L.packetProjection P a k k.2.2.1) (L.reading P T) := by
  choose U h using h
  refine ⟨ht, fun y hy => ?_⟩
  have hv := L.track_lt hy
  let f z g i := L.spoke (U i) y z g
  have hg g i : Integrable (fun z => f z g i) (volume.restrict (Ioi 0)) :=
    (L.integrate (h i) hv g).1
  refine ⟨fun z => P (f z), P.continuous.comp (continuous_pi fun g =>
    continuous_pi fun i => L.continuous_spoke (h i) hv g), ?_, ?_⟩
  · rw [← integral_project P (fun g => integrable_pi_iff.mpr (hg g))]
    exact congrArg P (funext fun g => funext fun i =>
      (L.integrate (h i) hv g).2.trans (eval_integral (hg g) i).symm)
  · intro e z C hz he hc
    rw [Steer.Pulse.dose, hp, ← hd, packetProjection, ← map_smul]
    exact congrArg P (funext fun g => funext fun i => L.spoke_eq (h i) hv hz he hc g)

end Lane

/-! ## Two-sided steering

Interface the payload calculation with a linear solver by a comparison
estimate against collar trials. Given a linear subspace of
attainable responses on both sides, we show it is full by probes
testing any putative dual constraint. We must use the *same*
launches on both sides, so this is an independence statement.
-/

abbrev Pairing (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  (SO → Fin 2 → Mat 4 4) →L[ℝ] E

def Legal (m : ℕ) (a : Fin 2 → SO → ℝ) : Prop := ∀ i, APoly m (a i)

def lane {S : Box} (H : S.High 6) (i : Bool) : Lane := ⟨S, H, i⟩

variable {E M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup M] [NormedSpace ℝ M]
  [NormedAddCommGroup N] [NormedSpace ℝ N]

/-- Response kernel and sensor. `E`: stress projection. `M`: state. `N`: readings. -/
structure Device (E M N : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup M] [NormedSpace ℝ M]
  [NormedAddCommGroup N] [NormedSpace ℝ N] where
  B : ℝ → E →L[ℝ] M
  sensor : M →L[ℝ] N

/-- Control requirement on response kernel: any nonzero
dual reading can be focused by choice of angular test. -/
structure Device.Ready (D : Device E M N) (L : Lane) (P : Pairing E) (m : ℕ) (δ : ℝ) : Prop where
  collar : L.Collar δ
  cB : ∀ y ∈ L.band δ, ContDiffAt ℝ 6 D.B y
  focus (p : N →L[ℝ] ℝ) : p ≠ 0 → ∃ a j, Legal m a ∧ j ≤ 2 ∧
    Focus j (fun v => p (D.sensor (L.tap D.B (L.delivery P a) v)))

variable {S : Box}

/-- Solver condition: for painted forcings of angular degree ≤m
from label probes supported close to zero energy, horizon readings
belonging to V can be obtained close to trial predictions. -/
def Access (H : S.High 6) (P : Pairing E) (m : ℕ) (δ : ℝ) (D : Bool → Device E M N)
    (V : Submodule ℝ (Bool → N)) : Prop :=
  ∃ C : Bool → ℝ, ∀ a, Legal m a → ∀ d : ℝ → ℝ, ContDiff ℝ ∞ d →
    (∀ x, d x ≠ 0 → |x| ≤ 1 / 4) →
    ∃ T, (∀ i, ∃ U, Paint S d (a i) U (T i)) ∧
      (∀ i, ContinuousOn ((lane H i).reading P T) (lane H i).track) ∧
      ∀ R : ℝ, 0 ≤ R → ∀ W : Bool → M,
        (∀ i, (lane H i).Fired δ (D i).B ((lane H i).reading P T) (W i) R) →
        ∃ v ∈ V, ∀ i, ‖v i - (D i).sensor (W i)‖ ≤ C i * R

namespace Access

lemma weight_ge (L : Lane) : 10 ≤ L.weight := by
  have h := L.H.small L.i
  unfold Lane.weight Pair.Small at *
  push_cast at h
  rarith [h]

lemma turn_sq (L : Lane) : L.turn * L.turn = 1 := by
  rw [← sq, ← sq_abs, L.abs_turn, one_pow]

def OffGrid (L : Lane) := ∀ n : ℕ, L.weight ≠ n

/-- Match the moment tests on both sides. The half-moment is
nonzero on side i; if its weight is noninteger, the other side
can be kept silent up to the error cost. -/
lemma pulses (H : S.High 6) (i : Bool) (k₀ : ℕ)
    (hw : |(lane H false).weight - (lane H true).weight| ≤ 1) :
    ∃ s : Bool → Steer.Pulse, (∀ j, (s j).p = (lane H j).weight) ∧
      (∀ j, (s j).N = (s i).N) ∧
      (∀ j x, (s j).d ((lane H j).turn * x) = (s i).d ((lane H i).turn * x)) ∧
      part ((s i).p + k₀) (s i).d ≠ 0 ∧
      (OffGrid (lane H i) → ∀ x, 0 < x → (s (!i)).d x = 0) := by
  let w j := (lane H j).weight
  let r := w false + 5
  obtain ⟨k, hk⟩ := exists_nat_gt (r ^ 2)
  have h10 (j) : 10 ≤ w j := weight_ge _
  obtain ⟨d, hd, hp, hs⟩ := exists_cancel
    (show 0 ≤ w i + k₀ by rarith [h10 i, Nat.cast_nonneg (α := ℝ) k₀]) k
  let m j := (lane H i).turn * (lane H j).turn
  have hlim j : w j + 4 ≤ r ∧ r ≤ w j + 6 := by
    change |w false - w true| ≤ 1 at hw
    unfold r
    cases j <;> constructor <;> rarith [abs_le.mp hw]
  let s (j) : Steer.Pulse :=
    ⟨w j, fun x => d (m j * x), k, r, h10 j,
      hd.reorient (by unfold m; rw [abs_mul, Lane.abs_turn,
        Lane.abs_turn, one_mul]), hk.le, (hlim j).1, (hlim j).2⟩
  have si : (s i).d = d := by simp [s, m, turn_sq]
  refine ⟨s, fun _ => rfl, fun _ => rfl, fun j x => ?_, ?_, ?_⟩
  · rw [si]
    change d ((_ * _) * (_ * x)) = _
    rw [mul_assoc, ← mul_assoc _ _ x, turn_sq, one_mul]
  · rw [si]
    exact hp
  · intro hn x hx
    have hni : ∀ n : ℕ, (n : ℝ) ≠ w i + k₀ := by
      intro n he
      apply hn (n - k₀)
      have h2 : k₀ ≤ n := by exact_mod_cast (show (k₀ : ℝ) ≤ n by rarith [h10 i, he])
      rw [Nat.cast_sub h2, he, add_sub_cancel_right]
    by_contra h
    have hm : m (!i) = -1 := by cases i <;> norm_num [m, lane, Lane.turn, Lane.σ, Box.sign]
    exact (mul_neg_of_neg_of_pos (hm.trans_lt (by norm_num)) hx).not_gt (hs hni _ h)

variable {m : ℕ}
variable {H : S.High 6} {P : Pairing E} {δ : ℝ} {D : Bool → Device E M N}
  {V : Submodule ℝ (Bool → N)} [PlayAPI]
  [CompleteSpace E] [CompleteSpace M]

/-- Probe output: trial predictions and nearby attainable readings on both sides. -/
lemma fire_both (ha : Access H P m δ D V)
    (hr : ∀ j, (D j).Ready (lane H j) P m δ)
    {a : Fin 2 → SO → ℝ} (hla : Legal m a)
    {i : Bool} {s : Bool → Steer.Pulse}
    (hp : ∀ j, (s j).p = (lane H j).weight) (hs : ∀ j, (s j).N = (s i).N)
    (hd : ∀ j x, (s j).d ((lane H j).turn * x) = (s i).d ((lane H i).turn * x)) :
    ∃ w : Bool → ℝ → M, ∃ C : Bool → ℝ,
      (∀ j, Trial.Detects (s j) ((lane H j).tap (D j).B ((lane H j).delivery P a)) (w j)) ∧
      ∀ᶠ t in 𝓝[>] 0,
        (∀ j, (∀ x, 0 < x → (s j).d x = 0) → w j t = 0) ∧
        ∃ v ∈ V, ∀ j, ‖v j - (D j).sensor (w j t)‖ ≤ C j * (s i).err t := by
  let L := lane H
  choose w R hR hlim hf using fun j =>
    (L j).fire (s j) (hr j).collar (hr j).cB
      ((L j).cd_packetProjection P hla contDiff_snd.snd.fst)
  obtain ⟨C, hC⟩ := ha
  let r := max (R false) (R true)
  have hr' (j) : R j ≤ r := by cases j <;> simp [r]
  have h0 := (hR i).trans (hr' i)
  refine ⟨w, fun j => C j * r, hlim, ?_⟩
  filter_upwards [eventually_all.mpr hf, self_mem_nhdsWithin,
    (s i).w_tendsto.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))]
    with t ht ht0 hw
  refine ⟨fun j => (ht j).1, ?_⟩
  -- One common launch profile.
  let d x := (s i).d ((L i).turn * x / (s i).w t)
  have ds x (hx : d x ≠ 0) : |x| ≤ 1 / 4 := by
    have h := (s i).support ht0 hx
    rw [abs_mul, (L i).abs_turn, one_mul] at h
    exact h.trans hw.le
  obtain ⟨T, hT, hc, hW⟩ := hC _ hla d
    ((s i).hd.cd.comp ((contDiff_const.mul contDiff_id).div_const _)) ds
  have ds' j e : d ((lane H j).turn * e) = (s j).d (e / (s j).w t) := by
    have eq : (s j).w t = (s i).w t := by
      simp only [Steer.Pulse.w, Steer.Pulse.r, hs j]
    unfold d L
    rw [mul_div_assoc, ← hd j, ← mul_div_assoc, ← mul_assoc, turn_sq, one_mul, eq]
  -- Now the predictions are realized by trials. Use Access.
  have hf := fun j =>
    (ht j).2 _ ((L j).receives P hT (hc j) (hp j) (ds' j))
  obtain ⟨v, hv, b⟩ := hW _ (mul_nonneg h0 ((s i).err_pos ht0).le) (fun j => w j t)
    (fun j => (hf j).mono (mul_le_mul (hr' j)
      (by simp only [Steer.Pulse.err, Steer.Pulse.r, hs j]; exact le_rfl)
      ((s j).err_pos ht0).le h0))
  exact ⟨v, hv, fun j => by rw [mul_assoc]; exact b j⟩

omit [PlayAPI] in
lemma singles {X : Type*} [AddZeroClass X] (i : Bool) (v : Bool → X) :
    Pi.single (!i) (v (!i)) + Pi.single i (v i) = v := by
  funext j
  cases i <;> cases j <;> simp

variable (ha : Access H P m δ D V)
  (hr : ∀ j, (D j).Ready (lane H j) P m δ)
  (hw : |(lane H false).weight - (lane H true).weight| ≤ 1)

include ha hr hw

/-- An annihilator must vanish on this side if
its weight is noninteger, or if we already have vanishing
on the other side.

Otherwise, focus that side of the annihilator with some test packet,
then match the probe pulses on both sides, with appropriate half-moment
on this side. Hence the pairing with the predictions on this side cannot
be of the error size. But it is: indeed, both predictions together
approximate an attainable reading, and the other-side prediction has
zero pairing (it vanishes or we have the other side already). -/
lemma one (ℓ : (Bool → N) →L[ℝ] ℝ) (hℓ : ∀ x ∈ V, ℓ x = 0)
    (i : Bool) (hi : OffGrid (lane H i) ∨ ∀ x, ℓ (Pi.single (!i) x) = 0)
    (x : N) : ℓ (Pi.single i x) = 0 := by
  let p := ℓ.comp (ContinuousLinearMap.single ℝ _ i)
  by_contra ne
  have pne : p ≠ 0 := fun h => ne (DFunLike.congr_fun h x)
  obtain ⟨a, k, hla, hk, test⟩ := (hr i).focus p pne
  obtain ⟨s, hp, hs, hd, hf, hz⟩ := pulses H i k hw
  obtain ⟨w, C, detect, near⟩ := fire_both ha hr hla hp hs hd
  let c := max (C false) (C true)
  refine detect i (p.comp (D i).sensor) k hk test hf (‖ℓ‖ * c) ?_
  filter_upwards [near, self_mem_nhdsWithin] with t ht ht0
  let u j := (D j).sensor (w j t)
  have sub : ℓ (Pi.single (!i) (u (!i))) = 0 := by
    rcases hi with hi | hi
    · simp [u, ht.1 _ (hz hi)]
    exact hi _
  obtain ⟨v, hv, hb⟩ := ht.2
  have b : ‖u - v‖ ≤ c * (s i).err t := by
    rw [norm_sub_rev, pi_norm_le_iff_of_nonempty]
    exact fun j => (hb j).trans (mul_le_mul_of_nonneg_right
      (by cases j <;> simp [c]) ((s i).err_pos ht0).le)
  have eq : ℓ (u - v) = ℓ (Pi.single i (u i)) := by
    rw [map_sub, hℓ v hv, sub_zero]
    exact (congrArg ℓ (singles i u).symm).trans (by rw [map_add, sub, zero_add])
  change ‖ℓ (Pi.single i (u i))‖ ≤ _
  rw [← eq, mul_assoc]
  exact (ℓ.le_opNorm _).trans (mul_le_mul_of_nonneg_left b (norm_nonneg _))

/-- Two-sided steering conclusion. -/
theorem full [FiniteDimensional ℝ N]
    {i : Bool} (hi : ∀ n : ℕ, (lane H i).weight ≠ n)
    (x : Bool → N) : x ∈ V := by
  apply (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff ..).mp
  intro f hf
  let ℓ : (Bool → N) →L[ℝ] ℝ := f.toContinuousLinearMap
  have hℓ : ∀ v ∈ V, ℓ v = 0 := (Submodule.mem_dualAnnihilator ..).mp hf
  have h := one ha hr hw ℓ hℓ i (Or.inl hi)
  have g := one ha hr hw ℓ hℓ (!i) (Or.inr (by rwa [Bool.not_not]))
  change ℓ x = 0
  rw [← singles i x, map_add, g, h, add_zero]

end Access

end Packets

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Steer
