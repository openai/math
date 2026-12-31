module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.Scri.ShellProfileAPI
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.Scri.Calculus
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.APSpinRep
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.CR
-- Complex products in apring.
import all Mathlib.Basic.Complex.Basic

/-!
# Pulse profiles and their angular momentum

We prescribe the energy and rotational moment of a short pulse as
in “Producing rotation with a short pulse / Prescribing energy and
angular momentum”, here in AP spin-weighted notation.

At unit lapse, we want the mass increase constant and, when starting
from rest mass, the third Weyl component at pulse end a positive
multiple (up to the cubic scaling in stretched gauge) of a prescribed
axial one-form. Integrating its evolution equation at scri, this is
achieved with five additive moment prescriptions on the spin-two shear S
(`Packet`):

* mean of S zero;
* integral of |S'|² given;
* centered moment of |S'|² zero;
* integral of S times conjugate S' zero;
* work (integral of S times conjugate eth S') a negative multiple
  of the axial form.

Indeed the first four make the integral of the second Weyl component
constant on the sphere, so its angular derivative does not contribute.
Then only the work contributes. See `Packet.third`.

For the construction, take a real time-tone g of mean zero, normalized
by ∫(g')²=1. With smooth spin-two polarization F, the basic packet
S = F (a g' + b g) has work |F|² (a db - b da), in dyad components.
Use two polarizations forming a square partition of unity, and first use
two such packets, with a,b linear on the sphere, to prescribe exactly
the rotational work. Then filler packets (a=0) to balance the total and
centered moments without changing work; their required squared
amplitudes are positive by taking target total energy large. Finally
scale everything down or up by a constant.

Time is pulse-local. We use fully quiet margins; no initial-front shape
is needed from this profile. In particular there's no need for a piece
prescribed to be nonzero all the way near time zero.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation

set_option autoImplicit false

noncomputable section

section
namespace Pulse.AP.Scri.Packets
open SmoothBranching

open Set Filter
open scoped Topology ContDiff ComplexConjugate SmoothBranching.FastInstances

/-! ## Average over the pulse -/

section

open MeasureTheory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A continuous function with given integral on the unit interval. -/
structure Avg (f : ℝ → E) (a : E) : Prop where
  cont : Continuous f
  eq : ∫ t in (0:ℝ)..1, f t = a

namespace Avg

variable {f g : ℝ → E} {a b : E}

lemma congr (h : Avg f a) (h₁ : ∀ t, g t = f t) (h₂ : b = a) : Avg g b := by
  rw [funext h₁, h₂]; exact h

lemma cong (h : Avg f a) (h₁ : ∀ t, g t = f t) : Avg g a := h.congr h₁ rfl

lemma val (h : Avg f a) (h₂ : b = a) : Avg f b := h.congr (fun _ => rfl) h₂

lemma unique (h : Avg f a) (g : Avg f b) : a = b := h.eq.symm.trans g.eq

lemma of_cont (h : Continuous f) : Avg f (∫ t in (0:ℝ)..1, f t) := ⟨h, rfl⟩

lemma const [CompleteSpace E] (a : E) : Avg (fun _ => a) a :=
  ⟨continuous_const, by rw [intervalIntegral.integral_const, sub_zero, one_smul]⟩

lemma of_deriv [CompleteSpace E] (F : ℝ → E) (hd : ∀ t, HasDerivAt F (f t) t)
    (hc : Continuous f) : Avg f (F 1 - F 0) :=
  ⟨hc, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
    (hc.intervalIntegrable _ _)⟩

lemma ii (h : Avg f a) : IntervalIntegrable f volume 0 1 := h.cont.intervalIntegrable _ _

lemma add (hf : Avg f a) (hg : Avg g b) : Avg (fun t => f t + g t) (a+b) :=
  ⟨hf.cont.add hg.cont, by rw [intervalIntegral.integral_add hf.ii hg.ii, hf.eq, hg.eq]⟩

lemma sub (hf : Avg f a) (hg : Avg g b) : Avg (fun t => f t - g t) (a-b) :=
  ⟨hf.cont.sub hg.cont, by rw [intervalIntegral.integral_sub hf.ii hg.ii, hf.eq, hg.eq]⟩

lemma smul (h : Avg f a) (c : ℝ) : Avg (fun t => c • f t) (c • a) :=
  ⟨continuous_const.smul h.cont, by rw [intervalIntegral.integral_smul, h.eq]⟩

lemma const_mul {𝕜 : Type*} [RCLike 𝕜] {f : ℝ → 𝕜} {a : 𝕜} (h : Avg f a) (c : 𝕜) :
    Avg (fun t => c * f t) (c * a) :=
  ⟨continuous_const.mul h.cont, by rw [intervalIntegral.integral_const_mul, h.eq]⟩

lemma ofReal {f : ℝ → ℝ} {a : ℝ} (h : Avg f a) :
    Avg (fun t => (f t : ℂ)) (a : ℂ) :=
  ⟨Complex.continuous_ofReal.comp h.cont, by rw [intervalIntegral.integral_ofReal, h.eq]⟩

lemma «conj» {f : ℝ → ℂ} {a : ℂ} (h : Avg f a) :
    Avg (fun t => conj (f t)) (conj a) := by
  have g := Complex.conjCLE.toContinuousLinearMap.intervalIntegral_comp_comm h.ii
  rw [h.eq] at g
  exact ⟨h.cont.star, g⟩

end Avg

end

/-! ## Packets: additive moments -/

section

/-- Smoothness off zero spinor. -/
def Reg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : Sky → E) : Prop :=
  ∀ p : Sky, p.2 ≠ 0 → ContDiffAt ℝ ∞ f p

/-- Flux in the untilted gauge. -/
def power (H : Beam) (p : Sky) : ℝ := Complex.normSq (dvS H p)

structure Moments (H : Beam) (u : Q) (e d : ℝ) (j : ℂ) : Prop where
  mean : Avg (fun v => H (v, u)) 0
  total : Avg (fun v => power H (v, u)) e
  center : Avg (fun v => (v - 1/2) * power H (v, u)) d
  polar : Avg (fun v => H (v, u) * conj (dvS H (v, u))) 0
  work : Avg (fun v => H (v, u) * conj (dz (dvS H) (v, u))) j

/-- Packet supported in U with prescribed moments. The work controls
the angular-momentum aspect if total and center are constant in angle. -/
structure Packet (U : Set ℝ) (H : Beam) (E D : Q → ℝ) (J : Q → ℂ) : Prop where
  quiet (v) : v ∉ U → ∀ᶠ t in 𝓝 v, ∀ u, H (t, u) = 0
  reg : Reg H
  weight : Weight 2 H
  atU {u} : u ≠ 0 → Moments H u (E u) (D u) (J u)

variable {U V : Set ℝ} {H K : Beam} {u : Q} {E D E' D' : Q → ℝ} {J J' : Q → ℂ}

lemma Packet.adjust (h : Packet U H E D J) (sub : U ⊆ V)
    (he : ∀ u, u ≠ 0 → E' u = E u ∧ D' u = D u ∧ J' u = J u) :
    Packet V H E' D' J' := by
  refine ⟨fun v hv => h.quiet v (fun e => hv (sub e)), h.reg, h.weight, fun {u} hu => ?_⟩
  obtain ⟨a, b, c⟩ := he u hu
  rw [a, b, c]
  exact h.atU hu

def triple (H : Beam) (p : Sky) : ℂ × ℂ × ℂ :=
  (H p, dvS H p, dz (dvS H) p)

lemma triple_zero (p : Sky) : triple 0 p = 0 := by
  have d : dvS (0 : Beam) = 0 := by ext1; simp [dvS]
  rw [triple, d, show dz 0 p = 0 from dz_time (fun _ => 0) p]
  rfl

lemma triple_congr {p : Sky} (h : H =ᶠ[𝓝 p] K) : triple H p = triple K p := by
  have hd : dvS H =ᶠ[𝓝 p] dvS K :=
    h.eventuallyEq_nhds.mono (fun _ => dvS_congr)
  rw [triple, h.self_of_nhds, hd.self_of_nhds, dz_congr hd]
  rfl

lemma Packet.near_zero (h : Packet U H E D J) {p : Sky} (hp : p.1 ∉ U) :
    H =ᶠ[𝓝 p] 0 :=
  ((continuous_fst.tendsto p).eventually (h.quiet _ hp)).mono (fun q h => h q.2)

lemma density_add (h : Packet U H E D J) (k : Packet V K E' D' J')
    (d : Disjoint U V) (p : Sky) {A : Type*} [AddMonoid A] (F : ℂ × ℂ × ℂ → A)
    (fz : F 0 = 0) :
    F (triple (H+K) p) = F (triple H p) + F (triple K p) := by
  by_cases hp : p.1 ∈ U
  · have a := k.near_zero (p := p) (disjoint_left.mp d hp)
    rw [triple_congr (H := H+K) a.add_left, add_zero, triple_congr a, triple_zero, fz, add_zero]
  · have a := h.near_zero hp
    rw [triple_congr (H := H+K) a.add_right, zero_add, triple_congr a, triple_zero, fz, zero_add]

lemma Packet.add (h : Packet U H E D J) (k : Packet V K E' D' J') (d : Disjoint U V) :
    Packet (U ∪ V) (H+K) (E+E') (D+D') (J+J') := by
  refine ⟨?_, fun p hp => (h.reg p hp).add (k.reg p hp), h.weight.add k.weight,
    fun {u} hu => ?_⟩
  · intro v hv
    filter_upwards [h.quiet v (fun e => hv (.inl e)), k.quiet v (fun e => hv (.inr e))]
      with t a b u
    rw [Pi.add_apply, a, b, add_zero]
  · have a := h.atU hu
    have b := k.atU hu
    exact
      { mean := (a.mean.add b.mean).val (add_zero _).symm
        total := (a.total.add b.total).cong (fun v => density_add h k d (v, u)
          (fun x => Complex.normSq x.2.1) (map_zero _))
        center := (a.center.add b.center).cong (fun v => density_add h k d (v, u)
          (fun x => (v - 1/2) * Complex.normSq x.2.1) (by simp))
        polar := (a.polar.add b.polar).congr (fun v => density_add h k d (v, u)
          (fun x => x.1 * conj x.2.1) (zero_mul _)) (add_zero _).symm
        work := (a.work.add b.work).cong (fun v => density_add h k d (v, u)
          (fun x => x.1 * conj x.2.2) (zero_mul _)) }

lemma power_smul (H : Beam) (c : ℝ) (p : Sky) :
    power (c • H) p = c^2 * power H p := by
  rw [power, dvS_smul, Complex.real_smul, map_mul, Complex.normSq_ofReal, sq]
  rfl

lemma Packet.scale (h : Packet U H E D J) (c : ℝ) :
    Packet U (c • H) (fun u => c^2 * E u) (fun u => c^2 * D u)
      (fun u => (c:ℂ)^2 * J u) := by
  refine ⟨?_, fun p hp => (contDiffAt_const (c := c)).smul (h.reg p hp),
    h.weight.smul c, fun {u} hu => ?_⟩
  · intro v hv
    filter_upwards [h.quiet v hv] with t ht u
    rw [Pi.smul_apply, ht, smul_zero]
  · have a := h.atU hu
    constructor
    · exact (a.mean.smul c).val (smul_zero _).symm
    · exact (a.total.const_mul (c^2)).cong (fun v => power_smul H c _)
    · apply (a.center.const_mul (c^2)).cong
      intro v
      rw [power_smul, mul_left_comm]
    · refine (a.polar.const_mul ((c:ℂ)^2)).congr (fun v => ?_) (mul_zero _).symm
      rw [dvS_smul, Pi.smul_apply, Complex.real_smul, Complex.real_smul,
        map_mul, Complex.conj_ofReal, sq, mul_mul_mul_comm]
    · have d : dvS (c • H) = c • dvS H := funext (dvS_smul c H)
      refine (a.work.const_mul ((c:ℂ)^2)).cong (fun v => ?_)
      rw [d, dz_smul, Pi.smul_apply, Complex.real_smul, Complex.real_smul,
        map_mul, Complex.conj_ofReal, sq, mul_mul_mul_comm]

/-- Copy from a fixed nonzero frame to the dummy angle zero. This keeps
the moments and gives literal energy equality at every argument. -/
lemma Packet.copy {c : ℝ} (h : Packet U H (fun _ => c) D J) :
    ∃ K, Packet U K (fun _ => c) D J ∧ ∀ u, energy level K u = c := by
  classical
  obtain ⟨z, hz⟩ := exists_ne (0 : Q)
  let r (u : Q) := if u = 0 then z else u
  let K (p : Sky) := H (p.1, r p.2)
  have eq (p : Sky) (hp : p.2 ≠ 0) : K p = H p := by simp [K, r, hp]
  have near (p : Sky) (hp : p.2 ≠ 0) : K =ᶠ[𝓝 p] H :=
    ((continuous_snd.tendsto p).eventually (eventually_ne_nhds hp)).mono eq
  refine ⟨K, ⟨?_, fun p hp => (h.reg p hp).congr_of_eventuallyEq (near p hp),
    fun v => (h.weight v).congr (fun u hu => (eq (v, u) hu).symm), fun {u} hu => ?_⟩, ?_⟩
  · exact fun v hv => (h.quiet v hv).mono (fun _ ht u => ht (r u))
  · have a := h.atU hu
    have d (v) := dvS_congr (near (v, u) hu)
    have t (v) : power K (v, u) = power H (v, u) := congrArg _ (d v)
    constructor
    · exact a.mean.cong (fun v => eq _ hu)
    · exact a.total.cong t
    · exact a.center.cong (fun v => by rw [t])
    · exact a.polar.cong (fun v => by rw [eq (v, u) hu, d])
    · exact a.work.cong (fun v => congrArg (fun x => x.1 * conj x.2.2)
        (triple_congr (near (v, u) hu)))
  · intro u
    have hu : r u ≠ 0 := by unfold r; split <;> assumption
    simp only [energy, flux, dot_level, tilt_level, one_mul]
    exact (h.atU hu).total.eq

lemma Packet.profile (h : Packet (Ioo 0.4 0.6) H E D J) : Profile H :=
  ⟨fun v hv => (h.quiet v hv).self_of_nhds, h.weight, h.reg⟩

end

/-! ## Integrals and angle derivatives -/

section
open SmoothBranching.Extensions

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {p : Sky} {u : Q}
  {f : Sky → E} {H : Beam}

lemma Reg.diff (h : Reg f) (hp : p.2 ≠ 0) : DifferentiableAt ℝ f p :=
  (h p hp).differentiableAt (by simp)

lemma Reg.cont (h : Reg f) (hu : u ≠ 0) : Continuous (fun v => f (v, u)) :=
  continuous_iff_continuousAt.mpr (fun v =>
    (h (v, u) hu).continuousAt.comp (f := fun v => (v, u))
      (continuousAt_id.prodMk_nhds continuousAt_const))

lemma Reg.hd (h : Reg f) (hu : u ≠ 0) (v : ℝ) :
    HasDerivAt (fun v => f (v, u)) (dvS f (v, u)) v :=
  hd_dvS (p := (v, u)) (h.diff hu)

lemma Reg.dv (h : Reg f) : Reg (dvS f) :=
  fun p hp => cd_dvS (h p hp)

lemma Reg.eth_reg (h : Reg H) : Reg (dz H) :=
  fun p hp => cd_dz (h p hp)

lemma Reg.power_reg (h : Reg H) : Reg (power H) :=
  fun p hp => spinContDiff_normSq.contDiffAt.comp p (h.dv p hp)

def prim (f : Sky → E) (p : Sky) : E := ∫ v in 0..p.1, f (v, p.2)

lemma prim_zero (f : Sky → E) (u : Q) : prim f (0, u) = 0 := intervalIntegral.integral_same

lemma Reg.primitive (h : Reg f) : Reg (prim f) :=
  fun p hp => contDiffAt_const.integral contDiffAt_fst
    (r₀ := fun z => f (z.2, z.1.2)) (fun v _ =>
      (h (v, p.2) hp).comp (f := fun z => (z.2, z.1.2)) (p, v)
        (contDiffAt_snd.prodMk contDiffAt_fst.snd)) (by simp)

lemma Reg.prim_hd [CompleteSpace E] (h : Reg f) (hu : u ≠ 0) (v) :
    HasDerivAt (fun t => prim f (t, u)) (f (v, u)) v :=
  ((h.cont hu).integral_hasStrictDerivAt 0 v).hasDerivAt

lemma Reg.dv_prim [CompleteSpace E] (h : Reg f) (hp : p.2 ≠ 0) :
    dvS (prim f) p = f p :=
  (h.prim_hd hp p.1).deriv

/-- If the integral is constant in angle, the angular derivative has
zero integral. Use the smooth primitive, commute derivatives, then FTC. -/
lemma Reg.integrate_dz (h : Reg H) {a : ℂ}
    (ha : ∀ u, u ≠ 0 → Avg (fun v => H (v, u)) a) (hu : u ≠ 0) :
    Avg (fun v => dz H (v, u)) 0 := by
  have le : 2 ≤ (∞ : ℕ∞ω) := WithTop.coe_le_coe.mpr (le_top (a := (2:ℕ∞)))
  have hd (v) : HasDerivAt (fun t => dz (prim H) (t, u)) (dz H (v, u)) v := by
    have e : dvS (prim H) =ᶠ[𝓝 (v, u)] H :=
      ((continuous_snd.tendsto (v, u)).eventually (eventually_ne_nhds hu)).mono
        (fun _ => h.dv_prim)
    have d := h.primitive.eth_reg.hd hu v
    rw [dvS_dz ((h.primitive (v, u) hu).of_le le), dz_congr e] at d
    exact d
  refine (Avg.of_deriv _ hd (h.eth_reg.cont hu)).val ?_
  have e₀ : dz (prim H) (0, u) = 0 :=
    (eth_congr (.of_forall (prim_zero H))).trans (eth_const _ _)
  have e₁ : dz (prim H) (1, u) = 0 :=
    (eth_congr ((eventually_ne_nhds hu).mono (fun _ hv => (ha _ hv).eq))).trans
      (eth_const _ _)
  rw [e₁, e₀, sub_self]

lemma Reg.integrate_dzBar (h : Reg H) {a : ℂ}
    (ha : ∀ u, u ≠ 0 → Avg (fun v => H (v, u)) a) (hu : u ≠ 0) :
    Avg (fun v => dzBar H (v, u)) 0 := by
  have g : Reg (fun p => conj (H p)) := fun p hp => cd_conj (h p hp)
  have d := g.integrate_dz (fun u hu => (ha u hu).conj) hu
  exact d.conj.congr (fun v => by rw [dz_conj, starRingEnd_self_apply]) (map_zero _).symm

lemma avg_primitive {f : Sky → ℝ} (h : Reg f) {e : ℝ} (hu : u ≠ 0)
    (m : Avg (fun v => f (v, u)) e) (d : Avg (fun v => (v - 1/2) * f (v, u)) 0) :
    Avg (fun v => prim f (v, u)) (e/2) := by
  have hd (v) : HasDerivAt (fun t => (t - 1/2) * prim f (t, u))
      (prim f (v, u) + (v - 1/2) * f (v, u)) v := by
    simpa only [one_mul] using! ((hasDerivAt_id' v).sub_const (1/2)).mul (h.prim_hd hu v)
  have g := Avg.of_deriv _ hd ((h.primitive.cont hu).add d.cont)
  have e₁ : prim f (1, u) = e := m.eq
  exact (g.sub d).congr (fun _ => (add_sub_cancel_right _ _).symm)
    (by rw [e₁, prim_zero]; ring)

end

/-! ## The third charge at the end of a pulse -/

section

variable {U : Set ℝ} {S : Beam} {μ : ℝ} {J : Q → ℂ} {u : Q}

lemma Packet.third (h : Packet U S (fun _ => μ) (fun _ => 0) J) (e m : ℝ) (hu : u ≠ 0) :
    (pay e level S 0 (fun _ => (m, 0, 0)) (1, u)).third = -(2 * (e:ℂ) * J u) := by
  have pw : flux level S = power S := by
    ext p
    rw [flux, tilt_level, dot_level, one_mul]
    rfl
  let ψ : Beam := fun p => weyl2 e level S p (m + prim (power S) p)
  have reg : Reg ψ := by
    simp only [ψ, weyl2, dot_level]
    intro p hp
    have r := h.reg
    exact (((contDiffAt_const (c := (e:ℂ)^2)).mul (cd_conj (r.eth_reg.eth_reg p hp))).sub
      ((r p hp).mul (cd_conj (r.dv p hp)))).add
      (cd_ofReal ((contDiffAt_const (c := m)).add (r.power_reg.primitive p hp)))
  have int (w) (hw : w ≠ 0) : Avg (fun v => ψ (v, w)) ((m + μ/2 : ℝ) : ℂ) := by
    simp only [ψ, weyl2, dot_level]
    have b := h.reg.eth_reg.integrate_dz (fun _ hz =>
      h.reg.integrate_dz (fun _ hx => (h.atU hx).mean) hz) hw
    have d := avg_primitive h.reg.power_reg hw (h.atU hw).total (h.atU hw).center
    exact (((b.conj.const_mul ((e:ℂ)^2)).sub (h.atU hw).polar).add
      ((Avg.const m).add d).ofReal).val (by simp)
  have a := reg.integrate_dzBar int hu
  have b := (a.const_mul (e:ℂ)).sub ((h.atU hu).work.const_mul (2*(e:ℂ)))
  have c : Avg (fun v => source e level S 2 (weyl1 e level S) ψ (v, u)) (-(2*e*J u)) := by
    refine b.congr (fun v => ?_) (by rw [mul_zero, zero_sub])
    rw [source, tilt_level, kick_level, mul_zero, zero_mul, add_zero, Complex.ofReal_one,
      one_mul, weyl1, dot_level, Nat.cast_ofNat, mul_mul_mul_comm]
  dsimp only [pay]
  rw [pw]
  exact (zero_add _).trans c.eq

lemma Packet.energy_mul {E D : Q → ℝ} (h : Packet (Ioo 0.4 0.6) S E D J)
    (L : Tilt) (hL : ∀ v ∈ Icc 0.4 0.6, L v = (1, 0)) (a : Q → ℝ) (u : Q) :
    energy L (fun p => a p.2 * S p) u = a u ^ 2 * energy level S u := by
  rw [energy, energy, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro v _
  have d : dvS (fun p => a p.2 * S p) (v, u) = a u * dvS S (v, u) :=
    dvS_const_mul (a u) S (v, u)
  dsimp only
  rw [flux, flux, tilt_level, one_mul, dot_level, dot, d]
  by_cases hv : v ∈ Ioo 0.4 0.6
  · have t : tilt L (v, u) = 1 := (tilt_congr (L' := level)
      (hL v (Ioo_subset_Icc_self hv))).trans (tilt_level _)
    rw [t, one_mul, Complex.ofReal_one, div_one, map_mul, Complex.normSq_ofReal, sq]
  · have eq : (fun t => S (t, u)) =ᶠ[𝓝 v] (fun _ => 0) :=
      (h.quiet v hv).mono (fun _ ht => ht u)
    have z : dvS S (v, u) = 0 := eq.deriv_eq.trans (deriv_const ..)
    simp [z]

lemma theory_of_packet
    (h : ∀ axis : V 3, ∃ (M : ℝ) (_ : 0 < M) (S : Beam),
      Packet (Ioo 0.4 0.6) S (fun _ => M) (fun _ => 0) (fun u => -axial axis u)) :
    ProfileTheory := by
  have p (axis : V 3) (μ : ℝ) (hμ : 0 < μ) :
      ∃ (c : ℝ) (_ : 0 < c) (H : Beam),
        Packet (Ioo 0.4 0.6) H (fun _ => μ) (fun _ => 0)
          (fun u => (c:ℂ)^2 * (-axial axis u)) ∧
        ∀ u, energy level H u = μ := by
    obtain ⟨M, hM, S, hs⟩ := h axis
    have hp := div_pos hμ hM
    have a := hs.scale (√(μ/M))
    simp only [Real.sq_sqrt hp.le, div_mul_cancel₀ _ hM.ne', mul_zero] at a
    exact ⟨_, Real.sqrt_pos.2 hp, a.copy⟩
  constructor
  · obtain ⟨c, _, H, a, b⟩ := p 0 1 one_pos
    refine ⟨H, a.profile, fun L hL f u => ?_⟩
    rw [a.energy_mul L hL, b, mul_one]
  · intro axis μ hμ
    obtain ⟨c, hc, H, a, b⟩ := p axis μ hμ
    refine ⟨2*c^2, mul_pos (by norm_num) (pow_pos hc _), H, a.profile, b, ?_⟩
    intro e m u hu
    have d := a.scale e
    simp only [mul_zero] at d
    rw [d.third _ _ hu, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_ofNat]
    ring

end

/-! ## Smoothness of packet costs -/

section

/-- Smooth scalar on the sphere. -/
structure Scalar (a : Q → ℝ) : Prop where
  cd {u} : u ≠ 0 → ContDiffAt ℝ ∞ a u
  spin : SpinZero a

variable {a b : Q → ℝ}

lemma Scalar.const (a : ℝ) : Scalar (fun _ => a) :=
  ⟨fun _ => contDiffAt_const, fun _ _ _ _ => rfl⟩

lemma Scalar.sub (ha : Scalar a) (hb : Scalar b) : Scalar (fun u => a u - b u) :=
  ⟨fun hu => (ha.cd hu).sub (hb.cd hu), fun c u hc hu =>
    congrArg₂ _ (ha.spin c u hc hu) (hb.spin c u hc hu)⟩

lemma Scalar.mul_const (ha : Scalar a) (c : ℝ) : Scalar (fun u => a u * c) :=
  ⟨fun hu => (ha.cd hu).mul contDiffAt_const, ha.spin.comp (· * c)⟩

lemma Scalar.div_const (ha : Scalar a) (c : ℝ) : Scalar (fun u => a u / c) :=
  ⟨fun hu => (ha.cd hu).div_const c, ha.spin.comp (· / c)⟩

lemma Scalar.sqrt (ha : Scalar a) (hp : ∀ u, u ≠ 0 → 0 < a u) :
    Scalar (fun u => √(a u)) :=
  ⟨fun hu => (ha.cd hu).sqrt (hp _ hu).ne', ha.spin.comp Real.sqrt⟩

lemma Scalar.bound (ha : Scalar a) :
    ∀ᶠ M in atTop, ∀ u, u ≠ 0 → a u < M := by
  obtain ⟨c, hc⟩ := (isCompact_qsq.image_of_continuousOn
    (f := a) (fun _ h => (ha.cd (ne_zero_of_qsq h)).continuousAt.continuousWithinAt)).bddAbove
  filter_upwards [eventually_gt_atTop c] with M hM u hu
  obtain ⟨z, hz, hq⟩ := exists_smul_qsq hu
  rw [← ha.spin z u hz hu]
  exact lt_of_le_of_lt (hc ⟨_, hq, rfl⟩) hM

lemma scalar_of_avg {f : Sky → ℝ} (h : Reg f)
    (hs : ∀ v, SpinZero (fun u => f (v, u)))
    (ha : ∀ u, u ≠ 0 → Avg (fun v => f (v, u)) (a u)) :
    Scalar a := by
  constructor
  · intro u hu
    have p := (h.primitive (1, u) hu).comp u (contDiffAt_const.prodMk contDiffAt_id)
    exact p.congr_of_eventuallyEq
      ((eventually_ne_nhds hu).mono (fun _ hz => (ha _ hz).eq.symm))
  · intro c u hc hu
    exact (ha _ (smul_ne_zero hc hu)).unique
      ((ha u hu).cong (fun v => hs v c u hc hu))

lemma Packet.costs {U : Set ℝ} {H : Beam} {E D : Q → ℝ} {J : Q → ℂ}
    (h : Packet U H E D J) : Scalar E ∧ Scalar D := by
  have s (v) : SpinZero (fun u => power H (v, u)) := by
    intro c u hc hu
    dsimp only [power]
    rw [h.weight.dvS.eq _ hc hu, map_mul, Complex.normSq_eq_norm_sq, norm_zpow,
      norm_rot hc, one_zpow, one_pow, one_mul]
  have r : Reg (fun p => (p.1 - 1/2) * power H p) :=
    fun p hp => (contDiffAt_fst.sub contDiffAt_const).mul (h.reg.power_reg p hp)
  exact ⟨scalar_of_avg h.reg.power_reg s (fun _ hu => (h.atU hu).total),
    scalar_of_avg r (fun v => (s v).comp ((v - 1/2) * ·))
      (fun _ hu => (h.atU hu).center)⟩

end

/-! ## A pair of time profiles -/

section

/-- A test function supported inside U and the unit interval. -/
structure Test (U : Set ℝ) (g : ℝ → ℝ) : Prop where
  cd : ContDiff ℝ ∞ g
  quiet (v) : v ∉ U ∩ Ioo 0 1 → ∀ᶠ t in 𝓝 v, g t = 0

/-- A mean-zero test function of unit derivative energy. -/
structure Tone (U : Set ℝ) (g : ℝ → ℝ) : Prop extends Test U g where
  mean : Avg g 0
  energy : Avg (fun t => deriv g t ^ 2) 1

variable {U : Set ℝ} {f g : ℝ → ℝ}

lemma Test.hd (h : Test U g) (t) : HasDerivAt g (deriv g t) t :=
  ((contDiff_infty_iff_deriv.mp h.cd).1 t).hasDerivAt

lemma Test.derivative (h : Test U g) : Test U (deriv g) := by
  refine ⟨(contDiff_infty_iff_deriv.mp h.cd).2, fun v hv => ?_⟩
  have eq : g =ᶠ[𝓝 v] (fun _ => 0) := h.quiet v hv
  exact eq.deriv.mono (fun _ he => he.trans (deriv_const ..))

lemma Test.left (h : Test U g) : g 0 = 0 := (h.quiet 0 (by simp)).self_of_nhds
lemma Test.right (h : Test U g) : g 1 = 0 := (h.quiet 1 (by simp)).self_of_nhds

lemma Test.mem (h : Test U g) {v} (hv : g v ≠ 0) : v ∈ U ∩ Ioo 0 1 :=
  by_contra (fun hn => hv (h.quiet _ hn).self_of_nhds)

lemma Test.const_mul (h : Test U g) (c : ℝ) : Test U (fun v => c * g v) :=
  ⟨contDiff_const.mul h.cd, fun v hv =>
    (h.quiet v hv).mono (fun _ ht => by rw [ht, mul_zero])⟩

lemma Test.avg_deriv (h : Test U g) : Avg (deriv g) 0 :=
  (Avg.of_deriv _ h.hd h.derivative.cd.continuous).val (by rw [h.left, h.right, sub_self])

lemma Test.skew (hf : Test U f) (hg : Test U g) :
    Avg (fun t => deriv f t * g t + f t * deriv g t) 0 := by
  have c := (hf.derivative.cd.continuous.mul hg.cd.continuous).add
    (hf.cd.continuous.mul hg.derivative.cd.continuous)
  exact (Avg.of_deriv (fun t => f t * g t) (fun t => (hf.hd t).mul (hg.hd t)) c).val
    (by rw [hf.left, hf.right, zero_mul, zero_mul, sub_self])

lemma Test.diag (h : Test U g) : Avg (fun t => g t * deriv g t) 0 :=
  ((h.skew h).const_mul (1/2)).congr (fun _ => by ring) (mul_zero _).symm

lemma Test.deriv_ne (h : Test U g) (hne : ∃ x, g x ≠ 0) :
    ∃ x, deriv g x ≠ 0 := by
  by_contra! d
  obtain ⟨x, hx⟩ := hne
  exact hx ((is_const_of_deriv_eq_zero (contDiff_infty_iff_deriv.mp h.cd).1 d x 0).trans h.left)

lemma test_exists (ho : IsOpen U) (hne : (U ∩ Ioo 0 1).Nonempty) :
    ∃ f, Test U f ∧ ∃ x, f x ≠ 0 := by
  obtain ⟨x, hx⟩ := hne
  obtain ⟨a, b, _, hx', hab⟩ := exists_Icc_mem_subset_of_mem_nhds
    ((ho.inter isOpen_Ioo).mem_nhds hx)
  rw [← mem_interior_iff_mem_nhds, interior_Icc] at hx'
  refine ⟨fun t => expNegInvGlue (t-a) * expNegInvGlue (b-t), ⟨?_, ?_⟩, x, ?_⟩
  · exact (expNegInvGlue.contDiff.comp (contDiff_id.sub contDiff_const)).mul
      (expNegInvGlue.contDiff.comp (contDiff_const.sub contDiff_id))
  · intro v hv
    have hn : v ∈ (Icc a b)ᶜ := fun h => hv (hab h)
    filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds hn] with t ht
    rcases lt_or_ge t a with h|h
    · rw [expNegInvGlue.zero_of_nonpos (sub_nonpos.mpr h.le), zero_mul]
    · have g : b < t := lt_of_not_ge (fun e => ht ⟨h, e⟩)
      rw [expNegInvGlue.zero_of_nonpos (sub_nonpos.mpr g.le), mul_zero]
  · exact (mul_pos (expNegInvGlue.pos_of_pos (sub_pos.mpr hx'.1))
      (expNegInvGlue.pos_of_pos (sub_pos.mpr hx'.2))).ne'

lemma tone_of_test (h : Test U g) (m : Avg g 0) (hne : ∃ x, g x ≠ 0) :
    ∃ g, Tone U g := by
  have c : Continuous (fun t => deriv g t ^ 2) := h.derivative.cd.continuous.pow 2
  let e := ∫ t in (0:ℝ)..1, deriv g t ^ 2
  have hp : 0 < e := by
    obtain ⟨x, hx⟩ := h.deriv_ne hne
    exact intervalIntegral.integral_pos one_pos c.continuousOn (fun _ _ => sq_nonneg _)
      ⟨x, Ioo_subset_Icc_self (h.derivative.mem hx).2, sq_pos_of_ne_zero hx⟩
  let a := (√e)⁻¹
  refine ⟨_, h.const_mul a, (m.const_mul a).val (mul_zero _).symm, ?_⟩
  exact ((Avg.of_cont c).const_mul (a^2)).congr (fun t => by
    rw [deriv_const_mul_field, mul_pow]) (by
      change 1 = (√e)⁻¹^2 * e
      rw [inv_pow, Real.sq_sqrt hp.le, inv_mul_cancel₀ hp.ne'])

lemma tone_exists (ho : IsOpen U) (hne : (U ∩ Ioo 0 1).Nonempty) :
    ∃ g, Tone U g := by
  obtain ⟨f, hf, h⟩ := test_exists ho hne
  exact tone_of_test hf.derivative hf.avg_deriv (hf.deriv_ne h)

def bias (g : ℝ → ℝ) : ℝ := ∫ t in (0:ℝ)..1, (t - 1/2) * deriv g t ^ 2

lemma Tone.bias_avg (h : Tone U g) :
    Avg (fun t => (t - 1/2) * deriv g t ^ 2) (bias g) :=
  Avg.of_cont ((continuous_id.sub continuous_const).mul h.energy.cont)

lemma Tone.sign (h : Tone U g) {s : ℝ} (hs : ∀ t ∈ U, 0 < s * (t - 1/2)) :
    0 < s * bias g := by
  have a : Avg (fun t => s * (t - 1/2) * deriv g t ^ 2) (s * bias g) :=
    (h.bias_avg.const_mul s).cong (fun _ => mul_assoc ..)
  rw [← a.eq]
  refine intervalIntegral.integral_pos one_pos a.cont.continuousOn ?_ ?_
  · intro t _
    by_cases hd : deriv g t = 0
    · simp [hd]
    · exact mul_nonneg (hs t (h.derivative.mem hd).1).le (sq_nonneg _)
  · obtain ⟨x, hx⟩ : ∃ x, deriv g x ≠ 0 := by
      by_contra! he
      exact one_ne_zero (h.energy.unique ((Avg.const 0).cong (fun t => by simp [he])))
    have m := h.derivative.mem hx
    exact ⟨x, Ioo_subset_Icc_self m.2, mul_pos (hs x m.1) (sq_pos_of_ne_zero hx)⟩

lemma Tone.bias_neg (h : Tone U g) (hs : U ⊆ Iio (1/2)) : bias g < 0 := by
  have a := h.sign (s := -1) (fun _ ht =>
    mul_pos_of_neg_of_neg (neg_neg_of_pos one_pos) (sub_neg.mpr (hs ht)))
  simpa using a

lemma Tone.bias_pos (h : Tone U g) (hs : U ⊆ Ioi (1/2)) : 0 < bias g := by
  simpa using h.sign (s := 1) (fun _ ht => mul_pos one_pos (sub_pos.mpr (hs ht)))

lemma Tone.reverse (h : Tone U g) :
    Avg (fun t => g t * deriv (deriv g) t) (-1) :=
  ((h.skew h.derivative).sub h.energy).congr (fun _ => by rw [sq, add_sub_cancel_left])
    (zero_sub _).symm

end

/-! ## The angular moment generated by a pair of time profiles -/

section
open scoped CR

/-- Smooth polarization. -/
structure Polar (X : Q → ℂ) : Prop where
  cd {u} : u ≠ 0 → ContDiffAt ℝ ∞ X u
  spin : Spin 2 X

/-- The one-form a db - b da, in dyad components. -/
def bracket (a b : Q → ℝ) (u : Q) : ℂ :=
  a u * ethBar (fun u => b u) u - b u * ethBar (fun u => a u) u

variable {U : Set ℝ} {g : ℝ → ℝ} {X Y F : Q → ℂ} {a b : Q → ℝ} {u : Q}

lemma Polar.mul (h : Polar F) (ha : Scalar a) : Polar (fun u => a u * F u) :=
  ⟨fun hu => (cd_ofReal (ha.cd hu)).mul (h.cd hu), ha.spin.ofReal.mul h.spin⟩

lemma Polar.diff (h : Polar X) (hu : u ≠ 0) : DifferentiableAt ℝ X u :=
  (h.cd hu).differentiableAt (by simp)

/-- Two timeshapes deriv g and g with angular coefficients X and Y. -/
def pair (g : ℝ → ℝ) (X Y : Q → ℂ) : Beam :=
  fun p => deriv g p.1 * X p.2 + g p.1 * Y p.2

lemma pair_reg (hg : Tone U g) (hx : Polar X) (hy : Polar Y) :
    Reg (pair g X Y) := fun p hp =>
  ((cd_ofReal (hg.derivative.cd.comp contDiff_fst).contDiffAt).mul
    ((hx.cd hp).comp p contDiffAt_snd)).add
  ((cd_ofReal (hg.cd.comp contDiff_fst).contDiffAt).mul
    ((hy.cd hp).comp p contDiffAt_snd))
lemma pair_dv (hg : Tone U g) (X Y : Q → ℂ) :
    dvS (pair g X Y) = pair (deriv g) X Y := by
  funext p
  have d {f} (h : Test U f) (z : ℂ) : HasDerivAt (fun v => f v * z) (deriv f p.1 * z) p.1 :=
    (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt _ (h.hd _)).mul_const z
  exact ((d hg.derivative (X p.2)).add (d hg.toTest (Y p.2))).deriv

lemma pair_dz (hx : Polar X) (hy : Polar Y) (hu : u ≠ 0) (v : ℝ) :
    dz (pair g X Y) (v, u) = pair g (eth X) (eth Y) (v, u) := by
  dsimp only [dz, pair]
  rw [eth_add ((hx.diff hu).const_mul _) ((hy.diff hu).const_mul _),
    eth_const_mul, eth_const_mul]

lemma pair_mean (hg : Tone U g) (X Y : Q → ℂ) (u : Q) :
    Avg (fun v => pair g X Y (v, u)) 0 :=
  ((hg.avg_deriv.ofReal.const_mul (X u)).add (hg.mean.ofReal.const_mul (Y u))).congr
    (fun _ => congrArg₂ _ (mul_comm ..) (mul_comm ..)) (by simp)

lemma correlation (hg : Tone U g) (X Y P R : Q → ℂ) (u : Q) :
    Avg (fun v => pair g X Y (v, u) * conj (pair (deriv g) P R (v, u)))
      (X u * conj (R u) - Y u * conj (P u)) := by
  have h₁ := hg.derivative.diag.ofReal.const_mul (X u * conj (P u))
  have h₂ := hg.energy.ofReal.const_mul (X u * conj (R u))
  have h₃ := hg.reverse.ofReal.const_mul (Y u * conj (P u))
  have h₄ := hg.diag.ofReal.const_mul (Y u * conj (R u))
  exact ((h₁.add h₂).add (h₃.add h₄)).congr (fun _ => by apring) (by apring)

lemma pair_packet (hg : Tone U g) (hx : Polar X) (hy : Polar Y)
    (align : ∀ u, X u * conj (Y u) = Y u * conj (X u)) :
    ∃ E D, Packet U (pair g X Y) E D
      (fun u => X u * conj (eth Y u) - Y u * conj (eth X u)) := by
  let w := power (pair g X Y)
  refine ⟨fun u => ∫ v in (0:ℝ)..1, w (v, u),
    fun u => ∫ v in (0:ℝ)..1, (v - 1/2) * w (v, u),
    ?_, pair_reg hg hx hy, ?_, ?_⟩
  · intro v hv
    have h : v ∉ U ∩ Ioo 0 1 := fun e => hv e.1
    filter_upwards [hg.quiet _ h, hg.derivative.quiet _ h] with t ht hd u
    simp [pair, ht, hd]
  · exact fun v => (hx.spin.const_mul (deriv g v : ℝ)).add (hy.spin.const_mul (g v))
  · intro u hu
    have wc := (pair_reg hg hx hy).power_reg.cont hu
    refine ⟨pair_mean hg X Y u, Avg.of_cont wc,
      Avg.of_cont ((continuous_id.sub continuous_const).mul wc), ?_, ?_⟩
    · rw [pair_dv hg]
      exact (correlation hg X Y X Y u).val (by rw [align, sub_self])
    · rw [pair_dv hg]
      exact (correlation hg X Y (eth X) (eth Y) u).cong (fun _ => by rw [pair_dz hx hy hu])

lemma eth_polar (h : Polar F) (ha : Scalar a) (hu : u ≠ 0) :
    conj (eth (fun u => a u * F u) u) =
      ethBar (fun u => a u) u * conj (F u) + a u * conj (eth F u) := by
  rw [eth_mul ((cd_ofReal (ha.cd hu)).differentiableAt (by simp)) (h.diff hu),
    map_add, map_mul, map_mul, Complex.conj_ofReal, ← ethBar_conj]
  simp only [Complex.conj_ofReal]

/-- The angular dependence generates a prescribed one-form. -/
lemma pair_exists (hg : Tone U g) (h : Polar F) (ha : Scalar a) (hb : Scalar b) :
    ∃ H E D, Packet U H E D
      (fun u => Complex.normSq (F u) * bracket a b u) := by
  obtain ⟨E, D, p⟩ := pair_packet hg (h.mul ha) (h.mul hb) (fun _ => by apring)
  refine ⟨_, E, D, p.adjust Subset.rfl (fun u hu => ⟨rfl, rfl, ?_⟩)⟩
  rw [eth_polar h ha hu, eth_polar h hb hu, bracket]
  apring

lemma single_exists (hg : Tone U g) (h : Polar F) (hb : Scalar b) :
    ∃ H, Packet U H (fun u => Complex.normSq (F u) * b u ^ 2)
      (fun u => Complex.normSq (F u) * b u ^ 2 * bias g) (fun _ => 0) := by
  let Y (u) := b u * F u
  have hy : Polar Y := h.mul hb
  have hx : Polar (fun _ => 0) := ⟨fun _ => contDiffAt_const, spin_zero _⟩
  obtain ⟨E, D, p⟩ := pair_packet hg hx hy (fun _ => by simp)
  refine ⟨_, p.adjust Subset.rfl (fun u hu => ?_)⟩
  let k := Complex.normSq (F u) * b u ^ 2
  have pw (v) : power (pair g (fun _ => 0) Y) (v, u) = k * deriv g v ^ 2 := by
    rw [power, pair_dv hg, pair]
    apring
  constructor
  · exact ((p.atU hu).total.unique
      (((hg.energy.const_mul k).cong pw).val (mul_one _).symm)).symm
  constructor
  · exact ((p.atU hu).center.unique
      ((hg.bias_avg.const_mul k).cong (fun _ => by rw [pw, mul_left_comm]))).symm
  · rw [eth_const, map_zero, zero_mul, mul_zero, sub_self]

end

/-! ## Angular profiles -/

section

open SpinRep
open scoped Matrix

/-- Square partition into two smooth polarizations. -/
lemma polar_pair :
    ∃ F G, Polar F ∧ Polar G ∧
      ∀ u, u ≠ 0 → Complex.normSq (F u) + Complex.normSq (G u) = 1 := by
  let f (i : Bool) (u : Q) := rot (gauge i u) ^ 2 * (weight i u : ℂ)
  have hf (i) : Polar (f i) := by
    constructor
    · intro u hu
      obtain ⟨g, c, e⟩ := local_gauge i hu
      have p := ((contDiffAt_rot e.self_of_nhds.1).comp u c).pow 2
      apply (p.mul (cd_ofReal (cd_weight i hu))).congr_of_eventuallyEq
      filter_upwards [e] with v hv
      change rot _ ^ 2 * _ = rot (g v) ^ 2 * (weight i v : ℂ)
      rcases hv.2.2 with w|w <;> simp [w]
    · intro z u hz hu
      dsimp only [f]
      rw [gauge_smul _ hz, weight_smul _ hz, rot_mul, mul_pow, mul_assoc]
      rfl
  refine ⟨_, _, hf false, hf true, fun u hu => ?_⟩
  have n (i) : Complex.normSq (f i u) = weight i u ^ 2 := by
    by_cases w : weight i u = 0
    · simp [f, w]
    dsimp only [f]
    rw [map_mul, map_pow, Complex.normSq_ofReal, Complex.normSq_eq_norm_sq,
      norm_rot (weight_spec hu w).1, one_pow, one_pow, one_mul, sq]
  rw [n, n, weight_sq hu]

lemma cross_repr (x : V 3) : ∃ a b : V 3, x = a ⨯₃ b := by
  by_cases hx : x = 0
  · exact ⟨0, 0, by rw [hx, map_zero]⟩
  exact ⟨eOne (spinor x), rad x • eTwo (spinor x),
    by rw [map_smul, eOne_cross_eTwo (spinor_ne_zero hx), n_spinor hx, rad_smul_dir]⟩

lemma scalar_dot (a : V 3) : Scalar (fun u => a ⬝ᵥ n u) :=
  ⟨fun hu => ((dotProductBilin ℝ ℝ a).toContinuousLinearMap).contDiff.contDiffAt.comp _
    (contDiffAt_n hu), spinZero_n.comp _⟩

lemma bracket_axial (axis : V 3) :
    ∃ a b, Scalar a ∧ Scalar b ∧
      ∀ u, u ≠ 0 → bracket a b u = -axial axis u := by
  obtain ⟨a, b, rfl⟩ := cross_repr axis
  refine ⟨_, _, scalar_dot b, scalar_dot a, fun u hu => ?_⟩
  rw [bracket, ethBar_dot_n hu, ethBar_dot_n hu, axial_eq hu,
    cross_cross_eq_smul_sub_smul, sub_eq_add_neg (b := (_ : V 3)),
    dyad_add, dyad_neg, dyad_smul, dyad_smul, Complex.real_smul, Complex.real_smul,
    ← sub_eq_add_neg, neg_sub]

end

/-! ## Making the pulse profile -/

section

variable {x y : ℝ} {E D : Q → ℝ}

lemma two_tones (hx : 0 ≤ x) (hxy : x < y) (hy : y ≤ 1) :
    ∃ U U' g g', Tone U g ∧ Tone U' g' ∧
      Disjoint U U' ∧ U ⊆ Ioo x y ∧ U' ⊆ Ioo x y := by
  obtain ⟨z, h₁, h₂⟩ := exists_between hxy
  have s₁ : Ioo x z ⊆ Ioo x y := Ioo_subset_Ioo le_rfl h₂.le
  have s₂ : Ioo z y ⊆ Ioo x y := Ioo_subset_Ioo h₁.le le_rfl
  have s := Ioo_subset_Ioo hx hy
  obtain ⟨g, hg⟩ := tone_exists isOpen_Ioo
    ((nonempty_Ioo.mpr h₁).mono (subset_inter Subset.rfl (s₁.trans s)))
  obtain ⟨g', hg'⟩ := tone_exists isOpen_Ioo
    ((nonempty_Ioo.mpr h₂).mono (subset_inter Subset.rfl (s₂.trans s)))
  exact ⟨_, _, _, _, hg, hg', disjoint_left.mpr (fun _ h k => lt_asymm h.2 k.1), s₁, s₂⟩

/-- Middle pair. Only angular work prescribed. -/
lemma middle (axis : V 3) (hx : 0 ≤ x) (hxy : x < y) (hy : y ≤ 1) :
    ∃ H E D, Packet (Ioo x y) H E D (fun u => -axial axis u) := by
  obtain ⟨F, G, hF, hG, fg⟩ := polar_pair
  obtain ⟨a, b, ha, hb, br⟩ := bracket_axial axis
  obtain ⟨U, V, g, g', hg, hg', d, s, t⟩ := two_tones hx hxy hy
  obtain ⟨_, _, _, p⟩ := pair_exists hg hF ha hb
  obtain ⟨_, _, _, q⟩ := pair_exists hg' hG ha hb
  refine ⟨_, _, _, (p.add q d).adjust (union_subset s t) (fun u hu => ⟨rfl, rfl, ?_⟩)⟩
  rw [Pi.add_apply, ← add_mul, ← Complex.ofReal_add, fg u hu, Complex.ofReal_one,
    one_mul, br u hu]

lemma part (e : Scalar E) (d : Scalar D) (hx : x ≠ 0) (hy : x ≠ y)
    (hs : 0 < x / (x-y)) :
    ∀ᶠ M in atTop, ∃ a, Scalar a ∧
      ∀ u, u ≠ 0 → a u ^ 2 * (x-y) = (M-E u) * x + D u := by
  have s := e.sub (d.div_const x)
  filter_upwards [s.bound] with M h
  have hp (u) (hu : u ≠ 0) := mul_pos (sub_pos.mpr (h u hu)) hs
  refine ⟨_, (((Scalar.const M).sub s).mul_const _).sqrt hp, fun u hu => ?_⟩
  rw [Real.sq_sqrt (hp u hu).le, mul_assoc, div_mul_cancel₀ _ (sub_ne_zero.mpr hy),
    ← sub_add, add_mul, div_mul_cancel₀ _ hx]

/-- Amplitudes for balancing biases x < 0 < y. Positivity of the
required squares follows by taking the target M large. -/
lemma balance (e : Scalar E) (d : Scalar D) (hx : x < 0) (hy : 0 < y) :
    ∀ᶠ M in atTop, ∃ a b, Scalar a ∧ Scalar b ∧
      ∀ u, u ≠ 0 →
        a u ^ 2 + b u ^ 2 = M - E u ∧ a u ^ 2 * x + b u ^ 2 * y = -D u := by
  have h := hx.trans hy
  have p := sub_pos.mpr h
  filter_upwards [part e d hy.ne' h.ne' (div_pos hy p),
    part e d hx.ne h.ne (div_pos_of_neg_of_neg hx (sub_neg.mpr h))] with M ha hb
  obtain ⟨a, sa, ha⟩ := ha
  obtain ⟨b, sb, hb⟩ := hb
  refine ⟨_, _, sa, sb, fun u hu => ⟨mul_right_cancel₀ p.ne' ?_, mul_right_cancel₀ p.ne' ?_⟩⟩
  · linear_combination ha u hu - hb u hu
  · linear_combination x * ha u hu - y * hb u hu

lemma filler {F : Q → ℂ} {U V : Set ℝ} {f g : ℝ → ℝ}
    (p : Polar F) (hf : Tone U f) (hg : Tone V g)
    (s : U ⊆ Iio (1/2)) (t : V ⊆ Ioi (1/2))
    (e : Scalar E) (d : Scalar D) :
    ∀ᶠ M in atTop, ∃ H, Packet (U ∪ V) H
      (fun u => Complex.normSq (F u) * (M - E u))
      (fun u => Complex.normSq (F u) * (-D u)) (fun _ => 0) := by
  filter_upwards [balance e d (hf.bias_neg s) (hg.bias_pos t)] with M h
  obtain ⟨a, b, sa, sb, h⟩ := h
  obtain ⟨_, p₁⟩ := single_exists hf p sa
  obtain ⟨_, p₂⟩ := single_exists hg p sb
  have dj : Disjoint U V := disjoint_left.mpr (fun _ i j => lt_asymm (mem_Iio.mp (s i)) (t j))
  refine ⟨_, (p₁.add p₂ dj).adjust Subset.rfl (fun u hu => ?_)⟩
  obtain ⟨he, hd⟩ := h u hu
  rw [← he, ← hd, mul_add, mul_add, ← mul_assoc, ← mul_assoc]
  exact ⟨rfl, rfl, (add_zero _).symm⟩

lemma fill {a b : ℝ} (hx : 0 ≤ x) (hxa : x < a) (ha : a < 1/2)
    (hb : 1/2 < b) (hby : b < y) (hy : y ≤ 1) (e : Scalar E) (d : Scalar D) :
    ∀ᶠ M in atTop, ∃ H, Packet (Ioo x a ∪ Ioo b y) H
      (fun u => M - E u) (fun u => -D u) (fun _ => 0) := by
  obtain ⟨F, G, hF, hG, fg⟩ := polar_pair
  have ab := ha.trans hb
  obtain ⟨U, U', _, _, hf, hf', du, s, s'⟩ := two_tones hx hxa ((ab.trans hby).le.trans hy)
  obtain ⟨V, V', _, _, hg, hg', dv, t, t'⟩ := two_tones (hx.trans (hxa.trans ab).le) hby hy
  have l : Ioo x a ⊆ Iio (1/2) := fun _ h => h.2.trans ha
  have r : Ioo b y ⊆ Ioi (1/2) := fun _ h => hb.trans h.1
  have z : Disjoint (Ioo x a) (Ioo b y) :=
    disjoint_left.mpr (fun _ i j => lt_asymm (i.2.trans ab) j.1)
  have dj : Disjoint (U ∪ V) (U' ∪ V') :=
    disjoint_union_left.mpr ⟨disjoint_union_right.mpr ⟨du, z.mono s t'⟩,
      disjoint_union_right.mpr ⟨(z.mono s' t).symm, dv⟩⟩
  filter_upwards [filler hF hf hg (s.trans l) (t.trans r) e d,
    filler hG hf' hg' (s'.trans l) (t'.trans r) e d] with M p q
  obtain ⟨_, p⟩ := p
  obtain ⟨_, q⟩ := q
  refine ⟨_, (p.add q dj).adjust
    (union_subset (union_subset_union s t) (union_subset_union s' t')) (fun u hu => ?_)⟩
  simp only [Pi.add_apply, ← add_mul, fg u hu, one_mul, add_zero, and_self]

/-- Packet balanced in total power and its center, with axial work.
First the middle pair, then filler tones on either side. -/
lemma make (hx : 0 ≤ x) (h₁ : x < 1/2) (h₂ : 1/2 < y) (hy : y ≤ 1)
    (axis : V 3) :
    ∃ (M : ℝ) (_ : 0 < M) (S : Beam),
      Packet (Ioo x y) S (fun _ => M) (fun _ => 0) (fun u => -axial axis u) := by
  obtain ⟨a, hxa, ha⟩ := exists_between h₁
  obtain ⟨b, hb, hby⟩ := exists_between h₂
  have ab := ha.trans hb
  obtain ⟨_, _, _, p⟩ := middle axis (hx.trans hxa.le) ab (hby.le.trans hy)
  obtain ⟨M, hM, _, q⟩ := ((eventually_gt_atTop 0).and
    (fill hx hxa ha hb hby hy p.costs.1 p.costs.2)).exists
  have dj : Disjoint (Ioo a b) (Ioo x a ∪ Ioo b y) :=
    disjoint_union_right.mpr ⟨disjoint_left.mpr (fun _ i j => lt_asymm i.1 j.2),
      disjoint_left.mpr (fun _ i j => lt_asymm i.2 j.1)⟩
  refine ⟨M, hM, _, (p.add q dj).adjust ?_ ?_⟩
  · exact union_subset (Ioo_subset_Ioo hxa.le hby.le)
      (union_subset (Ioo_subset_Ioo le_rfl (ab.trans hby).le)
        (Ioo_subset_Ioo (hxa.trans ab).le le_rfl))
  · intro u _
    rw [Pi.add_apply, Pi.add_apply, Pi.add_apply, add_sub_cancel, add_neg_cancel, add_zero]
    exact ⟨rfl, rfl, rfl⟩

end

public theorem profileTheory : ProfileTheory :=
  theory_of_packet (make (by norm_num) (by norm_num) (by norm_num) (by norm_num))

/-! ## Energy in independent channels for oracle pulses -/

section

variable {a b : ℝ} {ι : Type}

lemma Packet.adjustEnergy {U V : Set ℝ} {H : Beam} {E D E' : Q → ℝ} {J : Q → ℂ}
    (h : Packet U H E D J) (sub : U ⊆ V) (he : ∀ u, u ≠ 0 → E' u = E u) :
    Packet V H E' D J := h.adjust sub fun u hu => ⟨he u hu, rfl, rfl⟩

/-- One prescribed intensity. -/
lemma mono_packet {x : Q → ℝ} (hx : Scalar x) (pos : ∀ u, u ≠ 0 → 0 < x u)
    (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) :
    ∃ H D J, Packet (Ioo a b) H x D J := by
  obtain ⟨U, V, f, g, hf, hg, d, hU, hV⟩ := two_tones ha hab hb
  obtain ⟨F, G, hF, hG, h⟩ := polar_pair
  obtain ⟨P, hP⟩ := single_exists hf hF (hx.sqrt pos)
  obtain ⟨R, hR⟩ := single_exists hg hG (hx.sqrt pos)
  refine ⟨P+R, _, _, (hP.add hR d).adjustEnergy (union_subset hU hV) ?_⟩
  intro u hu
  rw [Pi.add_apply]
  rw [← add_mul, h u hu, one_mul, Real.sq_sqrt (pos u hu).le]

lemma empty_packet (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) :
    ∃ D J, Packet (Ioo a b) 0 (fun _ => 0) D J := by
  obtain ⟨H, _, _, h⟩ := mono_packet (Scalar.const 1) (fun _ _ => one_pos) ha hab hb
  have z := h.scale 0
  simp only [zero_smul, sq, zero_mul] at z
  exact ⟨_, _, z⟩

lemma many_packet (x : ι → Q → ℝ) (hx : ∀ i, Scalar (x i))
    (pos : ∀ i u, u ≠ 0 → 0 < x i u) (s : Finset ι)
    (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) :
    ∃ F : (ι → ℝ) →ₗ[ℝ] Beam, ∀ c, ∃ D J,
      Packet (Ioo a b) (F c) (fun u => ∑ i ∈ s, c i ^ 2 * x i u) D J := by
  classical
  induction s using Finset.induction_on generalizing a with
  | empty =>
    refine ⟨0, fun _ => ?_⟩
    simp only [LinearMap.zero_apply, Finset.sum_empty]
    exact empty_packet ha hab hb
  | @insert i s hi ih =>
    obtain ⟨t, hat, htb⟩ := exists_between hab
    obtain ⟨H, _, _, hH⟩ := mono_packet (hx i) (pos i) ha hat (htb.le.trans hb)
    obtain ⟨F, hF⟩ := ih (ha.trans hat.le) htb
    refine ⟨(LinearMap.proj i).smulRight H + F, fun c => ?_⟩
    obtain ⟨_, _, h⟩ := hF c
    have d : Disjoint (Ioo a t) (Ioo t b) :=
      Set.disjoint_left.mpr fun _ hv hw => lt_asymm hv.2 hw.1
    refine ⟨_, _, ((hH.scale (c i)).add h d).adjustEnergy
      (union_subset (Ioo_subset_Ioo_right htb.le) (Ioo_subset_Ioo_left hat.le))
      (fun _ _ => Finset.sum_insert hi)⟩

lemma Packet.energy_eq {H : Beam} {E D : Q → ℝ} {J : Q → ℂ}
    (h : Packet (Ioo 0.4 0.6) H E D J) (L : Tilt)
    (hL : ∀ v ∈ Icc 0.4 0.6, L v = (1, 0)) (u : Q) (hu : u ≠ 0) :
    energy L H u = E u := by
  have : energy level H u = E u := by
    simpa only [energy, flux, tilt_level, dot_level, one_mul, power] using
      (h.atU hu).total.eq
  simpa only [Complex.ofReal_one, one_mul, one_pow, this] using h.energy_mul L hL (fun _ => 1) u

/-- Independent channels: a linear space of shear profiles with
diagonal energy form, with entries given by prescribed smooth positive
intensities on the sphere. -/
public lemma channels [Fintype ι] (x : ι → Q → ℝ)
    (pos : ∀ i u, u ≠ 0 → 0 < x i u)
    (cd : ∀ i u, u ≠ 0 → ContDiffAt ℝ ∞ (x i) u)
    (spin : ∀ i, SpinZero (x i))
    (L : Tilt) (hL : ∀ v ∈ Icc 0.4 0.6, L v = (1, 0)) :
    ∃ F : (ι → ℝ) →ₗ[ℝ] Beam, ∀ c,
      Profile (F c) ∧ ∀ u, u ≠ 0 → energy L (F c) u = ∑ i, c i ^ 2 * x i u := by
  obtain ⟨F, hF⟩ := many_packet x (fun i => ⟨cd i _, spin i⟩) pos Finset.univ
    (a := 0.4) (b := 0.6) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨F, fun c => ?_⟩
  obtain ⟨_, _, h⟩ := hF c
  exact ⟨h.profile, h.energy_eq L hL⟩

end

end Pulse.AP.Scri.Packets
end

public section
namespace Assembly.Main

attribute [scoped instance] BlackHoleFormation.Pulse.AP.Scri.Packets.profileTheory

end Assembly.Main

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation
