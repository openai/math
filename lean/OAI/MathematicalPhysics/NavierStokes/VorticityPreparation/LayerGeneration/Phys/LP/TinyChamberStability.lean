module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LayerGeneration.Phys.SharpEstimatesInMovingFrame
public import OAI.Analysis.IncompressibleFlow.Vorticity.Chamber.Viscous
public import OAI.Analysis.PotentialTheory.BiotSavart.Newton
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LayerGeneration.Phys.LP.Gains
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LayerGeneration.Phys.LP.TransportBoundsAndLocalization

/-!
# Tiny chamber stability

On any successful prefix for the new chamber:

* Solve for a gauge of the error, transported by the **base velocity**
  at **new viscosity**.
* Continuity bootstrap, just on the gauge and its gradient.
* Gauge amplitude uses the coarse clock and improves by the
  tame-frame law on last chunks; Biot–Savart log estimates keep the
  feedback term small. Gradient improves by parabolic gain.
* Read off the vorticity and velocity errors.

Then conclude by continuation.
-/

open OAI.Analysis.Calculus.JetBounds OAI.Analysis.Calculus.RightDerivative
open OAI.Analysis.IncompressibleFlow.Vorticity OAI.Analysis.PotentialTheory.BiotSavart
open OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

namespace VorticityPreparation.LayerGeneration.Phys.LP

open Filter Set
open scoped Topology ContDiff FastVector

open Chamber
open scoped FastVorticity

/-- Data, w,m for base vorticity and initial impulse; u,f for perturbed. -/
structure Pairing where
  p : TierBudgets
  r : Arena
  Θ : ℝ → ℝ
  ν : ℝ → ℂ
  ζ : ℝ → ℂ
  q : Field C3
  h : Field C3
  w : Field C3
  u : Field C3
  m : R3 → C3
  f : R3 → C3

namespace Pairing

variable (z : Pairing)

/-- Base velocity. -/
def v := induced z.r.L z.q z.w
/-- Perturbed velocity. -/
def V := induced z.r.L z.h z.u

/-- Force for the comparison gauge: (V−v) × u minus viscosity change times curl w. -/
def source : Field C3 := fun t x =>
  cross (z.u t x) ((z.v t - z.V t) x) - (z.ζ t - z.ν t) • curl (z.w t) x

/-- Stability premises (at low regularity). -/
structure Test (s : Segment) : Prop where
  seg : s.Good
  arena : z.r.Good z.p s
  ground : Ground z.p z.r s z.Θ
  base : Stable z.p z.r s z.ν z.q z.w z.m
  pert : Nearby z.p z.r s z.ν z.q z.m z.ζ z.h z.f
  ambient : CxRPer 4 z.r.L z.h s.I

/-- Successful perturbed chamber on this segment. -/
structure Trial (s : Segment) : Prop extends z.Test s where
  regu : CxPer 4 z.r.L z.u s.I
  eqn : VorticityEquation z.ζ z.V 0 z.u s.I
  init : z.u s.a = curl z.f

/-- With gauge g: curl gives vorticity error. -/
structure Duo (s : Segment) (g : Field C3) : Prop extends z.Trial s where
  gauge : CxPer 3 z.r.L g s.I
  begin : g s.a = z.f - z.m
  transport : Impulses z.ζ z.v z.source g s.I
  curl_g : ∀ t ∈ s.I, curl (g t) = z.u t - z.w t

variable {z} {s : Segment} {t : ℝ} {g : Field C3}

/-! ## Restrictions -/

lemma stop_sub (ht : t ∈ s.I) : (s.stop t).I ⊆ s.I :=
  Icc_subset_Icc_right ht.2

lemma Test.stop (h : z.Test s) (ht : t ∈ s.I) : z.Test (s.stop t) := by
  obtain ⟨S, r, c, b, e, a⟩ := h
  have i := stop_sub ht
  exact ⟨⟨S.lo, ht.1, ht.2.trans S.hi⟩, restrictArena r i,
    ⟨fun _ ht => c.range _ (i ht), c.mono.mono i, c.cont.mono i,
      fun _ _ l m r => c.chunk _ _ l m (r.trans ht.2)⟩,
    ⟨b.regν.mono i, b.regq.mono i, b.regw.mono i, b.regm,
      fun _ ht => b.divq _ (i ht), b.vorts.mono i, b.init,
      fun _ ht => b.small _ (i ht), fun _ ht => b.crude _ (i ht),
      fun _ ht => b.mild _ (i ht), fun _ ht => b.imag _ (i ht)⟩,
    ⟨e.viscosity.mono i, fun _ ht => e.diff _ (i ht), fun _ ht => e.nearν _ (i ht),
      fun _ ht => e.nearq _ (i ht), e.nearm, e.reg, fun _ ht => e.crudeq _ (i ht), e.crudem⟩,
    a.mono i⟩

lemma Duo.stop (h : z.Duo s g) (ht : t ∈ s.I) : z.Duo (s.stop t) g :=
  let i := stop_sub ht
  ⟨⟨h.toTest.stop ht, h.regu.mono i, h.eqn.mono i, h.init⟩,
    h.gauge.mono i, h.begin, h.transport.mono i, fun _ ht => h.curl_g _ (i ht)⟩

/-! ## Gauge identity -/

namespace Test

variable (h : z.Test s)
include h

lemma period : z.r.L ∈ Icc (1 : ℝ) (z.p.tierBudget 280000) := ⟨h.arena.lo, h.arena.hi⟩
lemma Lpos : 0 < z.r.L := zero_lt_one.trans_le h.period.1
lemma start : s.a ∈ s.I := ⟨le_rfl, h.seg.le⟩
lemma finish : s.b ∈ s.I := ⟨h.seg.le, le_rfl⟩

lemma near : Near z.ζ s.I (z.p.V⁻¹ ^ 2) (1 / 2) :=
  Bernstein.near h.pert.viscosity h.pert.diff

lemma base_visc : Visc z.ν s.I := by
  refine Near.visc ⟨h.base.regν, h.near.pos, h.near.nonneg, le_rfl, fun t ht => ?_⟩
  refine (norm_sub_le_norm_sub_add_norm_sub _ (z.ζ t) _).trans ?_
  rw [norm_sub_rev (z.ν t)]
  exact (add_le_add (h.pert.nearν t ht) (h.pert.diff t ht)).trans (by payfund [])

lemma regv [KernelTheory] : CxRPer 4 z.r.L z.v s.I :=
  h.base.regq.induced_of_cxPer h.base.regw h.Lpos isCompact_Icc

end Test

variable [KernelTheory]

namespace Trial

variable (h : z.Trial s)
include h

lemma regV : CxRPer 4 z.r.L z.V s.I :=
  h.ambient.induced_of_cxPer h.regu h.Lpos isCompact_Icc

lemma source_reg : CxRPer 3 z.r.L z.source s.I :=
  (((h.regu.cxRPer h.Lpos isCompact_Icc).bil0 (h.regv.sub h.regV h.Lpos)
    h.Lpos .cross).of_le (by decide)).sub
      (((h.base.regw.cxRPer h.Lpos isCompact_Icc).lin h.Lpos .curl (by decide)).smul_time
        (h.near.visc.brcOn.sub h.base_visc.brcOn) h.Lpos) h.Lpos

variable [ViscousTheory]

omit h [KernelTheory] in
lemma divergence {ν : ℝ → ℂ} {v w : Field C3} {m : R3 → C3} {L : ℝ}
    (hL : 0 < L) (hs : s.a ≤ s.b) (hv : CxRPer 4 L v s.I) (hw : CxPer 4 L w s.I)
    (hm : SpatiallyPeriodic 4 L m) (hn : Visc ν s.I)
    (he : VorticityEquation ν v 0 w s.I) (hi : w s.a = curl m) :
    ∀ t ∈ s.I, coordDivergence (w t) = 0 :=
  (preserve hL hs hn (hv.of_le (by decide)) .zero (hw.of_le (by decide)) he
    (hi ▸ funext fun _ => coordDivergence_curl (hm.smooth.of_le (by decide)).contDiffAt)
    (fun _ _ => coordDivergence_op.zero)).1

/-- The curl equation, solved by the vorticity error. -/
lemma shadow :
    VorticityEquation z.ζ z.v (fun t => curl (z.source t)) (z.u - z.w) s.I := by
  have dw := divergence h.Lpos h.seg.le h.regv h.base.regw h.base.regm
    h.base_visc h.base.vorts h.base.init
  have du := divergence h.Lpos h.seg.le h.regV h.regu h.pert.reg h.near.visc h.eqn h.init
  have v t ht : ContDiff ℝ 1 (z.v t) := (h.regv.slice t ht).smooth.of_le (by decide)
  have V t ht : ContDiff ℝ 1 (z.V t) := (h.regV.slice t ht).smooth.of_le (by decide)
  have w t ht : ContDiff ℝ 2 (z.w t) := (h.base.regw.slice t ht).smooth.of_le (by decide)
  have u t ht : ContDiff ℝ 2 (z.u t) := (h.regu.slice t ht).smooth.of_le (by decide)
  have hu := h.eqn.trEq.change_coeff .lieTwo z.ζ v V
  have hw : VorticityEquation z.ν z.v 0 z.w s.I := h.base.vorts
  refine (hu.difference' hw.trEq .lieTwo v v u w).congr_F fun t ht => funext fun x => ?_
  have d₁ : DifferentiableAt ℝ (z.v t - z.V t) x :=
    ((v t ht).sub (V t ht)).differentiable one_ne_zero x
  have d₂ := (u t ht).differentiable (by decide) x
  have d₃ : ContDiff ℝ 1 (curl (z.w t)) := contDiff_curl (w t ht) (by decide)
  beta_reduce
  rw [sub_self (z.v t), lieTwo_op.zero_left, lieTwo_eq d₁ d₂, du t ht]
  unfold source
  rw [curl_op.sub (differentiableAt_cross d₂ d₁) ((d₃.differentiable one_ne_zero x).fun_const_smul _),
    curl_op.const_smul, curl_curl (w t ht).contDiffAt, dw t ht, grad_op.zero]
  simp

/-- Solve for gauge on any successful prefix; match curl by uniqueness. -/
lemma pair : ∃ g, z.Duo s g := by
  have hL := h.Lpos
  have a := h.seg.le
  have n := h.near.visc
  have v := h.regv
  have f := h.source_reg
  let g := impulse z.r.L z.ζ z.v z.source s.a (z.f - z.m)
  obtain ⟨r, e⟩ := solve_impulse (by decide) (by decide) hL a n
    (v.of_le (by decide)) f ((h.pert.reg.sub h.base.regm).of_le (by decide))
  have i : g s.a = z.f - z.m := impulse_initial
  refine ⟨g, h, r, i, e, ?_⟩
  have v₂ := v.of_le (show (2 : ℕ∞ω) ≤ 4 by decide)
  have ce := Impulses.curl hL n.brcOn v₂ (f.of_le (by decide)) r e
  have ci : (z.u - z.w) s.a = curl (g s.a) := by
    rw [Pi.sub_apply, h.init, h.base.init, i]
    exact (funext fun x => curl_op.sub
      (h.pert.reg.smooth.differentiable (by decide) x)
      (h.base.regm.smooth.differentiable (by decide) x)).symm
  have cf : CxRPer 2 z.r.L (fun t => curl (z.source t)) s.I :=
    f.lin hL .curl (by decide)
  have l := eq_vorts hL a n v₂ cf (r.lin hL .curl (by decide)) ce rfl
  have r := eq_vorts hL a n v₂ cf ((h.regu.sub h.base.regw).of_le (by decide)) h.shadow ci
  exact fun _ ht => (l ht).trans (r ht).symm

end Trial

/-! ## Bootstrap thresholds -/

variable (z)

/-- Gauge amplitude budget (times t117200 to leave margin). -/
def allowance (a t : ℝ) : ℝ :=
  (z.Θ t / z.Θ a) ^ 100 * (z.p.tierBudget 263800)⁻¹

/-- Gauge bootstrap: coarse-clock amplitude and weaker gradient bound. -/
def Guard (a : ℝ) (g : Field C3) (t : ℝ) : Prop :=
  bcNorm 0 (g t) ≤ z.p.tierBudget 117200 * z.allowance a t ∧
    bcNorm 1 (g t) ≤ (z.p.tierBudget 263200)⁻¹

def Improved (a : ℝ) (g : Field C3) (t : ℝ) : Prop :=
  bcNorm 0 (g t) ≤ z.p.tierBudget 117100 * z.allowance a t ∧
    bcNorm 1 (g t) ≤ (z.p.tierBudget 263300)⁻¹

def air : Air ℂ :=
  Air.one z.p z.ζ z.v

variable {z}

namespace Test

variable (h : z.Test s)
include h

omit [KernelTheory] in
lemma floor (ht : t ∈ s.I) : (z.p.tierBudget 263800)⁻¹ ≤ z.allowance s.a t :=
  h.ground.growth (by payfund []) ht

omit [KernelTheory] in
lemma roof (ht : t ∈ s.I) : z.allowance s.a t ≤ (z.p.tierBudget 263700)⁻¹ := by
  unfold allowance
  obtain ⟨l, r⟩ := h.ground.range t ht
  payfund [l, r, (h.ground.range _ h.start).1]

/-! ### Mild base drift -/

lemma mild (ht : t ∈ s.I) (x : R3) :
    MildAt z.p z.r z.air t x ∧ JetBoundAt 1 1 1 (z.v t) x (z.p.tierBudget 111001) := by
  have hL := h.Lpos
  let j := ofRealVec (d := 3) ℂ
  have hv := h.regv.slice t ht
  have H : SpatiallyPeriodic (1 : ℕ) z.r.L (z.r.H t) :=
    (h.arena.reg.slice t ht).of_le (by decide)
  have e : SpatiallyPeriodic (1 : ℕ) z.r.L (z.air.err z.r t) :=
    (hv.of_le (by decide)).sub (H.lin0 hL (.map j))
  have a := (e.jetOn hL x trivial).weaken (h.base.mild t ht)
  constructor
  · exact .of_small rfl (by payfund [a.norm_le]) (by payfund [a.fderiv_le one_pos le_rfl])
  · rw [show z.v t = z.air.err z.r t + j ∘ z.r.H t from (sub_add_cancel ..).symm]
    exact (a.add (((H.jetOn hL x trivial).weaken (h.arena.bound t ht)).map_of_le_one j
      norm_ofRealVec_le_one)).weaken (by payfund [])

lemma air_ok : z.air.Good z.p z.r s :=
  .one (h.regv.of_le (by decide)) (fun t ht => (Bernstein.div_add_bs
    ((h.base.regq.slice t ht).smooth.of_le (by decide))
    ((h.base.regw.slice t ht).smooth.of_le (by decide)) h.Lpos).trans (h.base.divq t ht))
    h.near.cont h.pert.diff

lemma cover : Cover z.p z.r s z.air (fun _ _ => True) (fun _ _ => True) :=
  cover_unit fun t ht x =>
    ⟨h.base.imag t ht x, norm_zero.le.trans (div_nonneg h.air_ok.diff.1 (by payfund []))⟩

end Test

/-! ## Log feedback estimate -/

omit [KernelTheory] in
lemma curl_le (f : R3 → C3) (x : R3) : ‖curl f x‖ ≤ 3 * ‖fderiv ℝ f x‖ := by
  rw [curl_op.clm_eq]
  apply ContinuousLinearMap.le_of_opNorm_le
  simpa using (curl_op (𝕜 := ℂ)).norm_diffCLM

omit [KernelTheory] in
lemma curl_jet {f : R3 → C3} {A} (j : JetBoundOn 1 1 1 f univ A) (x : R3) :
    ‖curl f x‖ ≤ 3 * A :=
  (curl_le f x).trans (mul_le_mul_of_nonneg_left
    (((j x trivial).fderiv_le one_pos le_rfl).trans_eq (div_one _)) (by norm_num))

namespace Duo

variable (h : z.Duo s g)
include h

section

omit [KernelTheory]

lemma jetG (ht : t ∈ s.I) : JetBoundOn 1 1 1 (g t) univ (bcNorm 1 (g t)) :=
  ((h.gauge.slice t ht).of_le (by decide)).jetOn h.Lpos

lemma jetW (ht : t ∈ s.I) : JetBoundOn 1 1 1 (z.w t) univ (z.p.tierBudget 263000) :=
  (((h.base.regw.slice t ht).of_le (by decide)).jetOn h.Lpos).weaken (h.base.crude t ht)

lemma entry : bcNorm 1 (g s.a) ≤ (z.p.tierBudget 264000)⁻¹ := h.begin ▸ h.pert.nearm

end

end Duo

variable [ViscousTheory]

structure Fees (p : TierBudgets) : Prop where
  gain : (gradient_estimate (𝕜 := ℂ) (E := C3)).choose ≤ p.tierBudget 0
  singular : singularC 3 newtonC ≤ p.tierBudget 0
  crude : (vorts_gradient (𝕜 := ℂ)).choose ≤ p.tierBudget 0

variable (z)

/-- Successful comparison on this segment. -/
structure Close (s : Segment) (g : Field C3) : Prop extends z.Duo s g where
  fee : Fees z.p
  guard : ∀ t ∈ s.I, z.Guard s.a g t

variable {z}

namespace Close

variable (h : z.Close s g)
include h

omit [KernelTheory] in
section

lemma bound (ht : t ∈ s.I) (x) : ‖g t x‖ ≤ z.p.tierBudget 117200 * z.allowance s.a t :=
  (((h.gauge.slice t ht).of_le (by decide)).norm_le h.Lpos x).trans (h.guard t ht).1

lemma diff (ht : t ∈ s.I) (x) : ‖(z.u t - z.w t) x‖ ≤ (z.p.tierBudget 263100)⁻¹ := by
  rw [← h.curl_g t ht]
  exact (curl_jet ((h.jetG ht).weaken (h.guard t ht).2) x).trans (by payfund [])

lemma small (ht : t ∈ s.I) (x) : ‖z.u t x‖ ≤ (z.p.tierBudget 117990)⁻¹ :=
  (norm_le_norm_sub_add ..).trans ((add_le_add (h.diff ht x)
    (h.base.small t ht x)).trans (by payfund []))

end

lemma bs_eq (ht : t ∈ s.I) :
    biotSavart z.r.L (z.u t - z.w t) = biotSavart z.r.L (z.u t) - biotSavart z.r.L (z.w t) :=
  biotSavart_sub (h.regu.slice t ht).smooth.continuous
    (h.base.regw.slice t ht).smooth.continuous (.inl h.Lpos)

/-- Velocity price via log estimate on gauge. -/
lemma bs_bound (ht : t ∈ s.I) (x) :
    ‖biotSavart z.r.L (z.u t - z.w t) x‖ ≤ z.p.tierBudget 117201 * z.allowance s.a t := by
  have j := (h.jetG ht).weaken (h.guard t ht).2
  have a := h.floor ht
  rw [← h.curl_g t ht, biotSavart_curl j.contDiff (.inl h.Lpos)]
  have d := Bernstein.gradBS h.fee.singular h.period (h.bound ht)
    ((j.shrink (by payfund [])).weaken (by payfund [a])) x
  exact (curl_le _ x).trans (by payfund [a, d])

lemma vel (ht : t ∈ s.I) (x) :
    ‖z.v t x - z.V t x‖ ≤ z.p.tierBudget 117202 * z.allowance s.a t := by
  rw [norm_sub_rev, V, v, induced, induced, add_sub_add_comm, ← Pi.sub_apply (biotSavart _ _),
    ← h.bs_eq ht]
  exact (norm_add_le ..).trans ((add_le_add (h.pert.nearq t ht x) (h.bs_bound ht x)).trans
    (by payfund [h.floor ht]))

/-- This closes on gauge amplitude because the velocity error multiplies
tiny vorticity in the forcing. -/
lemma cost (ht : t ∈ s.I) (x) :
    ‖z.source t x‖ ≤ z.allowance s.a t := by
  rw [source, Pi.sub_apply]
  payfund [h.floor ht, norm_cross_le (z.u t x) (z.v t x - z.V t x),
    h.vel ht x, h.small ht x, h.pert.nearν t ht, curl_jet (h.jetW ht) x]

/-! ### Amplitude bootstrap improvement by coarse transport -/

lemma amplitude (ht : t ∈ s.I) :
    bcNorm 0 (g t) ≤ z.p.tierBudget 117100 * z.allowance s.a t := by
  refine JetBoundOn.sup_le (fun x _ => ?_) univ_nonempty
  have load : (Load.one (k := .impulse) g z.source).Good z.p z.r s z.air :=
    .one (h.gauge.of_le (by decide))
      (fun _ t ht => (h.guard t ht).2.trans (by payfund [])) h.transport
  have b := (h.cover.coarse_growing ⟨h.seg, h.arena, h.air_ok⟩ load h.ground
    (fun _ ht x _ => (h.mild ht x).1) (.inl (by payfund []))
    (fun x _ => Load.one_bound (((h.jetG h.start) x trivial).norm_le.trans
      (h.entry.trans (show _ ≤ (z.p.tierBudget 263800)⁻¹ by payfund []))))
    (fun _ ht x _ => Load.one_force (h.cost ht x)) t ht x trivial).2
  rw [mul_assoc] at b
  refine ⟨((h.gauge.slice t ht).smooth.of_le (by decide)).contDiffAt, ?_⟩
  rw [jetNorm_zero_order]; exact b

/-! ### Gradient bootstrap improvement by parabolic gain -/

attribute [local trop_rule] norm_transp norm_jacobian_le

lemma low (ht : t ∈ s.I) (x) :
    ‖lieOne (z.v t) (g t) x‖ ≤ z.p.tierBudget 112000 * bcNorm 1 (g t) := by
  have a := (h.mild ht x).2
  have b := h.jetG ht x trivial
  rw [lieOne, advect_eq_jacobian]
  payfund [a.norm_le, b.norm_le, a.fderiv_le one_pos le_rfl, b.fderiv_le one_pos le_rfl]

lemma improved : z.Improved s.a g s.b := by
  refine ⟨h.amplitude h.finish, ?_⟩
  obtain ⟨_, gain⟩ := (gradient_estimate (𝕜 := ℂ) (E := C3)).choose_spec
  have v := h.regv
  have G := h.gauge
  have L := h.Lpos
  have f : CxRPer 0 z.r.L (fun t x => z.source t x - lieOne (z.v t) (g t) x) s.I :=
    (h.source_reg.of_le (by decide)).sub
      (v.bil (G.cxRPer L isCompact_Icc) L .lieOne (by decide) (by decide)) L
  refine ((gain (K := z.p.tierBudget 251000)
    (D := z.p.tierBudget 112000) (A := (z.p.tierBudget 263500)⁻¹)
    (by payfund []) (by payfund []) (by payfund []) L h.seg.le h.near (by payfund [])
    (G.of_le (by decide)) f ?_ ?_).2 ?_ (h.entry.trans (by payfund [])) _ h.finish).trans
      (by payfund [h.fee.gain])
  · refine HasDtR.congr h.transport (fun _ _ => rfl) (fun _ _ => funext fun _ => ?_)
    abel
  · exact fun _ ht x => (h.bound ht x).trans (by payfund [h.floor ht, h.roof ht])
  · intro t ht x
    have i := Ioo_subset_Icc_self ht
    rw [norm_sub_rev]
    exact (norm_sub_le ..).trans (add_le_add (h.low i x)
      (((h.cost i x).trans (h.roof i)).trans (by payfund [])))

end Close

/-- Both bounds propagate by continuity bootstrap. -/
lemma Duo.close (h : z.Duo s g) (fee : Fees z.p) : z.Close s g := by
  have c : ContinuousOn (z.allowance s.a) s.I :=
    ((h.ground.cont.div_const _).pow _).mul continuousOn_const
  have G := h.gauge
  have buf : Buffer s.I (z.Improved s.a g) (z.Guard s.a g) :=
    .and (.le ((G.of_le (by decide)).continuousOn_bcNorm h.Lpos)
      (continuousOn_const.mul c) (continuousOn_const.mul c)
      (fun _ ht => by payfund [h.floor ht]))
    (.le ((G.of_le (by decide)).continuousOn_bcNorm h.Lpos)
      continuousOn_const continuousOn_const (fun _ _ => by payfund []))
  refine ⟨h, fee, fun t ht => buf.self ht (buf.boot ?_ ?_ t ht)⟩
  · constructor
    · exact (((G.slice _ h.start).of_le (by decide)).bcNorm_mono h.Lpos (by decide)).trans
        (h.entry.trans (by payfund [h.floor h.start]))
    · exact h.entry.trans (by payfund [])
  · intro u hu ih
    exact Close.improved (s := s.stop u) ⟨h.stop hu, fee, ih⟩

/-! ## Final crude gradient -/

namespace Close

variable (h : z.Close s g)
include h

omit [KernelTheory] in
lemma crude (ht : t ∈ s.I) : bcNorm 1 (z.u t) ≤ z.p.tierBudget 297000 := by
  have L := h.Lpos
  have i : bcNorm 1 (z.u s.a) ≤ z.p.tierBudget 296000 := by
    rw [h.init]
    have j := ((h.pert.reg.of_le (by decide)).jetOn L).weaken h.pert.crudem
    refine ((j.order (by decide)).curl one_pos).weaken ?_ |>.sup_le univ_nonempty
    rw [pdCost_unit]
    payfund []
  have b : ∀ t ∈ s.I, ∀ x, ‖z.u t x‖ ≤ z.p.tierBudget 296000 :=
    fun _ ht x => (h.small ht x).trans (by payfund [])
  obtain ⟨_, gain⟩ := (vorts_gradient (𝕜 := ℂ)).choose_spec
  have e := h.regu.of_le (show (2 : ℕ∞ω) ≤ 4 by decide)
  refine ((gain (by payfund []) (by payfund []) L (h.arena.hi.trans (by payfund []))
    h.seg.le h.near (by payfund []) (h.ambient.of_le (by decide)) e e
    h.eqn h.eqn ?_ b b).2 i i t ht).trans (by payfund [h.fee.crude])
  intro t ht
  have a := Ioo_subset_Icc_self ht
  exact (((h.ambient.slice t a).of_le (by decide)).bcNorm_mono L (by decide)).trans
    ((h.pert.crudeq t a).trans (by payfund []))

/-- Vorticity error already tiny from curl identity; price even one velocity
derivative by further log estimate, given crude vorticity gradients. -/
lemma velocity (ht : t ∈ s.I) :
    bcNorm 1 (biotSavart z.r.L (z.u t) - biotSavart z.r.L (z.w t)) ≤ (z.p.tierBudget 252000)⁻¹ := by
  rw [← h.bs_eq ht]
  have j := ((((h.regu.slice t ht).of_le (by decide)).jetOn h.Lpos).weaken (h.crude ht)).sub
    (h.jetW ht)
  refine JetBoundOn.sup_le
    (fun x _ => ⟨(contDiff_biotSavart (k := 1) j.contDiff (.inl h.Lpos)).contDiffAt,
    ?_⟩) univ_nonempty
  have d := Bernstein.gradBS h.fee.singular h.period (h.diff ht)
    ((j.shrink (by payfund [])).weaken (by payfund [])) x
  rw [jetNorm_one]
  payfund [h.floor ht, h.roof ht, h.bs_bound ht x, d]

end Close

lemma Trial.close (h : z.Trial s) (fee : Fees z.p) :
    ∃ g, z.Close s g := by
  obtain ⟨g, h⟩ := h.pair
  exact ⟨g, h.close fee⟩

end Pairing

/-! ## Continuation -/

public theorem TinyLaw.eventually [KernelTheory] [ViscousTheory] : ∀ᶠ p in funded, TinyLaw p := by
  filter_upwards [pennies (singularC 3 newtonC),
    pennies (gradient_estimate (𝕜 := ℂ) (E := C3)).choose,
    pennies (vorts_gradient (𝕜 := ℂ)).choose] with p tax a b
  have fee : Pairing.Fees p := ⟨a, tax, b⟩
  constructor
  intro r s ν q w m Θ ζ h f k ground arena seg base perturb hk ambient seed u
  let z : Pairing := ⟨p, r, Θ, ν, ζ, q, h, w, u, m, f⟩
  have h4 : 4 ≤ (k : ℕ∞ω) := by exact_mod_cast hk
  have d : z.Test s := ⟨seg, arena, ground, base, perturb, ambient.of_le h4⟩
  let Ok := Regular k r.L ζ h 0 s.a (curl f)
  have c t (ht : t ∈ s.I) (e : Ok t) : ∃ g, z.Close (s.stop t) g :=
    Pairing.Trial.close ⟨d.stop ht, e.cx.of_le h4, e.eqn, chamber_initial⟩ fee
  have ok : Ok s.b := by
    refine regular_of_bound (le_trans (by decide) h4) (nat_le_infty _)
      d.Lpos seg.le d.near.visc ambient .zero seed (z.p.tierBudget 117990)⁻¹ ?_
    intro t ht e
    obtain ⟨_, pair⟩ := c t (Ico_subset_Icc_self ht) e
    exact pair.small pair.finish
  obtain ⟨_, pair⟩ := c s.b d.finish ok
  exact ⟨ok, fun _ ht x => (pair.diff ht x).trans (by payfund []),
    fun _ ht => pair.velocity ht⟩

end VorticityPreparation.LayerGeneration.Phys.LP

end

end OAI.MathematicalPhysics.NavierStokes
