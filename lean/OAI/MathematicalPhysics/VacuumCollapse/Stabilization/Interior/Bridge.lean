module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Interior.Decay
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Cusp.SlotDesk.Lathe
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.SeamLaw
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Frame.Slot
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManJNormComp
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.MicroFourierSobolev
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.Periodize
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Interior

open Stabilization

/-!
# From song to moving-frame state

This file defines the comoving correction and isolates the bridge
facts needed from the slab theory. The seam theory uses variations of
the remainder at fixed spatial argument, rather than in a relative
alignment. The change is an elementary finite-rank correction (including
the time derivative of that correction, in particular the effect of the
moving chart). Importantly the change is triangular in the order

1. Slots
2. Displacement
3. Velocity.

`BridgeAPI` itself has no estimates for seam powers: only facts about the
finite-slab dictionary and uniform bounds on the change of state.
This file also proves the correction bound (`uniform_adjustment`).
`Dictionary` proves the interface; `Readout` uses it.
-/

set_option autoImplicit false

noncomputable section
open SmoothBranching

@[expose] public section

section
open Stabilization.Branching

open Set SmoothBranching.Cusp Stabilization.Branching.Cusp SmoothBranching.Stab Stabilization.Branching.Stab SmoothBranching.Ultra
open scoped SmoothBranching.FastInstances Stabilization.Branching.Cusp.Fast

variable {θ : Turf}

def program (τ : Take θ) : Program θ :=
  ⟨τ.P, τ.setup, τ.rates, τ.cut, τ.tape, Body.mk τ.u τ.slots,
    SlotDesk.Lathe.full⟩

/-- Here we use only undetuned plays. -/
structure Active [Engine] (τ : Take θ) : Prop where
  play : τ.On
  off : τ.k = 0

/-- Unforced zero-profile-variation zero-rate-variation flow on a slab. -/
structure Free [Tracks] (τ : Take θ) (T : ℝ) (s : Song θ) : Prop where
  flow : τ.FlowOn true (Icc 0 T) s
  drive : s.drive = 0

/-- Shift field (variation of the chart at fixed time). -/
def chartShift {n : ℕ} (a : Frame.Slot n) (x : V 3) : Frame.Slot n →L[ℝ] V 3 :=
  collar x • Frame.linCL (Frame.Slot.lin_X (a.inv x))

theorem chartShift_apply {n : ℕ} (a : Frame.Slot n) (x : V 3) (b : Frame.Slot n) :
    chartShift a x b = collar x • b.X (a.inv x) := rfl

/-- The correction field. -/
def correction [Engine] (τ : Take θ) (s : Song θ) : Ground (EAlg.Ten ℝ) := fun t x =>
  fderiv ℝ (τ.rem t) x (chartShift (τ.frame t) x (s.slots t).frame)

/-- Its Cauchy data change the remainder pair; no correction of slots. -/
def adjust [Engine] (τ : Take θ) (t : ℝ) (s : Song θ) : State θ :=
  State.mk ((correction τ s).pair t) 0

def moving [Engine] [Tracks] (τ : Take θ) (t : ℝ) (s : Song θ) :=
  τ.slice t s + adjust τ t s

/-- Control cost for the correction. -/
def Corrects [Engine] [Tracks] (τ : Take θ) (C : ℝ) : Prop :=
  ∀ ⦃T : ℝ⦄, 0 < T → ∀ {s : Song θ}, Free τ T s →
  ∀ {M : ℝ}, Body.volume θ (Icc 0 T) s.body M → ∀ {t : ℝ}, t ∈ Icc 0 T →
    Bound (θ.S + (5 : ℝ)) (adjust τ t s) (C * M)

class BridgeAPI [Engine] [Tracks] : Prop where
  data {θ : Turf} {τ : Take θ} (h : Active τ)
      (hb : Page.Built θ τ.tape) :
    (program τ).Data

  unique {θ : Turf} {τ : Take θ} (h : Active τ) {T : ℝ} (hT : 0 < T)
      {v w : Body θ} (hv : (program τ).Linearized v (Icc 0 T))
      (hw : (program τ).Linearized w (Icc 0 T))
      (hi : Same ((program τ).dstate v 0) ((program τ).dstate w 0))
      {t} (ht : t ∈ Icc 0 T) :
    Same ((program τ).dstate v t) ((program τ).dstate w t) ∧ EqOn (v.u t) (w.u t) chamber

  decode {θ : Turf} {τ : Take θ} (h : Active τ) {T : ℝ} (hT : 0 < T)
      {s : Song θ} (hs : Free τ T s) :
    (program τ).Linearized s.body (Icc 0 T) ∧
      ∀ t ∈ Icc 0 T, Same ((program τ).dstate s.body t) (moving τ t s)

  triangular {θ : Turf} {τ : Take θ} (h : Active τ) {T : ℝ} (hT : 0 < T)
      {s s' : Song θ} (hs : Free τ T s) (hs' : Free τ T s')
      {t} (ht : t ∈ Icc 0 T) (eq : s.slots t = s'.slots t)
      (he : EqOn (τ.slice t s).pair.1 (τ.slice t s').pair.1 chamber) :
    adjust τ t s = adjust τ t s'

  restart {θ : Turf} {τ : Take θ} (h : Active τ) {T : ℝ}
      {s : Song θ} (hs : Free τ T s) (n : ℕ) (hn : n * τ.P + τ.P ≤ T) :
    ∃ r, Free τ τ.P r ∧ ∀ t ∈ Icc 0 τ.P,
      τ.slice t r = τ.slice (t + n * τ.P) s ∧
      moving τ t r = moving τ (t + n * τ.P) s

  uniform {θ : Turf} {τ : Take θ} (h : Active τ) {σ : Hy (Take θ)}
      (hc : τ.Near σ) (hs : Ev (Active σ)) :
    ∃ C D : ℝ, Ev (Corrects σ C ∧ ∀ R ≥ D, (program σ).Frames R)

theorem Free.tune [Engine] [Tracks] [LawAPI] {τ : Take θ} {T : ℝ} {s : Song θ}
    (hs : Free τ T s) (h : Active τ) : τ.TuneOn true (Icc 0 T) s :=
  hs.flow.tune h.play.toBasic .zero

theorem chamber_sub : chamber ⊆ Ha.ki :=
  fun x hx => le_trans (show rad x ≤ 0.130 from hx) (by norm_num : (0.130:ℝ) ≤ 0.133)

variable {x y z : State θ}

namespace Same

theorem refl (x : State θ) : Same x x :=
  ⟨fun _ _ => rfl, fun _ _ => rfl, rfl⟩

theorem symm (h : Same x y) : Same y x :=
  ⟨h.displacement.symm, h.velocity.symm, h.slots.symm⟩

theorem trans (h : Same x y) (g : Same y z) : Same x z :=
  ⟨h.displacement.trans g.displacement, h.velocity.trans g.velocity, h.slots.trans g.slots⟩

theorem add {w : State θ} (h : Same x y) (g : Same z w) : Same (x + z) (y + w) :=
  ⟨fun _ a => congrArg₂ (· + ·) (h.displacement a) (g.displacement a),
   fun _ a => congrArg₂ (· + ·) (h.velocity a) (g.velocity a), congrArg₂ (· + ·) h.slots g.slots⟩

theorem neg (h : Same x y) : Same (-x) (-y) :=
  ⟨fun _ a => congrArg Neg.neg (h.displacement a),
   fun _ a => congrArg Neg.neg (h.velocity a), congrArg Neg.neg h.slots⟩

end Same

variable [Engine] {s r : Song θ} {t : ℝ}

theorem displacement (τ : Take θ) (eq : s.slots t = r.slots t) :
    (adjust τ t s).pair.1 = (adjust τ t r).pair.1 := by
  change correction τ s t = correction τ r t
  unfold correction
  rw [eq]

theorem no_slots (τ : Take θ) (t : ℝ) (s : Song θ) :
    (adjust τ t s).slots = 0 := rfl

variable [Tracks] [LawAPI]

theorem slots (τ : Take θ) (t : ℝ) (s : Song θ) :
    (moving τ t s).slots = s.slots t := by
  rw [moving, map_add, LawAPI.slice_slots, no_slots, add_zero]

end

/-!
## Calculus of the moving chart

Near the tip the relative particle is labelled by the *same*
alignment variables for every perturbation of the frame slot; the
relabeling between those variables and our state coordinates is fixed
(periodic in time). Far away we don't move the particle at all.
-/

open Stabilization.Branching

open Set Filter SmoothBranching.Frame Stabilization.Branching.Frame SmoothBranching.Stab Stabilization.Branching.Stab SmoothBranching.Cusp Stabilization.Branching.Cusp
open scoped ContDiff Topology SmoothBranching.FastInstances Stabilization.Branching.Cusp.Fast

/-! ### Chart and its infinitesimal shift -/

variable {n : ℕ}

private theorem collar_near {x} (hx : rad x < 0.12) : collar x = 1 :=
  Real.smoothTransition.one_of_one_le (by nlinarith [rad_nonneg x])

private theorem collar_far {x} (hx : 0.126 ≤ rad x) : collar x = 0 :=
  Real.smoothTransition.zero_of_nonpos (by nlinarith)

private theorem collar_cd : ContDiff ℝ ∞ collar := by
  unfold collar
  simp only [rad_sq]
  apply Real.smoothTransition.contDiff.comp
  unfold dotProduct
  fun_prop

theorem rel_cd {a : Slot n} (ha : a.OK) (b : Slot n) (x : V 3) :
    ContDiffAt ℝ ∞ (fun z => rel z.1 z.2.1 z.2.2) (a, b, x) :=
  contDiffAt_snd.snd.add <|
    (collar_cd.contDiffAt.comp _ contDiffAt_snd.snd).smul <|
      (Slot.cd_X contDiffAt_snd.fst
        (Slot.cd_inv contDiffAt_fst contDiffAt_snd.snd ha)).sub contDiffAt_snd.snd

theorem rel_self {a : Slot n} (ha : a.OK) : rel a a = id := by
  funext x
  rw [rel, ha.X_inv, sub_self, smul_zero, add_zero, id]

theorem rel_near {a : Slot n} (ha : a.OK) (b : Slot n) {y : V 3}
    (hy : rad (a.X y) < 0.12) :
    rel a b (a.X y) = b.X y := by
  rw [rel, ha.inv_X, collar_near hy, one_smul, add_sub_cancel]

theorem rel_far (a b : Slot n) {x} (hx : 0.126 ≤ rad x) :
    rel a b x = x := by rw [rel, collar_far hx, zero_smul, add_zero]

theorem rel_line {a : Slot n} (ha : a.OK) (b : Slot n) (x : V 3) (h : ℝ) :
    rel a (a + h • b) x = x + h • chartShift a x b := by
  rw [rel, chartShift_apply, (Slot.lin_X _).map_add, (Slot.lin_X _).map_smul,
    ha.X_inv, add_sub_cancel_left, smul_comm]

private theorem chartShift_cd {a : Slot n} (ha : a.OK) (x : V 3) :
    ContDiffAt ℝ ∞ (fun z => chartShift z.1 z.2) (a, x) := by
  have c : ContDiff ℝ ∞ (fun x => linCL (Slot.lin_X (a := n) x)) := by
    rw [contDiff_clm_apply_iff]
    intro b
    exact Slot.contDiff_X _
  exact (collar_cd.contDiffAt.comp _ contDiffAt_snd).smul <|
    c.contDiffAt.comp _ (Slot.cd_inv contDiffAt_fst contDiffAt_snd ha)

/-- Time derivative of this coefficient at fixed spatial argument. -/
def shiftRate (a c : Slot n) (x : V 3) : Slot n →L[ℝ] V 3 :=
  fderiv ℝ (fun y => chartShift y x) a c

private theorem shiftRate_cd {a : Slot n} (ha : a.OK) (c : Slot n) (x : V 3) :
    ContDiffAt ℝ ∞ (fun z => shiftRate z.1.1 z.1.2 z.2) ((a, c), x) := by
  unfold shiftRate
  apply ContDiffAt.clm_apply _ contDiffAt_fst.snd
  apply ContDiffAt.fderiv (n := ∞) _ contDiffAt_fst.fst (by simp)
  exact (chartShift_cd ha x).comp (f := fun z => (z.2, z.1.2)) (((a, c), x), a)
    (contDiffAt_snd.prodMk contDiffAt_fst.snd)

private theorem deriv_shift {a b : ℝ → Slot n} {t : ℝ} {a' b' : Slot n} (ha : (a t).OK)
    (da : HasDerivAt a a' t) (db : HasDerivAt b b' t) (x : V 3) :
    HasDerivAt (fun t => chartShift (a t) x (b t))
      (shiftRate (a t) a' x (b t) + chartShift (a t) x b') t := by
  have c : DifferentiableAt ℝ (fun y => chartShift y x) (a t) :=
    ((chartShift_cd ha x).comp (f := fun y => (y, x)) _
      (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt (by simp)
  exact (c.hasFDerivAt.comp_hasDerivAt t da).clm_apply db

/-! ### Velocity of the correction -/

section Mixed
open SmoothBranching.Extensions

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Differentiate a spatial differential in time. -/
private theorem mixed {f : ℝ → E → F} {t : ℝ} {x : E} {g : E → F}
    (hf : ContDiffAt ℝ 2 (Function.uncurry f) (t, x))
    (hg : ∀ y, HasDerivAt (fun r => f r y) (g y) t) :
    HasDerivAt (fun r => fderiv ℝ (f r) x) (fderiv ℝ g x) t := by
  have c : ContDiffAt ℝ 1 (fun r => fderiv ℝ (f r) x) t :=
    ContDiffAt.fderiv hf contDiffAt_const (by norm_num)
  have d := (c.differentiableAt (by simp)).hasDerivAt
  apply d.congr_deriv
  ext v
  simpa using (d.clm_apply (hasDerivAt_const _ v)).unique
    (SlotDesk.mixed_deriv hf (.of_forall hg) v)

theorem cd_pair {g : Ground F} {k : ℕ} {T : Set ℝ} (hg : g.Class k T)
    {t : ℝ} (ht : t ∈ T) (x : V 3) :
    ContDiffAt ℝ k (fun z => g z.1 z.2) (t, x) := by
  have c : ContDiffAt ℝ k (fun z => tx z.1 z.2) (t, x) := contDiffAt_fst.tx contDiffAt_snd
  simpa [Function.comp_def, Ground.uncurry] using
    (hg t ht x).comp (f := fun z => tx z.1 z.2) (t, x) c

end Mixed

variable {θ : Turf} {τ : Take θ} [Engine]

private theorem Active.frame_deriv (ha : Active τ) (t : ℝ) :
    HasDerivAt τ.frame (deriv τ.frame t) t :=
  (ha.play.aligned.hasDerivAt t).differentiableAt.hasDerivAt

theorem correction_deriv (ha : Active τ) (hc : τ.rem.Class 2 univ)
    {s : Song θ} {t : ℝ} {b} (hb : HasDerivAt (fun t => (s.slots t).frame) b t) (x : V 3) :
    HasDerivAt (fun t => correction τ s t x)
      (fderiv ℝ (τ.rem.dt t) x (chartShift (τ.frame t) x (s.slots t).frame) +
        fderiv ℝ (τ.rem t) x
          (shiftRate (τ.frame t) (deriv τ.frame t) x (s.slots t).frame +
            chartShift (τ.frame t) x b)) t := by
  have h := mixed (f := τ.rem) (t := t) (x := x)
    (by simpa using! cd_pair hc (mem_univ t) x)
    ((hc.of_le (by decide)).hasDerivAt (mem_univ t))
  exact h.clm_apply (deriv_shift (ha.play.aligned.good t).ok (ha.frame_deriv t) hb x)

end

/-!
## Boundedness of the comoving correction

Observation at a fixed time: the comoving correction to the varied
remainder is the spatial differential of the base remainder applied
to a smooth spatial field linear in the frame variation. For the time
derivative of the correction, we need additionally

* spatial differential of the base remainder velocity,
* time derivative of that smooth field.

All have ample spatial regularity beyond the orders of interest and
only finite-dimensional input from the solution (frame part of the slot
variation, and its time derivative). Here we give the uniform estimates.
-/

open scoped SmoothBranching.Ultra.UPar
open Stabilization.Branching

open Set Filter SmoothBranching.Stab Stabilization.Branching.Stab SmoothBranching.Cusp Stabilization.Branching.Cusp SmoothBranching.Ground Stabilization.Branching.Ground SmoothBranching.Frame Stabilization.Branching.Frame SmoothBranching.EAlg Stabilization.Branching.EAlg SmoothBranching.Ultra SmoothBranching.Micro Stabilization.Branching.Micro
open scoped ContDiff Topology SmoothBranching.FastInstances Stabilization.Branching.Cusp.Fast

/-! ### A spatial estimate with parameters -/

section Estimate

variable {A B : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
variable [NormedAddCommGroup B] [NormedSpace ℝ B]
variable {K : Set A} {k : ℕ}

/-- With a bound D on the high base norm and with parameters for the
smooth field in a compact set: uniform operator bound on one product
of spatial differential by smooth field applied to a vector. -/
private theorem product_bound (hK : IsCompact K)
    (L : A → V 3 → B →L[ℝ] V 3)
    (hc : ∀ a ∈ K, ∀ x, ContDiffAt ℝ ∞ (fun z => L z.1 z.2) (a, x))
    {D s : ℝ} (hd : 0 ≤ D) (hs : ↑(k + 1) + (3 : ℕ) / (2 : ℝ) < s) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (g : V 3 → Ten ℝ), TorBall (sob s) g D →
      ∀ a ∈ K, ∀ b : B, ∀ M, ‖b‖ ≤ M →
        ∃ u, EqOn (fun x => fderiv ℝ g x (L a x b)) u chamber ∧
          TorBall (sob (k : ℝ)) u (C * M) := by
  obtain ⟨p, hp, cp, bd, i⟩ := PDE.exists_contDiff_periodic_local_id_ball
    (r := 0.130) 0 (by norm_num) zero_lt_one (by norm_num)
  change TPer p at hp
  have lk : (k : ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.mpr le_top
  -- Uniform jet bound for x ↦ L a (p x), by smooth composition on a compact set.
  obtain ⟨d, hd₀⟩ := hK.exists_bound_of_continuousOn (f := id) continuousOn_id
  obtain ⟨U, hU⟩ := tor_mem_smooth hp cp s
  obtain ⟨C, hc', c⟩ := jnorm_comp_compact (E := V 3) (g := Function.uncurry L)
    (hK.prod (isCompact_closedBall 0 1))
    (fun z hz => (hc _ hz.1 z.2).of_le lk) (max d (jetEmbedC 3 k s * U))
  let R := jetEmbedC 3 (k + 1) s * D
  have hR : 0 ≤ R := mul_nonneg (zero_le_one.trans (le_max_left ..)) hd
  refine ⟨(↑(3 : ℕ) + 1 : ℝ) ^ k * (2 ^ k * R * C), by positivity, ?_⟩
  intro g hg a ha b M hb
  have cg := (hg.contDiff (k := k + 1) hs).fderiv_right (m := k) (by simp)
  have pair : ContDiff ℝ k (fun x => (a, p x)) :=
    contDiff_const.prodMk (cp.of_le lk)
  have cL : ContDiff ℝ k (fun x => L a (p x)) :=
    contDiff_iff_contDiffAt.mpr fun x =>
      ((hc _ ha _).of_le lk).comp (f := fun x => (a, p x)) x pair.contDiffAt
  have jc (x) : jnorm k (fun y => L a (p y)) x ≤ C := by
    apply c pair.contDiffAt ⟨ha, Metric.ball_subset_closedBall (bd x)⟩
    rw [jnorm_prodMk contDiffAt_const (cp.of_le lk).contDiffAt, jnorm_const]
    refine max_le_max (hd₀ a ha) (TorBall.jnorm_le hU (?_ : _ < s) x)
    apply lt_of_le_of_lt _ hs
    exact add_le_add_left (by exact_mod_cast Nat.le_succ k) _
  refine ⟨fun x => fderiv ℝ g x (L a (p x) b), ?_, ?_⟩
  · intro x hx
    have e : p x = x := i (by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact (norm_le_rad _).trans hx)
    simp only [e]
  rw [mul_assoc, mul_assoc, mul_comm C M]
  apply torBall_of_jnorm _ (cg.clm_apply (cL.clm_apply contDiff_const))
  · intro x
    have j := jnorm_clm_apply (x := x) cg.contDiffAt
      ((cL.clm_apply (contDiff_const (c := b))).contDiffAt)
    have jg : jnorm k (fderiv ℝ g) x ≤ R :=
      jnorm_fderiv_le.trans (hg.jnorm_le hs x)
    have jl : jnorm k (fun y => L a (p y) b) x ≤ M * C :=
      (jnorm_clm_apply_const cL.contDiffAt b).trans
        (mul_le_mul hb (jc x) (jnorm_nonneg ..) ((norm_nonneg b).trans hb))
    exact j.trans (mul_le_mul (mul_le_mul_of_nonneg_left jg (by positivity)) jl
      (jnorm_nonneg ..) (by positivity))
  · intro x n
    have e := fderiv_comp_add_right (𝕜 := ℝ) (f := g) (x := x) (grid n)
    rw [show (fun y => g (y + grid n)) = g from funext (fun y => hg.per y n)] at e
    simp only [← e, hp x n]

end Estimate

/-! ### The correction estimate -/

variable {θ : Turf}

private theorem frame_le (s : Slots θ) : ‖s.frame‖ ≤ ‖s‖ := le_max_left _ _

private theorem velocity_le {q : ℝ → Slots θ} {b} {T : Set ℝ} {k : ℕ} {M t : ℝ}
    (h : Gauge.ofNorm.cube k T q M) (hk : 1 ≤ k)
    (u : UniqueDiffOn ℝ T) (ht : t ∈ T)
    (d : HasDerivAt (fun x => (q x).frame) b t) : ‖b‖ ≤ M := by
  have : (𝓝[≠] t ⊓ 𝓟 T).NeBot := (u t ht).accPt
  apply le_of_tendsto ((hasDerivAt_iff_tendsto_slope.mp d).norm.mono_left
    (inf_le_left (b := 𝓟 T)))
  have ball : Metric.ball t 1 ∈ 𝓝[≠] t :=
    mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds _ zero_lt_one)
  filter_upwards [mem_inf_of_left ball, mem_inf_of_left self_mem_nhdsWithin,
    mem_inf_of_right (mem_principal_self T)] with x hx hne hxT
  have pos : 0 < ‖x - t‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have e := (Gauge.cube_ofNorm_iff.mp h).2.norm_sub_le zero_lt_one zero_le_one hk
    hxT ht (by simpa [← dist_eq_norm] using (Metric.mem_ball.mp hx).le)
  rw [div_one] at e
  rw [slope_def_module, norm_smul, norm_inv, inv_mul_le_iff₀ pos, mul_comm]
  exact (frame_le (q x - q t)).trans e

variable [Engine]

private structure Cheap (K : Set (Slot θ.a)) (D : ℝ) (τ : Take θ) : Prop where
  active : Active τ
  frame (t : ℝ) : τ.frame t ∈ K
  speed (t : ℝ) : ‖deriv τ.frame t‖ ≤ D
  crown : Wave θ.crown univ τ.rem D

private theorem estimates [Tracks] [LawAPI]
    (v : θ.Valid) {K : Set (Slot θ.a)} (hK : IsCompact K) (hok : ∀ a ∈ K, Slot.OK a)
    {D : ℝ} (hd : 0 ≤ D) :
    ∃ C : ℝ, ∀ τ : Take θ, Cheap K D τ → τ.rem.Class 2 univ → Corrects τ C := by
  let k := θ.S + 5
  have hs : ↑(k + 1) + (3 : ℕ) / (2 : ℝ) < (θ.crown : ℝ) - 1 := by
    unfold k Turf.crown
    upar at v.tower
  obtain ⟨C, hc, cost⟩ := product_bound hK chartShift
    (fun a ha => chartShift_cd (hok a ha)) hd hs
  obtain ⟨C', hc', cost'⟩ := product_bound
    (hK.prod (isCompact_closedBall (0 : Slot θ.a) D))
    (fun ac => shiftRate ac.1 ac.2)
    (fun ac hac => shiftRate_cd (hok _ hac.1) _) hd hs
  refine ⟨C + (C' + C), fun τ q reg => ?_⟩
  intro T hT s h M hb t ht
  let b (y) := (s.slots y).frame
  have ds : ContDiffAt ℝ (2 : ℕ) s.slots t := (h.tune q.active).slots t ht
  have db : HasDerivAt b (deriv b t) t := (ds.differentiableAt (by norm_num)).fst.hasDerivAt
  have b0 : ‖b t‖ ≤ M := (frame_le (s.slots t)).trans (Gauge.cube_apply hb.2 ht)
  have m := (norm_nonneg _).trans b0
  have b1 : ‖deriv b t‖ ≤ M := velocity_le hb.2 (by upar at v.tower)
    (uniqueDiffOn_Icc hT) ht db
  have par : (τ.frame t, deriv τ.frame t) ∈ K ×ˢ Metric.closedBall 0 D :=
    ⟨q.frame t, Metric.mem_closedBall.mpr (by simpa using q.speed t)⟩
  have pg := WaveBall.pair q.crown t (mem_univ _)
  have d0 : TorBall (sob ((θ.crown : ℝ) - 1)) (τ.rem t) D :=
    TorBall.wmono pg.1 (sob_mono (sub_le_self _ zero_le_one))
  obtain ⟨u0, e0, p0⟩ := cost _ d0 _ (q.frame t) _ _ b0
  obtain ⟨u1, e1, p1⟩ := cost (τ.rem.dt t) pg.2 _ (q.frame t) _ _ b0
  obtain ⟨u2, e2, p2⟩ := cost' _ d0 _ par _ _ b0
  obtain ⟨u3, e3, p3⟩ := cost _ d0 _ (q.frame t) _ _ b1
  rw [show (θ.S : ℝ) + 5 = (k : ℝ) by simp [k], add_mul, add_mul]
  have nn := add_nonneg (mul_nonneg hc' m) (mul_nonneg hc m)
  refine ⟨State.mk (u0, u1 + (u2 + u3)) 0, ⟨e0, ?_, rfl⟩, ⟨?_, ?_⟩, ?_⟩
  · intro x hx
    change deriv (fun t => correction τ s t x) t = u1 x + (u2 x + u3 x)
    rw [(correction_deriv q.active reg (s := s) db x).deriv, map_add, ← e1 hx, ← e2 hx, ← e3 hx]
  · exact p0.mono (le_add_of_nonneg_right nn)
  · exact (p1.add (p2.add p3)).wmono (sob_mono (sub_le_self _ zero_le_one))
  · change ‖(0 : Slots θ)‖ ≤ _
    rw [norm_zero]
    exact add_nonneg (mul_nonneg hc m) nn

omit [Engine] in
private theorem little_one {E : Type} [AddCommGroup E] [Module ℝ E]
    {g : Gauge E} {x : Hy E} (v : g.Valid) (h : x ≺₀g[g] 1) :
    ∀ ε : ℝ, 0 < ε → Ev (g x ε) :=
  v.evValid.little_one.mp h

private theorem frames {K : Set (Slot θ.a)} (hK : IsCompact K) (o : IsOpen {b : Slot θ.a | b.OK})
    (ok : K ⊆ {b | b.OK}) (D : ℝ) :
    ∃ R₀, ∀ τ : Take θ, Cheap K D τ → ∀ R ≥ R₀, (program τ).Frames R := by
  obtain ⟨δ, hd, loc⟩ := hK.exists_cthickening_subset_open o ok
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn (f := id) continuousOn_id
  refine ⟨max (max D B) δ⁻¹, fun τ h R hR t => ?_⟩
  obtain ⟨hdb, he⟩ := max_le_iff.mp hR
  obtain ⟨d, b⟩ := max_le_iff.mp hdb
  have le : R⁻¹ ≤ δ := (inv_le_comm₀ ((inv_pos.mpr hd).trans_le he) hd).mpr he
  exact ⟨(hB _ (h.frame t)).trans b, (h.speed t).trans d, fun _ hx => loc
    (Metric.mem_cthickening_of_dist_le _ _ _ _ (h.frame t)
      ((Metric.mem_closedBall.mp hx).trans le))⟩

public theorem uniform_adjustment [Tracks] [LawAPI] {τ : Take θ}
    (reg : ∀ σ : Take θ, Active σ → σ.rem.Class 2 univ)
    (ha : Active τ) {σ : Hy (Take θ)} (hn : τ.Near σ) (hs : Ev (Active σ)) :
    ∃ C D : ℝ, Ev (Corrects σ C ∧ ∀ R ≥ D, (program σ).Frames R) := by
  have a := ha.play.aligned
  have o : IsOpen {b : Slot θ.a | b.OK} :=
    isOpen_iff_mem_nhds.mpr fun _ h => Slot.OK.eventually h
  have c : IsCompact (range τ.frame) := a.periodic.compact_of_continuous a.pos.ne'
    (continuous_iff_continuousAt.mpr fun t => (ha.frame_deriv t).continuousAt)
  obtain ⟨ε, he, ok⟩ := c.exists_cthickening_subset_open o (by
    rintro _ ⟨t, rfl⟩; exact (a.good t).ok)
  obtain ⟨p, hp⟩ := ha.play.pitch
  obtain ⟨q, hq⟩ := ha.play.crown
  obtain ⟨C, g⟩ := estimates ha.play.valid c.cthickening (fun _ h => ok h)
    (add_nonneg he.le ((Wave_valid.nonneg hq).trans (le_max_right p _)))
  obtain ⟨D, f⟩ := frames c.cthickening o ok (ε + max p q)
  refine ⟨C, D, ?_⟩
  have small := little_one (Take.brightness_valid θ) hn.image ε he
  filter_upwards [hs, small] with i act h
  have ds : Gauge.ofNorm.cube θ.pitch univ (σ.slots - τ.slots) ε := h.2.1
  have dr : Wave θ.crown univ (σ.rem - τ.rem) ε := h.2.2
  refine (fun h => ⟨g _ h (reg _ act), f _ h⟩) ⟨act, ?_, ?_, ?_⟩
  · intro t
    apply Metric.mem_cthickening_of_dist_le _ _ _ _ (mem_range_self t)
    rw [dist_eq_norm]
    exact (frame_le (σ.slots t - τ.slots t)).trans (Gauge.cube_apply ds (mem_univ t))
  · intro t
    have v := Gauge.ofNorm_valid.cube (F := Slots θ) θ.pitch (univ : Set ℝ)
    have b := v.add ds (v.mono hp (le_max_left _ q))
    rw [sub_add_cancel] at b
    exact velocity_le b (by unfold Turf.pitch Turf.sound Turf.cash; upar at ha.play.valid.tower)
      uniqueDiffOn_univ (mem_univ _) (act.frame_deriv t)
  · have b := Wave_valid.add dr (Wave_valid.mono hq (le_max_right p _))
    rwa [sub_add_cancel] at b

end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Interior
