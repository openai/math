module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.MR.Field
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraCubeIFT
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.StabRegUltra
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.StabPhiSolverPrelim
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Phi.Focus
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.RetakeAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.VGrow
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.StabWorkshopBoxAPI
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching

open scoped Names

open_stabilization_methods

/-!
# Chart of a matching game

This file defines a nonlinear testing map (including its field-code stream)
and the recalibration of trial fields used inside it.

## Recalibrating

A cube implicit function theorem application on a fixed finite-dimensional
slice to set detuning. See Hc (trial equation) and the methods for
period correction in Hm.

-/

set_option autoImplicit false

@[expose] public section
noncomputable section
open scoped SmoothBranching.Ultra.Grow

section
open SmoothBranching

open Filter Branching.Ultra SmoothBranching.Ultra Branching.Ground SmoothBranching.Ground
open scoped Topology SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

theorem Ultra.boxNorm_prod
    {E F : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [SeminormedAddCommGroup F] [NormedSpace ℝ F]
    {B : Hy Box} {x : HC (E × F)} {R : Hy ℝ → Hy ℝ → Prop} {b : Budget}
    [GRel R b] {t : Hy ℝ} :
    GBound R (Gauge.ofNorm.box B) x t ↔
      GBound R (Gauge.ofNorm.box B) x.1 t ∧ GBound R (Gauge.ofNorm.box B) x.2 t := by
  have h : Gauge.ofNorm (E := E × F) = Gauge.ofNorm.prod Gauge.ofNorm := by
    ext
    exact max_le_iff
  rw [h]
  exact Gauge.ofNorm_valid.evValid.box_prod_iff Gauge.ofNorm_valid.evValid

theorem Ultra.boxNorm_const
    {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {B : Hy Box} {b : Budget} (x : E) :
    x ≲g[b, Gauge.ofNorm.box B] 1 :=
  (gbound_ofNorm_iff.mpr (b.of_bound (.const ‖x‖))).const_box Gauge.ofNorm_valid.evValid B

/-! ## Finite-dimensional inputs for gauges -/

section

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem clm_finite_limit {ι : Type*} {l : Filter ι} {f : ι → E →L[ℝ] E}
    {v : E →L[ℝ] E} (h : ∀ x, Tendsto (fun i => f i x) l (𝓝 (v x))) :
    Tendsto f l (𝓝 v) := by
  let J : (E →L[ℝ] E) →ₗ[ℝ] (E → E) :=
    { toFun := fun u => u
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have e : LinearMap.ker J = ⊥ := LinearMap.ker_eq_bot.mpr DFunLike.coe_injective
  exact (LinearMap.isClosedEmbedding_of_injective e).isInducing.tendsto_nhds_iff.mpr
    (tendsto_pi_nhds.mpr h)

variable [AddCommGroup F] [Module ℝ F] {q : Gauge F}
    {R : Hy ℝ → Hy ℝ → Prop} {b : Budget} [rel : GRel R b] {r : Hy ℝ}

include rel

theorem Ultra.GBound.from_small {x : Hy E} (hx : GBound R Gauge.ofNorm x r)
    (v : q.Valid) (L : E →ₗ[ℝ] F) (h : ∀ y, q.mem (L y)) :
    GBound R q (L x) r := by
  let f : E →ₗ[ℝ] v.Space := L.codRestrict v.dom h
  let J := f.toContinuousLinearMap
  refine hx.map_constant ‖J‖ (.of_forall fun [_] {_} hx => ?_)
  exact v.mono (J x).ball (J.le_opNorm_of_le hx)

theorem Ultra.GBound.box_from_small {B : Hy Box} {x : HC E}
    (hx : GBound R (Gauge.ofNorm.box B) x r)
    (v : q.Valid) (L : E →ₗ[ℝ] F) (h : ∀ y, q.mem (L y)) :
    GBound R (q.box B) (L x) r :=
  hx.box_map (.of_forall v) L (fun _ g => g.from_small v L h)

end

namespace Stab.Phi.Cabin
open SmoothBranching.Stab

open Branching.EAlg SmoothBranching.EAlg Branching.Gear SmoothBranching.Gear Branching.Stab.MR SmoothBranching.Stab.MR Set

abbrev Film := Ground (Ten ℝ)

abbrev Dial (r : Rack) := (r.nodes → ℝ)

abbrev Rod (r : Rack) := Dial r →ₗ[ℝ] Film

variable {r : Rack}

def err (ρ : Rod r) (v : Film) (d y : Dial r) :=
  readD r (v + ρ y) - d

def tweak (ρ : Rod r) (v : Film) (d : Dial r) :=
  nearestRoot (err ρ v d)

theorem tweak_zero (ρ : Rod r) {v : Film} {d : Dial r} (h : readD r v = d) :
    tweak ρ v d = 0 :=
  nearestRoot_eq_zero (by rw [err, map_zero, add_zero, h, sub_self])

abbrev gapGauge : Gauge Film := Iso 102 univ

structure Port (b : Budget) (r : Rack) (u : Film) (v : Hy Film) : Prop where
  approach : Approach 100 r.keep uf @v u
  size : v ≲g[b, gapGauge] 1

structure Axle (u : Film) (ρ : Rod r) : Prop where
  licensed : Licensed r u
  gap (y) : gapGauge.mem (ρ y)
  right (y) : diffD r u (ρ y) = y

structure Reaches (ρ : Rod r) (v : Film) (d : Dial r) : Prop where
  tune : readD r v = d
  licensed : Licensed r v
  inj : Function.Injective (fun y => diffD r v (ρ y))

structure Want (b : Budget) (u : Film) (v : Hy Film) (d : Hy (Dial r)) : Prop
    extends Port b r u v where
  resid : ‖readD r v - d‖ ≺[b] 1

variable [IsoAPI] {u : Film} {b : Budget} {v w : Hy Film} {d e : Hy (Dial r)}

theorem approach_zero (h : v ≺₀g[b, gapGauge] 1) :
    Approach 100 r.keep uf @v 0 := by
  apply IsoAPI.small_approach (k := 102) (by decide) clean_zero
  simpa only [sub_zero] using h.little_mono b.base_le

theorem Port.add (hv : Port b r u v) (hw : w ≺₀g[b, gapGauge] 1) :
    Port b r u (v + w) where
  size := Iso_evValid.add hv.size hw.bound
  approach := add_zero u ▸ hv.approach.add (approach_zero hw)

theorem Port.close (hv : Port b r u v) (hw : w - v ≺₀g[b, gapGauge] 1) :
    Port b r u w := by simpa only [add_sub_cancel] using hv.add hw

theorem Port.matching (hv : Port b r u v) (hu : Licensed r u)
    (hw : w - v ≺₀g[b, gapGauge] 1) :
    ‖readD r w - readD r v‖ ≺[b] 1 := by
  intro h
  let y : Hy (Dial r) := readD r w - readD r v
  change 1 ≲[b] ‖y‖ at h
  have inv : ‖y‖⁻¹ ≲[b] 1 := by ugrow [h]
  have nz : Ev (‖y‖ ≠ 0) := by ugrow [h]
  have tiny : ‖y‖⁻¹ • (w - v) ≺₀g[b, gapGauge] 1 := by
    simpa only [one_mul] using Iso_evValid.smul inv hw
  have g := hu.secant hv.approach (hv.close hw).approach (approach_zero tiny)
  have z : diffD r u 0 = 0 := by
    simpa only [zero_smul, add_zero] using hu.linear clean_zero clean_zero 0 0
  rw [z] at g
  have e := tendsto_nhds_unique_of_eventuallyEq g.norm
    (tendsto_const_nhds (x := (1 : ℝ))) (nz.mono fun h => by
      change ‖‖y‖⁻¹ • y‖ = 1
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ h])
  simp at e

theorem Want.close (hv : Want b u v d) (hu : Licensed r u)
    (hw : w - v ≺₀g[b, gapGauge] 1) (he : ‖e - d‖ ≺₀[b] 1) :
    Want b u w e :=
  ⟨hv.toPort.close hw, by
    have g : ‖readD r w - readD r v + (readD r v - d) - (e - d)‖ ≺[b] 1 := by
      vgrow [hv.resid, hv.matching hu hw, he]
    simpa only [sub_add_sub_cancel, sub_sub_sub_cancel_right] using g⟩

variable {ρ : Rod r}

theorem Axle.clean (a : Axle u ρ) (y) :
    Clean 100 r.keep (ρ y) :=
  (IsoAPI.clean (by decide : 100 + 2 ≤ 102) (a.gap y)).mono (subset_univ _)

theorem Axle.push (a : Axle u ρ) (h : Port b r u v)
    {y : Hy (Dial r)} (hy : ‖y‖ ≺[b] 1) :
    Port b r u (v + ρ y) :=
  h.add ((gbound_ofNorm_iff.mpr hy.little).from_small Iso_valid ρ a.gap)

theorem Axle.diff (a : Axle u ρ) {f : Film} {d y : Dial r}
    (h : DifferentiableAt ℝ (err ρ f d) y)
    (lic : Licensed r (f + ρ y)) (z : Dial r) :
    fderiv ℝ (err ρ f d) y z = diffD r (f + ρ y) (ρ z) := by
  let l := 𝓝[≠] (0 : ℝ)
  let g := f + ρ y
  let j (t : ℝ) := f + ρ (y + t • z)
  have eq (t) : j t = g + t • ρ z := by
    rw [← map_smul, add_assoc, ← map_add]
  have base : Approach 100 r.keep l (fun _ => g) g := lic.clean.approach
  have near : Approach 100 r.keep l j g := by
    have c : Approach 100 r.keep l (fun _ => ρ z) (ρ z) := (a.clean z).approach
    simpa only [zero_smul, add_zero] using
      (base.add (c.smul nhdsWithin_le_nhds)).congr (.of_forall (fun t => (eq t).symm))
  have slope : Approach 100 r.keep l (fun t => t⁻¹ • (j t - g)) (ρ z) :=
    (a.clean z).approach.congr (by
      filter_upwards [self_mem_nhdsWithin] with t ht
      rw [eq, add_sub_cancel_left, inv_smul_smul₀ (show t ≠ 0 from ht)])
  refine tendsto_nhds_unique_of_eventuallyEq
    ((h.hasFDerivAt.hasLineDerivAt z).tendsto_slope_zero)
    (lic.secant base near slope) ?_
  exact .of_forall (fun _ => congrArg _ (sub_sub_sub_cancel_right ..))

theorem Axle.diff_limit (a : Axle u ρ) (h : Port b r u v)
    (hd : Ev (DifferentiableAt ℝ (err ρ v d) 0)) :
    Near (𝓝 (ContinuousLinearMap.id ℝ (Dial r))) (fderiv ℝ (err ρ v d) 0) := by
  apply clm_finite_limit
  intro z
  have near := a.push h (y := 0) (by vgrow [])
  have i := a.licensed.tendsto_diff near.approach (a.clean z).approach
  rw [a.right] at i
  refine i.congr' ?_
  filter_upwards [hd, a.licensed.persists near.approach] with _ dh lic
  exact (a.diff dh lic z).symm

variable [RackBox] {B : Hy Box} {V : HC Film} {D : HC (Dial r)}

theorem Axle.err_box (a : Axle u ρ) (dim : Ev (B.dim ≤ 20))
    (ports : ∀ s : Hy (Finset ℕ), Ev (s ⊆ B.axes) → Port b r u (vertex s V))
    (hv : V ≲g[b, gapGauge.box B] 1) (hd : D ≲g[b, Gauge.ofNorm.box B] 1) :
    CubeBound b B (err ρ V D) := by
  intro Y tiny hy
  have size := (Iso_evValid.box B).add hv
    ((gbound_box_of_N hy).box_from_small Iso_valid ρ a.gap)
  have g := RackBox.box (ui := V + ρ Y) a.licensed dim
    (fun s hs => (a.push (ports s hs) (tiny s hs)).approach) le_rfl size
  exact ((EvValid.box (.of_forall Gauge.ofNorm_valid) B).sub
    (gbound_box_of_N g) hd).box_N ((Budget.PowClosed.const 20).of_le dim)

omit [IsoAPI] [RackBox] in
theorem _root_.OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ultra.UnitOn.stable_limit
    {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {L : E →L[ℝ] F} (i : L.IsInvertible) {A : Hy (E →L[ℝ] F)}
    (h : Near (𝓝 L) A) :
    UnitOn b A :=
  have i₀ : UnitOn .base L := ⟨.of_forall i, .const _⟩
  have h₁ : UnitOn .base A := i₀.perturb (by
    simpa only [near_nhds_iff, dist_eq_norm_sub, Budget.strict_base] using h)
  ⟨h₁.isInvertible,h₁.bound.mono b.base_le⟩

theorem Want.rootable (a : Axle u ρ) (h : Want b u v d) :
    Rootable b (err ρ v d) := by
  have t : Near (𝓝 (readD r u)) (readD r v) := a.licensed.tendsto h.approach
  have size : d ≲g[b, Gauge.ofNorm] 1 := by
    have g : ‖readD r v - readD r u‖ ≲[b] 1 :=
      b.of_bound (by
        simp only [near_nhds_iff, dist_eq_norm_sub] at t
        exact t.bound)
    have s : ‖(readD r v - readD r u) + readD r u - (readD r v - d)‖ ≲[b] 1 := by
      vgrow [g,h.resid]
    simp only [sub_add_cancel, sub_sub_cancel] at s
    exact gbound_ofNorm_iff.mpr s
  have reg : C11 b (err ρ v d) :=
    fun B dim _ => a.err_box (dim.mono (fun i => i.trans (by decide)))
      (fun _ _ => h.toPort) (h.size.const_box Iso_evValid B)
      (size.const_box (.of_forall Gauge.ofNorm_valid) B)
  exact ⟨reg, UnitOn.stable_limit ⟨.refl .., rfl⟩
    (a.diff_limit h.toPort (reg.diff (by vgrow []))),
    by simpa only [err,map_zero,add_zero] using h.resid⟩

theorem Want.tiny (a : Axle u ρ) (h : Want b u v d) :
    ‖tweak ρ v d‖ ≺[b] 1 :=
  (h.rootable a).tiny

theorem Want.tuned (a : Axle u ρ) (h : Want b u v d) :
    Port b r u (v + ρ (tweak ρ v d)) :=
  a.push h.toPort (h.tiny a)

theorem Want.reaches (a : Axle u ρ) (h : Want b u v d) :
    Ev (Reaches ρ (v + ρ (tweak ρ v d)) d) := by
  have g := h.rootable a
  have sm := h.tiny a
  filter_upwards [a.licensed.persists (h.tuned a).approach,
    g.zero, g.c11.diff sm, (g.c11.unit g.unit sm).isInvertible] with _ lic eq dh unit
  exact ⟨sub_eq_zero.mp eq, lic,
    fun x y e => unit.injective ((a.diff dh lic x).trans (e.trans (a.diff dh lic y).symm))⟩

theorem Axle.tweak_box (a : Axle u ρ) (dim : Ev (B.dim ≤ 20))
    (ports : ∀ s : Hy (Finset ℕ), Ev (s ⊆ B.axes) → Want b u (vertex s V) (vertex s D))
    (hv : V ≲g[b, gapGauge.box B] 1) (hd : D ≲g[b, Gauge.ofNorm.box B] 1) :
    tweak ρ V D ≲g[b, Gauge.ofNorm.box B] 1 :=
  gbound_box_of_N (cube_roots (g := err ρ V D) dim
    (fun s hs => (ports s hs).rootable a)
    (a.err_box dim (fun s hs => (ports s hs).toPort) hv hd))

end Stab.Phi.Cabin
end

/-!
## The chart and the testing map

The chart parameters are fixed at a positive period, turf with its
levels of regularity, rack of detuning meters, and chosen columns for
compensating them. Trial knobs here include

* a code (ambient Hilbert space),
* the slot normalization,
* data for making a trial (e.g. the tape).

We organize these into one `Ticket`, then score that using the rates, the
recalibration knob, and a field-code stream, especially its compact
part. Aiming for zero on that stream enforces the field equation.
-/

namespace Stab.Phi.Cabin
open scoped Extensions.Matrix
open SmoothBranching SmoothBranching.Stab

open Branching.Ultra SmoothBranching.Ultra Set Branching.EAlg SmoothBranching.EAlg Branching.Ground SmoothBranching.Ground Branching.Gear SmoothBranching.Gear Branching.Stab.MR SmoothBranching.Stab.MR SmoothBranching.Stab.Codec
open scoped SmoothBranching.FastInstances FastGround SmoothBranching.Weyl.Fast
open scoped Matrix.Norms.Elementwise SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed Cusp.Fast

sb_fix_matrix

variable [Radio] {θ : Turf} {r : Rack}

abbrev low (θ : Turf) := Low θ θ.xlo univ
abbrev rich (θ : Turf) := Rich θ θ.xlo univ

structure Setup (θ : Turf) (r : Rack) where
  period : ℝ
  rod : Rod r

abbrev Setup.key (K : Setup θ r) : Focus θ := ⟨θ.xlo, K.period⟩

structure Sound (K : Setup θ r) : Prop where
  valid : θ.Valid
  key : K.key.Facts
  rod_rich y : (rich θ).mem (K.rod y)
  rod_periodic y : Function.Periodic (K.rod y) K.period
  rod_canon y : Canon (K.rod y)

structure Ticket (K : Setup θ r) where
  x : X
  norm : Frame.Rates
  goal : Dial r
  seed : Bichar.Phase
  stamp : Take θ
  source : Film

variable {K : Setup θ r}

namespace Ticket

variable (z : Ticket K)

def raw : Film := K.key.read z.x

def y : Dial r := tweak K.rod z.raw z.goal

def field : Film := z.raw + K.rod z.y

def temp : Take θ := { z.stamp with u := z.field }

variable [Cusp.Engine]

def play : Take θ := z.temp.retake z.seed z.norm

def fit (p : Props) : Film := phi p z.play z.source

def echo (p : Props) : X := K.key.write (K.rod z.y) - K.key.write (z.fit p)

def stream (p : Props) : X := z.x + z.echo p

end Ticket

section

variable [Cusp.Engine]

structure Good (p : Props) (z : Ticket K) : Prop where
  period : z.play.P = K.period
  norms : z.play.norms = z.norm
  reaches : Reaches K.rod z.play.u z.goal
  admits : Admits p z.play
  charge : Charge θ z.play.P z.source

/-- Center ticket for a play. -/
structure Centers (z : Ticket K) (t : Take θ) : Prop where
  period : t.P = K.period
  playing : t.Playing z.source
  stamp : z.stamp = t
  norm : z.norm = t.norms
  seed : z.seed = t.red
  x : z.x = K.key.write t.u
  tune : t.tune r = z.goal

/-- Clearance of a whole box for the testing map. -/
structure Green (b : Budget) (B : Hy Box) (p : Hy Props) (z : HC (Ticket K)) : Prop where
  stack : Stack b B p z.play
  charged : Charged b B z.play z.source
  period : Ev (B.At (z.play.P = K.period))
  norms : Ev (B.At (z.play.norms = z.norm))
  reaches : Ev (B.At (Reaches K.rod z.play.u z.goal))
  x : z.x ≲g[b, Gauge.ofNorm.box B] 1
  y : z.y ≲g[b, Gauge.ofNorm.box B] 1
  detail : z.play.slots ≲g[b, (Gauge.ofNorm.cube 3 univ).box B] 1

end

/-! ## Through the codec -/

namespace Sound

variable (h : Sound K)
include h

theorem rod_low y : (low θ).mem (K.rod y) :=
  (h.rod_rich y).imp fun _ g => WS_of_le g (by turf_pay h.valid) (by turf_pay h.valid)

theorem read_low x : (low θ).mem (K.key.read x) :=
  let ⟨_,g⟩ := h.key.bounds
  ⟨_,g.read x⟩

theorem rod_written y : K.key.read (K.key.write (K.rod y)) = K.rod y :=
  h.key.read_write (h.rod_periodic y) (h.rod_rich y) (h.rod_canon y)

section

variable {R : Hy ℝ → Hy ℝ → Prop} {b : Budget} [rel : GRel R b]
  {s : Hy ℝ} {B : Hy Box}

include rel

theorem read {x : Hy X} (hx : GBound R Gauge.ofNorm x s) :
    GBound R (low θ) (K.key.read x) s :=
  let ⟨C,g⟩ := h.key.bounds
  hx.map_constant C (.of_forall fun [_] {_} hx => WS_valid.mono (g.read _)
    (mul_le_mul_of_nonneg_left hx g.pos.le))

theorem read_box {x : HC X} (hx : GBound R (Gauge.ofNorm.box B) x s) :
    GBound R ((low θ).box B) (K.key.read x) s :=
  hx.box_map WS_evValid K.key.read fun _ => h.read

theorem write {u : Hy Film} (hp : Ev (Function.Periodic u K.period))
    (hu : GBound R (rich θ) u s) :
    GBound R Gauge.ofNorm (K.key.write u) s :=
  let ⟨C,g⟩ := h.key.bounds
  hu.map_constant C (hp.mono fun hp _ hu => g.write hp hu)

theorem write_box {u : HC Film} (hp : Ev (B.At (Function.Periodic u K.period)))
    (hu : GBound R ((rich θ).box B) u s) :
    GBound R (Gauge.ofNorm.box B) (K.key.write u) s := by
  obtain ⟨C,g⟩ := h.key.bounds
  apply hu.map_constant C
  filter_upwards [hp] with _ hp r hr f hf
  have per : Function.Periodic (B.coeff f.axes (f.pull u)) K.period :=
    B.coeff_closed (fun v : Film => Function.Periodic v K.period) (fun _ => rfl)
      (fun p q => p.add q) (fun a _ p t => congrArg (a • ·) (p t)) (fun _ _ => hf.pull hp)
  have j := g.write per (hr f hf)
  rw [Box.map_coeff_linear] at j
  exact j

omit h rel in
theorem window_box {x : HC X} (hx : Ev (B.At (K.key.write (K.key.read x) = x)))
    (hu : GBound R ((rich θ).box B) (K.key.read x) s) :
    GBound R (K.key.window.box B) x s := by
  apply hu.map
  filter_upwards [hx] with _ hx r hr f hf
  constructor
  · rw [Box.map_coeff_linear]; exact hr f hf
  · change K.key.write (K.key.read (B.coeff f.axes (f.pull x))) = _
    rw [Box.map_coeff_linear, Box.map_coeff_linear]
    exact Box.coeff_congr _ (fun _ _ => hf.pull hx)

end

variable [RegAPI]

theorem low_class_neat {u : Film} (hu : (low θ).mem u) : u.Class 1 univ :=
  (low_class h.valid hu).of_le (by decide)

theorem field_canon (z : Ticket K) : Canon z.field :=
  (h.key.canon _).add_class (h.rod_canon _)
    (h.low_class_neat (h.read_low _)) (h.low_class_neat (h.rod_low _))

omit [RegAPI] in
theorem field_periodic (z : Ticket K) : Function.Periodic z.field K.period :=
  (h.key.periodic _).add (h.rod_periodic _)

theorem rod_gap y : gapGauge.mem (K.rod y) :=
  ws_iso (h.rod_low y) (by turf_pay h.valid)

variable [Cusp.Engine] {t : Take θ} {f : Film}

theorem rich_play (play : t.Playing f) : (rich θ).mem t.u :=
  iso_ws play.sound play.per (by turf_pay h.valid)

theorem write_play (play : t.Playing f) (period : t.P = K.period) :
    K.key.read (K.key.write t.u) = t.u :=
  h.key.read_write (show Function.Periodic _ K.period from period ▸ play.period) (h.rich_play play) play.canon

end Sound

/-! ## The testing map -/

namespace Good

variable [Cusp.Engine] [PhiAPI] {z : Ticket K} {p : Props}
  (h : Sound K) (g : Good p z)

include g

theorem reception : Reception p z.play z.source (z.fit p) :=
  PhiAPI.value g.admits g.charge

include h

theorem rich_fit : (rich θ).mem (z.fit p) :=
  g.reception.plus.imp fun _ hw => WS_of_le hw (by turf_pay h.valid) (by turf_pay h.valid)

omit h in
theorem fit_periodic : Function.Periodic (z.fit p) K.period :=
  g.period ▸ g.reception.periodic

theorem read_echo : K.key.read (z.echo p) = K.rod z.y - z.fit p := by
  rw [Ticket.echo, map_sub, h.rod_written,
    h.key.read_write g.fit_periodic (g.rich_fit h) g.reception.canon]

theorem write_echo : K.key.write (K.key.read (z.echo p)) = z.echo p := by
  rw [g.read_echo h, map_sub]; rfl

theorem read_stream : K.key.read (z.stream p) = z.play.u - z.fit p := by
  rw [Ticket.stream, map_add, g.read_echo h]
  exact (add_sub_assoc ..).symm

theorem stream_eqn (t : ℝ) :
    EqOn (z.play.push p (K.key.read (z.stream p)) t) ((z.play.F - z.source) t) Ha.ki := by
  intro x hx
  rw [g.read_stream h, map_sub]
  change z.play.push p z.play.u t x - z.play.push p (z.fit p) t x = _
  rw [g.reception.eqn t hx]
  change _ - (_ - z.play.F t x + _) = z.play.F t x - _
  rw [← sub_sub, sub_sub_cancel]

theorem silence (zero : z.stream p = 0) : z.play.Playing z.source :=
  (PhiAPI.fixed g.admits g.charge).mp (by
    have e := g.read_stream h
    rw [zero, map_zero] at e
    exact (sub_eq_zero.mp e.symm).symm)

end Good

namespace Centers

variable [Cusp.Engine] [RegAPI] {z : Ticket K} {t : Take θ} {p : Props}
    (h : Sound K) (c : Centers z t)

include h c

theorem raw : z.raw = t.u :=
  (congrArg _ c.x).trans (h.write_play c.playing c.period)

theorem y : z.y = 0 :=
  tweak_zero _ ((congrArg _ (c.raw h)).trans c.tune)

theorem play [RetakeAPI] : z.play = t := by
  rw [Ticket.play, Ticket.temp, Ticket.field, c.y h, map_zero, add_zero,
    c.raw h, c.stamp, c.norm, c.seed]
  exact c.playing.retake_self

theorem fit [RetakeAPI] [PhiAPI] (g : Good p z) :
    z.fit p = t.u :=
  (((PhiAPI.fixed g.admits g.charge).mpr ((c.play h).symm ▸ c.playing)).trans
    (congrArg _ (c.play h)))

theorem stream [RetakeAPI] [PhiAPI] (g : Good p z) :
    z.stream p = 0 := by
  rw [Ticket.stream, Ticket.echo, c.y h, c.fit h g, map_zero, map_zero,
    c.x, add_sub_cancel]

end Centers

namespace Green
open scoped SmoothBranching.FilterAll

variable [Cusp.Engine] {z : HC (Ticket K)} {p : Hy Props} {B : Hy Box} {b : Budget}
    (h : Sound K) (g : Green b B p z)

include g

theorem good : Ev (B.At (Good p z)) :=
  filter_all _i => fun _ i =>
    ⟨(¡(g.period)) i, (¡(g.norms)) i, (¡(g.reaches)) i,
      (¡(g.stack.admits)) i, (¡(g.charged.good)) i⟩

theorem rates : z.play.rates ≲g[b, Gauge.ofNorm.box B] 1 :=
  g.stack.seat.rates

theorem slots : z.play.slots ≲g[b, (Gauge.ofNorm.cube 2 univ).box B] 1 :=
  g.stack.seat.band

variable [PhiAPI]

include h

theorem fit : z.fit p ≲g[b, (rich θ).box B] 1 :=
  (PhiAPI.box g.stack g.charged).1.box_ws_of_le (by turf_pay h.valid) (by turf_pay h.valid)

theorem read : K.key.read (z.echo p) ≲g[b, (rich θ).box B] 1 :=
  ((WS_evValid.box B).sub (g.y.box_from_small WS_valid _ h.rod_rich)
    (g.fit h)).box_congr
    (filter_all _i => fun _ i => (((¡(g.good)) i).read_echo h).symm)

theorem window : z.echo p ≲g[b, K.key.window.box B] 1 :=
  Sound.window_box (filter_all _i => fun _ i => ((¡(g.good)) i).write_echo h) (g.read h)

theorem echo : z.echo p ≲g[b, Gauge.ofNorm.box B] 1 :=
  (h.write_box (.of_forall (fun _ => h.key.periodic _)) (g.read h)).box_congr
    (filter_all _i => fun _ i => ((¡(g.good)) i).write_echo h)

theorem stream : z.stream p ≲g[b, Gauge.ofNorm.box B] 1 :=
  (normOK.box B).add g.x (g.echo h)

theorem bright (dim : Ev (B.dim ≤ 16)) (zero : Ev (B.At (z.stream p = 0))) :
    z.play.image ≲g[b, (Take.brightness θ).box B] 1 :=
  PhiAPI.box_light g.stack g.charged dim
    (filter_all _i => fun _ i => ((¡(g.good)) i).silence h ((¡zero) i))

end Green

/-! ## Providing recalibration near centers -/

section

variable [Cusp.Engine] {t : Hy (Take θ)} {u : Film} {b : Budget}

/-- A center of play with particular target dials. -/
structure Dock (b : Budget) (K : Setup θ r) (u : Film)
    (t : Hy (Take θ)) (d : Hy (Dial r)) : Prop where
  period : Ev (t.P = K.period)
  play : Ev (∃ f, t.Playing f)
  calibrated : Ev (t.tune r = d)
  low : t.u ≲g[b, low θ] 1
  approach : Approach 100 r.keep uf (fun _ => t.u) u

structure NearDock (b : Budget) (u : Film) (t : Hy (Take θ)) (d : Hy (Dial r))
    (z : Hy (Ticket K)) : Prop extends Dock b K u t d where
  x : z.x - K.key.write t.u ≺₀g[b, Gauge.ofNorm] 1
  goal : ‖z.goal - d‖ ≺₀[b] 1

structure Geared (K : Setup θ r) (u : Film) : Prop extends Sound K where
  axle : Axle u K.rod

namespace NearDock

variable [RegAPI] {d : Hy (Dial r)} {z : Hy (Ticket K)} (g : Geared K u)
  (n : NearDock b u t d z)
include g n

theorem raw : z.raw - t.u ≺₀g[b, low θ] 1 := by
  apply (g.read n.x).congr
  filter_upwards [n.period,n.play] with _ period play
  obtain ⟨_,play⟩ := play
  rw [map_sub,g.write_play play period]
  rfl

variable [IsoAPI]

theorem want : Want b u z.raw z.goal := by
  have ref : Want b u t.u d :=
    ⟨⟨n.approach, n.low.fit_iso (by turf_pay g.valid)⟩, by
      have e : Ev (readD r t.u = d) := n.calibrated
      vgrow [show Ev (readD r t.u - d = 0) from e.mono (fun h => sub_eq_zero.mpr h)]⟩
  exact ref.close g.axle.licensed ((n.raw g).fit_iso (by turf_pay g.valid)) n.goal

variable [RackBox]

theorem y : ‖z.y‖ ≺[b] 1 :=
  (n.want g).tiny g.axle

theorem reaches : Ev (Reaches K.rod z.play.u z.goal) :=
  (n.want g).reaches g.axle

theorem field : z.play.u - t.u ≺₀g[b, low θ] 1 :=
  (WS_evValid.add (n.raw g)
    ((gbound_ofNorm_iff.mpr (n.y g).little).from_small WS_valid _ g.rod_low)).congr
    (.of_forall (sub_add_eq_add_sub ..))

end NearDock
end

structure Gray (b : Budget) (B : Hy Box) (u : Film) (z : HC (Ticket K)) : Prop where
  dim : Ev (B.dim ≤ 20)
  want (s : Hy (Finset ℕ)) (hs : Ev (s ⊆ B.axes)) :
    Want b u (vertex s z).raw (vertex s z).goal
  x : z.x ≲g[b, Gauge.ofNorm.box B] 1
  goal : z.goal ≲g[b, Gauge.ofNorm.box B] 1

namespace Gray

variable [RegAPI] [IsoAPI] [RackBox] {z : HC (Ticket K)} {B : Hy Box} {u : Film} {b : Budget}
    (g : Geared K u) (h : Gray b B u z)
include g h

theorem y : z.y ≲g[b, Gauge.ofNorm.box B] 1 :=
  g.axle.tweak_box (V := z.raw) (D := z.goal) h.dim h.want
    ((g.read_box h.x).fit_box_iso (by turf_pay g.valid)) h.goal

theorem field : z.field ≲g[b, (low θ).box B] 1 :=
  (WS_evValid.box B).add (g.read_box h.x)
    ((h.y g).box_from_small WS_valid _ g.rod_low)

omit [RegAPI] in
theorem reaches : Ev (B.At (Reaches K.rod z.field z.goal)) :=
  ev_at.mpr fun s hs => (h.want s hs).reaches g.axle

end Gray

/-! ## Preparing a chart -/

def gaugeRead (r : Rack) (u : Film) : Film →ₗ[ℝ] Dial r :=
  Ha.total (Clean 100 r.keep) (diffD r u)

omit [Radio] in
theorem read_clean {u v : Film} (h : Licensed r u) (g : Clean 100 r.keep v) :
    gaugeRead r u v = diffD r u v :=
  Ha.total_eq
    (fun _ _ x y => ⟨x.add y, by simpa only [one_smul] using h.linear x y 1 1⟩)
    (fun a _ x => ⟨x.smul a,
      by simpa only [zero_smul, add_zero] using h.linear x x a 0⟩)
    g

omit [Radio] in
theorem rich_gap [RegAPI] {v : Film} (ok : θ.Valid) (hv : (rich θ).mem v) :
    gapGauge.mem v :=
  ws_iso hv (by turf_pay ok)

omit [Radio] in
theorem read_gap [IsoAPI] {u v : Film} (h : Licensed r u) (g : gapGauge.mem v) :
    gaugeRead r u v = diffD r u v :=
  read_clean h ((IsoAPI.clean (by decide : 100 + 2 ≤ 102) g).mono (subset_univ _))

theorem geared [IsoAPI] [RegAPI] [FocusAPI] {u : Film} {P : ℝ}
    (ok : θ.Valid) (pos : 0 < P) (lic : Licensed r u)
    (cols : ∀ y, ∃ v : Film, Canon v ∧ Function.Periodic v P ∧
      (rich θ).mem v ∧ diffD r u v = y) :
    ∃ ρ, Geared (θ := θ) ⟨P,(ρ : Rod r)⟩ u := by
  let R (y : Dial r) (v : Film) : Prop :=
    Canon v ∧ Function.Periodic v P ∧ (rich θ).mem v ∧ gaugeRead r u v = y
  have neat {v : Film} (g : (rich θ).mem v) : v.Class 1 univ :=
    ws_class g (by turf_pay ok)
  have add {y v z w} (h : R y v) (g : R z w) : R (y+z) (v+w) :=
    ⟨h.1.add_class g.1 (neat h.2.2.1) (neat g.2.2.1), h.2.1.add g.2.1,
      WS_valid.add_mem h.2.2.1 g.2.2.1, by rw [map_add,h.2.2.2,g.2.2.2]⟩
  have smul (c : ℝ) {y v} (h : R y v) : R (c • y) (c • v) :=
    ⟨h.1.smul_class (neat h.2.2.1) _, fun t => congrArg (c • ·) (h.2.1 t),
      WS_valid.smul_mem c h.2.2.1, by rw [map_smul,h.2.2.2]⟩
  have hit (y) : R y (Ha.chooseLin R y) := by
    obtain ⟨v,ca,per,g,e⟩ := cols y
    have a : R y v := ⟨ca,per,g,(read_gap lic (rich_gap ok g)).trans e⟩
    exact Ha.chooseLin_spec (by simpa only [zero_smul] using smul 0 a) @add @smul y v a
  exact ⟨Ha.chooseLin R,
    ⟨ok,FocusAPI.facts ⟨ok,.inl rfl,pos⟩,fun y => (hit y).2.2.1,
      fun y => (hit y).2.1,fun y => (hit y).1⟩,lic,
    fun y => rich_gap ok (hit y).2.2.1,fun y =>
      (read_gap lic (rich_gap ok (hit y).2.2.1)).symm.trans (hit y).2.2.2⟩

end Stab.Phi.Cabin

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching
