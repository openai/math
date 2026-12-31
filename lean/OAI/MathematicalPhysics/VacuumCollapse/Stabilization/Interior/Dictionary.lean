module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Physics.Tube

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.Wiring
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.SlabLyrics
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Interior.Bridge
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Frame.InstantAPI
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Slab.Local
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Life.SeamLife
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.CoreWave
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.WiringAct
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Interior

open scoped Names

open_stabilization_methods

open Stabilization

/-!
# Song dictionary

For any solution of the semantic equations, the state agrees with
the corrected seam state. We don't need an equivalence: the slab theory
produces solutions on a larger disk, and we show uniqueness directly
on the smaller disk.

Contents:

* Profile specification and base
* Dictionary between linearizations and songs
* Triangularity
* Uniqueness
* BridgeAPI instance
-/

set_option autoImplicit false

noncomputable section
open SmoothBranching
open scoped SmoothBranching.Ultra.UPar

/-! ## Profile specification and base -/

section
open Stabilization.Branching

open Set Filter SmoothBranching.Cusp Stabilization.Branching.Cusp SmoothBranching.Stab Stabilization.Branching.Stab
open scoped ContDiff Topology SmoothBranching.FastInstances Stabilization.Branching.Cusp.Fast

variable {θ : Turf} {τ : Take θ} {T : Set ℝ} {t : ℝ} {v : Body θ}

namespace Active

variable [Engine] (ha : Active τ)
include ha

/-! ### Base regularity and coordinates -/

theorem regular : Program.Regular (program τ).base univ where
  cd := ha.play.smooth.of_le (by unfold Turf.xt; upar at ha.play.valid.tower)
  slots r hr := (ha.play.slots r hr).of_le (by
    norm_cast
    unfold Turf.xt
    upar at ha.play.valid.tower)

theorem view (t : ℝ) : (τ.tip.view t).Well τ.cut :=
  ha.play.reg.view trivial

theorem inner (t : ℝ) (y : V 3) (hy : ‖y‖ ≤ τ.cut) :
    rad ((τ.frame t).X y) < 0.12 :=
  (ha.play.foot t trivial _ ⟨y, by simpa, rfl⟩).1

theorem ok (t : ℝ) : (τ.frame t).OK := (ha.view t).ok

theorem coordinates : (program τ).Coordinates where
  aligned := ha.play.aligned
  red := ha.play.red
  view := ha.view
  footprint t y hy :=
    ⟨ha.inner t y hy, (ha.play.foot t trivial _ ⟨y, by simpa, rfl⟩).2.1⟩
  smooth t := rel_cd (ha.ok t)
  reference t := rel_self (ha.ok t)
  near t b y hy := rel_near (ha.ok t) b (ha.inner t y hy)
  far _ _ _ hx := rel_far _ _ hx

theorem fed : Fed θ τ.P (fun _ => τ.tape) :=
  let ⟨_, hR, hp⟩ := ha.play.tape
  fed_const hR hp

theorem reconstruction [TransportAPI] [EmitAPI] [FlashAPI] :
    (program τ).Reconstruction where
  open_view := isOpen_iff_mem_nhds.mpr fun _ hw => View.Well.eventually hw
  sum hw _ hz := (EmitAPI.sum ha.play.valid ha.play.pos ha.fed hz hw).1.summable
  lift hw := TransportAPI.facts ha.play.valid hw.toFine
  cd hw _ _ := FlashAPI.cd_lead ha.play.valid _ _ _ _ hw.toFine
  support hw _ _ hz := (FlashAPI.vanish ha.play.valid _ _ hw.toFine hz).self_of_nhds
  lead hH hw k A hA := by
    obtain ⟨C, h⟩ := FlashAPI.lead ha.play.valid ha.play.reg.pos hH
      (fun _ hx => (hw _ hx).toFine) k A
    refine ⟨C * Weyl.size (k + θ.S ^ 4) τ.tape, fun w hw d hd y hy => ?_⟩
    rw [mul_right_comm]
    exact h w hw d ((neg_nonpos.mpr hA).trans hd) y hy τ.tape

/-! ### The field equation -/

theorem shape : Ha.Shape 1 τ.scene := by
  rw [ha.play.shrink]
  exact ha.play.studio.setup.shape.of_le le_top

theorem probe_in (z : V 4) (hz : z ∈ τ.scene.sensors) : sp z ∈ Ha.ki := by
  have : rad (sp z) < 0.120 := hz.elim
    (fun h => ha.play.studio.setup.supp (Or.inl h))
    (fun h => ha.play.studio.recv h)
  exact this.le.trans (by norm_num)

theorem listen : Ha.orthodox.ListenOK τ.scene τ.u (τ.scene.region T) where
  one _ _ := (ha.regular.cd.of_le (by upar at ha.play.valid.tower : 1 ≤ _)).at trivial
  cd z hz := by
    rw [Ground.uncurry_j1]
    exact EAlg.Reduced.C_cd contDiffAt_id (ha.play.studio.good _ _ (ha.probe_in _ hz.1))

theorem wave_var {T : ℝ} (hv : Program.Regular v (Icc 0 T)) (ht : t ∈ Icc 0 T)
    {x : V 3} (hx : x ∈ chamber) :
    HasDerivAt (fun h : ℝ => τ.scene.F (τ.u + h • v.u) t x)
      (τ.scene.dF τ.u v.u t x) 0 := by
  have near : Ha.OneNear (τ.scene.region (Icc 0 T)) v.u := fun z hz =>
    (hv.cd.of_le (by upar at ha.play.valid.tower : 1 ≤ _)).at hz.2
  have eu := ha.listen.evalξ ha.shape (.Icc_zero ha.shape.span_pos _) near 0 ht
    ((ha.regular.cd.of_le (by upar at ha.play.valid.tower : 2 ≤ _)) t trivial x)
    ((hv.cd.of_le (by upar at ha.play.valid.tower : 2 ≤ _)) t ht x)
    (EAlg.Reduced.form_smoothAt (ha.play.studio.good _ _ (chamber_sub hx)))
  simpa only [smul_zero, add_zero] using! eu

theorem eqn (t : ℝ) : EqOn (τ.setup.shrink.F τ.u t) 0 chamber := by
  have : τ.F = τ.scene.F τ.u + τ.damp.op τ.k τ.u := rfl
  rw [ha.off, He.Damp.op_off, add_zero] at this
  rw [← ha.play.shrink, ← this]
  exact (ha.play.eqn t).mono chamber_sub

theorem linF : τ.linF true = τ.scene.dF τ.u := by
  funext w
  change τ.scene.dF τ.u w + τ.damp.op τ.k w = _
  rw [ha.off, He.Damp.op_off, add_zero]

end Active

/-! ### Slot equation -/

/-- Variation with fixed profiles and rates and no forcing. -/
def mute (v : Body θ) : Song θ := Song.mk 0 v

theorem input_line (p : Program θ) (v : Body θ) (h : ℝ) :
    p.input (p.base + h • v) = p.input p.base + h • (mute v).tip := by
  refine Prod.ext ?_ (Prod.ext ?_ rfl)
  · change p.rates = p.rates + h • 0
    rw [smul_zero, add_zero]
  · change p.west.localS = p.west.localS + h • 0
    rw [smul_zero, add_zero]

theorem rhs_field [Engine] [LocatorAPI] [SlotDesk.Lathe.Built]
    (b : Body θ) (t : ℝ) :
    (program τ).rhs b t = ((program τ).input b).field t := by
  rw [LocatorAPI.field, SlotDesk.Lathe.Built.cook]
  rfl

namespace Active

variable [Engine] (ha : Active τ)
include ha

theorem transport [LocatorAPI] [SlotDesk.Lathe.Built] [AlignAPI]
    [TransportAPI] [RowAPI] [LiftAPI] : (program τ).Transport where
  smooth_rule _ h := SlotDesk.Lathe.cd_full ha.play.valid h
  run hl hb fine law := by
    have span := Ground.Span.Icc hl
    simp only [rhs_field] at law
    have motion : ((program τ).input _).Motion _ := {
      bright := (ha.view 0).bright
      ok := fun t ht => (fine t ht).ok
      good := fun t ht => (fine t ht).good
      reg := {
        s := ha.play.reg.base.s.mono (subset_univ _)
        u := hb.cd.of_le (by unfold buffer N; upar at ha.play.valid.tower) }
      law := law
      qclass := hb.slots }
    exact ⟨(motion.lamp ha.play.valid).framed,
      LiftAPI.lift ha.play.valid span motion,
      fun t ht _ hk => RowAPI.row ha.play.valid span motion ht hk⟩

theorem rhs_var [LocatorAPI] [SlotDesk.Lathe.Built]
    (hv : Program.Regular v T) (ht : t ∈ T) :
    HasDerivAt (fun h : ℝ => (program τ).rhs ((program τ).base + h • v) t)
      (τ.tip.dfield (mute v).tip t) 0 := by
  simp only [rhs_field, input_line]
  refine Input.field_var ha.play.valid (ha.view t).toFine
    ((ha.play.reg.base.tip trivial).of_le ?_) ?_
  · norm_cast
    unfold depth buffer N
    upar at ha.play.valid.tower
  · have c := hv.cd.of_le ((Slab.depth_le ha.play.valid).trans (by unfold Turf.xt; omega))
    exact contDiffAt_const.prodMk (c t ht ((τ.frame t).X 0))

theorem drhs [LocatorAPI] [SlotDesk.Lathe.Built]
    (hv : Program.Regular v T) (ht : t ∈ T) :
    (program τ).drhs v t = τ.tip.dfield (mute v).tip t :=
  (ha.rhs_var hv ht).deriv

end Active

/-! ### Smooth playback

For this comparison we can work with an engine rendition. It
equals the explicit page sum whenever the view stays in the open
playback regime and the particle stays sufficiently central.
-/

section

variable {E F : Type} [NormedAddCommGroup E] [NormedAddCommGroup F]
  [NormedSpace ℝ E] [NormedSpace ℝ F]

/-- From variation at fixed point to variation at a moving point. -/
theorem across {f : ℝ × E → F} {x : E}
    (hf : DifferentiableAt ℝ f (0, x)) {fixed : F}
    (d : HasDerivAt (fun h => f (h, x)) fixed 0) (v : E) :
    HasDerivAt (fun h => f (h, x + h • v))
      (fixed + fderiv ℝ (fun y => f (0, y)) x v) 0 := by
  have dx := hf.hasFDerivAt
  have y := dx.comp x (hasFDerivAt_prodMk_right 0 x)
  have hor := dx.comp (f := fun h => (h, x)) (0 : ℝ) (hasFDerivAt_prodMk_left (0 : ℝ) x)
  simp only [Function.comp_def] at y hor
  rw [d.unique hor.hasDerivAt, y.fderiv]
  change HasDerivAt _ (fderiv ℝ f (0, x) (1, 0) + fderiv ℝ f (0, x) (0, v)) _
  rw [← map_add, Prod.mk_add_mk, add_zero, zero_add]
  simpa [HasLineDerivAt] using dx.hasLineDerivAt (1, v)

end

/-- `ContDiffAt.comp`, inside out. -/
theorem compose
    {E F G : Type} [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedAddCommGroup G]
    [NormedSpace ℝ E] [NormedSpace ℝ F] [NormedSpace ℝ G]
    {f : E → F} {g : F → G} {x}
    (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g (f x)) :
    ContDiffAt ℝ 2 (fun z => g (f z)) x := hg.comp _ hf

def slide (τ : Take θ) (v : Body θ) (h : ℝ) :=
  (program τ).base + h • v

def particle (τ : Take θ) (v : Body θ) (x : V 3) (z : ℝ × ℝ) :=
  rel (τ.frame z.2) ((slide τ v z.1).slots z.2).frame x

def seen (τ : Take θ) (v : Body θ) (z : ℝ × ℝ) :=
  ((program τ).input (slide τ v z.1)).view z.2

def fixed [Engine] (τ : Take θ) (b : Body θ) (t : ℝ) (x : V 3) :=
  b.u t x - ((program τ).input b).play τ.cut τ.P (fun _ => τ.tape) t x

theorem seen_base (τ : Take θ) (v : Body θ) (t : ℝ) :
    seen τ v (0, t) = τ.tip.view t := by
  simp only [seen, slide, zero_smul, add_zero]; rfl

namespace Active
open SmoothBranching.Extensions

variable [Engine] (ha : Active τ) (hv : Program.Regular v T) (ht : t ∈ T)
include ha hv ht

theorem cd_slots :
    ContDiffAt ℝ 2 (fun z => (slide τ v z.1).slots z.2) (0, t) :=
  ((ha.regular.slots t trivial).comp (0, t) (f := Prod.snd) contDiffAt_snd).add <|
    contDiffAt_fst.smul ((hv.slots t ht).comp (0, t) (f := Prod.snd) contDiffAt_snd)

theorem cd_field (x : V 3) :
    ContDiffAt ℝ 2 (fun z => (slide τ v z.1.1).u z.1.2 z.2) ((0, t), x) := by
  have c : ContDiffAt ℝ 2 (fun z => (z.1.2, z.2)) (((0 : ℝ), t), x) :=
    contDiffAt_fst.snd.prodMk contDiffAt_snd
  have a := cd_pair (ha.regular.cd.of_le (by upar at ha.play.valid.tower : 2 ≤ _)) (mem_univ t) x
  have b := cd_pair (hv.cd.of_le (by upar at ha.play.valid.tower : 2 ≤ _)) ht x
  exact (compose c a).add (contDiffAt_fst.fst.smul (compose c b))

theorem seen_cd : ContDiffAt ℝ 2 (seen τ v) (0, t) := by
  have cx := Frame.Slot.cd_X (ha.cd_slots hv ht).fst (contDiffAt_const (c := 0))
  refine contDiffAt_const.prodMk ((ha.cd_slots hv ht).prodMk ?_)
  unfold Input.tip Frame.Slot.pt Ground.uncurry
  simp only [sp_tx, tx_zero]
  exact compose (contDiffAt_id.prodMk cx) (ha.cd_field hv ht _)

theorem particle_cd (x : V 3) : ContDiffAt ℝ 2 (particle τ v x) (0, t) := by
  have ca := (ha.regular.slots t trivial).fst.comp ((0 : ℝ), t) (f := Prod.snd) contDiffAt_snd
  have cb := (ha.cd_slots hv ht).fst
  have c := compose (ca.prodMk (cb.prodMk (contDiffAt_const (c := x))))
    ((rel_cd (ha.ok t) _ x).of_le (by decide))
  exact c

variable [EmitAPI]

theorem fixed_cd (x : V 3) :
    ContDiffAt ℝ 2 (fun z => fixed τ (slide τ v z.1.1) z.1.2 z.2) ((0, t), x) := by
  simp only [fixed, EmitAPI.play]
  have c : ContDiffAt ℝ 2 (fun z => (tx z.1.2 z.2, seen τ v z.1)) ((0, t), x) :=
    (contDiffAt_fst.snd.tx contDiffAt_snd).prodMk
      ((ha.seen_cd hv ht).comp (f := Prod.fst) ((0, t), x) contDiffAt_fst)
  have hw : (seen τ v (0, t)).Well τ.cut := seen_base τ v t ▸ ha.view t
  exact (ha.cd_field hv ht x).sub (compose c
    (EmitAPI.cd ha.play.valid ha.play.pos
      ((plays_three ha.play.valid _ _).mono (by decide : 2 ≤ _)) hw _))

omit hv ht in
theorem play_explicit (b : Body θ) (t : ℝ) (x : V 3)
    (hw : (((program τ).input b).view t).Well τ.cut) (hx : ‖x‖ ≤ 0.6) :
    (program τ).play b t x = ((program τ).input b).play τ.cut τ.P (fun _ => τ.tape) t x := by
  rw [EmitAPI.play]
  exact (EmitAPI.sum ha.play.valid ha.play.pos ha.fed (by simpa) hw).1.tsum_eq

theorem remainder_rel {x : V 3} (hx : x ∈ chamber) :
    (fun z => (program τ).remainder (slide τ v z.1) z.2 x)
      =ᶠ[𝓝 (0, t)] fun z => fixed τ (slide τ v z.1) z.2 (particle τ v x z) := by
  have hw : (seen τ v (0, t)).Well τ.cut := seen_base τ v t ▸ ha.view t
  have e : particle τ v x (0, t) = x := by
    simp only [particle, slide, zero_smul, add_zero]
    exact congrFun (rel_self (ha.ok t)) x
  have hx' : ‖particle τ v x (0, t)‖ < 0.6 :=
    e.symm ▸ lt_of_le_of_lt ((norm_le_rad x).trans hx) (by norm_num)
  filter_upwards [(ha.seen_cd hv ht).continuousAt.eventually hw.eventually,
    (ha.particle_cd hv ht x).continuousAt.norm.eventually (gt_mem_nhds hx')] with z hw hx
  exact congrArg (_ - ·) (ha.play_explicit _ _ _ hw hx.le)

theorem remainder_cd {x : V 3} (hx : x ∈ chamber) :
    ContDiffAt ℝ 2 (fun z => (program τ).remainder (slide τ v z.1) z.2 x) (0, t) :=
  (compose (contDiffAt_id.prodMk (ha.particle_cd hv ht x))
    (ha.fixed_cd hv ht _)).congr_of_eventuallyEq
    (ha.remainder_rel hv ht hx)

/-! ### Chart correction for the variation

Exactly as for a field, we must differentiate the *subtraction*
(in particular, its spatial argument). The net chart term therefore
uses the gradient of the remainder, not of the total field.
-/

theorem fixed_var (x : V 3) :
    HasDerivAt (fun h => fixed τ (slide τ v h) t x) (τ.drem (mute v) t x) 0 := by
  have hu := (ha.regular.cd.of_le (by upar at ha.play.valid.tower : 1 ≤ _)) t trivial ((τ.frame t).X 0)
  have dv := hv.cd t ht ((τ.frame t).X 0)
  have p := Input.play_var (v := (mute v).tip) ha.play.valid ha.play.pos (ha.view t)
    (hu.differentiableAt (by simp)) dv.continuousAt (fun _ => τ.tape) 0 x
  simp only [smul_zero, add_zero] at p
  simp only [fixed, slide, input_line]
  have q := ((hasDerivAt_id' (0 : ℝ)).smul_const (v.u t x)).const_add (τ.u t x)
  rw [one_smul] at q
  exact q.sub p

theorem drem {x : V 3} (hx : x ∈ chamber) :
    (program τ).drem v t x = τ.drem (mute v) t x + correction τ (mute v) t x := by
  let f := fun z : ℝ × V 3 => fixed τ (slide τ v z.1) t z.2
  have cd : ContDiffAt ℝ 2 f (0, x) :=
    (ha.fixed_cd hv ht x).comp (f := fun z => ((z.1, t), z.2)) (0, x)
      ((contDiffAt_fst.prodMk contDiffAt_const).prodMk contDiffAt_snd)
  have d := across (cd.differentiableAt (by norm_num)) (ha.fixed_var hv ht x)
    (chartShift (τ.frame t) x (v.slots t).frame)
  have base : (fun y => f (0, y)) = τ.rem t := by
    simp only [f, slide, zero_smul, add_zero]
    rfl
  rw [base] at d
  unfold Program.drem
  apply HasDerivAt.deriv
  refine d.congr_of_eventuallyEq ?_
  have c : Tendsto (fun h : ℝ => (h, t)) (𝓝 0) (𝓝 (0, t)) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  filter_upwards [c.eventually (ha.remainder_rel hv ht hx)] with h eq
  refine eq.trans (congrArg _ ?_)
  exact rel_line (ha.ok t) (v.slots t).frame x h

end Active

/-! ### Base state -/

namespace Active

variable [Engine] [EmitAPI] (ha : Active τ)
include ha

theorem differentiates [LocatorAPI] [SlotDesk.Lathe.Built]
    {T : ℝ} (hv : Program.Regular v (Icc 0 T)) :
    (program τ).Differentiates v (Icc 0 T) where
  wave ht _ hx := by
    change HasDerivAt (fun h : ℝ => τ.setup.shrink.F (τ.u + h • v.u) _ _)
      (τ.setup.shrink.dF _ _ _ _) _
    rw [← ha.play.shrink]
    exact ha.wave_var hv ht hx
  field ht := (ha.rhs_var hv ht).congr_deriv (ha.drhs hv ht).symm
  remainder_cd ht _ hx := ha.remainder_cd hv ht hx

theorem base_eq (t : ℝ) {x : V 3} (hx : x ∈ chamber) :
    (program τ).remainder (program τ).base t x = τ.rem t x := by
  dsimp only [Program.remainder]
  change τ.u t (rel (τ.frame t) (τ.frame t) x) -
    (program τ).play _ _ (rel (τ.frame t) (τ.frame t) x) = _
  rw [rel_self (ha.ok t), id_eq]
  rw [ha.play_explicit (program τ).base t x (ha.view t)
    (((norm_le_rad x).trans hx).trans (by norm_num))]
  rfl

theorem data [AlignAPI] [LiftAPI] [RowAPI] [TransportAPI] [FlashAPI]
    [LocatorAPI] [SlotDesk.Lathe.Built]
    (hb : Page.Built θ τ.tape) : (program τ).Data := by
  have bright : Bright θ τ.rates := (ha.view 0).bright
  have near := abs_lt.mp bright.near
  unfold Turf.Splan at near
  refine {
    toTransport := ha.transport
    toCoordinates := ha.coordinates
    toReconstruction := ha.reconstruction
    large := by refine ⟨?_, ?_, ?_, ?_⟩ <;> upar at ha.play.valid.tower
    range := ⟨bright.valid.κ_pos, ?_⟩
    built := hb
    no_accel := ha.play.studio.setup.no_alloc
    periodic := ha.play.period
    slots_periodic := ha.play.period_slots
    regular := ha.regular
    eqn := ha.eqn
    law := ?_
    differentiates := fun _ _ => ha.differentiates
    bounded := ?_ }
  · change τ.rates.κ < 1
    rw [← inv_lt_inv₀ (by norm_num) bright.valid.κ_pos]
    unfold Frame.Rates.s at near
    have : 3 ≤ (θ.S : ℝ) := by upar at ha.play.valid.tower
    linarith only [near.1, this]
  · intro t
    rw [rhs_field]
    exact ha.play.law t trivial
  · obtain ⟨U, hu⟩ := ha.play.crown
    obtain ⟨V, hv⟩ := ha.play.pitch
    refine ⟨max U V, fun t => ⟨State.mk (τ.rem.pair t) (τ.slots t),
      ⟨fun _ hx => ha.base_eq t hx, ?_, rfl⟩, ?_, ?_⟩⟩
    · intro x hx
      exact congrArg (fun f => deriv f t) (funext fun t => ha.base_eq t hx)
    · apply Ground.Phase.gauge_valid.mono _ (le_max_left ..)
      refine Ground.Phase.gauge_of_le (Ground.WaveBall.pair hu t trivial) ?_
      unfold Turf.crown
      push_cast
      change τ.rates.s + _ ≤ _
      linarith only [near.2, Nat.cast_nonneg (α := ℝ) θ.B]
    · have z : ‖τ.slots t‖ ≤ V := Gauge.cube_apply hv (mem_univ t)
      exact z.trans (le_max_right ..)

end Active

end

/-! ## Dictionary -/

section
open Stabilization.Branching

open Set Filter SmoothBranching.EAlg Stabilization.Branching.EAlg SmoothBranching.Ground Stabilization.Branching.Ground SmoothBranching.Cusp Stabilization.Branching.Cusp SmoothBranching.Stab Stabilization.Branching.Stab
open scoped SmoothBranching.FastInstances Stabilization.Branching.Cusp.Fast

variable {θ : Turf} {τ : Take θ} {s : Song θ} {v : Body θ}

open scoped Topology in
theorem Active.loc_nhds [Engine] (ha : Active τ) (t : ℝ) : chamber ∈ 𝓝 (Slab.loc τ t) := by
  have h := (ha.inner t 0 (by simpa using ha.play.reg.pos.le)).trans
    (by norm_num : (0.12 : ℝ) < 0.130)
  exact continuous_rad.continuousAt (ge_mem_nhds h)

theorem Active.rem_cd [Engine] [EmitAPI] (ha : Active τ) :
    τ.rem.Class 2 univ := by
  have hu : τ.tip.u.Class 2 univ := ha.regular.cd.of_le (by upar at ha.play.valid.tower)
  have hq : τ.tip.QClass 2 univ := fun t ht => by simpa using! ha.regular.slots t ht
  exact hu.sub (EmitAPI.class_play ha.play.valid ha.play.pos
    ((plays_three ha.play.valid _ _).mono (by decide)) ha.play.reg.toWell hu hq).1

theorem time_drem {T : Set ℝ} {p : Program θ} (hv : p.Differentiates v T) {t : ℝ} (ht : t ∈ T)
    {x} (hx : x ∈ chamber) :
    DifferentiableAt ℝ (fun t => p.drem v t x) t := by
  let f := fun (t h : ℝ) => p.remainder (p.base + h • v) t x
  have c : ContDiffAt ℝ 2 (Function.uncurry f) (t, 0) :=
    ((hv.remainder_cd ht hx).comp (f := Prod.swap) (t, (0 : ℝ))
      (contDiffAt_snd.prodMk contDiffAt_fst) : _)
  have d : ContDiffAt ℝ 1 (fun t => fderiv ℝ (f t) 0) t :=
    c.fderiv contDiffAt_const (by norm_num)
  exact (d.clm_apply (contDiffAt_const (c := 1))).differentiableAt (by simp)

variable [Engine] [EmitAPI]

namespace Active

variable [Tracks] [LawAPI] [LocatorAPI] [SlotDesk.Lathe.Built]
  {T : ℝ} (ha : Active τ)
include ha

omit [Tracks] [LawAPI] [EmitAPI] in
theorem voiced (hv : (program τ).Linearized v (Icc 0 T)) :
    Slab.Voiced τ (Icc 0 T) (mute v) where
  smooth := hv.cd
  slot t ht := by simpa using! hv.slots t ht
  law t ht := (ha.drhs hv.toRegular ht) ▸ hv.law t ht

theorem same (hT : 0 < T) (hv : (program τ).Linearized v (Icc 0 T))
    {t} (ht : t ∈ Icc 0 T) :
    Same ((program τ).dstate v t) (moving τ t (mute v)) := by
  have hs := ha.voiced hv
  have pair : (moving τ t (mute v)).pair =
      (τ.drem (mute v)).pair t + (correction τ (mute v)).pair t := by
    rw [← hs.slice_pair ha.play.toBasic ht]
    rfl
  constructor
  · rw [pair]; exact fun _ hx => ha.drem hv.toRegular ht hx
  · rw [pair]
    intro x hx
    have d := ((hs.rem_two ha.play.toBasic).of_le (by decide)).hasDerivAt ht x
    have c := correction_deriv ha ha.rem_cd (hs.law t ht).fst x
    have e := d.add c.differentiableAt.hasDerivAt
    have dv := ha.differentiates hv.toRegular
    exact (uniqueDiffOn_Icc hT t ht).eq_deriv _
      (time_drem dv ht hx).hasDerivAt.hasDerivWithinAt
      (e.hasDerivWithinAt.congr (fun _ hu => ha.drem hv.toRegular hu hx)
        (ha.drem hv.toRegular ht hx))
  · rw [slots]
    rfl

theorem decode (hT : 0 < T) (hs : Free τ T s) :
    (program τ).Linearized s.body (Icc 0 T) ∧
      ∀ t ∈ Icc 0 T, Same ((program τ).dstate s.body t) (moving τ t s) := by
  have tune := hs.tune ha
  have e : mute s.body = s := by
    rw [mute, ← hs.drive]; rfl
  have hr : Program.Regular s.body (Icc 0 T) :=
    ⟨tune.smooth, fun t ht => by simpa using! tune.slots t ht⟩
  have f : s.force = 0 := congrArg Drive.force hs.drive
  refine and_iff_left_of_imp (fun lin t ht => ?_) |>.mpr ⟨hr, ?_, ?_⟩
  · simpa only [e] using ha.same hT lin ht
  · intro t ht
    change EqOn (τ.setup.shrink.dF τ.u s.u t) 0 chamber
    rw [← ha.play.shrink, ← ha.linF]
    simpa only [f] using! (tune.eqn t ht).mono chamber_sub
  · intro t ht
    rw [ha.drhs hr ht, e]
    exact tune.law t ht

end Active

/-! ### Restart at a seam

This also transports the correction, by periodicity of the base remainder.
-/

namespace Active

theorem adjust_shift (ha : Active τ) (s : Song θ) (j : ℤ) (t : ℝ) :
    adjust τ t (Song.shift τ.P j s) = adjust τ (t + j * τ.P) s := by
  have cusp : Function.Periodic τ.cusp (j * τ.P) := fun t => by
    have c := EmitAPI.shift ha.play.valid ha.play.pos ha.fed j (ha.view (t + j * τ.P))
    rw [Slab.tip_shift ha.play.toBasic] at c
    exact c.symm
  have rem : Function.Periodic τ.rem (j * τ.P) := (ha.play.period.int_mul j).sub cusp
  have frame : Function.Periodic τ.frame (j * τ.P) := fun t =>
    congrArg Slots.frame (ha.play.period_slots.int_mul j t)
  have corr : correction τ (Song.shift τ.P j s) = advance (j * τ.P) (correction τ s) := by
    funext t x
    change correction τ _ t x = correction τ s _ _
    rw [correction, correction, rem t, frame t]
    rfl
  rw [adjust, adjust, corr, pair_advance]

variable [Tracks] [LawAPI] [LocatorAPI] [Ha.RunAPI] [CabinetAPI]

theorem restart (ha : Active τ) {T : ℝ}
    (hs : Free τ T s) (n : ℕ) (hn : n * τ.P + τ.P ≤ T) :
    ∃ r, Free τ τ.P r ∧ ∀ t ∈ Icc 0 τ.P,
      τ.slice t r = τ.slice (t + n * τ.P) s ∧
      moving τ t r = moving τ (t + n * τ.P) s := by
  let j : ℤ := n
  have e : (j : ℝ) = n := by simp [j]
  have tune := hs.flow.tune ha.play.toBasic .zero
  have hm : MapsTo (fun t => t + j * τ.P) (Icc 0 τ.P) (Icc 0 T) := by
    rw [e]
    rintro t ⟨t₀, t₁⟩
    exact ⟨add_nonneg t₀ (mul_nonneg (by positivity) ha.play.pos.le), by linarith⟩
  obtain ⟨_, b⟩ := Slab.Backend.from_basic ha.play.toBasic
  have shifted := b.realizes.shift .zero tune .zero hm
  refine ⟨_, ⟨shifted.flow ha.play.toBasic .zero, ?_⟩, fun t ht => ?_⟩
  · rw [Song.drive_shift, hs.drive, map_zero]
  · have tape : s.tape = 0 := congrArg Drive.tape hs.drive
    have p : τ.Spool s.tape := tape ▸ Take.Spool.zero
    have a := tune.voiced.slice_shift ha.play.toBasic hm p ht
    rw [← e]
    exact ⟨a, congrArg₂ (· + ·) a (ha.adjust_shift s j t)⟩

end Active
end

/-!
## Triangularity

Holding slots fixed (the **values** at the slice), the position
correction is fixed, and holding also the Eulerian-remainder
displacement fixed, even the velocity correction is fixed. Indeed:

1. The field displacement variation agrees at the tip because the plays,
   even varied, vanish there.
2. So the subtractions agree everywhere on the slice. Thus the two
   Eulerian field displacement variations agree on the ball.
3. The slot velocities agree **in their component moving the chart**:
   this component only reads spatial jets of the metric.

Thus there's no need to write an explicit inversion formula on any
fractional state space. See Readout.
-/

open Stabilization.Branching

open Filter Set SmoothBranching.EAlg Stabilization.Branching.EAlg SmoothBranching.Stab Stabilization.Branching.Stab SmoothBranching.Cusp Stabilization.Branching.Cusp
open scoped ContDiff Topology Matrix.Norms.Elementwise SmoothBranching.FastInstances Stabilization.Branching.Cusp.Fast

/-! ### Slice locality of the linearized frame field -/

section

open SmoothBranching.Frame Stabilization.Branching.Frame SmoothBranching.Bichar

variable [InstantAPI] {a : ℕ} {s : Slot a}

/-- Holding the spatial jet fixed gives the same velocity in the X component. -/
theorem vertical (ha : 2 ≤ a) (hs : s.OK) {T : Tape a} (ht : tapeOK T) (r : Rates)
    (U : Tape a) (hu : U.1 = 0) (y : V 3) :
    (fderiv ℝ factory (T, r, s) (U, 0, 0)).X y = 0 := by
  have d := ((InstantAPI.cd_factory ha ht r hs).differentiableAt (by simp)).hasFDerivAt
  have v := (Frame.linCL (Slot.lin_X y)).hasFDerivAt.comp_hasDerivAt 0
    (d.hasLineDerivAt (U, 0, 0))
  refine v.unique ((hasDerivAt_const _ ((factory (T, r, s)).X y)).congr_of_eventuallyEq ?_)
  refine Eventually.of_forall fun h => ?_
  have e : T.1 = (T + h • U).1 := by simp [hu]
  dsimp only [Function.comp_apply]
  rw [show (T, r, s) + h • (U, 0, 0) = (T + h • U, r, s) by simp]
  exact congrFun (InstantAPI.factory_X ha hs ht e r).symm y

theorem lin_local (ha : 2 ≤ a) {g k k' : Met} {t : ℝ} (hg : Good g t s)
    (hk : ContDiffAt ℝ a k (s.pt t)) (hk' : ContDiffAt ℝ a k' (s.pt t))
    (he : ∀ᶠ x in 𝓝 (s.X 0), k (tx t x) = k' (tx t x))
    (r d : Rates) (w : Slot a) :
    (lin g r t s k d w).X = (lin g r t s k' d w).X := by
  have eq : (SmoothBranching.Frame.tape a k (s.pt t)).1 = (SmoothBranching.Frame.tape a k' (s.pt t)).1 := by
    have c : Tendsto (fun x => s.X 0 + x) (𝓝 0) (𝓝 (s.X 0)) := by
      simpa using (tendsto_const_nhds (x := s.X 0)).add (tendsto_id (x := 𝓝 (0 : V 3)))
    have e : (fun x => k (s.pt t + tx 0 x)) =ᶠ[𝓝 0] (fun x => k' (s.pt t + tx 0 x)) := by
      simpa [Slot.pt, ← tx_add] using! c.eventually he
    exact funext fun m => congrFun (Taylor.coeff_congr e) m

  have ht : tapeOK (SmoothBranching.Frame.tape a g (s.pt t)) := by
    rw [tapeOK, InstantAPI.fake_tape]
    exact hg.reg.sliced_near.self_of_nhds
  rw [InstantAPI.lin_factory ha hg hk, InstantAPI.lin_factory ha hg hk']
  funext y
  apply sub_eq_zero.mp
  rw [← (Slot.lin_X y).map_sub, ← map_sub, Prod.mk_sub_mk, sub_self]
  exact vertical ha hg.ok ht r _ (by simp [eq]) _

end

namespace Active

variable {θ : Turf} {τ : Take θ} [Engine] (ha : Active τ)
  {T : Set ℝ} {s u : Song θ} (hs : Slab.Voiced τ T s) (hu : Slab.Voiced τ T u)
  {t : ℝ} (ht : t ∈ T) (eq : s.slots t = u.slots t) (er : s.rates = u.rates)
include ha hs ht

theorem dmet_cd : ContDiffAt ℝ θ.a (τ.tip.dmet s.tip) (τ.tip.tip t) := by
  have c : θ.a ≤ θ.xt / 100 := by unfold Turf.xt; upar at ha.play.valid.tower
  have d : ContDiff ℝ ∞ Reduced.decode :=
    contDiff_iff_contDiffAt.mpr fun _ => Reduced.decode_cd contDiffAt_id
  unfold Input.dmet
  have le : (θ.a : ℕ∞ω) + 1 ≤ ∞ := by
    norm_cast
    exact le_top
  exact ((d.fderiv_right le).contDiffAt.comp _
    ((ha.play.smooth.of_le (c.trans (by omega))).at trivial)).clm_apply
      ((hs.smooth.of_le c) t ht _)

theorem frame_vel [LocatorAPI] :
    (τ.tip.dfield s.tip t).frame = Frame.lin τ.tip.met τ.rates t (τ.frame t)
      (τ.tip.dmet s.tip) s.rates (s.slots t).frame :=
  LocatorAPI.dframe ha.play.valid (ha.play.reg.baseReg.mono (subset_univ _))
    ⟨.zero, hs.smooth.of_le (Slab.buffer_le ha.play.valid)⟩ ht

include hu eq er

theorem vel_eq [LocatorAPI] [Frame.InstantAPI] (he : EqOn (s.u t) (u.u t) chamber) :
    (τ.tip.dfield s.tip t).frame.X = (τ.tip.dfield u.tip t).frame.X := by
  have near : chamber ∈ 𝓝 ((τ.frame t).X 0) := ha.loc_nhds t
  rw [ha.frame_vel hs ht, ha.frame_vel hu ht, eq, er]
  apply lin_local (by upar at ha.play.valid.tower) (ha.play.aligned.good t)
    (ha.dmet_cd hs ht) (ha.dmet_cd hu ht)
  filter_upwards [near] with x hx
  rw [Input.dmet, Input.dmet, Song.tip_u, Song.tip_u, Ground.uncurry_tx s.u,
    Ground.uncurry_tx u.u, he hx]

variable [EmitAPI]

theorem adjust_eq [LocatorAPI] [Frame.InstantAPI] (he : EqOn (s.u t) (u.u t) chamber) :
    adjust τ t s = adjust τ t u := by
  unfold adjust Ground.pair
  refine congrArg (fun p => State.mk p 0) (Prod.ext (funext fun x => ?_) (funext fun x => ?_))
  · change correction τ s t x = correction τ u t x
    rw [correction, correction, eq]
  · change (correction τ s).dt t x = (correction τ u).dt t x
    have ds := (correction_deriv (s := s) ha ha.rem_cd (hs.law t ht).fst x).deriv
    have du := (correction_deriv (s := u) ha ha.rem_cd (hu.law t ht).fst x).deriv
    unfold Ground.dt
    rw [ds, du, eq, chartShift_apply, chartShift_apply, chartShift_apply]
    rw [ha.vel_eq hs hu ht eq er he]

variable [Tracks] [LawAPI] [FlowAPI]

theorem recover_displacement (hT : Ground.Span T) (ep : s.tape = u.tape)
    (he : EqOn (τ.slice t s).pair.1 (τ.slice t u).pair.1 chamber) :
    EqOn (s.u t) (u.u t) chamber := by
  have h := ha.play.toBasic
  rw [hs.slice_pair h ht, hu.slice_pair h ht] at he
  have tip := mem_of_mem_nhds (ha.loc_nhds t)
  have eu : s.u.uncurry (τ.tip.tip t) = u.u.uncurry (τ.tip.tip t) := by
    rw [Slab.tip_eq, Ground.uncurry_tx, Ground.uncurry_tx,
      ← τ.drem_add s, ← τ.drem_add u]
    exact congrArg₂ (· + ·) (he tip)
      ((hs.blank h hT ht).1.value.trans (hu.blank h hT ht).1.value.symm)
  rw [← τ.drem_add s, ← τ.drem_add u]
  exact fun x hx => congrArg₂ (· + ·) (he hx) (congrFun (Slab.dcusp_value h er eu eq ep) x)

end Active

/-! ## Uniqueness

Fix an interior time t. We relate data of two Voiced evolutions by
a triangular algebraic argument. If their raw Cauchy pairs have the
same high jets at the tip, so do the spacetime jets there, by the local
metric equation. Thus if additionally slots agree, so does the drift
(Cauchy pair of the subtracted term). Crucially the data of that
subtracted term *always vanish to high order at the tip*. So in place of
equality of jets for raw data we can use that equality for **remainder**
data. This lets us pass from Same at t to actual agreement of raw data;
the converse holds too, given equal slots.

The remaining evolution of field and slots can then be compared
directly from the equations. We have classical uniqueness for each,
in particular on our **smaller** disk (with no assumption on
extensions).
-/

namespace Active
open scoped VacuumCollapse.Extensions.Matrix

open SmoothBranching.Ground Stabilization.Branching.Ground SmoothBranching.Ha Stabilization.Branching.Ha Stabilization.Branching.Stab.Slab SmoothBranching.WJ Stabilization.Branching.WJ
open scoped SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

variable {θ : Turf} {τ : Take θ} [Engine] (ha : Active τ)
  {T t : ℝ} {s u : Song θ} {v w : Body θ}

abbrev localPart (τ : Take θ) := orthodox.lc τ.setup.shrink τ.u

/-- Local homogeneous equation near the ray, every t. -/
structure Echoes (τ : Take θ) (T : ℝ) (s : Song θ) : Prop
    extends Voiced τ (Icc 0 T) s where
  drive : s.drive = 0
  tip (t : ℝ) : ∀ᶠ z in 𝓝 (tx t (Slab.loc τ t)), z 0 ∈ Icc 0 T →
    ((localPart τ).uncurry z).resid (s.u.j2 (z 0) (sp z)) = 0

include ha

lemma safe (t : ℝ) : ∀ᶠ z in 𝓝 (tx t (Slab.loc τ t)), sp z ∈ chamber :=
  continuous_sp.continuousAt (by rw [sp_tx]; exact ha.loc_nhds t)

lemma echoes [LocatorAPI] [SlotDesk.Lathe.Built]
    (hv : (program τ).Linearized v (Icc 0 T)) : Echoes τ T (mute v) where
  toVoiced := ha.voiced hv
  drive := rfl
  tip t := by
    let noise := (orthodox.delay τ.setup.shrink τ.u).act v.u
    have supp : footprint noise ⊆ τ.setup.shrink.senders :=
      footprint_push (Duty.delay_sender_subset _ _)
    rw [Setup.shrink_senders] at supp
    have clear := (ha.play.foot t trivial _ (loc_foot ha.play.toBasic t)).2.1
    have silent := eventually_zero_of_notMem_footprint
      (ki_cube (chamber_sub (ha.safe t).self_of_nhds))
      (fun hz => clear (.inr (supp hz)))
    filter_upwards [ha.safe t, silent] with z hz he ht
    have sol : orthodox.deval τ.setup.shrink τ.u v.u (z 0) (sp z) = 0 := hv.eqn _ ht hz
    rw [Doctrine.deval_split _ (Reduced.form_smoothAt
      (ha.play.studio.good _ _ (chamber_sub hz)))] at sol
    exact (add_eq_right.mp (sol.trans he.symm))

lemma echoes_sub (hs : Echoes τ T s) (hu : Echoes τ T u) :
    Echoes τ T (s - u) where
  smooth := hs.smooth.sub hu.smooth
  slot t ht := (hs.slot t ht).sub (hu.slot t ht)
  law t ht := by
    rw [map_sub, LinearMap.map_sub]
    exact (hs.law t ht).sub (hu.law t ht)
  drive := by rw [map_sub, hs.drive, hu.drive, sub_self]
  tip t := by
    filter_upwards [hs.tip t, hu.tip t] with z s' u' ht
    have j := (hs.two ha.play.toBasic).j2_sub (hu.two ha.play.toBasic) ht
    apply (add_eq_right (b := ((localPart τ).uncurry z).resid (u.u.j2 (z 0) (sp z)))).mp
    change ((localPart τ).uncurry z).resid ((s.u - u.u).j2 (z 0) (sp z)) + _ = _
    rw [← LC.resid_add, j, Pi.sub_apply, Pi.sub_apply, sub_add_cancel, s' ht, u' ht]

omit ha [Engine] in
lemma jnorm_iff {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {x} {k : ℕ} :
    EqJet k f 0 x ↔ ContDiffAt ℝ k f x ∧ jnorm k f x = 0 := by
  rw [le_antisymm_iff, and_iff_left (jnorm_nonneg ..), jnorm_le_iff]
  simp only [norm_le_zero_iff]
  exact ⟨fun h => ⟨h.left, fun i hi => (h.eq i hi).trans (congrFun iteratedFDeriv_fun_zero x)⟩,
    fun ⟨h, e⟩ => ⟨h, contDiffAt_const, fun i hi =>
      (e i hi).trans (congrFun iteratedFDeriv_fun_zero x).symm⟩⟩

/-- Initial jet recovery as for `Slab.Backend.recover`, but used
without agreement with a Song on the larger disk. -/
lemma jet (hT : 0 < T) (hs : Echoes τ T s) (ht : t ∈ Icc 0 T)
    (hx : Blank τ t (s.u.pair t)) :
    EqJet (depth θ + 2) s.u.uncurry 0 (τ.tip.tip t) := by
  rw [tip_eq]
  have good : ∀ᶠ z in 𝓝 (tx t (Slab.loc τ t)), Reduced.Good (τ.u.uncurry z) :=
    (ha.safe t).mono fun _ hz => ha.play.studio.good _ _ (chamber_sub hz)
  have hk : Cusp.depth θ + 2 ≤ θ.xt / 100 :=
    le_trans (Nat.add_le_add_left (show 2 ≤ 65 by decide) _) (spine_room ha.play.valid)
  have hc := Physics.lc_cd (k := depth θ) (s := τ.setup.shrink)
    (ha.play.studio.setup.shape.of_le le_top) (ha.regular.cd.of_le hk) good.self_of_nhds
  have hu := hs.smooth.of_le hk _ ht (Slab.loc τ t)
  refine jnorm_iff.mpr ⟨hu, Life.lc_zero hc ?_ hu ?_ ?_ ?_⟩
  · have : ∀ᶠ z in 𝓝 (tx t (Slab.loc τ t)), ((localPart τ).uncurry z).good :=
      good.mono fun _ hg => Reduced.form_good hg
    exact this.mono fun _ h => h.2
  · rw [show s.u.uncurry ∘ tx t = s.u t from funext (Ground.uncurry_tx _ _)]
    exact (jnorm_iff.mp hx.1).2
  · rw [show pd 0 s.u.uncurry ∘ tx t = s.u.dt t from
      (dt_as_pd (toOne (hs.two ha.play.toBasic)) ht).symm]
    exact (jnorm_iff.mp hx.2).2
  · refine (jnormWithin_eq_jnorm (Span.Icc hT).uniqueDiffOn_slab (by simpa)
      (Laser.wc_cd hc hu (by norm_cast))).symm.trans
      ((jnormWithin_congr (eventually_nhdsWithin_iff.mpr ?_) (by simpa)).trans
        jnormWithin_zero_fun)
    unfold Laser.wc
    rw [← Ground.uncurry_j2]
    exact hs.tip _

open Stabilization.Public

lemma blank_congr {x y} (he : DI.Same x y) (hy : Blank τ t y) : Blank τ t x := by
  have n := ha.loc_nhds t
  exact ⟨hy.1.congr (he.1.eventuallyEq_of_mem n) .rfl,
    hy.2.congr (he.2.eventuallyEq_of_mem n) .rfl⟩

lemma blank {x} (he : DI.Same x 0) : Blank τ t x :=
  ha.blank_congr he ⟨EqJet.refl contDiffAt_const, EqJet.refl contDiffAt_const⟩

variable [EmitAPI] [LocatorAPI] [FlowAPI] [Tracks] [LawAPI]

omit ha [Engine] [EmitAPI] [LocatorAPI] [FlowAPI] [Tracks] [LawAPI] in
lemma sub_zero_iff (x y : State θ) : Same (x - y) 0 ↔ Same x y := by
  constructor
  · intro h; simpa only [sub_add_cancel, zero_add] using h.add (.refl y)
  · intro h; simpa only [add_neg_cancel, sub_eq_add_neg] using h.add (.refl (-y))

/-- At a single slice, remainder data determine actual wave data,
and conversely (include slots in both). -/
lemma slice_zero (hs : Echoes τ T s) (hT : 0 < T) (ht : t ∈ Icc 0 T) :
    Same (τ.slice t s) 0 ↔ Same (rawData t s) 0 := by
  have b := ha.play.toBasic
  have same (hq : s.slots t = 0) (hx : Blank τ t (s.u.pair t)) :
      τ.slice t s = rawData t s := by
    have e := dcusp_pair (s' := 0) b (congrArg Drive.rates hs.drive)
      (ha.jet hT hs ht hx) hq (congrArg Drive.tape hs.drive) hs.law Input.DLaw.zero ht
    rw [hs.slice_sub b ht]
    have ez : drift τ t s = 0 := by
      refine State.ext ?_ rfl
      rw [hs.drift_pair b ht, e, map_zero, Ground.pair_zero]; rfl
    rw [ez, sub_zero]
  constructor
  · intro h
    have hq := h.slots
    rw [LawAPI.slice_slots] at hq
    rw [← same hq]
    · exact h
    rw [hs.slice_sub b ht, sub_zero_iff] at h
    apply ha.blank_congr _ (hs.blank b (.Icc hT) ht)
    rw [← hs.raw_pair b ht, ← hs.drift_pair b ht]
    exact ⟨h.displacement, h.velocity⟩
  · intro h
    rw [same h.slots]
    · exact h
    rw [← hs.raw_pair b ht]
    exact ha.blank ⟨h.displacement, h.velocity⟩

lemma triangular [Frame.InstantAPI] (hs : Voiced τ (Icc 0 T) s)
    (hu : Voiced τ (Icc 0 T) u) (ed : s.drive = u.drive)
    (hT : 0 < T) (ht : t ∈ Icc 0 T) (eq : s.slots t = u.slots t)
    (he : EqOn (τ.slice t s).pair.1 (τ.slice t u).pair.1 chamber) :
    adjust τ t s = adjust τ t u :=
  let er := congrArg Drive.rates ed
  ha.adjust_eq hs hu ht eq er
    (ha.recover_displacement hs hu ht eq er (.Icc hT) (congrArg Drive.tape ed) he)

lemma moving_iff [Frame.InstantAPI] (hs : Echoes τ T s) (hu : Echoes τ T u)
    (hT : 0 < T) (ht : t ∈ Icc 0 T) :
    Same (moving τ t s) (moving τ t u) ↔ Same (rawData t s) (rawData t u) := by
  rw [← sub_zero_iff (rawData t s), ← map_sub, ← ha.slice_zero (ha.echoes_sub hs hu) hT ht,
    map_sub, sub_zero_iff]
  have tr := ha.triangular hs.toVoiced hu.toVoiced (hs.drive.trans hu.drive.symm) hT ht
  constructor
  · intro h
    have base := h.slots
    rw [slots, slots] at base
    have d := h.displacement
    rw [moving, moving, map_add, map_add, Prod.fst_add, Prod.fst_add, displacement τ base] at d
    have h := h.add (Same.refl (-adjust τ t u))
    rwa [moving, moving, tr base (fun _ hx => add_right_cancel (d hx)),
      add_neg_cancel_right, add_neg_cancel_right] at h
  · intro h
    have base := h.slots
    rw [LawAPI.slice_slots, LawAPI.slice_slots] at base
    rw [moving, moving, tr base h.displacement]
    exact h.add (.refl _)

lemma unique [Frame.InstantAPI] [SlotDesk.Lathe.Built] [PDE.FinitePropagation]
    (hT : 0 < T)
    (hv : (program τ).Linearized v (Icc 0 T))
    (hw : (program τ).Linearized w (Icc 0 T))
    (hi : Same ((program τ).dstate v 0) ((program τ).dstate w 0))
    (ht : t ∈ Icc 0 T) :
    Same ((program τ).dstate v t) ((program τ).dstate w t) ∧ EqOn (v.u t) (w.u t) chamber := by
  have h := ha.play.toBasic
  have p := ha.echoes hv
  have q := ha.echoes hw
  have h0 := left_mem_Icc.mpr hT.le
  have ini := (ha.moving_iff p q hT h0).mp <|
    (ha.same hT hv h0).symm.trans (hi.trans (ha.same hT hw h0))
  have hall : HallI τ.setup τ.u 4 τ.P := {
    setup := h.studio.setup.of_le le_top
    profile := ⟨contDiff_iff_contDiffAt.mpr fun _ =>
      (ha.regular.cd.of_le (by upar at h.valid.tower : 4 ≤ _)).at trivial,
      fun _ => h.per _ trivial⟩
    periodic := h.period
    good := h.studio.good
    out := h.studio.out }
  -- Metric uniqueness on the smaller disk.
  have wave : ∀ t ∈ Icc 0 T, DI.Same ((mute v).u.pair t) ((mute w).u.pair t) := by
    refine Physics.metric_i hall le_rfl hT _ _
      (fun _ he _ _ => p.two h _ he _) (fun _ he _ _ => q.two h _ he _)
      (fun _ hz => hz.2.elim) ?_ ?_
    · rw [← p.raw_pair h h0, ← q.raw_pair h h0]
      exact ⟨ini.displacement, ini.velocity⟩
    · exact fun _ hz => (hv.eqn _ hz.1 hz.2).trans (hw.eqn _ hz.1 hz.2).symm
  refine ⟨(ha.same hT hv ht).trans (Same.trans ((ha.moving_iff p q hT ht).mpr ?_)
    (ha.same hT hw ht).symm), (wave t ht).1⟩
  -- Now slots.
  have r := ha.echoes_sub p q
  have nil t (he : t ∈ Icc 0 T) :
      DI.Same (rawData t (mute v - mute w)).pair 0 := by
    rw [map_sub, map_sub, p.raw_pair h he, q.raw_pair h he]
    exact ⟨fun _ hx => sub_eq_zero.mpr ((wave t he).1 hx),
      fun _ hx => sub_eq_zero.mpr ((wave t he).2 hx)⟩
  rw [← sub_zero_iff, ← map_sub]
  refine ⟨(nil t ht).1, (nil t ht).2, r.slots_zero h (.Icc hT)
    (congrArg Drive.rates r.drive) ?_ h0 (sub_eq_zero.mpr ini.slots) ht⟩
  intro t he
  exact (ha.jet hT r he (ha.blank ((r.raw_pair h he) ▸ nil t he))).of_le (by omega)

end Active

/-! ## Interface -/

public theorem bridgeAPI [Engine] [Tracks] [LawAPI] [FlowAPI]
    [AlignAPI] [LiftAPI] [RowAPI]
    [EmitAPI] [LocatorAPI] [TransportAPI] [FlashAPI] [SlotDesk.Lathe.Built]
    [Frame.InstantAPI] [PDE.FinitePropagation] [Ha.RunAPI] [CabinetAPI] :
    BridgeAPI where
  data ha := ha.data
  unique ha _ hT _ _ hv hw hi _ ht := ha.unique hT hv hw hi ht
  decode ha _ hT _ hs := ha.decode hT hs
  triangular ha _ hT _ _ hs hu _ ht :=
    ha.triangular (hs.tune ha).voiced (hu.tune ha).voiced
      (hs.drive.trans hu.drive.symm) hT ht
  restart ha _ _ hs := ha.restart hs
  uniform ha := uniform_adjustment (fun _ => Active.rem_cd) ha

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] Stabilization.Interior.bridgeAPI

end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Interior
