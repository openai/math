module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.F.Dimer.Goals
import OAI.MathematicalPhysics.NewtonianGravity.Two.FromEscape
import OAI.MathematicalPhysics.NewtonianGravity.Slice
import OAI.MathematicalPhysics.NewtonianGravity.Symp.Basic
import Mathlib.Analysis.Analytic.Uniqueness

/-!
# Building a spatial token with physical passages

This file is the *geometric* part of `CompactSpec`. We work at a single set of
ordinary parameters. We assume input on a small tube: chart, transits, estimates,
etc. Using these we construct the token: in particular, get an **analytic**
symplectic return, although the chart need only be smooth. Equatorial symmetry of the
step follows by continuation on a connected source.

See `CompactProof` for a guide to the whole argument.
-/

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.F.Dimer.Forge

open Symp Triple Filter Set Final D
open scoped ContDiff Topology

@[expose] public section

/-! ## Nested tubes

`source` contains the requested tube (width exp(-CK)). Our `target` is a
larger compact also containing the output. Finally `cover` gives room for
the chart.
-/

def openTube (r w : ℝ) : Set (PC 3) :=
  {x | ‖(pcSplit x).1‖ < r ∧ ‖(pcSplit x).2‖ < w}

def closedTube (r w : ℝ) : Set (PC 3) :=
  {x | ‖(pcSplit x).1‖ ≤ r ∧ ‖(pcSplit x).2‖ ≤ w}

structure Bands where
  thin : ℝ
  wide : ℝ
  R : ℝ

namespace Bands

def source (q : Job) (b : Bands) := openTube (q.radius + 1) b.thin
def target (b : Bands) := closedTube b.R b.wide
def cover (b : Bands) := openTube (b.R + 1) (2 * b.wide)

structure Fit (q : Job) (low : ℕ) (K : ℝ) (b : Bands) : Prop where
  thin : Real.exp (-(rate low).C * K) < b.thin
  wide : b.thin ≤ b.wide
  radius : q.radius + 1 ≤ b.R

end Bands

/-! ## Kit for building a plate

Three main inputs:

* On the cover, the gate maps coated states to a deck patch. The gate is
  smooth symplectic up to constant.
* On the source, consecutive gate visits (for one step of the return map),
  from after winding at the first gate to before winding at the second,
  are connected by physical passages.
* The new map (tack conjugated by the coat) satisfies the bounds and maps
  source into target.
-/

structure GateAt (k : ℝ) (g : StateN → Dock) (x : StateN) : Prop where
  refl : g (x.1, -x.2) = Port.equator 3 (g x)
  smooth : ContDiffAt ℝ ∞ g x
  preserves : Preserves (k • areaN) (portForm 3) (fderiv ℝ g x)

structure Trip (T : Setup) (u : ℝ) (k : ℤ) (g : StateN → Dock)
    (t : StateN → StateN) (fee : StateN → Pair) (x : StateN) : Prop where
  sail : Sail T u .past .future (after T k (g x)) (g (t x)) (fee x)
  fee_cont : ContinuousAt fee x
  cont : ContinuousAt t x

def Bounds (q : Job) (low : ℕ) (K θ : ℝ) (w : Coat) (t : StateN → StateN) : Prop :=
  ∀ token χ, Impl.Bounds ⟨token, χ, w.conj t, w.θ, w.ε, w.a⟩ q (rate low) K θ

structure Kit where
  w : Coat
  t : StateN → StateN
  bands : Bands
  k : ℤ
  g : StateN → Dock
  factor : ℝ
  d : Deck
  patch : Set Dock
  fee : StateN → Pair

/-- Predicted dock for receipts: after winding (forward), or reversed before (backward). -/
def via (T : Setup) (q : Job) (e : PC 2 ≃ State) (b : Bool)
    (k : ℤ) (g : StateN → Dock) (x : PC 2) : Dock :=
  let y := g (e (q.model.target b x), 0)
  if b then backDock y else after T k y

/-- Output of a kit. -/
def Product (T : Setup) (q : Job) (low : ℕ) (e : PC 2 ≃ State) (K θ u : ℝ)
    (k : ℤ) (g : StateN → Dock) (p : Plate) : Prop :=
  Plate.Valid T q low K θ u p ∧
    ∀ b, ∃ fee : PC 2 → Pair, ∀ x ∈ q.model.box,
      Receipt T u b (Plate.here T b u p x) .past (via T q e b k g x) (fee x) ∧
        ContinuousAt fee x

namespace Kit

variable (c : Kit)

def P := c.w.conj c.t
def dock := c.g ∘ c.w.put
/-- Soft coordinates to epoch cut coordinates. -/
def χ := c.d.chart ∘ c.dock

structure Ok (T : Setup) (q : Job) (low : ℕ) (e : PC 2 ≃ State) (K θ u : ℝ)
    (c : Kit) : Prop where
  epoch : EpochAPI
  setup : T.Good
  total : T.m.total = 1
  energy : T.h = -1 / 2
  job : q.Ok
  coat : c.w.Valid e
  bands : c.bands.Fit q low K
  factor : 0 < c.factor
  inj : Function.Injective c.g
  patch : c.patch.InjOn c.d.chart
  deck : ∀ x ∈ c.patch, c.d.At T u x
  cover : ∀ x ∈ c.bands.cover,
    GateAt c.factor c.g (c.w.put x) ∧ c.dock x ∈ c.patch
  trip : ∀ x ∈ c.bands.source q, Trip T u c.k c.g c.t c.fee (c.w.put x)
  maps : MapsTo c.P (c.bands.source q) c.bands.target
  anchor : pcRefl (c.P 0) = c.P 0
  bounds : Bounds q low K θ c.w c.t

end Kit

end -- public section

/-! ## Tubes -/

open Metric

theorem openTube_eq (r w) :
    openTube r w = pcSplit ⁻¹' (ball 0 r ×ˢ ball 0 w) := by
  ext
  simp only [openTube, mem_ofPred, mem_preimage, mem_prod, mem_ball, dist_zero_right]

theorem closedTube_eq (r w) :
    closedTube r w = pcSplit ⁻¹' (closedBall 0 r ×ˢ closedBall 0 w) := by
  ext
  simp only [closedTube, mem_ofPred, mem_preimage, mem_prod, mem_closedBall, dist_zero_right]

theorem job_tube (q : Job) (R : Rate) (K) :
    q.tube R K = closedTube q.radius (Real.exp (-R.C * K)) :=
  (closedTube_eq ..).symm

theorem open_tube (r w) : IsOpen (openTube r w) := by
  rw [openTube_eq]
  exact (isOpen_ball.prod isOpen_ball).preimage pcSplit.continuous

theorem connected_tube (r w) : IsPreconnected (openTube r w) := by
  rw [openTube_eq]
  exact (((convex_ball _ _).prod (convex_ball _ _)).linear_preimage
    pcSplit.toLinearEquiv.toLinearMap).isPreconnected

theorem open_refl (r w) : MapsTo pcRefl (openTube r w) (openTube r w) := by
  intro x hx
  simpa only [openTube, mem_ofPred, pcSplit_refl, norm_neg]

theorem compact_tube (r w) : IsCompact (closedTube r w) := by
  rw [closedTube_eq]
  exact pcSplit.toHomeomorph.isCompact_preimage.mpr
    ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _))

theorem convex_tube (r w) : Convex ℝ (closedTube r w) := by
  rw [closedTube_eq]
  exact ((convex_closedBall _ _).prod (convex_closedBall _ _)).linear_preimage
    pcSplit.toLinearEquiv.toLinearMap

theorem closed_refl (r w) : MapsTo pcRefl (closedTube r w) (closedTube r w) := by
  intro x hx
  simpa only [closedTube, mem_ofPred, pcSplit_refl, norm_neg]

variable {q : Job} {low : ℕ} {K : ℝ}

namespace Bands.Fit

variable {b : Bands} (h : b.Fit q low K)
include h

theorem source : q.tube (rate low) K ⊆ b.source q := by
  rw [job_tube]
  exact fun _ hx => ⟨hx.1.trans_lt (lt_add_one _), hx.2.trans_lt h.thin⟩

theorem target : b.source q ⊆ b.target :=
  fun _ hx => ⟨hx.1.le.trans h.radius, hx.2.le.trans h.wide⟩

theorem cover : b.target ⊆ b.cover :=
  fun _ hx => ⟨hx.1.trans_lt (lt_add_one _), hx.2.trans_lt
    (lt_two_mul_self (((Real.exp_pos _).trans h.thin).trans_le h.wide))⟩

theorem sub : b.source q ⊆ b.cover := h.target.trans h.cover

theorem plane {x : PC 2} (hx : x ∈ q.disk) : pcUp x ∈ b.source q := by
  apply h.source
  rw [Job.tube, mem_preimage, pcSplit_up]
  exact ⟨hx, mem_closedBall_self (Real.exp_pos _).le⟩

theorem zero (hq : q.Ok) : 0 ∈ b.source q := by
  simpa only [map_zero] using h.plane (mem_closedBall_self hq.pos.le)

end Bands.Fit

namespace Kit

variable (c : Kit)

def cut := c.χ '' c.bands.cover
def src (q : Job) := c.χ '' c.bands.source q
def read := Function.invFunOn c.χ c.bands.cover
def step := c.χ ∘ c.P ∘ c.read
def token (q : Job) : Token :=
  ⟨c.cut, c.src q, c.step, fun b => planar c.χ ∘ q.model.target b, q.model.δ⟩
def plate (q : Job) : Plate :=
  ⟨⟨c.token q, c.χ, c.P, c.w.θ, c.w.ε, c.w.a⟩, c.d.cut⟩

def payment : PC 3 → Pair :=
  c.d.rest ∘ c.dock + c.fee ∘ c.w.put + c.d.first ∘ c.dock ∘ c.P

def cost := c.payment ∘ c.read

def station (T : Setup) (x : ℝ × PC 3) :=
  c.d.cut.station (Param.ofMass x.1 T.m, x.2)

namespace Ok

variable {c} {T : Setup} {e : PC 2 ≃ State} {θ u : ℝ} {x : PC 3}
variable (h : c.Ok T q low e K θ u)
include h

/-! ## The chart and cut -/

theorem gate (hx : x ∈ c.bands.cover) : GateAt c.factor c.g (c.w.put x) := (h.cover x hx).1

theorem atDeck (hx : x ∈ c.bands.cover) : c.d.At T u (c.dock x) :=
  h.deck _ (h.cover x hx).2

theorem section_at : ∀ x ∈ c.cut, c.d.cut.At (T.param u, x)
  | _, ⟨_, hx, rfl⟩ => (h.atDeck hx).valid

theorem slice (hx : x ∈ c.cut) :
    SliceAt ω T.m T.h (std 3) (c.station T) (T.spin u, x) := by
  rw [h.energy, ← Param.mass_ofMass (T.spin u) h.total]
  exact ((h.epoch.atDim (.inr rfl)).slice (h.section_at x hx)).slice

theorem dock_smooth (hx : x ∈ c.bands.cover) : ContDiffAt ℝ ∞ c.dock x :=
  (h.gate hx).smooth.comp _ h.coat.smooth.contDiffAt

theorem smooth (hx : x ∈ c.bands.cover) : ContDiffAt ℝ ∞ c.χ x :=
  (h.atDeck hx).smooth.comp _ (h.dock_smooth hx)

theorem refl (hx : x ∈ c.bands.cover) : c.χ (pcRefl x) = pcRefl (c.χ x) := by
  rw [χ, Function.comp_apply, Function.comp_apply, ← (h.atDeck hx).equator,
    dock, Function.comp_apply, h.coat.refl, (h.gate hx).refl]
  rfl

theorem injective : c.bands.cover.InjOn c.χ := by
  intro x hx y hy hxy
  have hinj : Function.Injective c.w.put :=
    (show Function.LeftInverse _ _ from h.coat.left).injective
  exact hinj (h.inj (h.patch (h.cover x hx).2 (h.cover y hy).2 hxy))

theorem pos : 0 < c.factor * (1/8) :=
  mul_pos h.factor (by norm_num)

theorem preserves (hx : x ∈ c.bands.cover) :
    Preserves ((c.factor * (1/8)) • std 3) (std 3) (fderiv ℝ c.χ x) := by
  have H : (∞ : ℕ∞ω) ≠ 0 := by decide
  rw [χ, fderiv_comp _ ((h.atDeck hx).smooth.differentiableAt H)
    ((h.dock_smooth hx).differentiableAt H)]
  apply (h.atDeck hx).preserves.comp
  rw [dock, fderiv_comp _ ((h.gate hx).smooth.differentiableAt H)
    (h.coat.smooth.contDiffAt.differentiableAt H)]
  exact (h.gate hx).preserves.comp_scaled (h.coat.symp _)

/-- Image neighborhood (IFT). -/
theorem map_nhds (hx : x ∈ c.bands.cover) : map c.χ (𝓝 x) = 𝓝 (c.χ x) := by
  have hs := (h.slice (mem_image_of_mem _ hx)).symp
  have hd := (h.smooth hx).hasStrictFDerivAt (by decide)
  obtain ⟨L, hL⟩ := (h.preserves hx).isInvertible (hs.smul h.pos.ne')
  rw [← hL] at hd
  exact hd.map_nhds_eq_of_equiv

theorem image_open {s} (ho : IsOpen s) (hs : s ⊆ c.bands.cover) : IsOpen (c.χ '' s) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro _ ⟨x, hx, rfl⟩
  rw [← h.map_nhds (hs hx)]
  exact image_mem_map (ho.mem_nhds hx)

theorem image_refl {s} (hr : MapsTo pcRefl s s) (hs : s ⊆ c.bands.cover) :
    MapsTo pcRefl (c.χ '' s) (c.χ '' s) := by
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨_, hr hx, h.refl (hs hx)⟩

theorem src_sub : c.src q ⊆ c.cut := image_mono h.bands.sub

theorem src_open : IsOpen (c.src q) := h.image_open (open_tube ..) h.bands.sub

theorem src_refl : MapsTo pcRefl (c.src q) (c.src q) :=
  h.image_refl (open_refl ..) h.bands.sub

theorem connected : IsPreconnected (c.src q) :=
  (connected_tube _ _).image _ fun _ hx =>
    (h.smooth (h.bands.sub hx)).continuousAt.continuousWithinAt

theorem left (hx : x ∈ c.bands.cover) : c.read (c.χ x) = x :=
  h.injective.leftInvOn_invFunOn hx

theorem read_limit (hx : x ∈ c.bands.cover) : Tendsto c.read (𝓝 (c.χ x)) (𝓝 x) := by
  rw [← h.map_nhds hx, tendsto_map'_iff]
  exact tendsto_id.congr' (((open_tube ..).eventually_mem hx).mono fun _ hy => (h.left hy).symm)

/-! ## Step continuity and fees -/

theorem into (hx : x ∈ c.bands.source q) : c.P x ∈ c.bands.cover :=
  h.bands.cover (h.maps hx)

theorem step_eq (hx : x ∈ c.bands.source q) : c.step (c.χ x) = c.χ (c.P x) :=
  congrArg (c.χ ∘ c.P) (h.left (h.bands.sub hx))

theorem step_mem : MapsTo c.step (c.src q) c.cut := by
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨_, h.into hx, (h.step_eq hx).symm⟩

theorem cont (hx : x ∈ c.bands.source q) : ContinuousAt c.P x :=
  h.coat.smooth_off.continuous.continuousAt.comp
    ((h.trip x hx).cont.comp h.coat.smooth.continuous.continuousAt)

theorem step_cont (hx : x ∈ c.src q) : ContinuousAt c.step x := by
  obtain ⟨x, hx, rfl⟩ := hx
  rw [ContinuousAt, h.step_eq hx]
  exact (h.smooth (h.into hx)).continuousAt.tendsto.comp
    ((h.cont hx).tendsto.comp (h.read_limit (h.bands.sub hx)))

theorem cost_cont (hx : x ∈ c.src q) : ContinuousAt c.cost x := by
  obtain ⟨x, hx, rfl⟩ := hx
  have hc := h.bands.sub hx
  have hi := h.into hx
  have hp : ContinuousAt c.payment x :=
    (((h.atDeck hc).continuousAt_rest.comp (h.dock_smooth hc).continuousAt).add
      ((h.trip x hx).fee_cont.comp h.coat.smooth.continuous.continuousAt)).add
      (((h.atDeck hi).continuousAt_first.comp
        (h.dock_smooth hi).continuousAt).comp (h.cont hx))
  rw [ContinuousAt, cost, Function.comp_apply, h.left hc]
  exact hp.tendsto.comp (h.read_limit hc)

/-- Second piece of first wind; tack; first piece of last wind. -/
theorem fare (hx : x ∈ c.src q) :
    Fare T (c.station T (T.spin u, x)) (c.station T (T.spin u, c.step x)) (c.cost x) := by
  obtain ⟨x, hx, rfl⟩ := hx
  rw [h.step_eq hx, cost, Function.comp_apply, h.left (h.bands.sub hx)]
  have i := h.atDeck (h.bands.sub hx)
  have j := h.atDeck (h.into hx)
  have eq : c.dock (c.P x) = c.g (c.t (c.w.put x)) :=
    congrArg c.g (h.coat.right _)
  have mid := (h.trip x hx).sail.2.2
  rw [← eq] at mid
  exact Fare.trans (Fare.trans ⟨i.fromCut c.k, i.rest_pos⟩ mid h.setup)
    ⟨j.toCut, j.first_pos⟩ h.setup

/-! ## Continuation on the cut -/

theorem hops (hx : x ∈ c.src q) : ∀ᶠ z in 𝓝 x,
    Hop T.m T.h (c.station T (T.spin u, z)) (c.station T (T.spin u, c.step z)) (c.cost z) :=
  (h.src_open.eventually_mem hx).mono fun _ hz => (h.fare hz).1

theorem step_preserves (hx : x ∈ c.src q) :
    Preserves (std 3) (std 3) (fderiv ℝ c.step x) :=
  (h.slice (h.src_sub hx)).preserves (h.step_cont hx) (h.slice (h.step_mem hx))
    (h.cost_cont hx) (h.hops hx)

/-- Continuing the passage from x: the step is analytic. -/
theorem analytic (hx : x ∈ c.src q) : ContDiffAt ℝ ω c.step x := by
  have out := h.slice (h.step_mem hx)
  obtain ⟨f, fee, fe, ce, af, ac, hp⟩ :=
    (h.slice (h.src_sub hx)).exists_continuation out (h.fare hx).1
  have a : ContDiffAt ℝ ω (fun z => (T.spin u, z)) x :=
    contDiffAt_const.prodMk contDiffAt_id
  have tf := af.continuousAt.tendsto.comp a.continuousAt
  rw [fe] at tf
  have tc := (h.cost_cont hx).tendsto.sub (ac.continuousAt.tendsto.comp a.continuousAt)
  rw [ce, sub_self] at tc
  have eq := (out.unique tendsto_const_nhds (h.step_cont hx) tf tc
    (h.hops hx) (a.continuousAt.eventually hp)).1
  exact (af.contDiffAt.comp x a).congr_of_eventuallyEq eq

theorem station_refl (hx : x ∈ c.cut) :
    c.station T (T.spin u, pcRefl x) = mapR (flipAxis 3 2) (c.station T (T.spin u, x)) :=
  h.epoch.station_flip (h.section_at x hx)

/-- Reflection law in the germ at one planar point. -/
theorem germ (hx : x ∈ c.src q) (hx₀ : pcRefl x = x) (hy₀ : pcRefl (c.step x) = c.step x) :
    c.step ∘ pcRefl =ᶠ[𝓝 x] pcRefl ∘ c.step := by
  have tr := pcRefl.continuous.tendsto x
  rw [hx₀] at tr
  have ts := (h.step_cont hx).tendsto
  have ts' := (pcRefl.continuous.tendsto _).comp ts
  rw [hy₀] at ts'
  have tc := ((h.cost_cont hx).tendsto.comp tr).sub (h.cost_cont hx)
  rw [sub_self] at tc
  refine ((h.slice (h.step_mem hx)).unique tendsto_const_nhds (ts.comp tr) ts' tc
    (tr.eventually (h.hops hx)) ?_).1
  filter_upwards [h.hops hx, h.src_open.eventually_mem hx] with z hop hz
  rw [Function.comp_apply, h.station_refl (h.src_sub hz), h.station_refl (h.step_mem hz)]
  exact hop.equator h.setup.pos (.inr rfl)

theorem step_refl : EqOn (c.step ∘ pcRefl) (pcRefl ∘ c.step) (c.src q) := by
  have hz := h.bands.zero h.job
  have hx : c.χ 0 ∈ c.src q := mem_image_of_mem _ hz
  apply AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq (𝕜 := ℝ)
    _ _ h.connected hx
  · apply h.germ hx
    · rw [← h.refl (h.bands.sub hz), map_zero]
    · rw [h.step_eq hz, ← h.refl (h.into hz), h.anchor]
  · exact fun x hx => ((h.analytic (h.src_refl hx)).comp x pcRefl.contDiff.contDiffAt).analyticAt
  · exact fun x hx => (pcRefl.contDiff.contDiffAt.comp x (h.analytic hx)).analyticAt

/-! ## Validating the plate -/

theorem token : (c.token q).Valid where
  cut_open := h.image_open (open_tube ..) (Subset.refl _)
  src_open := h.src_open
  src_sub := h.src_sub
  cut_refl := h.image_refl (open_refl ..) (Subset.refl _)
  src_refl := h.src_refl
  maps := h.step_mem
  refl _ hx := h.step_refl hx
  analytic _ := h.analytic
  preserves _ := h.step_preserves
  δ_pos := h.job.valid.δ_pos

theorem near : ∀ᶠ x in 𝓝ˢ c.bands.target, x ∈ c.bands.cover :=
  (open_tube ..).mem_nhdsSet.mpr h.bands.cover

theorem coords : (c.plate q).w.Coords q (rate low) K c.bands.target where
  compact := compact_tube ..
  convex := convex_tube _ _
  symm := closed_refl _ _
  sub := h.bands.source.trans h.bands.target
  image := fun _ hx => h.maps (h.bands.source hx)
  injOn := h.injective.mono h.bands.cover
  smooth := h.near.mono fun _ => h.smooth
  refl := h.near.mono fun _ => h.refl
  preserves := ⟨_, h.pos, h.near.mono fun _ => h.preserves⟩

theorem witness : (c.plate q).w.Witness q (rate low) K θ where
  valid := h.token
  coords := ⟨_, h.coords⟩
  bounds := h.bounds _ _
  src := fun _ hx => mem_image_of_mem _ (h.bands.source hx)
  intertwine := mem_of_superset ((open_tube ..).mem_nhdsSet.mpr h.bands.source)
    fun _ hx => h.step_eq hx
  δ_eq := rfl
  target _ := fun _ _ => rfl

omit h in
theorem of_fixed (hx : pcRefl x = x) : pcUp (pcSplit x).1 = x := by
  apply pcSplit.injective
  rw [pcSplit_up]
  have he := pcSplit_refl x
  rw [hx] at he
  have hn : (pcSplit x).2 = -(pcSplit x).2 := congrArg Prod.snd he
  exact Prod.ext rfl (neg_eq_self.mp hn.symm).symm

variable {x : PC 2}

theorem goal (b) (hx : x ∈ q.model.box) : pcUp (q.model.target b x) ∈ c.bands.cover :=
  h.bands.sub (h.bands.plane (h.job.covers _ hx))

theorem target_eq (b) (hx : x ∈ q.model.box) :
    Plate.target b (c.plate q) x = c.χ (pcUp (q.model.target b x)) := by
  apply of_fixed
  rw [← h.refl (h.goal b hx), pcRefl_up]

theorem valid : Plate.Valid T q low K θ u (c.plate q) where
  witness := h.witness
  section_at := h.section_at
  step := ⟨c.cost, mem_of_superset (h.src_open.mem_nhdsSet.mpr (Subset.refl _)) fun _ hx =>
    ⟨h.cost_cont hx, h.fare hx⟩⟩
  target_mem b := by
    intro x hx
    rw [h.target_eq b hx]
    exact mem_image_of_mem _ (h.goal b hx)

/-! ## Receipts both ways -/

theorem continuousAt_dock (b) (hx : x ∈ q.model.box) :
    ContinuousAt (c.dock ∘ pcUp ∘ q.model.target b) x :=
  (h.dock_smooth (h.goal b hx)).continuousAt.comp_of_eq
    (pcUp.continuous.continuousAt.comp
      (((h.job.valid.smooth b).filter_mono (nhds_le_nhdsSet hx)).self_of_nhds).continuousAt) rfl

theorem product : Product T q low e K θ u c.k c.g (c.plate q) := by
  refine ⟨h.valid, ?_⟩
  intro b
  let f := if b then c.d.first else c.d.rest
  refine ⟨f ∘ c.dock ∘ pcUp ∘ q.model.target b, ?_⟩
  intro x hx
  have a := h.atDeck (h.goal b hx)
  have t := h.continuousAt_dock b hx
  rw [Plate.here, h.target_eq b hx, via, ← h.coat.planar]
  cases b
  · exact ⟨⟨a.fromCut c.k, a.rest_pos⟩, a.continuousAt_rest.comp_of_eq t rfl⟩
  · simp only [Receipt, ↓reduceIte, backDock_backDock]
    exact ⟨⟨a.toCut, a.first_pos⟩, a.continuousAt_first.comp_of_eq t rfl⟩

/-- Forge the plate: using the inputs in `Ok`, the tube/token construction
and the two pieces of the wind. -/
public theorem build : ∃ p, Product T q low e K θ u c.k c.g p :=
  ⟨_, h.product⟩

end Ok
end Kit
end OAI.MathematicalPhysics.NewtonianGravity.Two.F.Dimer.Forge
