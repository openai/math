module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.LaunchLabels.Programme
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Vortex.ParticleEquationsAndPersistence
public import OAI.Analysis.AsymptoticField.Flow.Chart
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Harvest
import OAI.Analysis.AsymptoticField.Flow.Quantitative
import OAI.Analysis.AsymptoticField.MatrixCD


open OAI.Analysis.AsymptoticField.Flow OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.Analysis.AsymptoticField.Stress OAI.Analysis.PotentialTheory.BiotSavart
open OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.AsymptoticField.StandardScale
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback.LaunchLabels

open Analysis.AsymptoticField HarmonicTransfer BufferedCylinder WindingPlacement Cadence Address Set
open Filter Metric
open scoped Topology FastCol Matrix Matrix.Norms.Elementwise

open Album JoinedLayer
open HarmonicTransfer.Material (pull Straight)
open Function (uncurry)

section
variable [Scale]

namespace View

/-- Base placement. -/
abbrev atPos (v : View) (t : 𝓡) (x : AsymptoticVector3) := v.pos (t, x)

/-- Chart at a fixed stress. -/
abbrev chart (v : View) (σ t : 𝓡) (x : AsymptoticVector3) := v.Y ((t, σ), x)

/-! ## Through tension: support and determinants -/

variable [Params] [Address]

/-- Good playback on an interval. -/
structure Showing (v : View) (I : Set 𝓡) : Prop extends v.Works I where
  ord : I.OrdConnected

namespace Showing

variable {v : View} {I : Set 𝓡} (g : v.Showing I)
  {σ a t : 𝓡} {z : 𝓡 × 𝓡} {x y : AsymptoticVector3}
include g

lemma nhd (ht : t ∈ I) : I ∈ 𝓝 t := g.open'.mem_nhds ht

lemma chart_reg (hs : ‖σ‖ < Slot.tiny) :
    RegularOn (uncurry (v.chart σ)) (I ×ˢ disk) :=
  atstress hs g.y

section
variable [NearlyInternal.ColKernelTheory]

lemma u_reg : RegularOn (uncurry v.u) (HyperfiniteJoining.scope I ×ˢ univ) := g.evolve.reg_wind

end

section
variable [Hall] [AddressOK]

lemma joint_nhd (hz : z ∈ HyperfiniteJoining.scope I) (hx : x ∈ disk) :
    HyperfiniteJoining.scope I ×ˢ disk ∈ 𝓝 (z, x) :=
  prod_mem_nhds (g.evolve.isOpen.mem_nhds hz) (disk_nhd hx)

lemma F_reg : RegularOn (uncurry v.F) (HyperfiniteJoining.scope I ×ˢ disk) :=
  g.y.jacobianWithin_slice (g.evolve.isOpen.prod AddressOK.region.isOpen)

lemma impulse (hx : x ∈ disk) (ha : a ∈ I) (ht : t ∈ I) :
    v.impulse t x = v.impulse a x := by
  refine constant (slice_reg g.n zero_tiny hx).ni ?_ (g.ord.uIcc_subset ha ht)
  intro s l
  exact (g.traceN l zero_tiny hx).congr_deriv (zero_smul ..)

variable [NearlyInternal.ColKernelTheory]

lemma flow (hs : ‖σ‖ < Slot.tiny) :
    CFlowChart (fun t => v.u (t, σ)) (v.chart σ) I disk := by
  exact RegOn.chart (atstress hs g.u_reg) (g.chart_reg hs) AddressOK.region.isOpen
    (fun _ hx _ ht => (g.traceY ht hs hx).hasDerivWithinAt)

lemma det (hs : ‖σ‖ < Slot.tiny) (hx : x ∈ disk)
    (ha : a ∈ I) (ht : t ∈ I) : (v.F (t, σ) x).det = (v.F (a, σ) x).det := by
  refine (g.flow hs).det_eq g.ord hx (fun _ h => ?_) ha ht
  exact (g.evolve.div_wind_eq (scope h hs) _).trans ((g.now (scope h hs)).div _)

lemma weight (hs : ‖σ‖ < Slot.tiny) (hx : x ∈ disk)
    (ha : a ∈ I) (ht : t ∈ I) :
    (v.L (t, σ)).a (v.chart σ t x) = (v.L (a, σ)).a (v.chart σ a x) := by
  have d := g.evolve.drift g.open' g.ord (fun _ h => scope h hs)
  have p := g.ord.uIcc_subset ha ht
  exact d.weight_traj p (((g.flow hs).traj hx).mono p)

lemma impulse_off (hs : ‖σ‖ < Slot.tiny) (hx : x ∈ disk)
    (ha : a ∈ I) (ht : t ∈ I) (h : (v.L (a, σ)).a (v.chart σ a x) = 0) :
    v.N ((t, σ), x) = v.N ((a, σ), x) := by
  refine constant (slice_reg g.n hs hx).ni ?_ (g.ord.uIcc_subset ha ht)
  intro s l
  have e : (v.L (s, σ)).a (v.Y ((s, σ), x)) = 0 := (g.weight hs hx ha l).trans h
  refine (g.traceN l hs hx).congr_deriv ?_
  rw [Raw.force, e]; simp

end

/-!
## Through zero tension: passage and straightening

We have stable particle passages, in particular through seeds;
we use this also for points on our placement chart (including passive
particles). The `sail` map is thus along our labels, and preserves
seed and marker data.
-/

omit [Params] [Address] g in
private lemma no_seed (s : ¬ v.L.Seed t y) :
    (v.L.base t).W y = 0 ∧ (v.L.base t).ω y = 0 :=
  ⟨by_contra fun e => s (Vortex.seed_of_W e),
    by_contra fun e => s (Vortex.spark_of_vort e).seed⟩

variable [NearlyInternal.ColKernelTheory]

lemma passage : v.L.Passage v.H I := by
  obtain ⟨C, _, r⟩ := g.room
  refine g.evolve.passage (A := C) g.ord g.open'
    ⟨_, ball_mem_nhds _ (Real.exp_pos _), Subset.rfl⟩ (fun _ _ => rfl) ?_
  intro s t sub x hx
  have n := mem_closedBall_zero_iff.mp (hx.mem_of_closed isClosed_closedBall
    (tiny_near.mono fun _ h => (g.now (scope (sub left_mem_uIcc) h)).confined))
  obtain ⟨_, p, rfl⟩ := r.exists_traj sub n
  exact ⟨_, p, rfl, r.stable sub p n⟩

variable [Hall] [AddressOK]

lemma sail (ha : a ∈ I) (ht : t ∈ I) (hx : x ∈ disk) :
    v.L.sail v.H a t (v.atPos a x) = v.atPos t x := by
  have sub := g.ord.uIcc_subset ha ht
  have tr : CTraj (v.L.current v.H) (fun s => v.atPos s x) (uIcc a t) :=
    ((g.flow zero_tiny).traj hx).mono sub
  obtain ⟨_, _, r⟩ := g.room
  have st : StableFlow (v.L.current v.H) a t (v.atPos a x) :=
    ⟨_, tr, rfl, _, r.stable sub tr ((g.now (scope ha zero_tiny)).cage _ hx)⟩
  exact ((st.good (g.passage.reg.mono (prod_mono sub Subset.rfl))).unique
    t right_mem_uIcc _ tr rfl).symm

lemma sail_frame (ha : a ∈ I) (ht : t ∈ I) (hx : x ∈ disk)
    (s : v.L.Seed a (v.atPos a x)) :
    jacobianWithin univ (v.atPos t) x =
      jacobianWithin univ (v.L.sail v.H a t) (v.atPos a x) * jacobianWithin univ (v.atPos a) x := by
  have k := g.passage.smooth ha ht s
  have e : v.atPos t =ᶠ[𝓝 x] v.L.sail v.H a t ∘ v.atPos a :=
    eventually_of_mem (disk_nhd hx) fun _ hy => (g.sail ha ht hy).symm
  exact (jacobianWithin_congr e).trans (jacobianWithin_comp k.diff
    ((g.placement (scope ha zero_tiny)).regAt (disk_nhd hx)).diff)

/-- Marked vectors are constant pulled back. -/
lemma buoy (ha : a ∈ I) (ht : t ∈ I) (hx : x ∈ disk) :
    Material.pull (v.atPos t) (v.L.base t).W x = Material.pull (v.atPos a) (v.L.base a).W x ∧
    Material.pull (v.atPos t) (v.L.base t).ω x = Material.pull (v.atPos a) (v.L.base a).ω x := by
  by_cases s : v.L.Seed a (v.atPos a x)
  · have p := g.passage.arrival ha ht s
    have d := p.tangent
    have r := p.vort
    rw [g.sail ha ht hx, ← jacobianWithin_mulVec] at d r
    simp only [Material.pull, d, r, g.sail_frame ha ht hx s,
      Matrix.mulVec_mulVec, Matrix.mul_inv_rev, Matrix.mul_assoc,
      inv_mul_of_det_one p.det, Matrix.mul_one, true_and]
  have q : ¬ v.L.Seed t (v.atPos t x) := fun h =>
    s (g.sail ht ha hx ▸ (g.passage.arrival ht ha h).seed)
  simp [Material.pull, (no_seed s).1, (no_seed s).2, (no_seed q).1, (no_seed q).2]

/-- Preserve straightness, updating the price. -/
lemma straight {A : ℝ} (ha : a ∈ I) (ht : t ∈ I)
    (h : Material.Straight A disk (v.atPos a) (v.L.base a))
    (price : ∀ x ∈ disk, ‖x‖ ≤ A ∧ JetBound (closedBall 0 A⁻¹) (v.atPos t) x A) :
    Material.Straight A disk (v.atPos t) (v.L.base t) where
  region := h.region
  maps := h.maps
  regular := g.placement (scope ht zero_tiny)
  inj := (g.now (scope ht zero_tiny)).inj
  det x hx := (g.det zero_tiny hx ha ht).trans (h.det x hx)
  cover := by
    intro y hy
    obtain ⟨x, hx, k⟩ := h.cover (g.passage.persists_W ht ha hy)
    exact ⟨x, hx, by rw [← g.sail ha ht hx, k, g.passage.back ht ha (Vortex.seed_of_W hy)]⟩
  tangent j x hx := by
    rw [(g.buoy ha ht hx).1, (g.buoy ha ht (h.maps j hx)).1, h.tangent j x hx]
  vort j x hx := by
    rw [(g.buoy ha ht hx).2, (g.buoy ha ht (h.maps j hx)).2, h.vort j x hx]
  orient x hx hy := by
    rw [(g.buoy ha ht hx).1]
    exact h.orient x hx ((g.weight zero_tiny hx ha ht).symm.trans_ne hy)
  price _ hx _ := price _ hx

end Showing

/-! ## Static data propagating through all paths -/

/-- Data propagating in the material chart. In particular, a common compact
covers even the nonlinear impulse. -/
structure Stamp (k : Set AsymptoticVector3)
    (n : AsymptoticVector3 → AsymptoticVector3) (v : View) (t : 𝓡) : Prop where
  det {σ x} : ‖σ‖ < Slot.tiny → x ∈ disk → (v.F (t, σ) x).det = 1
  impulse : EqOn (v.impulse t) n disk
  support {σ x} : ‖σ‖ < Slot.tiny → x ∈ disk → x ∉ k →
    v.N ((t, σ), x) = 0 ∧ (v.L (t, σ)).a (v.Y ((t, σ), x)) = 0

variable [Hall] [AddressOK]
variable {k : Set AsymptoticVector3}
  {n : AsymptoticVector3 → AsymptoticVector3} {v w : View} {a t : 𝓡}

lemma Stamp.congr (h : Stamp k n v t) (e : w.SameAt v t) : Stamp k n w t where
  det hs hx := by rw [e.F hs hx, h.det hs hx]
  impulse _ hx := (e.N _ zero_tiny _ hx).trans (h.impulse hx)
  support hs hx nx := by
    rw [e.N _ hs _ hx, e.L _ hs, e.Y _ hs _ hx]
    exact h.support hs hx nx

variable [NearlyInternal.ColKernelTheory]

lemma Showing.stamp {I}
    (g : v.Showing I) (ha : a ∈ I) (ht : t ∈ I)
    (h : v.Stamp k n a) : v.Stamp k n t := by
  refine ⟨?_, fun _ hx => (g.impulse hx ha ht).trans (h.impulse hx), ?_⟩
  · exact fun hs hx => (g.det hs hx ha ht).trans (h.det hs hx)
  · intro σ x hs hx nx
    obtain ⟨p, e⟩ := h.support hs hx nx
    exact ⟨(g.impulse_off hs hx ha ht e).trans p, (g.weight hs hx ha ht).trans e⟩

end View

end

/-! ## Parking -/

section

wvariable Collection

variable {i : ℕ}

lemma show_path (hi : i ≤ t1.m) : (view i).Showing (filmHours i) :=
  ⟨Collection.programme.works hi, hours_ord _⟩

wvariable Routes

lemma same_origin (hi : i ≤ t1.m) : (view i).SameAt origin Day.park :=
  (Collection.programme.replay hi (park_span hi)).trans
    (Collection.programme.replay le_rfl (park_span le_rfl)).symm

lemma page_layer (hi : i ≤ t1.m) {σ} (hs : ‖σ‖ < Slot.tiny) :
    (view i).L (Day.park, σ) = Page.layer (Day.park, σ) :=
  (Collection.programme.replay hi (park_span hi) |>.L _ hs).trans
    (Collection.layer (scope ⟨⟨(park_hours (Nat.zero_le _)).1, Or.inl le_rfl⟩, Collection.park⟩ hs))

wvariable AddressOK GridOK
variable [NearlyInternal.ColKernelTheory]

/-- The stamp originates at root launch and propagates via parking. -/
lemma stamp (hi : i ≤ t1.m) {t} (ht : t ∈ filmHours i) :
    (view i).Stamp k (origin.impulse rootTime) t := by
  refine (show_path hi).stamp (park_hours hi) ht
    (((show_path le_rfl).stamp (start_hours le_rfl) (park_hours le_rfl) ?_).congr (same_origin hi))
  refine ⟨fun hs => Collection.det hs _, fun _ _ => rfl, ?_⟩
  intro σ x hs hx nx
  obtain ⟨p, e⟩ := Collection.support hs x hx nx
  exact ⟨p, congrArg (fun r => r.2.2) e⟩

end

/-- At parking, supply the straightened chart for constructing the
material bands. Take path M only; it gives a cheap price
and a route to the cylinder data. -/
theorem mark [NearlyInternal.ColKernelTheory] :
    WStep (FarApart GridOK Routes Depth₁ AddressOK Collection)
      (Material.Ground Material.GroundLaw : Anchor) := by
  filter_upwards
  intros
  let ground : Material.Ground := ⟨disk, origin.atPos Day.park⟩
  refine ⟨ground, ⟨?_⟩, ⟨rfl, rfl⟩⟩
  rw [Vortex.base, ← page_layer le_rfl zero_tiny]
  exact (show_path le_rfl).straight (start_hours le_rfl) (park_hours le_rfl)
    Collection.straight fun x hx => ⟨AddressOK.bound hx, by
      have r := Collection.programme.rates le_rfl _ (park_hours le_rfl) x hx
      rw [root_depth] at r
      exact r.simple_price⟩

/-!
## Recognizing the bands

After constructing the material bands on the actual page,
propagate their snapshot descriptions to every playback.
-/

section

open Material Farm
open ReferenceMotion (work)

wvariable Collection Routes

variable {i : ℕ}

wvariable Anchor FarmLaw

omit [Collection] [Encore] [Act] [Routes] in
lemma work_disk : work ⊆ disk := by
  rw [← Anchor.domain]; exact fun _ hx => (FarmLaw.anchor _ hx).1

lemma park_chart (hi : i ≤ t1.m) :
    EqOn ((view i).atPos Day.park) (fun x => Y (Day.park, x)) work := by
  intro x hx
  dsimp only [View.atPos]
  rw [(same_origin hi).pos (work_disk hx), (FarmLaw.anchor _ hx).2, Anchor.chart]

lemma park_snap (hi : i ≤ t1.m) :
    Planted garden (view i).L Day.park ((view i).atPos Day.park) :=
  (FarmLaw.motion.slice _ Collection.park).congr ReferenceMotion.Week.farm_region.isOpen
    (tiny_near.mono fun _ hs => page_layer hi hs) (park_chart hi)

wvariable AddressOK
variable [NearlyInternal.ColKernelTheory]

/-- Even the open work band is inside our compact. -/
lemma work_parcel [GridOK] : work ⊆ k := by
  intro x hx
  by_contra e
  have g := show_path le_rfl
  have p := g.passage.persists_W (park_hours le_rfl) (start_hours le_rfl)
    ((park_snap le_rfl).live _ hx)
  rw [g.sail (park_hours le_rfl) (start_hours le_rfl) (work_disk hx)] at p
  exact p (congrArg (fun r => r.2.1) (Collection.support zero_tiny x (work_disk hx) e).2)

/-- Recover band geometry on every path. -/
lemma path_snapshot (hi : i ≤ t1.m) {t} (ht : t ∈ filmHours i) :
    Planted garden (view i).L t ((view i).atPos t) := by
  have g := show_path hi
  have p := park_hours hi
  have carry := (park_snap hi).carry g.passage p ht fun _ hx =>
    (g.placement (scope p zero_tiny)).regAt (View.disk_nhd (work_disk hx))
  exact carry.congr ReferenceMotion.Week.farm_region.isOpen (Eventually.of_forall fun _ => rfl)
    (fun _ hx => (g.sail p ht (work_disk hx)).symm)

end

end PressureFeedback.LaunchLabels

end

end OAI.MathematicalPhysics.NavierStokes
