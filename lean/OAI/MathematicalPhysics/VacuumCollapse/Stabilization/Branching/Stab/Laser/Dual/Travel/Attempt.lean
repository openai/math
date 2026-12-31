module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Dual.Compare
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Dual.Stage
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Dual.Travel.Haze
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Cross.Passport
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Optics.Sentinel
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Ray.World
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Port.Control.PoolPairs
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Port.Control.RenderBase
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.StabDeskStory
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.StabPlayWedgeRegularity
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.AlmanacLoader
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Cal.Continuation
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorPathAPI
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Fill.API
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorSpaceChart
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Ray.Fleet.Ops
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Dual.Travel

open scoped Names

open_stabilization_methods

/-!
# The theater, walls and geometry

The off-source `TravelAPI` proof.
The hard local scene at periodic orbits was already handled (see
`Travel.Haze`); we now connect more of the departments involved.

* Projection from an active campaign (`Attempt`).
* Availability of the packet passage criteria and localization to `S`,
  the clean region.
* Thermodynamic and survivor geometry.
* Propagation away from nodes, including ruling out an exit by red.
* No-front argument at nodes: collar test and ray escape.
* Exclusion of survivors and high-frequency off-source conclusion.
-/

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix
open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Laser
  SmoothBranching.Stab.Laser.Dual SmoothBranching.Stab.Laser.Dual.Travel

open Set Filter Topology SmoothBranching.Ultra Branching.EAlg SmoothBranching.EAlg SmoothBranching.Lor SmoothBranching.Bichar
open Branching.Wedge SmoothBranching.Wedge Branching.Gear SmoothBranching.Gear Port.Control
open Port.Control.Base (show0)
open scoped Matrix Matrix.Norms.Elementwise ContDiff
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

local notation "X" => V 4

variable [Keys] [Port.Control.Base] [Album.Base] [Piano] [Requested] [Optics.Booth]
    [Aperture.Data] [Fill.Rim] [Plan] [Cusp.Engine] [Tracks]

/-- Scene of a putative obstruction. -/
structure Attempt where
  e : Cal.Env
  point : Hy (Cue e)
  z : Hy ℂ
  pin : Prop
  active : Active point z pin
  stage' : (hall point z pin).Stage
  refines : (Fill.rim e).Refines (Plan.mold e)
  v : Hy (Price SymIx)
  paid' : Paid (hall point z pin).pitch v

namespace Attempt
open SmoothBranching.Extensions
open scoped SmoothBranching.Ultra.UPar

variable (a : Attempt)

def N : Theater a.e := hall a.point a.z a.pin

abbrev P := a.N.P
abbrev pitch := a.N.pitch
abbrev g : Met := a.N.R.g
abbrev region := a.N.region
abbrev shell := (show0 a.e).site.shell

abbrev h := a.shell.sheet
abbrev price := Front a.pitch.scale a.v

abbrev flag := Travel.Flag a.price a.g
abbrev l := (show0 a.e).scene.lc (show0 a.e).u

variable [Ray.Layout]

abbrev f := Ray.Layout.fleet a.e

def spine : Set X :=
  {x | x ∈ a.f.lanes ∧ a.f.label x = 0}

def dirty : Set X := a.f.vertices ∪ a.spine

def S : Set X := a.region \ a.dirty

abbrev spark := Spark a.pitch a.g a.v a.S

def A : X → Mat 4 4 := fun x => (a.l.uncurry x).a

-- Inside the provider proof: several blocks include the package of APIs
-- used in that part (not minimizing hypotheses of individual lemmas).

set_option linter.unusedSectionVars false

lemma stage : a.N.Stage := a.stage'
lemma paid : Paid a.pitch a.v := a.paid'

lemma quiet : Quiet a.pitch.scale a.v a.region := a.paid.quiet

/-! ## Port from the passport -/

section

open Branching.Stab.Laser.Cross SmoothBranching.Stab.Laser.Cross Branching.Stab.Laser.Exterior SmoothBranching.Stab.Laser.Exterior SmoothBranching.Stab.Port.HJ
variable [MoldAPI] [Exterior.Mount] [Next.West] [Fill.Data] [CompareAPI] [Cross.PassportAPI]

abbrev board := Exterior.board a.e

abbrev band : Hy (Band a.e.θ) := ((Aperture.band a.e).fn a.point)

abbrev take : Hy (Take a.e.θ) := a.band.take a.board.τ

lemma passport : Passport a.board a.take a.N.view :=
  PassportAPI.passport a.active.valid
    (a.active.disk.mono (fun h => lt_trans h (by norm_num)))

lemma scope (c : View) :
    a.N.rim.D c (-1) 0 ⊆ a.board.M.D c 1 0 :=
  fun _ hx => ((a.refines.D_eq c
    (by norm_num : (-1:ℝ) ≤ 2) (by norm_num : (-2:ℝ) ≤ 1) 0).subset hx).1

lemma board_D : a.region ⊆ a.board.D :=
  (a.scope a.N.R.view).trans (Mold.D_subset _ a.stage.ok.aligned.valid.weights le_rfl (by norm_num))

lemma same : Ev (Dual.Same a.N.τ a.band (closure a.N.wedge)) := a.active.compare.aperture

lemma patch_eqn {x : Hy X} (hx : Ev (x ∈ a.N.wedge)) :
    Ev (a.N.eqn =ᶠ[𝓝 x] Passport.eqn a.take) := by
  filter_upwards [hx, a.same, a.stage.wave, a.stage.wedge_open] with i hx cmp wave ho
  filter_upwards [ho.mem_nhds hx] with y hy
  rw [wave]
  exact congrArg _ (cmp.lc (subset_closure hy))

variable {y : X}

lemma applies (hy : y ∈ a.region) : Passport.Applies a.take a.N.eqn y :=
  fun _ hx => a.patch_eqn ((a.stage.persists hx).1 hy)

lemma regular (hy : y ∈ a.region) (hn : y ∉ a.f.vertices) (n) :
    RegularCriterion a.pitch.scale a.A a.dirty a.f.k n a.pitch.e y :=
  a.passport.regular (a.board_D hy) hn (a.applies hy) .rfl
    (.of_forall (fun _ h => Or.inr h)) _

lemma tends (hy : y ∈ a.S) :
    TendsCAt ∞ uf (@a.pitch.e) (dye a.l) y :=
  a.passport.clean (a.board_D hy.1)
    (fun h => hy.2 (Or.inl h)) (fun h => hy.2 (Or.inr h)) (a.applies hy.1)

lemma red (t) :
    RedCriterion a.pitch.scale a.A a.pitch.r a.pitch.D a.pitch.e (a.pitch.src t)
      (Frame.unchart a.N.R.s) a.pitch.Z a.board.S false := by
  have tip : a.pitch.src t = a.board.X (tx t 0) := by
    simp only [Board.X, Frame.chart, tx_zero, sp_tx]; rfl
  exact a.passport.red tip .rfl (fun _ _ hx =>
    (hx.mono (fun h => a.scope _ h)).and (a.patch_eqn hx)) (a.same.mono fun h =>
      congrArg (fun (f : ℝ → Cusp.Slots a.e.θ) => Frame.unchart (fun t => (f t).frame)) h.slots)

end

abbrev room : Set X := Geometry.shell 0 0.133

lemma in_room {x : X} : x ∈ room ↔ sp x ∈ disk :=
  ⟨fun h => h.2, fun h => ⟨rad_nonneg _, h⟩⟩

lemma region_room : a.region ⊆ room :=
  a.stage.region_sub.trans (subset_of_eq a.stage.chamber_eq)

lemma setting : a.h.Setting a.g a.P 0 0.133 :=
  a.stage.ok.setting

lemma reg (x) (hx : x ∈ room) : Bichar.Regular a.g x :=
  a.setting.setup.reg x (by rw [Geometry.tube_univ]; exact hx)

/-! ## Thermodynamics -/

variable [Stage] [RenderBaseAPI]

lemma shown : Rendered a.e false (show0 a.e) := RenderBaseAPI.rendered a.active.valid

section

variable [Climate] [ClimateAPI] [Wedge.StageAPI] [FamiliarAPI]
    [Ha.ThermostatAPI] [ThermalLaw]

abbrev κ := a.N.R.r.κ

lemma thermal :
    (∃ r, Warm a.e.θ a.P a.κ (show0 a.e).red a.g r) ∧
      Rated a.P disk a.g a.l 1 := by
  obtain ⟨_, h⟩ := a.shown.exists_vocal.exists
  obtain ⟨_, h⟩ := h.exists
  obtain ⟨_, hv, -⟩ := h 1 one_pos
  obtain ⟨r, ht, -⟩ := hv.base
  have rated := ht.toMellow.rated (ht.toLive.of_le le_top)
  refine ⟨⟨r, ClimateAPI.eqOn ht.warm (congrFun a.setting.periodic.metric)
    (fun _ hx => a.reg _ (in_room.mpr hx))
    (fun _ hx => a.setting.cd _ (in_room.mpr hx))
    (fun _ hx => hv.west hx)⟩, ?_⟩
  exact rated.conformal fun x hx => ⟨1, one_pos, (hv.west hx).trans (one_smul ℝ _).symm⟩

lemma symbol (x) (hx : x ∈ room) : a.A x = Gear.symbol (a.g x) :=
  a.thermal.2.principal x (in_room.mp hx)

lemma gamma_small : a.e.θ.α ^ 9 * a.κ ≤ 1 / 4 := by
  obtain ⟨_, h⟩ := a.thermal.1
  have tower := h.laws.turf.tower
  have hα : a.e.θ.α ^ 9 ≤ 1 := by upar at tower
  have ht : 10 ≤ (a.e.θ.S : ℝ) := by upar at tower
  refine ((mul_le_mul_of_nonneg_right hα h.laws.positive.le).trans ?_)
  rw [one_mul, ← inv_le_inv₀ (by norm_num) h.laws.positive]
  have hh := (abs_lt.mp h.laws.planned).1
  dsimp only [Turf.Splan] at hh
  linarith only [ht, hh, inv_anti₀ (by norm_num) ht]

lemma twist : Ev (Real.exp (-(a.P / 2)) ≤ ‖a.z‖) := by
  filter_upwards [a.stage.z_lower, a.stage.rates] with i hi he
  rw [Take.γ, he] at hi
  refine (Real.exp_le_exp.mpr ?_).trans hi
  have h := mul_le_mul_of_nonneg_right a.gamma_small a.stage.pos.le
  change _ ≤ -2 * (_ * a.κ) * a.P
  linarith only [h]

variable [MoldAPI] [Exterior.Mount] [Next.West] [Fill.Data] [CompareAPI] [Cross.PassportAPI]

lemma oasis (op : IsOpen a.S) (per : ∀ x, x + tx a.P 0 ∈ a.S ↔ x ∈ a.S) :
    Nonempty (Oasis a.pitch a.g a.S) := by
  obtain ⟨r, h⟩ := a.thermal.1
  exact ⟨{
    θ := _
    κ := _
    src := _
    rack := r
    warm := h
    l := _
    rated := a.thermal.2
    one := a.stage.one
    disk := fun _ hx => in_room.mp (a.region_room hx.1)
    sub := fun _ hx => hx.1
    clear := fun _ hx => hx.1
    isOpen := op
    per := per
    twist := a.twist
    good := a.stage.good.mono fun g _ hx => g _ (a.stage.region_sub hx.1)
    echo := a.stage.eqn_per
    tends := fun _ => a.tends }⟩

end

/-! ## Inside and continuation -/

variable [Cal.SiteCore] [Cal.SiteData] [StoryAPI] [Cal.HeaderFace]
    [Cal.SiteAssets] [Frame.ReadingAPI]

lemma good : Cal.SiteGood a.e false (show0 a.e).site := a.shown.bare.good

lemma header : Cal.Header a.e.farm (Cal.cap false) a.shell :=
  a.good.posture.header

lemma period : a.P = a.shell.P := a.shown.bare.story.period

lemma valid : a.h.Valid a.g := a.setting.valid

def inside : Set X := {x | a.h.gap x ≤ 0}

lemma iband : Cal.IBand a.h := a.header.front.band

lemma inside_small {x} (hx : x ∈ a.inside) : rad (sp x) < 0.104 :=
  (sub_nonpos.mp hx).trans_lt (a.iband _ _).2

lemma inside_room : a.inside ⊆ interior room := by
  intro x hx
  rw [mem_interior_iff_mem_nhds]
  apply mem_of_superset (x := sp ⁻¹' disk) (continuous_sp.continuousAt.preimage_mem_nhds
    (mem_interior_iff_mem_nhds.mp (interior_disk ((a.inside_small hx).trans (by norm_num)))))
  exact fun _ => in_room.mpr

lemma open_outside : IsOpen a.pitch.outside :=
  isOpen_iff_mem_nhds.mpr fun _ hx => a.valid.radGraph_reg.eventually_pos (mem_univ _) hx

lemma outside_eq : a.pitch.outside = a.insideᶜ :=
  Set.ext fun x => (show 0 < a.h.gap x ↔ _ from not_le.symm)

lemma inside_closed : IsClosed a.inside :=
  isOpen_compl_iff.mp (a.outside_eq ▸ a.open_outside)

lemma inside_compact {I} (hi : IsCompact I) :
    IsCompact (zone I ∩ a.inside) :=
  (compact_tube (R := 0.133) hi).of_isClosed_subset
    ((hi.isClosed.preimage (continuous_apply _)).inter a.inside_closed)
    (fun _ hz => ⟨hz.1, interior_subset (s := room) (a.inside_room hz.2)⟩)

/-- Continuation in either temporal direction. -/
lemma complete {s z t} (hx : tx s z.1 ∈ a.inside) (hz : z.2 ≠ 0)
    (stay : ∀ u ∈ uIcc s t, Through a.g room s z u → event a.g s z u ∈ a.inside) :
    Through a.g room s z t := by
  have start := a.inside_room hx
  have sub : zone (uIcc s t) ∩ a.inside ⊆ interior room :=
    inter_subset_right.trans a.inside_room
  exact (trap_compact (a.inside_compact isCompact_uIcc)
    (fun _ hy => a.reg _ (interior_subset (sub hy))) isOpen_interior sub isPreconnected_uIcc
    left_mem_uIcc right_mem_uIcc ⟨a.reg _ (interior_subset start), hz⟩ start
    (fun u hu p => ⟨zone_tx hu _, stay u hu (p.mono interior_subset)⟩)).mono interior_subset

abbrev src := a.pitch.src

lemma cover {x} (hx : x ∈ a.inside) (hne : x ≠ a.src (x 0)) : x ∈ a.region := by
  refine Mold.D_subset _ a.stage.ok.aligned.valid.weights
    (by norm_num) (by norm_num) (a.stage.built.covers x hx fun h => hne ?_)
  have h0 : (a.N.R.s (x 0)).inv (sp x) = 0 := h
  change x = tx _ ((a.N.R.s (x 0)).X 0)
  rw [← h0, (a.stage.src_ok _).X_inv, tx_sp]

/-! ## Phase geometry -/

lemma seam : Frame.seam a.N.R.s = a.shell.red 0 :=
  a.shown.bare.story.seam

abbrev bridge := (show0 a.e).site.program.bridge

lemma dag : Hb.DAG a.e.circuit a.P Geometry.Sector.R a.g a.h a.bridge := by
  rw [a.period]; exact a.good.dag

lemma poles : Hb.TwoPoles a.P a.g a.h a.shell.src a.shell.sink := by
  rw [a.period]; exact a.good.geo.poles

lemma red_ray (s t) : pRay a.g s (a.shell.red s) t = a.shell.red t := by
  unfold Cal.Shell.red
  rw [a.valid.invariant, a.poles.ns.sourcePole.orbit.step]

lemma src_phase (t) : normed (a.N.R.s t).ray = a.shell.red t := by
  rw [a.stage.ok.aligned.facts.pRay_eq, a.seam]
  exact a.red_ray ..

lemma src_eq (t) : a.src t = tx t (a.shell.red t).1 := by
  rw [← a.src_phase]
  rfl

lemma src_gap (t) : a.h.gap (a.src t) = 0 := by
  rw [a.src_eq]; exact a.valid.gap_pt _ _

lemma not_source {x} (hx : x ∈ a.region) : x ∉ Ray.source a.shell := by
  intro he
  have eq : a.src (x 0) = x := by
    change sp x = _ at he
    rw [a.src_eq, ← he, tx_sp]
  exact a.stage.src_out (x 0) (by exact eq.symm ▸ hx)

variable [Ray.Layout.Basic] [Optics.Threats] [Ray.Layout.Suit] [Ray.Layout.World]

lemma fleet : a.f.Geometry := Ray.Layout.Basic.geometry a.active.valid
lemma world : Ray.Layout.Valid a.e := Ray.Layout.World.valid a.active.valid

lemma clean_green {x} (hx : x ∈ a.inside) (hne : x ≠ a.src (x 0))
    (hg : x ∈ (Optics.Threats.threat a.e).green) : x ∈ a.S := by
  have hy := a.cover hx hne
  refine ⟨hy, ?_⟩
  rintro (hd|hd)
  · exact a.fleet.exterior_not_vertex (a.fleet.exterior_of
      (fun k => disjoint_left.mp a.world.collision_green (subset_closure k) hg)) hd
  · exact a.not_source hy (a.world.green ⟨subset_closure hd.1, hg⟩)

lemma centers [Optics.Sentinel] (b)
    (hb : b = a.h.phase 0 (a.shell.sink 0) ∨ ∃ i ∈ a.e.circuit.nodes, b = a.bridge i)
    (t) : Through a.g a.S 0 b t := by
  rcases hb with rfl | ⟨i, hi, rfl⟩
  · refine ⟨a.valid.lives .., fun u _ => ?_⟩
    rw [← pRay_fst, a.valid.invariant, a.poles.ns.sinkPole.orbit.step]
    refine a.clean_green (a.valid.gap_pt .. |>.le) ?_ (Optics.Sentinel.sink a.active.valid u)
    rw [tx_zero, a.src_eq, Cal.Shell.red]
    intro eq
    have eq' := congrArg angle (congrArg sp eq)
    simp only [sp_tx, a.valid.angle_phase, angle_eq (a.poles.ns.sourcePole.orbit.rad u),
      angle_eq (a.poles.ns.sinkPole.orbit.rad u)] at eq'
    exact a.poles.ns.ne u eq'.symm
  · have hn (u) : a.h.gap (event a.g 0 (a.bridge i) u) < 0 :=
      a.dag.inside _ hi u
    have hx := hn 0
    rw [event, ray_self] at hx
    have journey : Through a.g room 0 (a.bridge i) t :=
      a.complete hx.le (Model.nz (a.dag.bridge i hi).unit) (fun u _ _ => (hn u).le)
    refine ⟨journey.lives, fun u _ => a.clean_green (hn u).le ?_
      (Optics.Sentinel.bridges a.active.valid _ hi u)⟩
    exact fun he => (hn u).ne ((congrArg a.h.gap he).trans (a.src_gap _))

/-! ## The last approach to red -/

abbrev p (t) := (a.shell.red t).2
abbrev q (t) := (a.N.R.s t).ray.2

lemma p_unit (t) : rad (a.p t) = 1 := a.valid.unit _ _

lemma p_ne (t) : a.p t ≠ 0 := Model.nz (a.p_unit t)

lemma q_dir (t) : dir (a.q t) = a.p t :=
  congrArg Prod.snd (a.src_phase t)

lemma q_ne (t) : a.q t ≠ 0 := fun he => a.p_ne t (by rw [← a.q_dir, he]; simp)

lemma red_cont : Continuous a.p := by
  suffices Continuous a.shell.red from this.snd
  rw [← funext (a.red_ray 0), continuous_iff_continuousAt]
  exact fun _ => (a.valid.lives ..).p_deriv.continuousAt

lemma row [Frame.InstantAPI] (t) :
    jacmat (Frame.unchart a.N.R.s) (a.src t) 1 = wav (a.g (a.src t)) (a.q t) := by
  have h := a.stage.ok.aligned
  have tower := a.stage.valid.tower
  have ha : 2 ≤ a.e.θ.a := by upar at tower
  have w := Frame.InstantAPI.wav_field ha (h.good t) (r := a.N.R.r) rfl
  rw [Matrix.mulVec_single_one] at w
  refine Eq.trans ?_ w.symm
  have e := Frame.jac_unchart (z := tx t 0) (h.hasDerivAt _) (a.stage.src_ok _)
  simp only [tx_zero, sp_tx, Frame.chart] at e
  exact congrArg (fun m => m 1) e

lemma red_speed (t) :
    HasDerivAt a.src (tang (a.g (a.src t)) (a.p t)) t := by
  have e : a.src = fun u => tx u (ray a.g t (a.shell.red t) u).1 := by
    funext u; rw [← pRay_fst, a.red_ray, a.src_eq]
  have h : Lives a.g t (a.shell.red t) t := a.valid.lives ..
  have h' := h.base_deriv
  rw [ray_self] at h'
  rw [a.src_eq, e]; exact h'

lemma red_speed' (t) : deriv a.src t = tang (a.g (a.src t)) (a.q t) := by
  rw [(a.red_speed t).deriv, ← a.q_dir]
  exact tang_smul _ _ (inv_pos.mpr (rad_pos_iff.mpr (a.q_ne t)))

variable {s t : ℝ} {z : Phase}

lemma transverse (l : Lives a.g s z t) (hx : tx s z.1 ∈ a.region)
    (hit : event a.g s z t = a.src t) : dir (ray a.g s z t).2 ≠ a.p t := by
  intro he
  have e : pRay a.g s z t = a.shell.red t := Prod.ext
    (by
      rw [event, a.src_eq] at hit
      have h := congrArg sp hit
      rwa [sp_tx, sp_tx] at h)
    he
  have hp := l.p_comp (l.sub left_mem_uIcc)
  rw [e, a.red_ray, pRay_self] at hp
  apply a.stage.src_out s
  change a.src s ∈ _
  rw [a.src_eq, hp]; exact hx

/-- Transverse arrivals cannot be approached through other lanes. -/
lemma final_tail (l : Lives a.g s z t) (hx : tx s z.1 ∈ a.region)
    (hit : event a.g s z t = a.src t) :
    ∀ᶠ u in 𝓝[<] t, event a.g s z u ∉ a.f.lanes := by
  let g := a.g (a.src t)
  let q := (ray a.g s z t).2
  let d := tang g q - tang g (a.p t)
  have sep : 0 < a.p t ⬝ᵥ sp d := by
    have hs : Sliced g := by unfold g; rw [← hit]; exact l.finish.1.sliced
    have ne := a.transverse l hx hit
    have pos : 0 < wav g (a.p t) ⬝ᵥ d := by
      rw [show d = _ - _ from rfl, dotProduct_sub, wav_tang hs (a.p_ne t), sub_zero]
      exact transverse_pos hs (a.p_ne t) l.finish.2
        (by rw [dir_eq (a.p_unit t)]; exact Ne.symm ne)
    rwa [← tx_sp d, dot_tx, show d 0 = 0 by simp [d], mul_zero, zero_add, sp_wav] at pos
  obtain ⟨c, cp, lt⟩ : ∃ c : ℝ, 0 < c ∧ c * ‖sp d‖ < |a.p t ⬝ᵥ sp d| :=
    ((frequently_gt_nhds (0:ℝ)).and_eventually ((continuous_id.mul continuous_const)
      |>.continuousAt |>.eventually (gt_mem_nhds (by simpa using abs_pos.mpr sep.ne')))).exists
  obtain ⟨δ, dp, bound⟩ := a.world.safe.tangent c cp
  let f (u) := event a.g s z u - a.src u
  have hd : HasDerivAt f d t :=
    (show HasDerivAt (event a.g s z) (tang (a.g (a.src t)) q) t from by
      rw [← hit]; exact l.base_deriv).sub (a.red_speed t)
  have zero : f t = 0 := sub_eq_zero.mpr hit
  have slopeLim := (continuous_sp.continuousAt.tendsto.comp hd.tendsto_slope)
  have lt' := (tendsto_const_nhds.mul slopeLim.norm).eventually_lt
    (((a.red_cont.continuousAt.continuousWithinAt).tendsto.dotProduct slopeLim).abs) lt
  have tiny : ∀ᶠ u in 𝓝 t, ‖sp (f u)‖ < δ :=
    ((continuous_sp.continuousAt.tendsto.comp hd.continuousAt).norm).eventually
      (gt_mem_nhds (by rw [zero]; simpa using dp))
  filter_upwards [lt'.filter_mono (nhdsLT_le_nhdsNE _),
    tiny.filter_mono nhdsWithin_le_nhds] with u lt' tiny lane
  have small : |a.p u ⬝ᵥ sp (f u)| ≤ c * ‖sp (f u)‖ := by
    simp only [f, sp_sub, event, a.src_eq, sp_tx] at tiny ⊢
    exact bound _ _ (subset_closure lane) tiny
  simp only [Function.comp_apply, slope_def_module, zero, sub_zero,
    sp_smul, norm_smul, dotProduct_smul, smul_eq_mul, abs_mul,
    Real.norm_eq_abs] at lt'
  exact lt'.not_ge
    ((mul_le_mul_of_nonneg_left small (abs_nonneg (u - t)⁻¹)).trans_eq (mul_left_comm _ _ _))

variable [MoldAPI] [Exterior.Mount] [Next.West] [Fill.Data] [CompareAPI] [Cross.PassportAPI]
variable [Climate] [ClimateAPI] [Wedge.StageAPI] [FamiliarAPI]
    [Ha.ThermostatAPI] [ThermalLaw]

lemma conform {x} (hx : x ∈ interior room) : Port.HJ.Same a.A a.g x := by
  have reg y (hy : y ∈ room) := a.reg y hy
  have loc := mem_interior_iff_mem_nhds.mp hx
  constructor
  · exact ((symbol_cd (reg x (interior_subset hx)).sliced).comp x
      (reg x (interior_subset hx)).cd).congr_of_eventuallyEq
        (Eventually.mono loc (fun _ hy => a.symbol _ hy))
  · filter_upwards [loc] with y hy
    exact ⟨_, inv_pos.mpr (neg_pos.mpr (reg y hy).sliced.inv_neg), a.symbol y hy⟩

lemma conform_region {x} (hx : x ∈ a.region) : Port.HJ.Same a.A a.g x :=
  a.conform ((interior_maximal a.region_room a.stage.region_open) hx)

lemma exit_red [Frame.InstantAPI] [Port.HJ.AlongAPI]
    (hs : s < t) (l : Lives a.g s z t) (hx : tx s z.1 ∈ a.region)
    (hit : event a.g s z t = a.src t)
    {r} (hr : r ≠ 0)
    (tail : ∀ᶠ u in 𝓝[<] t, event a.g s z u ∉ a.f.lanes →
      event a.g s z u ∈ a.region ∧ a.price (event a.g s z u) (mark a.g s z r u)) : False :=
  red_exit a.paid.refund hs l hit
    (a.conform (a.inside_room (a.src_gap _).le)) (a.red t) (a.q_ne t)
    (a.red_speed' t) (a.row t) (by rw [a.q_dir]; exact a.transverse l hx hit)
    hr ((a.final_tail l hx hit).mp tail)

/-! ## Recognizing a spark -/

def Bad (x : X) : Prop := ∃ p, a.price x p

variable {x y : X}

section
variable {p : X}

lemma inside_bad (hx : x ∈ a.region) (h : a.Bad x) : x ∈ a.inside := by
  obtain ⟨p, hp⟩ := h
  by_contra hn
  have ho : x ∈ a.pitch.outside := a.outside_eq.symm ▸ hn
  exact hp.not_safe _ (a.paid.safe.mono (singleton_subset_iff.mpr ⟨hx, ho⟩))

lemma bad_flag (h : a.flag t z) : a.Bad (tx t z.1) :=
  let ⟨_, _, hp⟩ := h; ⟨_, hp⟩

lemma e_reg {n} (hn : n ≤ a.pitch.m + 1) :
    Dual.Reg a.pitch.scale n a.pitch.e a.region :=
  a.stage.reg.le (hn.trans (by change _ + 1050 + 1 ≤ _; omega))

lemma soft (hx : x ∈ a.S) (m) : Soft a.pitch.scale m a.pitch.e {x} := by
  apply Slow.soft
  rintro y ⟨_, rfl, h⟩ n
  have j := Seed.jet_of_near ((a.tends hx).of_le (WithTop.coe_le_coe.mpr (le_top (a := (n:ℕ∞))))) h
  exact ⟨j.cd, j.bound.mono (Budget.base_le _)⟩

variable [FrontAPI]

lemma position (hx : x ∈ a.S) (hp : a.price x p) :
    ∃ z, tx (x 0) z.1 = x ∧ a.spark (x 0) z ∧
      ∃ r : ℝ, r ≠ 0 ∧ p = r • cov a.g (x 0) z := by
  have loc : {x} ⊆ a.region := singleton_subset_iff.mpr hx.1
  have hc : p ⬝ᵥ a.A x *ᵥ p = 0 := by
    rw [a.symbol x (a.region_room hx.1)]
    exact hp.characteristic (a.paid.sound.mono loc) (a.paid.solves.mono loc)
      (a.soft hx _) (fun _ => a.stage.symbol_limit hx.1)
  obtain ⟨z, he, hu, r, hr, rfl⟩ := flag_representation (a.reg _ (a.region_room hx.1)).sliced
    (a.conform_region hx.1) hp.1 hc
  refine ⟨z, he, ⟨hu, he.symm ▸ hx, r, hr, ?_⟩, r, hr, rfl⟩
  rw [he]; exact hp

lemma spark_bad (hx : x ∈ a.S) (h : a.Bad x) : ∃ z, a.spark (x 0) z :=
  let ⟨_, hp⟩ := h
  let ⟨z, _, hz, _⟩ := a.position hx hp
  ⟨z, hz⟩

abbrev bounce := Bounce a.pitch a.v
abbrev lit (u : Hy (Signal SymIx)) := Travel.Flag (FrontOf a.pitch.scale u) a.g

lemma bounce_bad (b : a.bounce x y) : a.Bad y :=
  let ⟨p, hp, _⟩ := b.2
  ⟨p, hp⟩

lemma match_bounce (b : a.bounce x y) (hy : y ∈ a.S) :
    ∃ z, tx (y 0) z.1 = y ∧ a.spark (y 0) z ∧
      ∃ u, Pulse a.pitch x u ∧ a.lit u (y 0) z := by
  obtain ⟨p, hp, hb⟩ := b.2
  obtain ⟨z, he, hs, r, hr, rfl⟩ := a.position hy hp
  obtain ⟨u, hu, hf⟩ := hb (a.soft hy _)
  refine ⟨z, he, hs, u, hu, r, hr, ?_⟩
  rw [he]; exact hf

lemma collar (h : a.Bad x) {K U} (hx : x ∈ K) (hK : IsCompact K) (hU : IsOpen U)
    (sub : K ⊆ U) (m : U ⊆ a.region) : ∃ y ∈ U \ K, a.bounce x y :=
  let ⟨_, hp⟩ := h
  Travel.collar a.paid a.quiet (a.e_reg le_rfl) hp hx hK hU sub m

lemma safe (h : ∀ x ∈ a.region, ¬a.Bad x) :
    Safe a.pitch.scale a.v (a.pitch.m + 200) a.region := by
  intro f hf rf
  by_contra hn
  obtain ⟨x, hx, p, hp, _⟩ := FrontAPI.detect a.paid.sound a.quiet hf (rf.le (by omega)) hn
  exact h x hx ⟨p, hp⟩

end

/-! ## Traveling across the lanes -/

open Branching.Stab.Laser.Ray SmoothBranching.Stab.Laser.Ray SmoothBranching.Lor.Ray

lemma room_field : room ⊆ a.f.field :=
  fun _ hx => hx.2.trans_lt (show (0.133:ℝ) < 0.134 by norm_num)

/-! ## Tagging dirt -/

abbrev Idx := Fin (Port.Control.Base.count a.e)

variable {i j : a.Idx} {k l : ℤ}

def vertex (i : a.Idx) (k) := (a.f.node i).event + a.f.step k

lemma node : x ∈ a.f.vertices ↔ ∃ i k, x = a.vertex i k :=
  exists_congr fun _ => exists_congr fun _ => sub_eq_iff_eq_add

def Tag (i : a.Idx) (k : ℤ) (x : X) : Prop :=
  x = a.vertex i k ∨ ∃ h, a.f.Echo i k h 0 x

lemma dirt : x ∈ a.dirty ↔ ∃ i k, a.Tag i k x := by
  constructor
  · rintro (h|h)
    · obtain ⟨i, k, hx⟩ := a.node.mp h
      exact ⟨i, k, Or.inl hx⟩
    · obtain ⟨i, k, s, hx⟩ := Fleet.label_spec h.1
      rw [h.2] at hx
      exact ⟨i, k, Or.inr ⟨s, hx⟩⟩
  · rintro ⟨i, k, hx|⟨_, hx⟩⟩
    · exact Or.inl (a.node.mpr ⟨i, k, hx⟩)
    · exact Or.inr ⟨hx.lanes, a.fleet.echo_label hx⟩

lemma vertex_diamond : a.vertex i k - a.f.step k ∈ a.f.diamond i a.f.maxT := by
  rw [vertex, add_sub_cancel_right]
  exact a.f.event_mem i a.fleet.maxT_pos

lemma vertex_tag (h : a.Tag i k (a.vertex j l)) : i = j ∧ k = l := by
  rcases h with h | ⟨_, h⟩
  · exact a.fleet.diamond_unique (x := a.vertex j l) (by rw [h]; exact a.vertex_diamond)
      a.vertex_diamond
  · have h' := h.add (-l)
    rw [a.f.step_neg, ← sub_eq_add_neg] at h'
    obtain ⟨hi, hk⟩ := a.fleet.own h' a.vertex_diamond
    exact ⟨hi, by omega⟩

lemma tag_unique (h : a.Tag i k x) (h' : a.Tag j l x) : i = j ∧ k = l := by
  rcases h' with rfl|⟨s, e⟩
  · exact a.vertex_tag h
  rcases h with rfl|⟨_, e'⟩
  · obtain ⟨hi, hk⟩ := a.vertex_tag (Or.inr ⟨s, e⟩)
    exact ⟨hi.symm, hk.symm⟩
  · obtain ⟨hi, hk, _⟩ := a.fleet.unique e' e; exact ⟨hi, hk⟩

lemma discrete (x : X) : ∀ᶠ y in 𝓝 x, y ∈ a.f.vertices → y = x := by
  by_cases hx : x ∈ a.f.vertices
  · obtain ⟨i, k, rfl⟩ := a.node.mp hx
    filter_upwards [((a.fleet.diamond_open i le_rfl).preimage
      (continuous_id'.sub continuous_const)).mem_nhds a.vertex_diamond] with y hy h
    obtain ⟨j, l, rfl⟩ := a.node.mp h
    obtain ⟨rfl, rfl⟩ := a.fleet.diamond_unique hy a.vertex_diamond
    rfl
  · exact Eventually.mono (a.fleet.vertices_closed.isOpen_compl.mem_nhds hx)
      (fun _ hn hy => (hn hy).elim)

lemma tag_closed (hx : x ∈ room) (h : ∃ᶠ y in 𝓝 x, a.Tag i k y) :
    a.Tag i k x := by
  rcases frequently_or_distrib.mp h with h|h
  · exact Or.inl (isClosed_iff_frequently.mp isClosed_singleton _ h)
  obtain ⟨s, he⟩ := frequently_exists.mp h
  have field : x - a.f.step k ∈ a.f.field := by
    rw [sub_eq_add_neg, ← a.f.step_neg, a.f.add_mem_field]
    exact a.room_field hx
  rcases a.fleet.on_limit (i := i) (s := s) field a.fleet.zero_label
    (mem_closure_iff_frequently.mpr ((tendsto_const_nhds.prodMk_nhds
      (tendsto_id.sub_const _)).frequently he)) with hon|hc
  · exact Or.inr ⟨s, hon⟩
  · exact Or.inl (sub_eq_iff_eq_add.mp (hc.trans (a.f.center_zero i)))

lemma lifting (hx : x ∈ a.region) :
    ∀ᶠ y in 𝓝 x, ∀ i k, a.Tag i k y → a.Tag i k x := by
  have hr := a.region_room hx
  obtain ⟨K, fin, few⟩ := a.world.safe.full.finite ⟨a.room_field hr, a.not_source hx⟩
  have h : ∀ᶠ y in 𝓝 x, ∀ i k, k ∈ K → a.Tag i k y → a.Tag i k x :=
    eventually_all.mpr fun _ => fin.eventually_all.mpr fun _ _ =>
      by_contra fun hh =>
        (by
          push Not at hh
          obtain ⟨_, _, hn⟩ := hh.exists
          exact hn (a.tag_closed hr (hh.mono fun _ => And.left)))
  filter_upwards [a.discrete x, few, h] with y disc few h i k tag
  rcases tag with he|⟨s, he⟩
  · exact Or.inl ((disc (a.node.mpr ⟨i, k, he⟩)).symm.trans he)
  · exact h i k (few he) (Or.inr ⟨s, he⟩)

lemma isOpen : IsOpen a.S := by
  refine isOpen_iff_mem_nhds.mpr fun x hx => ?_
  filter_upwards [a.stage.region_open.mem_nhds hx.1, a.lifting hx.1] with y hy lift
  refine ⟨hy, fun hd => ?_⟩
  obtain ⟨i, k, h⟩ := a.dirt.mp hd
  exact hx.2 (a.dirt.mpr ⟨i, k, lift i k h⟩)

lemma tag_upper (i : a.Idx) (k) : ∃ t, ∀ x, a.Tag i k x → x 0 ≤ t := by
  obtain ⟨T, bd⟩ := a.fleet.upper
  refine ⟨max (a.vertex i k 0) (T + a.f.step k 0), ?_⟩
  rintro x (rfl|⟨_, hx⟩)
  · exact le_max_left ..
  · exact le_max_of_le_right (sub_le_iff_le_add.mp (bd hx.toPass))

lemma per (x) : x + tx a.P 0 ∈ a.S ↔ x ∈ a.S := by
  refine and_congr (a.stage.region_plus x) (not_congr ?_)
  have add : ∀ x k, x ∈ a.dirty → x + a.f.step k ∈ a.dirty := by
    rintro y k (hy|hy)
    · exact Or.inl ((a.f.add_step_mem_vertices y k).mpr hy)
    exact Or.inr ⟨Fleet.add_mem_lanes hy.1 k, (a.f.label_add y k).trans hy.2⟩
  rw [show tx a.P 0 = a.f.step 1 by rw [Fleet.step, Int.cast_one, one_mul]; rfl]
  exact ⟨fun h => by simpa using add _ (-1) h, add x 1⟩

/-- Around a dirty point inside, choose the compact K for a collar test:
a whole relevant part of its tag, with an open collar allowing no others. -/
lemma pocket (nodes : a.f.vertices ⊆ a.region) (hx : x ∈ a.inside) (hd : x ∈ a.dirty) :
    ∃ K U, IsCompact K ∧ K ∈ 𝓝 x ∧ K ⊆ U ∧ IsOpen U ∧ U ⊆ a.region ∧
      ∀ y ∈ U \ K, y ∈ a.inside → x 0 - 1 ≤ y 0 → y ∈ a.S := by
  obtain ⟨i, k, tag⟩ := a.dirt.mp hd
  let U := {y | y ∈ a.region ∧ (y ∈ a.dirty → a.Tag i k y)}
  let A := {y | y ∈ a.inside ∧ x 0 - 1 ≤ y 0 ∧ a.Tag i k y}
  have op : IsOpen U := by
    refine isOpen_iff_mem_nhds.mpr fun y hy => ?_
    filter_upwards [a.stage.region_open.mem_nhds hy.1, a.lifting hy.1] with z hz lift
    refine ⟨hz, fun d => ?_⟩
    obtain ⟨_, _, t⟩ := a.dirt.mp d
    obtain ⟨rfl, rfl⟩ := a.tag_unique (hy.2 (a.dirt.mpr ⟨_, _, lift _ _ t⟩)) (lift _ _ t)
    exact t
  have cmp : IsCompact A := by
    obtain ⟨t, ht⟩ := a.tag_upper i k
    refine (a.inside_compact isCompact_Icc).of_isClosed_subset
      (isClosed_iff_frequently.mpr fun y h => ?_)
      (fun y hy => ⟨⟨hy.2.1, ht y hy.2.2⟩, hy.1⟩)
    have hi := isClosed_iff_frequently.mp a.inside_closed y (h.mono fun _ => And.left)
    exact ⟨hi, isClosed_iff_frequently.mp (isClosed_le continuous_const
      (continuous_apply 0)) y (h.mono fun _ h => h.2.1),
      a.tag_closed (interior_subset (a.inside_room hi)) (h.mono fun _ h => h.2.2)⟩
  have inc : A ⊆ U := by
    rintro y ⟨hi, -, t⟩
    refine ⟨?_, fun _ => t⟩
    rcases t with t|⟨_, t⟩
    · exact nodes (a.node.mpr ⟨i, k, t⟩)
    · exact a.cover hi fun he => a.world.safe.full.away t.lanes
        ((congrArg sp he).trans (by rw [a.src_eq, sp_tx]))
  obtain ⟨K, c, ne, sub⟩ := exists_compact_between cmp op inc
  exact ⟨K, U, c, mem_interior_iff_mem_nhds.mp (ne ⟨hx, by linarith, tag⟩), sub, op,
    fun _ h => h.1, fun y hy hi ht =>
    ⟨hy.1.1, fun d => hy.2 (interior_subset (ne ⟨hi, ht, hy.1.2 d⟩))⟩⟩

/-! ## Transversality -/

/-- A ray tangent to a carrier runs along that tagged stratum. First the
unshifted case. -/
lemma along {h} (e : a.f.On i h 0 (tx s z.1))
    (dir_eq : z.2 = dir (sp (a.f.k (tx s z.1))))
    (p : Through a.g a.f.field s z t) :
    let y := tx t (pRay a.g s z t).1
    y = (a.f.node i).event ∨ ∃ h, a.f.On i h 0 y := by
  let r := a.f.sky i 0
  have b : Through a.g a.f.field r.t r.phase s := e.through
  have eq : z = pRay a.g r.t r.phase s := by
    refine Prod.ext ?_ ?_
    · have q : tx s (pRay a.g r.t r.phase s).1 = tx s z.1 := e.eq
      simpa using congrArg sp q.symm
    · rw [dir_eq, a.fleet.k_fly e, Port.Sky.cov, sp_wav]
      rfl
  dsimp only
  rw [eq] at p ⊢
  have bt := b.p_iff.mp p
  rw [b.lives.p_comp bt.lives]
  change a.f.place i 0 t = _ ∨ ∃ h, a.f.On i h 0 (a.f.place i 0 t)
  by_cases ht : t = r.t
  · exact Or.inl (ht.symm ▸ ((a.f.place_vertex i 0).trans (a.f.center_zero i)))
  · obtain ⟨h', hh⟩ := exists_half (sub_ne_zero.mpr ht)
    exact Or.inr ⟨h', Fleet.Pass.on ⟨e.small, bt, hh⟩⟩

lemma on_echo {h} (e : a.f.Echo i k h 0 (tx s z.1))
    (dir_eq : z.2 = dir (sp (a.f.k (tx s z.1))))
    (p : Through a.g a.f.field s z t) :
    a.Tag i k (tx t (pRay a.g s z t).1) := by
  let d := k * a.P
  have per : Bichar.shift d a.g = a.g := metric_echo a.setting.periodic.metric k
  have shift u v : tx u v - a.f.step k = tx (u - d) v := by
    rw [Fleet.step, ← tx_sub, sub_zero]; rfl
  have q : Through a.g a.f.field (s - d) z (t - d) := by
    rw [← per, through_shift d (fun _ => (a.f.add_mem_field (k := k)).symm),
      sub_add_cancel, sub_add_cancel]
    exact p
  have eq : pRay a.g (s - d) z (t - d) = pRay a.g s z t := by
    simpa only [per, sub_add_cancel] using pRay_shift d a.g (s-d) z (t-d)
  rw [Fleet.Echo, shift] at e
  unfold Tag vertex Fleet.Echo
  rw [← eq, ← sub_eq_iff_eq_add, shift]
  exact a.along e (by
    rw [← a.f.k_add _ k, ← shift, sub_add_cancel]
    exact dir_eq) q

def road := a.region \ a.f.vertices

abbrev here := event a.g

abbrev Road := Through a.g a.road

lemma road_open : IsOpen a.road := a.stage.region_open.sdiff a.fleet.vertices_closed

lemma clean_road : a.S ⊆ a.road := fun _ hx => ⟨hx.1, fun h => hx.2 (Or.inl h)⟩

lemma crossing (hx : tx s z.1 ∈ a.S) (p : a.Road s z t)
    (hd : a.here s z t ∈ a.dirty) :
    cov a.g t (ray a.g s z t) ⬝ᵥ a.A (a.here s z t) *ᵥ a.f.k (a.here s z t) ≠ 0 ∧
      ∀ᶠ u in 𝓝[≠] t, a.here s z u ∈ a.S := by
  let y := a.here s z t
  let q := (ray a.g s z t).2
  let r := a.f.k y
  have hy := p.mem t right_mem_uIcc
  have sl : Sliced (a.g y) := p.lives.finish.1.sliced
  have qn : q ≠ 0 := p.lives.finish.2
  have hl : y ∈ a.f.lanes := ((show _ ∨ _ from hd).resolve_left hy.2).1
  have w : Wav (a.g y) r := a.fleet.wav hl
  have ne : dir q ≠ dir (sp r) := by
    intro eq
    obtain ⟨i, k, h|⟨_, e⟩⟩ := a.dirt.mp hd
    · exact hy.2 (a.node.mpr ⟨i, k, h⟩)
    · have tag := a.on_echo (z := pRay a.g s z t) e eq
        (p.p_rev.mono fun _ hz => a.room_field (a.region_room hz.1))
      rw [p.lives.p_back] at tag
      exact hx.2 (a.dirt.mpr ⟨i, k, tag⟩)
  constructor
  · change wav (a.g y) q ⬝ᵥ a.A y *ᵥ r ≠ 0
    rw [w.eq sl]
    exact (transverse_neg sl (a.conform_region hy.1) qn (w.sp_ne sl) ne).ne
  have d : HasDerivAt (a.here s z) (tang (a.g y) q) t := p.lives.base_deriv
  have f := a.world.safe.full.smooth
  have der : HasDerivAt (a.f.phase ∘ a.here s z) (r ⬝ᵥ tang (a.g y) q) t := by
    rw [dotProduct_comm, show _ ⬝ᵥ r = fderiv ℝ a.f.phase y _ from
      (fderiv_apply_eq_sum_pd ..).symm]
    exact (((f.phase hl (a.f.lanes_subset_field hl)).differentiableAt
      f.ne_zero).hasFDerivAt).comp_hasDerivAt _ d
  have pos : 0 < r ⬝ᵥ tang (a.g y) q := by
    rw [w.eq sl]; exact transverse_pos sl (w.sp_ne sl) qn ne.symm
  filter_upwards [d.continuousAt.continuousWithinAt.tendsto.eventually (a.road_open.mem_nhds hy),
    der.eventually_ne (c := 0) pos.ne'] with u hu hn
  refine ⟨hu.1, ?_⟩
  rintro (v|⟨_, l⟩)
  · exact hu.2 v
  · exact hn (congrArg Prod.fst l)

lemma isolated (hx : tx s z.1 ∈ a.S) (p : a.Road s z t) :
    ∀ᶠ u in 𝓝[≠] t, a.here s z u ∈ a.S := by
  by_cases h : a.here s z t ∈ a.dirty
  · exact (a.crossing hx p h).2
  · exact p.lives.base_deriv.continuousAt.continuousWithinAt.tendsto.eventually
      (a.isOpen.mem_nhds ⟨(p.mem t right_mem_uIcc).1, h⟩)

lemma line (hx : tx s z.1 ∈ a.S) (p : a.Road s z t) (hy : a.here s z t ∈ a.S)
    {U} (hu : Through a.g U s z t) :
    Travel.Line a.pitch.scale a.A a.dirty a.f.k a.pitch.m a.pitch.e a.g U s z t where
  through := hu
  same u h := a.conform_region (p.mem u h).1
  criterion u h := a.regular (p.mem u h).1 (p.mem u h).2 _
  start := hx.2
  finish := hy.2
  dense := fun _ h => mem_closure_iff_frequently.mpr
    (((a.isolated hx (p.sub h)).frequently.filter_mono nhdsWithin_le_nhds).mono fun _ h => h.2)
  transverse _ h d := (a.crossing hx (p.sub h) d).1

/-! ## Sparks on roads -/

section
variable [Frame.InstantAPI] [Port.HJ.AlongAPI] [FrontAPI]

lemma moves (sp : a.spark s z) (p : a.Road s z t) (hy : a.here s z t ∈ a.S) :
    a.spark t (pRay a.g s z t) :=
  ⟨p.lives.rad_pRay, hy, (a.line sp.2.1 p hy (p.mono sdiff_subset)).price_flag
    le_rfl a.paid.sound a.paid.solves sp.2.2⟩

lemma lit_moves {u} (hx : tx s z.1 ∈ a.S) (p : a.Road s z t) (hy : a.here s z t ∈ a.S)
    (pulse : Pulse a.pitch x u) (lit : a.lit u s z)
    (miss : ∀ v ∈ uIcc s t, a.here s z v ≠ x) : a.lit u t (pRay a.g s z t) := by
  have q : Through a.g (a.region \ {x}) s z t :=
    ⟨p.lives, fun v hv => ⟨(p.mem v hv).1, miss v hv⟩⟩
  exact (a.line hx p hy q).field_flag (pulse.reg.mono sdiff_subset)
    ((a.e_reg (by change 2 ≤ _ + 1050 + 1; omega)).mono sdiff_subset) lit (Or.inl pulse.free)

lemma spark_in (sp : a.spark s z) : tx s z.1 ∈ a.inside :=
  a.inside_bad sp.2.1.1 (a.bad_flag sp.2.2)

lemma next (p : a.Road s z t) : ∀ᶠ u in 𝓝 t, a.Road s z u :=
  (tendsto_const_nhds.prodMk_nhds (tendsto_const_nhds.prodMk_nhds tendsto_id)).eventually
    (p.eventually a.road_open)

lemma stays (sp : a.spark s z) (p : a.Road s z t) : a.here s z t ∈ a.inside := by
  apply isClosed_iff_frequently.mp a.inside_closed
  refine (p.lives.base_deriv.continuousAt.continuousWithinAt.tendsto
    (s := {t}ᶜ)).frequently ?_
  apply Eventually.frequently
  filter_upwards [(a.next p).filter_mono nhdsWithin_le_nhds,
    a.isolated sp.2.1 p] with u q hy
  exact a.spark_in (z := pRay a.g s z u) (a.moves sp q hy)

lemma bad_closure (sp : a.spark s z) (p : a.Road s z t) :
    a.here s z t ∈ closure {y | a.Bad y} := by
  apply mem_closure_iff_frequently.mpr
  refine (p.lives.base_deriv.continuousAt.continuousWithinAt.tendsto
    (s := {t}ᶜ)).frequently ?_
  apply Eventually.frequently
  filter_upwards [(a.next p).filter_mono nhdsWithin_le_nhds, a.isolated sp.2.1 p] with u q hy
  exact a.bad_flag (z := pRay a.g s z u) (a.moves sp q hy).2.2

/-- Propagation until reaching a node. A node blocking propagation must
itself be in the closure of the points with price fronts. -/
lemma spread (sp : a.spark s z) (le : s ≤ t) (p : Lives a.g s z t)
    (clear : ∀ u ∈ Icc s t, a.here s z u ∈ closure {y | a.Bad y} →
      a.here s z u ∉ a.f.vertices) :
    a.Road s z t := by
  by_contra miss
  have op : IsOpen {u | a.Road s z u} := isOpen_iff_mem_nhds.mpr fun _ => a.next
  obtain ⟨u, ⟨hu, stop⟩, least⟩ := (isCompact_Icc.inter_right op.isClosed_compl).exists_isLeast
    ⟨t, ⟨le, le_rfl⟩, miss⟩
  have us : s < u := hu.1.lt_of_ne (by
    rintro rfl
    refine stop ⟨p.sub left_mem_uIcc, ?_⟩
    simpa using a.clean_road sp.2.1)
  have short v (hv : v ∈ Ico s u) : a.Road s z v := by
    by_contra m
    exact hv.2.not_ge (least ⟨⟨hv.1, hv.2.le.trans hu.2⟩, m⟩)
  have prev : ∀ᶠ v in 𝓝[<] u, a.Road s z v :=
    Eventually.mono (Ico_mem_nhdsLT us) short
  have l := p.sub (by rwa [uIcc_of_le le] : u ∈ uIcc s t)
  have cont : ContinuousWithinAt (a.here s z) (Iio u) u :=
    l.base_deriv.continuousAt.continuousWithinAt
  have hi := a.inside_closed.mem_of_tendsto cont (prev.mono fun _ => a.stays sp)
  have hc := clear u hu (isClosed_closure.mem_of_tendsto cont
    (prev.mono fun _ => a.bad_closure sp))
  refine stop ⟨l, fun v hv => ?_⟩
  rw [uIcc_of_le us.le] at hv
  rcases hv.2.lt_or_eq with lt|rfl'
  · exact (short v ⟨hv.1, lt⟩).mem v right_mem_uIcc
  subst v
  refine ⟨a.cover hi fun hit => ?_, hc⟩
  obtain ⟨_, hr, front⟩ := sp.2.2
  refine a.exit_red us l sp.2.1.1 hit hr (prev.mono fun v q off => ?_)
  have hv' := q.mem v right_mem_uIcc
  have hy : a.here s z v ∈ a.S :=
    ⟨hv'.1, fun d => d.elim hv'.2 (fun h => off h.1)⟩
  exact ⟨hv'.1, (a.line sp.2.1 q hy (q.mono sdiff_subset)).price hr le_rfl
    a.paid.sound a.paid.solves front⟩

/-! ## No fronts near nodes -/

/-- Escape avoiding vertices with one allowed exception. -/
def Doom (w : X) (s : ℝ) (z : Phase) : Prop :=
  ∃ t > s, Through a.g (a.f.verticesᶜ ∪ {w}) s z t ∧ a.here s z t ∉ a.inside

structure Clearance : Prop where
  inside : a.f.vertices ⊆ a.inside
  region : a.f.vertices ⊆ a.region
  doom : ∀ {s z}, tx s z.1 ∈ a.f.vertices → rad z.2 = 1 → a.Doom (tx s z.1) s z

lemma move_event (p : Lives a.g s z t) {u} (q : Lives a.g s z u) :
    a.here t (pRay a.g s z t) u = a.here s z u :=
  let h := congrArg (fun e : Phase => tx u e.1) (p.p_comp q)
  h

variable [PathTheory] [Geometry.Sheet.BasinAPI]

lemma late (h : a.pitch.caus x y) : x 0 ≤ y 0 :=
  Causal.temporal_le h (temporalOn_ofSlice fun _ hz => (a.reg _ hz).sliced)

lemma past_in (p : Lives a.g t z s) (le : s ≤ t) (sp : a.spark t z) :
    a.here t z s ∈ a.inside ∩ a.region := by
  have caus : (ofSlice a.g).Causal univ (a.here t z s) (a.here t z t) := by
    have l u (h : u ∈ Icc s t) := p.sub (uIcc_of_ge le ▸ h)
    refine .of_deriv le (fun _ h => (l _ h).base_deriv.differentiableAt)
      (mapsTo_univ _ _) (fun u h => ?_)
    exact (l u h).base_deriv.deriv.symm ▸ tang_causal (l _ h).finish.1.sliced (l _ h).finish.2
  rw [show a.here t z t = tx t z.1 by simp [here, event]] at caus
  exact ⟨(a.valid.gap_causal a.setting.facing caus).2 (a.spark_in sp),
    a.stage.built.past_D (by norm_num) (by norm_num) caus sp.2.1.1⟩

/-- If the ray to a spark has such an escape from its starting point,
then even at the spark we are before the excepted point's time. -/
lemma inevitable {w} (p : Lives a.g t z s) (le : s ≤ t) (sp : a.spark t z)
    (d : a.Doom w s (pRay a.g t z s)) : t < w 0 := by
  obtain ⟨u, _, q, end_⟩ := d
  have l : Lives a.g t z u := p.p_iff.mp q.lives
  rw [a.move_event p l] at end_
  have lt : t < u := not_le.mp (fun h => end_ (a.past_in l h sp).1)
  by_contra! ge
  refine end_ (a.stays sp (a.spread sp lt.le l ?_))
  intro v hv _ vert
  have m := l.sub (uIcc_of_le lt.le ▸ hv)
  have h : a.here t z v ∈ a.f.verticesᶜ ∪ {w} := by
    rw [← a.move_event p m]
    exact q.mem v (by rw [uIcc_of_le (le.trans lt.le)]; exact ⟨le.trans hv.1, hv.2⟩)
  obtain rfl : w = a.here t z v := (show a.here t z v = w from
    (show _ ∨ _ from h).resolve_left (fun n => n vert)).symm
  obtain rfl := hv.1.antisymm ge
  simp only [here, event, ray_self] at vert
  exact (a.clean_road sp.2.1).2 vert

variable (c : a.Clearance)
include c

lemma backwards (sp : a.spark t z) (le : s ≤ t) : a.Road t z s := by
  have seg u (hu : u ∈ uIcc t s) : u ≤ t := ((uIcc_of_ge le).subset hu).2
  have r := a.complete (a.spark_in sp) (Model.nz sp.1)
    (fun u hu p => (a.past_in p.lives (seg u hu) sp).1)
  refine ⟨r.lives, fun u hu => ?_⟩
  have l := r.lives.sub hu
  refine ⟨(a.past_in l (seg u hu) sp).2, fun vert =>
    (a.inevitable l (seg u hu) sp (c.doom vert l.rad_pRay)).not_ge (seg u hu)⟩

/-- Backward visibility: a collar bounce onto a clean point actually
provides a spark whose ray comes from x. -/
lemma reflects (b : a.bounce x y) (hy : y ∈ a.S) :
    ∃ z, tx (y 0) z.1 = y ∧ a.spark (y 0) z ∧ a.here (y 0) z (x 0) = x := by
  obtain ⟨z, ez, sp, u, pulse, lit⟩ := a.match_bounce b hy
  refine ⟨z, ez, sp, ?_⟩
  by_contra h
  have le := a.late b.1
  obtain ⟨v, hv, sv⟩ := (Eventually.and (self_mem_nhdsWithin (s := Iio (x 0)))
    ((a.isolated sp.2.1 (a.backwards c sp le)).filter_mono (nhdsLT_le_nhdsNE _))).exists
  have lt : v < x 0 := hv
  obtain ⟨_, _, f⟩ := a.lit_moves sp.2.1 (a.backwards c sp (lt.le.trans le)) sv pulse lit
    (by intro _ _ e; apply h; rw [← e]; rfl)
  exact lt.not_ge (a.late (pulse.support _ sv.1 f.shades))

/-- From near a node all directions have an escape with that one
exception, with times up to the node's time spent near the node. -/
lemma uniform {w} (hw : w ∈ a.f.vertices) {K} (hK : K ∈ 𝓝 w) :
    ∀ᶠ x in 𝓝 w, ∀ s z, tx s z.1 = x → rad z.2 = 1 →
      a.Doom w s z ∧ Through a.g (interior K) s z (w 0) := by
  let U : Set (X × V 3) :=
    {q | a.Doom w (q.1 0) (sp q.1, q.2) ∧
      Through a.g (interior K) (q.1 0) (sp q.1, q.2) (w 0)}
  have op : IsOpen (a.f.verticesᶜ ∪ {w}) := by
    rw [isOpen_iff_mem_nhds]
    rintro x (h|rfl)
    · exact mem_of_superset (a.fleet.vertices_closed.isOpen_compl.mem_nhds h) subset_union_left
    · exact Eventually.mono (a.discrete _) (fun _ h => or_iff_not_imp_left.mpr
        (fun n => h (not_not.mp n)))
  have sub : {w} ×ˢ {q | rad q = 1} ⊆ interior U := by
    rintro ⟨x, q⟩ ⟨rfl, hq⟩
    apply mem_interior_iff_mem_nhds.mpr
    have d : a.Doom x (x 0) (sp x, q) := by
      simpa using c.doom (s := x 0) (z := (sp x, q)) (by simpa using hw) hq
    obtain ⟨t, lt, p, end_⟩ := d
    have p₀ : Through a.g (interior K) (x 0) (sp x, q) (x 0) :=
      ⟨p.lives.sub left_mem_uIcc, by simpa using mem_interior_iff_mem_nhds.mpr hK⟩
    have time : ContinuousAt (fun y : X × V 3 => y.1 0) (x, q) :=
      ((continuous_apply 0).comp continuous_fst).continuousAt
    have arg (u : ℝ) : ContinuousAt (fun y : X × V 3 => (y.1 0, (sp y.1, y.2), u)) (x, q) :=
      time.prodMk ((((continuous_sp.comp continuous_fst).prodMk
        continuous_snd).continuousAt).prodMk continuousAt_const)
    have reach : ContinuousAt (fun y : X × V 3 =>
        a.here (y.1 0) (sp y.1, y.2) t) (x, q) :=
      continuousAt_const.tx ((p.lives.cd1.continuousAt.comp_of_eq (arg t) rfl).fst)
    filter_upwards [time.eventually (gt_mem_nhds lt), (arg t).eventually (p.eventually op),
      reach.eventually (a.inside_closed.isOpen_compl.mem_nhds end_),
      (arg _).eventually (p₀.eventually isOpen_interior)]
      with y lt p e m using ⟨⟨t, lt, p, e⟩, m⟩
  obtain ⟨_, _, o, -, l, r, b⟩ := generalized_tube_lemma isCompact_singleton
    (isCompact_rad_eq 1) isOpen_interior sub
  filter_upwards [o.mem_nhds (l rfl)] with x hx s z he hu
  have m := interior_subset (b (a := (x, z.2)) ⟨hx, r hu⟩)
  simpa [U, ← he] using m

/-- Front near node → try escaping to a collar. Only a clean bounce
is possible; then the arrival proved by reflects is too close to the node. -/
lemma no_node {w} (hw : w ∈ a.f.vertices) : w ∉ closure {y | a.Bad y} := by
  obtain ⟨K, U, cmp, wk, sub, op, inc, clear⟩ :=
    a.pocket c.region (c.inside hw) (Or.inl hw)
  rw [mem_closure_iff_frequently, not_frequently]
  have soon : ∀ᶠ x in 𝓝 w, w 0 - 1 ≤ x 0 :=
    (continuous_apply 0).continuousAt.eventually (le_mem_nhds (by linarith))
  filter_upwards [wk, soon, a.uniform c hw wk] with x hx late_ test (bad : a.Bad x)
  obtain ⟨y, hy, b⟩ := a.collar bad hx cmp op sub inc
  have le := a.late b.1
  obtain ⟨z, eq, sp, hit⟩ := a.reflects c b
    (clear y hy (a.inside_bad (inc hy.1) (a.bounce_bad b)) (late_.trans le))
  have l := (a.backwards c sp le).lives
  obtain ⟨d, k⟩ := test _ (pRay a.g (y 0) z (x 0)) hit l.rad_pRay
  have soon := a.inevitable l le sp d
  apply hy.2
  have near : a.here (x 0) (pRay a.g (y 0) z (x 0)) (y 0) ∈ K :=
    interior_subset (k.mem _ (by rw [uIcc_of_le (le.trans soon.le)]; exact ⟨le, soon.le⟩))
  rwa [a.move_event l (l.sub left_mem_uIcc), here, event, ray_self, eq] at near

lemma unending (sp : a.spark s z) (t) : a.Road s z t := by
  rcases le_total t s with le | le
  · exact a.backwards c sp le
  have step u (hu : s ≤ u) (p : Through a.g room s z u) :=
    a.spread sp hu p.lives (fun _ _ h vert => a.no_node c vert h)
  exact step t le (a.complete (a.spark_in sp) (Model.nz sp.1)
    (fun _ hu p => a.stays sp (step _ ((uIcc_of_le le).subset hu).1 p)))

lemma no_bad (cold : ∀ r q, ¬a.spark r q) : ∀ x ∈ a.region, ¬a.Bad x := by
  have no y (hy : y ∈ a.S) (bad : a.Bad y) : False :=
    let ⟨_, h⟩ := a.spark_bad hy bad
    cold _ _ h
  intro x hx bad
  by_cases d : x ∈ a.dirty
  · obtain ⟨K, U, cmp, xk, sub, op, inc, clean⟩ :=
      a.pocket c.region (a.inside_bad hx bad) d
    obtain ⟨y, hy, b⟩ := a.collar bad (mem_of_mem_nhds xk) cmp op sub inc
    have bad := a.bounce_bad b
    exact no y (clean _ hy (a.inside_bad (inc hy.1) bad)
      (le_trans (by linarith) (a.late b.1))) bad
  exact no x ⟨hx, d⟩ bad

/-! ## Coming to dusk -/

lemma misses_red : a.shell.red 0 ∉ arrivals a.g a.P a.spark := by
  have wrap (n : ℕ) (v) : tx (n*a.P) v ∈ a.region → tx 0 v ∈ a.region := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ, add_mul, one_mul]
      refine fun hx => ih ((a.stage.region_plus _).mp ?_)
      rw [← tx_add, add_zero]; exact hx
  rintro ⟨i, s, z, -, sp, eq⟩
  apply a.stage.src_out 0
  change a.src 0 ∈ _
  rw [a.src_eq, ← eq]
  exact wrap i _ (a.unending c sp _).finish.1

variable [Micro.SignRegionAPI] [He.RenewalAPI] [TurnAPI] [CoolingAPI] [EnclosureAPI]
    [Micro.TorAPI] [Micro.BasicTorAPI] [Micro.PhaseAPI] [Ground.RegAPI]
    [Cross.Crossing] [Port.HJ.FlatAPI] [Micro.MaskAPI] [Micro.QuantAPI] [He.ExtraAPI]
    [Optics.Sentinel]

theorem settle : Dual.Safe a.pitch.scale a.v (a.pitch.m + 200) a.region := by
  obtain ⟨o⟩ := a.oasis a.isOpen a.per
  refine a.safe (a.no_bad c (fun _ _ => o.dusk_dark a.paid a.dag a.poles ?_
    (fun _ _ sp _ _ => a.moves sp (a.unending c sp _)) (a.misses_red c) a.centers))
  intro _ _ sp t _
  apply (a.unending c sp t).mono
  intro x hx
  have hr := a.region_room hx.1
  exact ⟨hr.1, hr.2.trans (by norm_num [Geometry.Sector.R])⟩

end

/-! ## Justification for clearance: the nodes are safe -/

variable [Geometry.Sheet.ArenaAPI] [Geometry.Sheet.BasinAPI]
    [Cal.SiteIntro] [PoolPairsAPI] [PoolAPI]

local notation "R" => Geometry.Sector.R

abbrev fake := a.shell.fi
abbrev spot := a.e.safety.patch

lemma pair (hx : x ∈ a.f.vertices) (hy : y ∈ a.f.vertices) (lt : x 0 < y 0) :
    a.h.Pair a.fake R 1 x y := by
  obtain ⟨i, k, rfl⟩ := a.node.mp hx
  obtain ⟨j, l, rfl⟩ := a.node.mp hy
  have he := a.active.valid
  exact (PoolPairsAPI.pairs he).pair (Layout.Basic.nodes he) (.inl i) (.inl j) k l lt

lemma interior_node (hx : x ∈ a.f.vertices) : a.h.gap x < 0 :=
  (a.pair hx ((a.f.add_step_mem_vertices x 1).mpr hx)
    (by simpa [a.f.step_time] using a.fleet.P_pos)).first.vertex.gap

lemma stable : a.e.safety.Valid a.e.farm a.shell :=
  a.good.posture.safety

lemma in_spot (hx : x ∈ a.f.vertices) : x ∈ a.spot := by
  obtain ⟨i, k, rfl⟩ := a.node.mp hx
  have per : Function.Periodic (· ∈ a.spot) (tx a.P 0) :=
    a.period.symm ▸ a.stable.periodic_patch
  have e : a.f.step k = k • tx a.P 0 := by
    rw [← Int.cast_smul_eq_zsmul ℝ, ← tx_smul, smul_zero]; rfl
  rw [vertex, e]; apply (per.zsmul k _).mpr
  exact ((PoolAPI.good a.active.valid).tuple (Layout.Basic.nodes a.active.valid)).patch (.inl i)

lemma fake_segment (hs : tx s z.1 ∈ a.f.vertices)
    (p : Through a.fake (Geometry.shell 0 R) s z t) (unit : rad z.2 = 1) (le : s ≤ t) :
    let r := event a.fake s z t
    r ∈ a.f.verticesᶜ ∪ {tx s z.1} ∧ a.g =ᶠ[𝓝 r] a.fake := by
  have inc : Geometry.Incidence a.fake R 1 (tx s z.1) z.2 (event a.fake s z t) := by
    unfold event
    refine ⟨unit, by simpa, by simpa, by simp⟩
  constructor
  · rcases le.lt_or_eq with lt | rfl
    · refine Or.inl (fun hx => ?_)
      have arena := a.header.arena_f
      have f := a.pair hs hx lt
      have chron := (f.chron.resolve_right (by rintro ⟨h, -⟩; norm_num at h)).2
      have earlier := (arena.emit_future f.first (tx s z.1 0) p.finish).mp
        (by rw [tx_sp]; exact chron)
      exact earlier.ne' (arena.emit_eq (Or.inl rfl) f.first inc)
    · right; simp [event]
  · exact (Cal.Shell.notMem_dirty (p.finish.2.trans (by norm_num [Geometry.Sector.R]))).mp
      (a.stable.clean _ (a.in_spot hs) _ (by simp) _ _ inc)

lemma doomed (hs : tx s z.1 ∈ a.f.vertices) (unit : rad z.2 = 1) :
    a.Doom (tx s z.1) s z := by
  have arena := a.header.arena_f
  have hx := a.interior_node hs
  have sm : rad z.1 < R := by simpa using arena.inside_radius hx.le
  have off : a.h.defect s (normed z) ≠ 0 := by
    rw [normed_eq unit, Ne, a.valid.defect_eq_zero]
    intro eq
    exact hx.ne (by rw [eq]; exact a.valid.gap_pt _ _)
  obtain ⟨t, le, p, edge, -⟩ := arena.escape sm.le (Model.nz unit) off
  have lt : s < t := le.lt_of_ne (by rintro rfl; rw [ray_self] at edge; exact sm.ne edge)
  have q : Through a.fake
      ((a.f.verticesᶜ ∪ {tx s z.1}) ∩ {x | a.g =ᶠ[𝓝 x] a.fake}) s z t :=
    ⟨p.lives, fun _ hu => a.fake_segment hs (p.sub hu) unit ((uIcc_of_le le).subset hu).1⟩
  obtain ⟨q', eq⟩ := q.congr fun _ h => h.2
  refine ⟨t, lt, q'.mono inter_subset_left, fun hi => ?_⟩
  have sm' := arena.inside_radius hi
  rw [here, event, eq, sp_tx] at sm'
  exact sm'.ne edge

lemma clearance : a.Clearance where
  inside := fun _ hx => (a.interior_node hx).le
  region := fun _ hx => a.cover (a.interior_node hx).le (fun e =>
    (a.interior_node hx).ne ((congrArg a.h.gap e).trans (a.src_gap _)))
  doom := a.doomed

section
variable [Booking] [Roster] [Dual.StageAPI]
variable [PathTheory] [Frame.InstantAPI] [Port.HJ.AlongAPI] [FrontAPI]
variable [Micro.SignStaticAPI] [He.RenewalAPI] [TurnAPI] [CoolingAPI] [EnclosureAPI]
    [Micro.TorAPI] [Micro.BasicTorAPI] [Micro.PhaseAPI] [Ground.RegAPI]
    [Cross.Crossing] [Port.HJ.FlatAPI] [Micro.MaskAPI] [Micro.QuantAPI] [He.ExtraAPI]
    [Optics.Sentinel]
variable [Fill.Aux] [Fill.API]

theorem travel : TravelAPI where
  safe booked := by
    obtain ⟨p, twist, pin, act, rfl⟩ := book_iff.mp booked
    intro v paid
    let w : Attempt :=
      ⟨_, p, twist, pin, act, Dual.StageAPI.stage booked, (Fill.grown act.valid).refines, v, paid⟩
    exact w.settle w.clearance

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] Stabilization.Branching.Stab.Laser.Dual.Travel.Attempt.travel
end

end Attempt

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Dual.Travel
