module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.PhysicalLayer.CalculusInLayerCoordinates
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.PhysicalLayer.Statement
public import OAI.Analysis.PotentialTheory.BiotSavart.NearlyInternal.ColInterior
import OAI.Analysis.AsymptoticField.Stress.Direction
import OAI.Analysis.AsymptoticField.Stress.Bounds

/-!
# Verification in physical space

We construct a single regular candidate layer in physical space.
Crucially, jet matching needs no high-order elliptic estimates;
it is a local consequence of being divergence-free and
irrotational. Apply this after subtracting off the incident field.

The momentum-equation derivation is local and only uses the pressure
gradient; there is no need to construct a single-valued pressure after
return to physical space. In vacuum we prescribe zero vorticity (we
don't need the incident field to stay harmonic far away).
-/

open OAI.Analysis.AsymptoticField.SmoothRepresentative
open OAI.Analysis.AsymptoticField.SpatialIntegral OAI.Analysis.AsymptoticField.Stress
open OAI.Analysis.PotentialTheory.BiotSavart
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer.PhysicalLayer

open Set Filter
open Analysis.AsymptoticField
open scoped Topology Matrix

variable [Scale]

open Verify
open scoped FastCol Matrix.Norms.Elementwise

variable {T : Trial} {s : Spot}
variable {E : Type} {E₀ : ℕ → Type} [Model E E₀] [NormedAddCommGroup E] [NormedSpace 𝓡 E]
variable {f : Spot → E}

/-! ## Joining to the vacuum -/

/-- All inputs to layer construction after matching values at the seam. -/
structure Built (T : Trial) : Prop extends Ready T where
  baseRep : OpenRep T.base
  bound : ∃ A, ∀ p ∈ T.base, ∃ D, SceneTag A D T p

/-! ### Gluing across film and vacuum -/

namespace Slab
variable (M : Slab)

open Classical in
def join (f g : Spot → E) :=
  M.wet.piecewise f g

open Classical in
theorem cover (hs : s ∈ M.world) :
    (∃ z ∈ M.inside, M.place z = s) ∨ s ∈ M.vacuum :=
  if e : s ∈ M.place '' M.inside then Or.inl e else Or.inr ⟨hs, e⟩

end Slab

variable {M : Slab}

theorem wetted (hs : s ∈ M.film) : M.place s ∈ M.wet :=
  ⟨_, hs, rfl⟩

def Joined (M : Slab) (u f g : Spot → E) :=
  Stitches M.world M.wet M.vacuum u f g

theorem joined [ModelVectorSpace E E₀] (h : Atlas M) (ho : OpenRep M.base)
    {g : Spot → E} (hf : RegPast f M.wet) (hg : RegPast g M.vacuum)
    (he : JetAgree (M.place '' M.faces) f g) :
    Joined M (M.join f g) f g := by
  refine (h.split ho).stitch hf hg ?_
  rintro vs _ ⟨⟨z, hz, rfl⟩, hw⟩
  exact he vs ⟨z, (h.seam_iff hz).mp hw, rfl⟩

theorem joinedZero [ModelVectorSpace E E₀] (h : Atlas M) (ho : OpenRep M.base)
    (hf : RegularOn f M.full) (hp : M.Periodic f)
    (he : ∀ z ∈ M.faces, f =ᶠ[𝓝 z] fun _ => 0) :
    Joined M (M.join (M.chartRead f) (fun _ => 0)) (M.chartRead f) (fun _ => 0) := by
  refine joined h ho (h.past_left ho hf hp)
    ⟨_, isOpen_univ, subset_univ _, RegularOn.const _⟩ ?_
  rintro vs _ ⟨z, hz, rfl⟩
  refine cds_congr_nhds ?_ vs
  rw [← h.map_place (h.facesFull hz), EventuallyEq, eventually_map]
  filter_upwards [he z hz, h.fullOpen.mem_nhds (h.facesFull hz)] with y hy hi
  exact (h.chartRead_eq hf hp hi).trans hy

theorem operator_agree {F G : Spot → AsymptoticVector3} (hf : RegularAt F s) (hg : RegularAt G s)
    (he : ∀ d, dirDerivWithin univ d F s = dirDerivWithin univ d G s) :
    divX F s = divX G s ∧ curlX F s = curlX G s := by
  have : Verify.jac F s = Verify.jac G s :=
    Matrix.ext_of_mulVec_single (fun _ => by rw [jac_mul hf, jac_mul hg, he])
  change (Verify.jac F s).trace = (Verify.jac G s).trace ∧
    axial (Verify.jac F s) = axial (Verify.jac G s)
  rw [this]
  exact ⟨rfl, rfl⟩

/-! ### Candidate fields -/

namespace Trial

variable (T)

/-- Total velocity, read from the wet chart. -/
def fluid := T.chartRead T.V

def bWet (s) := T.fluid s - T.H s
def b := T.join T.bWet T.bVac
def velocity (s) := T.H s + T.b s

def strandCut (s) := height T.cut s • T.strand s

def weight := T.join (T.chartRead (height T.a)) (fun _ => 0)
def ringField := T.join (T.chartRead T.strandCut) (fun _ => 0)

def layer : Vortex :=
  fun p x => (curlX T.b (p, x), T.ringField (p, x), T.weight (p, x))

end Trial

/-! ### Stitching the velocity, weight and ring fields -/

namespace Built
variable (h : Built T)
include h

theorem fluidAt (hs : s ∈ T.full) : RegularAt T.fluid (T.place s) :=
  h.read_regularAt h.VReg h.periodic_V hs

theorem fluid_eq (hs : s ∈ T.full) : T.fluid (T.place s) = T.V s :=
  h.chartRead_eq h.VReg h.periodic_V hs

theorem driven (hs : s ∈ T.full) : T.V =ᶠ[𝓝 s] T.fluid ∘ T.place := by
  filter_upwards [h.fullOpen.mem_nhds hs] with z hz
  exact (h.fluid_eq hz).symm

theorem div_fluid (hs : s ∈ T.film) : divX T.fluid (T.place s) = 0 := by
  have hi := h.filmFull hs
  have hd : T.D T.J s = T.J s * (divX T.fluid (T.place s) - divX T.v s) :=
    det_transport (d := (1, 0)) (h.reg hi) (h.vAt hi)
      (u := T.fluid) (h.fluidAt hi) (h.driven hi)
  have := (h.equations _ hs).continuity
  rwa [hd, mul_sub, mul_comm (divX T.v s), sub_add_cancel, mul_eq_zero,
    or_iff_right (h.nonsingular _ hi)] at this

theorem dir_V (hs : s ∈ T.full) (v) :
    dirDerivWithin univ (0, v) T.V s =
      dirDerivWithin univ (0, dirDerivWithin univ (0, v) T.Y s) T.fluid (T.place s) :=
  (dirDerivWithin_congr_near (h.driven hs) _).trans
    (dir_comp (h.reg hs) (f := T.fluid) (h.fluidAt hs) _)

theorem closed_fluid (hs : s ∈ T.full) :
    T.ClosedAt s ↔ curlX T.fluid (T.place s) = 0 := by
  rw [curl_zero_iff (h.fluidAt hs)]
  rw [(jac_onto (h.reg hs) (h.nonsingular _ hs)).forall₂, closed_iff]
  simp only [← h.dir_V hs]

theorem bWetPast : RegPast T.bWet T.wet := by
  obtain ⟨U, ho, hi, hr⟩ := h.past_left h.baseRep h.VReg h.periodic_V
  exact ⟨U ∩ T.world, ho.inter h.worldOpen, subset_inter hi Slab.wet_subset,
    (hr.mono inter_subset_left).sub (h.incidentReg.mono inter_subset_right)⟩

theorem bWetAt (hs : s ∈ T.film) : RegularAt T.bWet (T.place s) :=
  h.bWetPast.atPt (wetted hs)

theorem div_wet (hs : s ∈ T.film) : divX T.bWet (T.place s) = 0 := by
  unfold Trial.bWet
  rw [div_sub (h.fluidAt (h.filmFull hs)) (h.HAt (Slab.wet_subset (wetted hs))),
    (h.incident _ hs).1, h.div_fluid hs, sub_zero]

theorem curl_wet (hs : s ∈ T.film) :
    curlX T.bWet (T.place s) = curlX T.fluid (T.place s) := by
  unfold Trial.bWet
  rw [curl_sub (h.fluidAt (h.filmFull hs)) (h.HAt (Slab.wet_subset (wetted hs))),
    (h.incident _ hs).2, sub_zero]

theorem wet_edge : VacuumEdge (T.place '' T.faces) T.bWet := by
  rintro _ ⟨s, hs, rfl⟩
  refine ⟨h.bWetAt (h.facesFilm hs), ?_⟩
  rw [← h.map_place (h.facesFull hs), frequently_map]
  refine (h.clear _ hs).mono fun z hz => ?_
  rw [← h.map_place (h.insideFull hz.1), eventually_map]
  filter_upwards [hz.2, h.insideOpen.mem_nhds hz.1] with y hc hi
  have hf := Slab.interiorFilm hi
  exact ⟨h.div_wet hf, (h.curl_wet hf).trans ((h.closed_fluid (h.insideFull hi)).mp hc)⟩

theorem vacuum_edge : VacuumEdge (T.place '' T.faces) T.bVac := by
  rintro _ ⟨s, hs, rfl⟩
  refine ⟨h.bVacAt (h.vac_face hs), (h.vac_frequently hs).mono fun z hz => ?_⟩
  filter_upwards [hz] with y hy
  exact h.vacuum _ hy

theorem bJoined : Joined T.toSlab T.b T.bWet T.bVac := by
  refine joined h.toAtlas h.baseRep h.bWetPast h.vacuumReg
    (h.crossed.velocity h.wet_edge h.vacuum_edge ?_)
  rintro _ ⟨s, hs, rfl⟩
  rw [Trial.bWet, h.fluid_eq (h.facesFull hs), h.agrees _ hs, Trial.Vvac, add_sub_cancel_right]

theorem aJoined :
    Joined T.toSlab T.weight (T.chartRead (height T.a)) (fun _ => 0) :=
  joinedZero h.toAtlas h.baseRep h.aFull (periodic_height _ _)
    (fun _ hs => (h.edge_zero hs).mono fun _ hz => hz.2.1)

theorem strandCutReg : RegularOn T.strandCut T.full := h.cutFull.smul h.strandReg

theorem strandCut_periodic : T.Periodic T.strandCut where
  meridian _ hs := congrArg₂ (· • ·) ((periodic_height _ _).meridian _ hs)
    (h.periodic_strand.meridian _ hs)
  angle _ hs := congrArg₂ (· • ·) ((periodic_height _ _).angle _ hs)
    (h.periodic_strand.angle _ hs)

theorem wJoined :
    Joined T.toSlab T.ringField (T.chartRead T.strandCut) (fun _ => 0) := by
  refine joinedZero h.toAtlas h.baseRep h.strandCutReg h.strandCut_periodic (fun s hs => ?_)
  filter_upwards [h.edge_zero hs] with z hz
  rw [Trial.strandCut, height, hz.1, zero_smul]

theorem bAt (hs : s ∈ T.world) : RegularAt T.b s :=
  h.bJoined.reg.regAt (h.worldOpen.mem_nhds hs)

theorem velocityReg : RegularOn T.velocity T.world := h.incidentReg.add h.bJoined.reg

theorem velocityAt (hs : s ∈ T.world) : RegularAt T.velocity s :=
  h.velocityReg.regAt (h.worldOpen.mem_nhds hs)

theorem weightAt (hs : s ∈ T.world) : RegularAt T.weight s :=
  h.aJoined.reg.regAt (h.worldOpen.mem_nhds hs)

theorem ringAt (hs : s ∈ T.world) : RegularAt T.ringField s :=
  h.wJoined.reg.regAt (h.worldOpen.mem_nhds hs)

theorem b_film (hs : s ∈ T.film) :
    divX T.b (T.place s) = 0 ∧ curlX T.b (T.place s) = curlX T.fluid (T.place s) := by
  have hw := wetted hs
  obtain ⟨hd, hc⟩ := operator_agree (h.bAt (Slab.wet_subset hw)) (h.bWetAt hs)
    (fun d => h.bJoined.left [d] hw)
  exact ⟨hd.trans (h.div_wet hs), hc.trans (h.curl_wet hs)⟩

theorem b_vacuum (hs : s ∈ T.vacuum) : HarmonicAt T.b s := by
  obtain ⟨hd, hc⟩ := operator_agree (h.bAt hs.1) (h.bVacAt hs)
    (fun d => h.bJoined.right [d] hs)
  rw [HarmonicAt, hd, hc]
  exact h.vacuum _ hs

theorem div_b (hs : s ∈ T.world) : divX T.b s = 0 := by
  rcases T.cover hs with ⟨z, hz, rfl⟩ | hv
  · exact (h.b_film (Slab.interiorFilm hz)).1
  · exact (h.b_vacuum hv).1

theorem paint_v (hs : s ∈ T.film) : T.velocity (T.place s) = T.V s := by
  rw [Trial.velocity, h.bJoined.left.eqOn (wetted hs), Trial.bWet,
    h.fluid_eq (h.filmFull hs), add_sub_cancel]

theorem paint_a (hs : s ∈ T.film) : T.weight (T.place s) = height T.a s :=
  (h.aJoined.left.eqOn (wetted hs)).trans
    (h.chartRead_eq h.aFull (periodic_height _ _) (h.filmFull hs))

theorem paint_w (hs : s ∈ T.film) : T.ringField (T.place s) = T.strandCut s :=
  (h.wJoined.left.eqOn (wetted hs)).trans
    (h.chartRead_eq h.strandCutReg h.strandCut_periodic (h.filmFull hs))

theorem paint_zero (hs : s ∈ T.vacuum) : T.layer s.1 s.2 = 0 :=
  Prod.ext (h.b_vacuum hs).2 (Prod.ext (h.wJoined.right.eqOn hs) (h.aJoined.right.eqOn hs))

theorem paint_closed (hs : s ∈ T.film) : T.ClosedAt s ↔ curlX T.b (T.place s) = 0 := by
  rw [(h.b_film hs).2]
  exact h.closed_fluid (h.filmFull hs)

theorem curl_velocity (hs : s ∈ T.film) :
    curlX T.velocity (T.place s) = curlX T.b (T.place s) := by
  have hw := Slab.wet_subset (wetted hs)
  unfold Trial.velocity
  rw [curl_add (h.HAt hw) (h.bAt hw), (h.incident _ hs).2, zero_add]

theorem vac_often (hs : s ∈ T.vacuum) : ∃ᶠ z in 𝓝 s, T.vacuum ∈ 𝓝 z := by
  by_cases he : s ∈ T.wet
  · obtain ⟨_, hz, rfl⟩ := he
    exact h.vac_frequently ((h.seam_iff hz).mp hs)
  have ho := (h.outsideRep h.baseRep).isOpen
  refine Eventually.frequently (mem_of_superset (ho.mem_nhds ⟨hs.1, he⟩) fun _ hz => ?_)
  exact mem_of_superset (ho.mem_nhds hz) fun _ hr =>
    Slab.vacuum_of_outside hr.1.1 hr.2

theorem vac_flat (hs : s ∈ T.vacuum) (hf : RegularAt f s)
    (hz : ∀ z ∈ T.vacuum, f z = 0) (vs) : cds univ vs f s = 0 := by
  rw [cds_of_often hf (RegularAt.const 0), cds_zero]
  exact (h.vac_often hs).mono (fun _ hv => mem_of_superset hv (fun _ hi => hz _ hi))

/-! ### Properties of the resulting vorticity layer -/

theorem omegaReg : RegularOn (curlX T.b) T.world :=
  (jacReg h.bJoined.reg h.worldOpen).axial

theorem layerReg : RegularOn (Function.uncurry T.layer) T.world :=
  h.omegaReg.prod (h.wJoined.reg.prod h.aJoined.reg)

theorem layerAt (hs : s ∈ T.world) : RegularAt (Function.uncurry T.layer) s :=
  h.layerReg.regAt (h.worldOpen.mem_nhds hs)

theorem omegaAt (hs : s ∈ T.world) : RegularAt (curlX T.b) s := (h.layerAt hs).fst

theorem omega_div {p} (hp : p ∈ T.base) (x) :
    cdiv univ (T.layer p).ω x = 0 :=
  (h.bAt (s := (p, x)) ⟨hp, trivial⟩).holdLeft.cdiv_ccurl

theorem b_slice {p} (hp : p ∈ T.base) : Regular (fun x => T.b (p, x)) :=
  h.bJoined.reg.holdLeft hp

theorem layer_support {p} (hp : p ∈ T.base) {x} (hx : T.layer p x ≠ 0) :
    ∃ z ∈ T.inside, T.place z = (p, x) :=
  (T.cover ⟨hp, trivial⟩).resolve_right (fun hv => hx (h.paint_zero hv))

theorem harmonic {p} (hp : p ∈ T.base) (x) (hx : T.layer p x ≠ 0) : HarmonicAt T.H (p, x) :=
  let ⟨z, hz, he⟩ := h.layer_support hp hx
  he ▸ h.incident z (Slab.interiorFilm hz)

theorem far {p} (hp : p ∈ T.base) :
    ∀ᶠ x in Bornology.cobounded AsymptoticVector3, (p, x) ∈ T.vacuum := by
  have hn : ∀ᶠ x in Bornology.cobounded AsymptoticVector3, (p, x) ∉ T.wet :=
    (h.slice_kSet hp).isBounded
  exact hn.mono fun _ hx => Slab.vacuum_of_outside hp hx

theorem b_decay {p} (hp : p ∈ T.base) :
    Tendsto (fun x => T.b (p, x)) (Bornology.cobounded AsymptoticVector3) (𝓝 0) :=
  (h.decay p hp).congr' ((h.far hp).mono fun _ hx => (h.bJoined.right.eqOn hx).symm)

theorem omega_far {p} (hp : p ∈ T.base) :
    Bornology.IsBounded (Function.support (T.layer p).ω) :=
  (h.far hp).mono fun _ hx hn => hn (h.b_vacuum hx).2

end Built

/-! ## Verification of the Eulerian equations -/

variable {u : Spot → AsymptoticVector3}

/-! ### Calculus -/

theorem curl_dirDerivWithin (hu : RegularAt u s) (d) :
    dirDerivWithin univ d (curlX u) s = curlX (dirDerivWithin univ d u) s :=
  ((regJac hu).cdr.cds_clm axialCLM [d]).trans (congrArg axialCLM (cds_jac hu [d]))

theorem cross_dot (hu : RegularAt u s) (v w : AsymptoticVector3) :
    (v ⨯₃ curlX u s) ⬝ᵥ w =
      v ⬝ᵥ dirDerivWithin univ (0, w) u s - dirDerivWithin univ (0, v) u s ⬝ᵥ w := by
  rw [dotProduct_comm, ← triple_product_permutation, dotProduct_comm]
  change (w ⨯₃ v) ⬝ᵥ axial (Verify.jac u s) = _
  rw [dot_cross_axial, jac_mul hu, jac_mul hu, dotProduct_comm w]

theorem time_dirDerivWithin (hf : RegularAt f s) :
    dirDerivWithin univ 1 (fun t => f ((t, s.1.2), s.2)) s.1.1 = dirDerivWithin univ dt f s :=
  ((lookAt s s.1.1).after f hf).eqn

theorem transport_split (hf : RegularAt f s) (v : AsymptoticVector3) :
    dirDerivWithin univ ((1, 0), v) f s =
      dirDerivWithin univ 1 (fun t => f ((t, s.1.2), s.2)) s.1.1 +
      dirDerivWithin univ v (fun x => f (s.1, x)) s.2 := by
  rcases s
  rw [time_dirDerivWithin hf, hf.dirDerivWithin_right, ← dirDerivWithin_add_dir]
  simp [dt]

/-! ### Forces -/

namespace Trial
variable (T)

def force (s : Spot) := (T.layer s.1).force s.2
def flux (s : Spot) := (T.velocity s ⨯₃ curlX T.b s) + T.coeff s.1 • T.force s
def residual (s : Spot) := dirDerivWithin univ dt T.velocity s - T.flux s
def bernoulli (s : Spot) := T.p s + (1 / 2 : 𝓡) * (T.V s ⬝ᵥ T.V s)

theorem force_eq (s : Spot) :
    T.force s = T.weight s ^ 2 • dirDerivWithin univ (T.ringField s)
      (fun x => unitVec (T.ringField (s.1, x))) s.2 := rfl

theorem force_zero (hs : T.weight s = 0) : T.force s = 0 := by
  rw [force_eq, hs]
  simp

end Trial

namespace Built
variable (h : Built T)
include h

omit h in
theorem place_world (hs : s ∈ T.film) : T.place s ∈ T.world :=
  Slab.wet_subset (wetted hs)

theorem strand_active (hs : s ∈ T.film) (ha : height T.a s ≠ 0) :
    T.ringField (T.place s) = T.strand s := by
  rw [h.paint_w hs, Trial.strandCut, height, h.buffer _ (h.filmFull hs).2 ha, one_smul]

theorem safe_tag {A D p} (hp : p ∈ T.base) (ht : SceneTag A D T p)
    (x) (hx : (T.layer p).a x ≠ 0) :
    A⁻¹ ≤ ‖(T.layer p).W x‖ := by
  have hn : T.layer p x ≠ 0 := fun he => hx (congrArg (fun v => v.2.2) he)
  obtain ⟨z, hz, he⟩ := h.layer_support hp hn
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
  have hi := Slab.interiorFilm hz
  have ha : height T.a z ≠ 0 := by rw [← h.paint_a hi]; exact hx
  change _ ≤ ‖T.ringField (T.place z)‖
  rw [h.strand_active hi ha]
  exact ht.lower _ hi

theorem safe : ∃ r : ℝ, 0 < r ∧ ∀ p ∈ T.base, ∀ x,
    (T.layer p).a x ≠ 0 → r ≤ ‖(T.layer p).W x‖ := by
  obtain ⟨A, ha⟩ := h.bound
  refine ⟨(max 1 A)⁻¹, inv_pos.mpr (lt_max_of_lt_left zero_lt_one), fun p hp => ?_⟩
  obtain ⟨_, ht⟩ := ha p hp
  rw [max_eq_right ht.large]
  exact h.safe_tag hp ht

theorem forceAt (hs : s ∈ T.world) : RegularAt T.force s := by
  obtain ⟨_, hr, hf⟩ := h.safe
  exact (Raw.Proof.regularOn_force h.base_open h.layerReg hr hf).regAt (h.worldOpen.mem_nhds hs)

theorem paint_force (hs : s ∈ T.film) :
    T.force (T.place s) = T.tension s := by
  have hw := place_world hs
  rw [Trial.force_eq, h.paint_a hs]
  change _ = height T.a s ^ 2 • _
  by_cases ha : height T.a s = 0
  · rw [ha]; simp
  have hi : s ∈ T.inside := not_not.mp fun hn =>
    ha (h.edge_zero ((h.not_inside hs).mp hn)).self_of_nhds.2.1
  have hf := h.filmFull hs
  have hn : RegularAt (unitVec ∘ T.ringField) (T.place s) := by
    obtain ⟨_, hr, hs'⟩ := h.safe
    have hx : T.weight (T.place s) ≠ 0 := by rw [h.paint_a hs]; exact ha
    -- `unitVec` is `Raw.dir`.
    refine (Raw.reg_dir ?_).comp (h.ringAt hw)
    exact norm_pos_iff.mp (hr.trans_le (hs' _ hw.1 _ hx))
  apply congrArg (fun x => height T.a s ^ 2 • x)
  have e : unitVec ∘ T.strand =ᶠ[𝓝 s] (unitVec ∘ T.ringField) ∘ T.place := by
    filter_upwards [(h.aAt hf).diff.continuousAt.eventually_ne ha,
      h.insideOpen.mem_nhds hi] with z hne hz
    exact congrArg unitVec (h.strand_active (Slab.interiorFilm hz) hne).symm
  rw [dirDerivWithin_congr_near e, h.strand_active hs ha]
  refine (hn.dirDerivWithin_right _).trans ?_
  exact (dir_comp (h.reg hf) (f := unitVec ∘ T.ringField) hn (0, T.w s)).symm

/-! ### Vorticity and ring equations -/

theorem fluxAt (hs : s ∈ T.world) : RegularAt T.flux s :=
  ((h.velocityAt hs).cross (h.omegaAt hs)).add
    (((h.coeffReg.regAt (h.base_open.mem_nhds hs.1)).comp RegularAt.id.fst).smul (h.forceAt hs))

theorem residualAt (hs : s ∈ T.world) : RegularAt T.residual s :=
  ((h.velocityAt hs).cd dt).sub (h.fluxAt hs)

theorem bernoulliAt (hs : s ∈ T.full) (d) :
    HasRegularDerivAlongAt s d T.bernoulli
      (dirDerivWithin univ d T.p s + T.V s ⬝ᵥ dirDerivWithin univ d T.V s) := by
  have hv := (h.VAt hs).cdat d
  refine (((h.pAt hs).cdat d).add ((HasRegularDerivAlongAt.const _).mul (hv.dot hv))).of_eq ?_
  rw [dotProduct_comm (dirDerivWithin univ d T.V s)]
  ring

theorem push_dir {g : Spot → E} (hs : s ∈ T.inside) (hf : RegularAt f (T.place s))
    (he : ∀ z ∈ T.film, f (T.place z) = g z) (d) :
    dirDerivWithin univ d g s = dirDerivWithin univ
      (d.1, dirDerivWithin univ d T.Y s) f (T.place s) := by
  have hm : g =ᶠ[𝓝 s] f ∘ T.place := by
    filter_upwards [h.insideOpen.mem_nhds hs] with z hz
    exact (he z (Slab.interiorFilm hz)).symm
  exact (dirDerivWithin_congr_near hm d).trans (dir_comp (h.reg (h.insideFull hs)) (f := f) hf d)

theorem push_rate {g : Spot → E} (hs : s ∈ T.inside) (hf : RegularAt f (T.place s))
    (he : ∀ z ∈ T.film, f (T.place z) = g z) :
    dirDerivWithin univ ((1, 0), T.velocity (T.place s)) f (T.place s) = T.D g s := by
  rw [h.paint_v (Slab.interiorFilm hs)]
  exact (h.push_dir hs hf he ((1, 0), T.v s)).symm

theorem bernoulli_balance (hs : s ∈ T.inside) (v) :
    T.residual (T.place s) ⬝ᵥ dirDerivWithin univ (0, v) T.Y s +
      dirDerivWithin univ (0, v) T.bernoulli s = 0 := by
  have hi := Slab.interiorFilm hs
  have hu := h.velocityAt (place_world hi)
  have hm := (h.equations _ hi).dot v
  rw [← h.push_rate hs hu (fun _ => h.paint_v),
    show ((1, 0), T.velocity (T.place s)) = dt + (0, T.velocity (T.place s)) by simp [dt],
    dirDerivWithin_add_dir, sub_dotProduct, add_dotProduct] at hm
  rw [Trial.residual, Trial.flux, h.paint_force hi, sub_dotProduct, add_dotProduct,
    ← h.curl_velocity hi, cross_dot hu, (h.bernoulliAt (h.insideFull hs) _).eqn,
    h.push_dir hs hu (fun _ => h.paint_v) (0, v), ← h.paint_v hi, ← hm]
  simp only [Slab.place]
  abel

theorem curl_residual (hs : s ∈ T.inside) :
    curlX T.residual (T.place s) = 0 := by
  have hi := h.insideFull hs
  have hr := h.residualAt (place_world (Slab.interiorFilm hs))
  rw [curl_zero_iff hr]
  rw [(jac_onto (h.reg hi) (h.nonsingular _ hi)).forall₂]
  intro a b
  have hu : RegularAt (T.residual ∘ along T.Y) s :=
    hr.comp (f := along T.Y) (h.atPlace hi)
  have he := wedge_zero hu (h.reg hi) (h.bernoulliAt hi 0).reg (by
    filter_upwards [h.insideOpen.mem_nhds hs] with z hz
    exact h.bernoulli_balance hz) a b
  rw [wedge, dir_comp (h.reg hi) (f := T.residual) hr,
    dir_comp (h.reg hi) (f := T.residual) hr, sub_eq_zero] at he
  exact he

theorem vacuum_dir (hs : s ∈ T.vacuum) (hf : RegularAt f s)
    (hz : ∀ z ∈ T.vacuum, f z = 0) (d) : dirDerivWithin univ d f s = 0 :=
  h.vac_flat hs hf hz [d]

theorem vort (hs : s ∈ T.world) :
    dirDerivWithin univ dt (curlX T.b) s = curlX T.flux s := by
  rcases T.cover hs with ⟨z, hz, rfl⟩ | hv
  · have he := h.curl_residual hz
    have hu := h.velocityAt hs
    unfold Trial.residual at he
    rw [curl_sub (hu.cd _) (h.fluxAt hs), ← curl_dirDerivWithin hu, sub_eq_zero] at he
    rw [← he]
    symm
    apply dirDerivWithin_congr_near
    rw [← h.map_place (h.insideFull hz), EventuallyEq, eventually_map]
    filter_upwards [h.insideOpen.mem_nhds hz] with y hy
    exact h.curl_velocity (Slab.interiorFilm hy)
  rw [h.vacuum_dir hv (h.omegaAt hs) (fun _ hz => (h.b_vacuum hz).2)]
  have he (y) (hy : y ∈ T.vacuum) : T.flux y = 0 := by
    rw [Trial.flux, (h.b_vacuum hy).2, T.force_zero (h.aJoined.right.eqOn hy),
      map_zero, smul_zero, add_zero]
  symm
  rw [curl_zero_iff (h.fluxAt hs)]
  intro v w
  simp only [h.vacuum_dir hv (h.fluxAt hs) he, zero_dotProduct]

theorem carry_weight (hs : s ∈ T.world) :
    dirDerivWithin univ ((1, 0), T.velocity s) T.weight s = 0 := by
  rcases T.cover hs with ⟨z, hz, rfl⟩ | hv
  · rw [h.push_rate hz (h.weightAt hs) (fun _ => h.paint_a)]
    exact h.D_a (Slab.interiorFilm hz)
  exact h.vacuum_dir hv (h.weightAt hs) (fun _ hz => h.aJoined.right.eqOn hz) _

theorem ring_zero (hs : s ∈ T.vacuum) : T.ringField s = 0 :=
  h.wJoined.right.eqOn hs

theorem carry_ring (hs : s ∈ T.world) :
    dirDerivWithin univ ((1, 0), T.velocity s) T.ringField s =
      dirDerivWithin univ (0, T.ringField s) T.velocity s := by
  rcases T.cover hs with ⟨z, hz, rfl⟩ | hv
  · have hi := Slab.interiorFilm hz
    have hf := h.filmFull hi
    have ha := h.D_strand hi
    rw [h.push_dir hz (h.velocityAt hs) (fun _ => h.paint_v)] at ha
    have he : T.D T.strandCut z =
        T.D (height T.cut) z • T.strand z + height T.cut z • T.D T.strand z :=
      (h.cutAt hf).cdr.dirDerivWithin_smul (h.strandAt hf).cdr _
    rw [h.push_rate hz (h.ringAt hs) (fun _ => h.paint_w),
      h.paint_w hi, he, h.D_cut hi, zero_smul, zero_add, ha, ← dirDerivWithin_smul_dir]
    simp only [Prod.smul_mk, smul_zero]
    rfl
  rw [h.vacuum_dir hv (h.ringAt hs) (fun _ => h.ring_zero), h.ring_zero hv]
  exact (dirDerivWithin_zero_dir ..).symm

section
variable [NearlyInternal.ColKernelTheory] {p : 𝓡 × 𝓡}

theorem induced (hp : p ∈ T.base) : T.layer.b p = fun x => T.b (p, x) :=
  (NearlyInternal.eq_cBs (h.b_slice hp) (funext fun x => h.div_b (s := (p, x)) ⟨hp, trivial⟩)
    (ω := (T.layer p).ω) rfl (BoundedSupport.iff_isBounded.mpr (h.omega_far hp))
    (h.b_decay hp)).symm

theorem painted : Painted T T.layer where
  pull {s} hs i j := by
    have e : (T.layer s.1).ω (T.Y s) = axial (Verify.jac T.fluid (T.place s)) :=
      (h.b_film hs).2
    have hf := h.filmFull hs
    rw [e, dot_cross_axial, jac_mul (h.fluidAt hf), jac_mul (h.fluidAt hf), ax, ax,
      ← h.dir_V hf, ← h.dir_V hf, dotProduct_comm, dotProduct_comm
        (dirDerivWithin univ (0, asymptoticUnitVec i) T.Y s)]
  vel s hs := by rw [h.induced hs.1]; exact h.paint_v hs
  a _ := h.paint_a
  w _ := h.paint_w
  closed _ := h.paint_closed
  force _ := h.paint_force
  bVac s hs := by rw [h.induced hs.1.1]; exact h.bJoined.right.eqOn hs
  zero _ := h.paint_zero

theorem vel_slice (hp : p ∈ T.base) :
    (T.layer p).vel (fun x => T.H (p, x)) 1 = fun x => T.velocity (p, x) := by
  funext x
  change T.H (p, x) + 1 • T.layer.b p x = _
  rw [one_smul, h.induced hp]
  rfl

theorem shader (hp : p ∈ T.base) :
    Raw.Shader (fun x => T.H (p, x)) 1 (T.coeff p) p.1 (fun t => T.layer (t, p.2)) where
  vort x := by
    rcases p
    rw [h.vel_slice hp, one_mul]
    have hs : (_, x) ∈ T.world := ⟨hp, trivial⟩
    exact (time_dirDerivWithin (h.omegaAt hs)).trans (h.vort hs)
  tangent x := by
    rcases p
    rw [h.vel_slice hp, eq_sub_iff_add_eq]
    have hs : (_, x) ∈ T.world := ⟨hp, trivial⟩
    exact (transport_split (h.ringAt hs) _).symm.trans
      ((h.carry_ring hs).trans ((h.velocityAt hs).dirDerivWithin_right _).symm)
  weight x := by
    rcases p
    rw [h.vel_slice hp, eq_neg_iff_add_eq_zero]
    have hs : (_, x) ∈ T.world := ⟨hp, trivial⟩
    exact (transport_split (h.weightAt hs) _).symm.trans (h.carry_weight hs)

end

/-! ### The ring frame -/

section

variable {F : Spot → AsymptoticVector3} (g : Angular T F)
include g

theorem paint_strand (hs : s ∈ T.film) :
    T.ringField (along (T.Z F) s) = height T.cut s • dirDerivWithin univ (ax 1) (T.Z F) s := by
  change T.ringField (T.place (along F s)) = _
  rw [h.paint_w (g.maps hs), Trial.strandCut, g.invariant_cut hs, g.push hs]
  rfl

theorem angular_field (hs : s ∈ T.film) :
    dirDerivWithin univ (0, height T.cut s • asymptoticUnitVec 1)
      (T.Z F) s = T.ringField (along (T.Z F) s) := by
  rw [h.paint_strand g hs, ← dirDerivWithin_smul_dir, ax, Prod.smul_mk, smul_zero]

omit h g in
theorem div_axis {c : Spot → 𝓡} (hc : RegularAt c s) :
    divX (fun z => c z • asymptoticUnitVec 1) s = dirDerivWithin univ (ax 1) c s := by
  rcases s
  rw [divX, hc.holdLeft.cdiv_smul (RegularAt.const _), cdiv_const, hc.dirDerivWithin_right]
  simp [ax]

omit h g in
theorem axis_smul (c : 𝓡) : ((0 : 𝓡 × 𝓡), c • asymptoticUnitVec 1) = c • ax 1 := by simp [ax]

theorem angular_div (hs : s ∈ T.inside) :
    divX T.ringField (along (T.Z F) s) = 0 := by
  have hi := Slab.interiorFilm hs
  have hr : RegularAt T.ringField (along (T.Z F) s) :=
    h.ringAt ⟨hi.1, trivial⟩
  have hc := h.cutAt (h.filmFull hi)
  have he := det_transport (F := T.Z F) (d := 0) (g.coordAt hi)
    (hc.smul (RegularAt.const (asymptoticUnitVec 1))) hr (by
      filter_upwards [h.insideOpen.mem_nhds hs] with z hz
      exact h.angular_field g (Slab.interiorFilm hz))
  have hj : dirDerivWithin univ (ax 1) (fun z => (Verify.jac (T.Z F) z).det) s = 0 := g.symmetric hs
  rw [div_axis hc, angle_height (h.cutLevel (h.filmFull hi)), sub_zero,
    axis_smul, dirDerivWithin_smul_dir, hj, smul_zero] at he
  exact (mul_eq_zero.mp he.symm).resolve_left (g.nonsingular_comp hi)

theorem angular_weight (hs : s ∈ T.film) :
    T.weight (along (T.Z F) s) = height T.a s :=
  (h.paint_a (g.maps hs)).trans (g.invariant_a hs)

theorem angular_along (hs : s ∈ T.inside) :
    dirDerivWithin univ (0, T.ringField (along (T.Z F) s)) T.weight (along (T.Z F) s) = 0 := by
  have hi := Slab.interiorFilm hs
  have hr : RegularAt T.weight (along (T.Z F) s) :=
    h.weightAt ⟨hi.1, trivial⟩
  have he : T.weight ∘ along (T.Z F) =ᶠ[𝓝 s] height T.a := by
    filter_upwards [h.insideOpen.mem_nhds hs] with z hz
    exact h.angular_weight g (Slab.interiorFilm hz)
  rw [← h.angular_field g hi]
  refine (dir_comp (F := T.Z F) (g.coordAt hi) hr
    (0, height T.cut s • asymptoticUnitVec 1)).symm.trans ?_
  rw [dirDerivWithin_congr_near he, axis_smul, dirDerivWithin_smul_dir,
    angle_height (h.aLevel (h.filmFull hi)), smul_zero]

theorem angular_loop (hs : s ∈ T.film) (ha : height T.a s ≠ 0) :
    ∃ p : 𝓡 → AsymptoticVector3, Regular p ∧ p 0 = T.Z F s ∧ Function.Periodic p (2 * cpi) ∧
      ∀ t, dirDerivWithin univ 1 p t = (T.layer s.1).W (p t) := by
  let q (t : 𝓡) := s + t • ax 1
  have q₁ (t) : (q t).1 = s.1 := by simp [q, ax]
  have q₂ (t) : (q t).2 2 = s.2 2 := by simp [q, ax, asymptoticUnitVec]
  have hq (t) : q t ∈ T.film :=
    ⟨by rw [q₁]; exact hs.1, show (q t).2 2 ∈ Icc 0 T.top by rw [q₂]; exact hs.2⟩
  have qr : Regular q := (RegularOn.const _).add (RegularOn.id.smul (.const _))
  refine ⟨T.Z F ∘ q, h.regular.comp
    (g.regAlong.comp qr (fun _ _ => h.filmFull (hq _))) (fun _ _ => g.toFull (hq _)),
    by simp [q], ?_, ?_⟩
  · intro t
    have he : q (t + 2 * cpi) = q t + Slab.da := by
      simp [q, add_smul, add_assoc, Slab.da, ax]
    change T.Y (along F (q (t + 2 * cpi))) = T.Y (along F (q t))
    rw [he, g.da (h.filmFull (hq t)), h.periodic.angle _ (g.toFull (hq t))]
  · intro t
    have hd : HasRegularDerivAlongAt t 1 q (ax 1) :=
      ((HasRegularDerivAlongAt.const _).add
        (HasRegularDerivAlongAt.id.smul (.const _))).of_eq (by simp)
    suffices dirDerivWithin univ 1 (T.Z F ∘ q) t = T.ringField (along (T.Z F) (q t)) by
      rw [this, along, q₁]
      rfl
    refine (hd.after (T.Z F) (g.coordAt (hq t))).eqn.trans ?_
    rw [h.paint_strand g (hq t), height, q₂, h.buffer _ (h.filmFull hs).2 ha, one_smul]

end

theorem ring_balance (hs : s ∈ T.world) :
    divX T.ringField s = 0 ∧ dirDerivWithin univ (0, T.ringField s) T.weight s = 0 := by
  rcases T.cover hs with ⟨z, hz, rfl⟩ | hv
  · obtain ⟨F, g⟩ := h.coordinate
    obtain ⟨y, hy, rfl⟩ := g.cover_inside hz
    exact ⟨h.angular_div g hy, h.angular_along g hy⟩
  · rw [h.ring_zero hv]
    refine ⟨?_, dirDerivWithin_zero_dir ..⟩
    have he := operator_agree (h.ringAt hs) (RegularAt.const 0) (fun d => by
      rw [h.vacuum_dir hv (h.ringAt hs) (fun _ => h.ring_zero), dirDerivWithin_const])
    exact he.1.trans (cdiv_const ..)

theorem frame {p} (hp : p ∈ T.base) : (Asymptotic.Raw.Frame (T.layer p)) where
  rings x hx := by
    obtain ⟨F, g⟩ := h.coordinate
    have hn : T.layer p x ≠ 0 := fun he => hx (congrArg (fun v => v.2.2) he)
    obtain ⟨z, hz, he⟩ := h.layer_support hp hn
    obtain ⟨y, hy, rfl⟩ := g.covers (Slab.interiorFilm hz)
    change (y.1, T.Z F y) = (p, x) at he
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
    apply h.angular_loop g hy
    rw [← h.angular_weight g hy]
    exact hx
  div x := (h.ring_balance (s := (p, x)) ⟨hp, trivial⟩).1
  along x :=
    have hs : (p, x) ∈ T.world := ⟨hp, trivial⟩
    ((h.weightAt hs).dirDerivWithin_right _).trans (h.ring_balance hs).2

end Built

end HarmonicTransfer.PhysicalLayer

end

end OAI.MathematicalPhysics.NavierStokes
