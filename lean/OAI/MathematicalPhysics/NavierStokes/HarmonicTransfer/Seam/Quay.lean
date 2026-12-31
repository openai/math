module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.FiberEquations.TransferringLayerEquations
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Seam.Tender
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ConstantHarmonicPackets
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.FiberEquations.EquationTransfer
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.CylinderEvolutionRates

/-!
# Changing frame for the quiet launch

The seam `CylinderEvolution.launchPatch` is where we carry over exact equations
from charging to flight units: rescale space and time, change meridian
label according to frozen arclength, and account for a shift
of height origin (small in slot units) along the transversals.

We prepare `pull`, with which to relate old and new fields in the two
frames. For estimates we work on the whole flight tile, retiming as
needed; the differential compatibility is on the seam only. We prove
this compatibility `sail_scales` and the wall relation `sail_wall`.

To carry the quiet solution, we recut charging packets for the new
frame. They adapt to new caps (especially `layer_adapts`, via lifts)
using calibration and probe control. The ferried packets give the
launch `tale`; in particular:

* `link` recovers their relation with charging (for all flight times);
* `tale_rig` preserves analyticity in program;
* `tale_laws` gives exact equations on launch patch by formal covariance.

We recover the budgets for the tale and fix the branch, in particular:

* Velocity and mass budgets from identifying the packet coefficients
  (`u_aboard`, `m_aboard`).
* Inner height budget from quiet calibration (`inner_plain`).
* Branch prescription in the exact chronicle (`branch`), using that
  the whole layer is still very thin and the reciprocal strand
  length reads simply as reciprocal radius.
-/

open OAI.Analysis.AsymptoticField.AnalyticDisc OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer.Seam

open Analysis.AsymptoticField Set Filter Topology Slot LayerCharging CylinderEvolution
open FiberEquations
open scoped FastPack FastFlight SingleStress.Fast

-- Progressive context: use common wiring dependencies in blocks.

/-! ## Relating frames -/

section
variable [Scale]

/-- Plain scalar packet. -/
abbrev chip : 𝓒 →+* Pack Label 𝓒 := Pack.embed

lemma chip_mul (c : 𝓒) (p : Pack Label 𝓒) : chip c * p = c • p :=
  Pack.single_zero_mul ..

variable [Params] [FarApart] [MovingLoop] [MovingLoop.Wind] [Floe]
attribute [scoped instance] SingleStress.page_sound

/-- The old base point for the quiet continuation. -/
abbrev lee := past rewind

lemma lee_quiet {x} (hx : x ∈ whole) : Quiet (lee x).1 := rewind_quiet hx.1

lemma lee_skin {x} (hx : x ∈ whole) : lee x ∈ skin.dom :=
  ⟨(lee_quiet hx).mem, trivial⟩

lemma lee_mem {x} (hx : x ∈ whole) : lee x ∈ ear.dom :=
  lee_skin hx

lemma lee_launch {x} (hx : x ∈ launchPatch) : lee x = (slot x.1, ξ x.2) := by
  rw [lee, past, rewind_launch hx.2.le]

/-- Reading quiet fields on a flight-time patch. -/
def pull (s : Set Memory.TZ) : Pull SingleStress.page page := ⟨s, lee, fun _ => .id ..⟩

abbrev sail := pull launchPatch

lemma pull_base {s f g} : (pull s).Base f g ↔
    ∀ x ∈ s, SingleStress.page.ev (lee x) f = page.ev x g := Iff.rfl

lemma pull_layer {s f g} : (pull s).Layer f g ↔
    ∀ x ∈ s, ∀ b i, ∀ y ∈ yBand.dom, ∀ q ∈ qBand.dom,
      SingleStress.page.lev (lee x) b i y q f = page.lev x b i y q g := Iff.rfl

/-- Change of units (length, time), meridian derivative and
its inverse, and height shift, for expressing old quantities
using new fields. -/
def units : UnitsOf Base :=
  ⟨rStar, hStar, Pack.single 0 (EmissionCurve.wrap win.slab dj),
    Pack.single 0 (EmissionCurve.wrap win.slab (fun x => (dj x)⁻¹)),
    Pack.single 0 (EmissionCurve.wrap win.slab shift)⟩

lemma time_ne : units.time ≠ 0 := (map_ne_zero _).mpr hStar_pos.ne'
lemma len_ne : units.len ≠ 0 := (map_ne_zero _).mpr rStar_pos.ne'
lemma speed_ne : units.speed ≠ 0 := mul_ne_zero len_ne (inv_ne_zero time_ne)
lemma speed_eq : units.speed = vStar := by
  rw [vStar, div_eq_mul_inv, RingHom.map_mul, map_inv₀]; rfl

omit [MovingLoop] [MovingLoop.Wind] [Floe] in
lemma launch_patch : page.Patch launchPatch :=
  ⟨win.slab.isOpen.inter (isOpen_Iio.preimage continuous_fst), fun _ hx => hx.1⟩

variable [EmissionCurve] [EmissionCurve.Props] [Iced] [MovingLoop.Room]

omit [FarApart] [EmissionCurve.Props] [MovingLoop.Room] in
lemma symbol_dj : EmissionCurve.Symbol dj (fun x => ‖dj x‖) :=
  ⟨regular_dj, dj_periodic, dj_jet, ‖rStar‖, fun x => by
    rw [norm_dj]
    exact div_le_self (norm_nonneg _) (MovingLoop.one_le_g _)⟩

omit [FarApart] [EmissionCurve.Props] in
lemma symbol_inv : EmissionCurve.Symbol (fun x => (dj x)⁻¹) (fun x => ‖dj x‖⁻¹) where
  reg := regular_dj.inv fun x _ => dj_ne x
  periodic x := congrArg Inv.inv (dj_periodic x)
  jet x := (dj_jet x).inv (dj_ne x) le_rfl
  bounded := ⟨_, fun x => by
    rw [norm_dj, inv_div]
    exact div_le_div_of_nonneg_right (MovingLoop.Room.g_upper _) (norm_nonneg _)⟩

omit [FarApart] [EmissionCurve.Props] in
lemma symbol_shift :
    EmissionCurve.Symbol shift (fun x => scalePowerNorm
      (-0.84) * ‖MovingLoop.r (ChargingGeometry.calm, ξ x)‖) :=
  ⟨regular_shift, shift_periodic, shift_jet, _, fun _ =>
    mul_le_mul_of_nonneg_left (MovingLoop.Room.r_upper _) (Real.exp_pos _).le⟩

omit [MovingLoop] [MovingLoop.Wind] [Floe] [EmissionCurve.Props] [Iced] [MovingLoop.Room] in
lemma glimpse {f l A} (s : EmissionCurve.Stamp f l A) {x} (hx : x ∈ whole) :
    page.ev x (Pack.single 0 f) = chip (l x.2) :=
  (Packet.ev_single ..).trans (congrArg _ (s.apply hx))

omit [MovingLoop.Room] in
lemma J_ev {x} (hx : x ∈ whole) : page.ev x units.J = chip (dj x.2) :=
  glimpse (symbol_dj.stamp _) hx

lemma Ji_ev {x} (hx : x ∈ whole) : page.ev x units.Ji = chip ((dj x.2 : 𝓒)⁻¹) := by
  rw [← map_inv₀]
  exact glimpse (symbol_inv.stamp _) hx

lemma shift_ev {x} (hx : x ∈ whole) : page.ev x units.shift = chip (shift x.2) :=
  glimpse (symbol_shift.stamp _) hx

section

omit [MovingLoop] [MovingLoop.Wind] [Floe] [Iced] [MovingLoop.Room]

lemma R_ev {x} (hx : x ∈ whole) : page.ev x wall.R = chip (EmissionCurve.r x.2) :=
  glimpse (EmissionCurve.stamp_R _) hx

lemma Z_ev {x} (hx : x ∈ whole) : page.ev x wall.Z = chip (EmissionCurve.z x.2) :=
  glimpse (EmissionCurve.stamp_Z _) hx

lemma nr_ev {x} (hx : x ∈ whole) : page.ev x wall.nr = chip (EmissionCurve.nr x.2) :=
  glimpse (EmissionCurve.stamp_nr _) hx

lemma nz_ev {x} (hx : x ∈ whole) : page.ev x wall.nz = chip (EmissionCurve.nz x.2) :=
  glimpse (EmissionCurve.stamp_nz _) hx

end

lemma J_inv : units.J * units.Ji = 1 := by
  refine Packet.ext_ev fun x hx => ?_
  change page.ev x _ = page.ev x 1
  rw [RingHom.map_mul, RingHom.map_one, J_ev hx, Ji_ev hx, ← RingHom.map_mul, mul_inv_cancel₀,
    RingHom.map_one]
  exact (map_ne_zero _).mpr (dj_ne x.2)

omit [MovingLoop.Room] in
lemma dt_J : page.dt units.J = 0 := by
  rw [show page.dt units.J = Pack.single _ (TrigonometricField.dt _) from Packet.pd_single ..,
    (symbol_dj.stamp _).dt, Pack.single_zero]

omit [MovingLoop] [MovingLoop.Wind] [Floe] [EmissionCurve]
  [EmissionCurve.Props] [Iced] [MovingLoop.Room] in
lemma da_simple (f : TrigonometricField win.slab) : page.da (Pack.single 0 f) = 0 :=
  (Packet.Sole.single_zero f).da_eq

/-! ### Wall compatibility -/

variable [PagesTheory]

-- Position (one component)
private lemma pos {x} (hx : x ∈ whole)
    {f : Skin} {y n : 𝓡} {Y N : Base}
    (hy : f (lee x) = (rStar * y - shift x.2 * n : 𝓡))
    (ey : page.ev x Y = chip y) (en : page.ev x N = chip n) :
    SingleStress.page.ev (lee x) (SingleStress.simple f) =
      page.ev x (units.len • Y - units.shift * N) := by
  refine (SingleStress.simple_eval _ (lee_skin hx)).trans ((congrArg chip hy).trans ?_)
  simp only [RingHom.map_sub, RingHom.map_mul, page.ev_smul, ey, en, shift_ev hx]
  rw [chip_mul]; rfl

-- Transversal (one component)
omit [EmissionCurve] [EmissionCurve.Props] [Iced] [MovingLoop.Room] [PagesTheory] in
private lemma transverse {x} (hx : x ∈ whole) {f : Skin} {n : 𝓡} {N : Base}
    (hf : f (lee x) = n) (hn : page.ev x N = chip n) :
    SingleStress.page.ev (lee x) (SingleStress.simple f) = page.ev x N :=
  (SingleStress.simple_eval _ (lee_skin hx)).trans ((congrArg chip hf).trans hn.symm)

wvariable SingleStress.EulerLaw

lemma sail_wall : sail.WallRel SingleStress.wall (units.wall wall) := by
  have view {x} (hx : x ∈ whole) :
      SingleStress.backdrop.via (TrigonometricField.ev (lee x)) =
      Wall.via (rStar • EmissionCurve.pos x.2 - shift x.2 • EmissionCurve.nu x.2,
        EmissionCurve.nu x.2) (algebraMap 𝓡 𝓒) :=
    let k := (lee_quiet hx).still.rest
    (SingleStress.EulerLaw.backdrop_eval (lee_skin hx)).trans
      (congrArg (Wall.via · _) (Prod.ext ((k.Y _).trans (Y_ξ _)) ((k.nu _).trans (nu_ξ _))))
  exact {
    R x hx := pos hx.1 (congrArg Wall.R (view hx.1)) (R_ev hx.1) (nr_ev hx.1)
    Z x hx := pos hx.1 (congrArg Wall.Z (view hx.1)) (Z_ev hx.1) (nz_ev hx.1)
    nr x hx := transverse hx.1 (congrArg Wall.nr (view hx.1)) (nr_ev hx.1)
    nz x hx := transverse hx.1 (congrArg Wall.nz (view hx.1)) (nz_ev hx.1)
  }

end

/-! ### Differential compatibility -/

section Differentiate

open Memory

variable [Scale]

section

variable {X : Type} {X₀ : ℕ → Type} [Model X X₀]
  [NormedAddCommGroup X] [NormedSpace 𝓡 X] {a b : Tile X}

/-- A diagonal derivative up to a nonzero factor. -/
private def Along (p : X → X) (x d : X) (c : 𝓡) :=
  c ≠ 0 ∧ HasRegularDerivAlongAt x d p (c • d)

-- Transfer fields differentiated in direction d.
private lemma Along.pd {f : Packet a} {g : Packet b} {x d c} {p : X → X}
    (h : Along p x d c) (ha : p x ∈ a.dom) (hb : x ∈ b.dom)
    (eq : ∀ᶠ z in 𝓝 x, Packet.ev (p z) f = Packet.ev z g) :
    Packet.ev (p x) (Packet.pd d f) = (c : 𝓒)⁻¹ • Packet.ev x (Packet.pd d g) := by
  refine Pack.ext fun l => (eq_inv_mul_iff_mul_eq₀ ((map_ne_zero _).mpr h.1)).mpr ?_
  have e : g l =ᶠ[𝓝 x] fun z => f l (p z) :=
    eq.mono fun _ he => DFunLike.congr_fun he.symm l
  change (c : 𝓒) * TrigonometricField.pd d _ (p x) = TrigonometricField.pd d _ x
  rw [TrigonometricField.pd_apply _ _ ha, TrigonometricField.pd_germ hb e,
    (h.2.after (f l) ((f l).reg.regAt (a.isOpen.mem_nhds ha))).eqn,
    dirDerivWithin_smul_dir, Algebra.smul_def]

private lemma pkt_da {f : Packet a} {g : Packet b} {x y}
    (h : Packet.ev x f = Packet.ev y g) :
    Packet.ev x (Packet.da f) = Packet.ev y (Packet.da g) := by
  refine Pack.ext fun l => ?_
  have e : f l x = g l y := DFunLike.congr_fun h l
  simp [e]

end

variable [Params] [FarApart] [MovingLoop] [MovingLoop.Wind] [Floe] [EmissionCurve] [Iced] {x : TZ}

private lemma cd_lee (hx : x ∈ launchPatch) (v) :
    HasRegularDerivAlongAt x v lee (v.1 * hStar, v.2 * dj x.2) := by
  have d := HasRegularDerivAlongAt.id (x := x) (v := v)
  have e := ((HasRegularDerivAlongAt.const 1).add (d.fst.mul_const hStar)).prod
    (d.snd.after ξ (regular_ξ.regAt univ_mem))
  rw [dirDerivWithin_as_smul_deriv, deriv_as_dirDerivWithin,
    dirDerivWithin_ξ, smul_eq_mul, zero_add] at e
  have h : lee =ᶠ[𝓝 x] fun p => (slot p.1, ξ p.2) :=
    eventually_of_mem (launch_patch.isOpen.mem_nhds hx) fun _ => lee_launch
  exact ⟨e.reg.congr h, (dirDerivWithin_congr_near h v).trans e.eqn⟩

private lemma lead_t (hx : x ∈ launchPatch) : Along lee x (1, 0) hStar :=
  ⟨hStar_pos.ne', (cd_lee hx _).of_eq (by simp)⟩

private lemma lead_x (hx : x ∈ launchPatch) : Along lee x (0, 1) (dj x.2) :=
  ⟨dj_ne _, (cd_lee hx _).of_eq (by simp)⟩

omit [EmissionCurve] [Iced] in
private lemma chain_base {f g} (h : sail.Base f g) (hx : x ∈ launchPatch)
    {d c} (p : Along lee x d c) :
    Packet.ev (lee x) (Packet.pd d f) = (c : 𝓒)⁻¹ • Packet.ev x (Packet.pd d g) :=
  p.pd (lee_mem hx.1) hx.1
    (eventually_of_mem (launch_patch.isOpen.mem_nhds hx) fun _ hz => h _ hz)

variable {f : SingleStress.Volume} {g : Fleet} (b : Block) (i : Strip) {y q : 𝓡}

omit [EmissionCurve] [Iced] in
private lemma layer_ev (h : sail.Layer f g) (hx : x ∈ launchPatch)
    (hy : y ∈ yBand.dom) (hq : q ∈ qBand.dom) :
    Packet.ev ((lee x, y), q) (f b i) = Packet.ev ((x, y), q) (g b i) :=
  h x hx b i y hy q hq

omit [EmissionCurve] [Iced] in
private lemma chain_layer (h : sail.Layer f g) (hx : x ∈ launchPatch)
    (hy : y ∈ yBand.dom) (hq : q ∈ qBand.dom)
    {d c} (lead : Along lee x d c) (w) (hw : c * w = w) :
    Packet.ev ((lee x, y), q) (Packet.pd ((d, 0), w) (f b i)) =
      (c : 𝓒)⁻¹ • Packet.ev ((x, y), q) (Packet.pd ((d, 0), w) (g b i)) := by
  have j := HasRegularDerivAlongAt.id (x := ((x, y), q)) (v := ((d, 0), w))
  have p : Along (pastQ rewind) ((x, y), q) ((d, 0), w) c :=
    ⟨lead.1, (((lead.2.comp j.fst.fst).prod j.fst.snd).prod j.snd).of_eq (by simp [hw])⟩
  refine p.pd ⟨⟨lee_mem hx.1, hy⟩, hq⟩ ⟨⟨hx.1, hy⟩, hq⟩ ?_
  have open_ := (launch_patch.isOpen.prod yBand.tile.isOpen).prod qBand.tile.isOpen
  exact eventually_of_mem (open_.mem_nhds ⟨⟨hx, hy⟩, hq⟩) fun _ hz =>
    layer_ev b i h hz.1.1 hz.1.2 hz.2

private lemma chain_q (h : sail.Layer f g) (hx : x ∈ launchPatch)
    (hy : y ∈ yBand.dom) (hq : q ∈ qBand.dom) :
    Packet.ev ((lee x, y), q) (Packet.pd (0, 1) (f b i)) =
      Packet.ev ((x, y), q) (Packet.pd (0, 1) (g b i)) := by
  have p : Along lee x 0 1 := ⟨one_ne_zero, (cd_lee hx _).of_eq (by simp)⟩
  simpa only [RingHom.map_one, inv_one, one_smul] using! chain_layer b i h hx hy hq p 1 (one_mul _)

/-- The reading `sail` on the launch patch respects differentiation
with change of units and meridian coordinate. This applies to any two
fields in agreement through that coordinate change, by chain rule. -/
lemma sail_scales [EmissionCurve.Props] [MovingLoop.Room] [PagesTheory] : sail.Scales units where
  patch := launch_patch
  valid := fun _ hx => lee_mem hx.1
  len := len_ne
  time := time_ne
  inv := fun _ _ => congrArg _ J_inv
  dt_J := fun _ _ => congrArg _ dt_J
  da_J := fun _ _ => congrArg _ (da_simple _)
  da_shift := fun _ _ => congrArg _ (da_simple _)
  dt h x hx := by
    rw [page.ev_smul]
    exact chain_base h hx (lead_t hx)
  dx h x hx := by
    rw [RingHom.map_mul, Ji_ev hx.1, chip_mul]
    exact chain_base h hx (lead_x hx)
  da h x hx := pkt_da (h x hx)
  dtL h x hx b i y hy q hq := by
    rw [page.lev_smul]
    exact chain_layer b i h hx hy hq (lead_t hx) 0 (mul_zero _)
  dxL h x hx b i y hy q hq := by
    rw [RingHom.map_mul, Page.lev_lift _ _ _ hx.1 hy hq, Ji_ev hx.1, chip_mul]
    exact chain_layer b i h hx hy hq (lead_x hx) 0 (mul_zero _)
  daL h x hx b i y hy q hq := pkt_da (layer_ev b i h hx hy hq)
  dq h x hx b i y hy q hq := chain_q b i h hx hy hq

end Differentiate

/-! ### Readings at layer sites -/

open Memory (TZ TZYQ)

section
variable [Scale] [Params] [FarApart]

/-- A valid site; we compare readings here (in flight units)
and there (in old charging units). -/
structure Seat extends Site where
  ok : toSite.coord ∈ SpanQ.dom

namespace Seat

variable (s : Seat)

lemma mem : s.pos ∈ whole := s.ok.1.1

def here := page.lev s.pos s.b s.i s.y s.q

lemma here_eq (f) : s.here f = Packet.ev s.coord (f s.b s.i) := pkt_lev ..

variable [MovingLoop] [MovingLoop.Wind] [Floe]

def there := SingleStress.page.lev (lee s.pos) s.b s.i s.y s.q

lemma there_eq (f) : s.there f = Packet.ev (pastQ rewind s.coord) (f s.b s.i) :=
  SingleStress.lev ..

lemma same {u} (hs : s.pos ∈ u) {f g} (h : (pull u).Layer f g) : s.there f = s.here g :=
  h _ hs _ _ _ s.ok.1.2 _ s.ok.2

variable [PagesTheory]

omit [MovingLoop] [MovingLoop.Wind] [Floe] in
lemma here_smul (z : 𝓒) (f) : s.here (z • f) = z • s.here f :=
  page.lev_smul ..

omit [MovingLoop] [MovingLoop.Wind] [Floe] in
lemma here_lift (f) : s.here (page.lift f) = page.ev s.pos f :=
  Page.lev_lift _ _ _ s.mem s.ok.1.2 s.ok.2

lemma there_lift (f) : s.there (SingleStress.page.lift f) = SingleStress.page.ev (lee s.pos) f :=
  Page.lev_lift _ _ _ (lee_mem s.mem) s.ok.1.2 s.ok.2

end Seat

variable [MovingLoop] [MovingLoop.Wind] [Floe] [EmissionCurve] [Iced]

omit [FarApart] in
lemma lee_add (x) : lee (x + EmissionCurve.per • Frame.ez) = lee x + Frame.ez := by
  simp [lee, past, Frame.ez_base, ξ_add]

end

/-! ## Carrying the solution -/

-- Preparations for admissible charging ticket.

wvariable SingleStress.EulerLaw PedalLaw EngineLaw EngineSpec
variable {n : ThroughLayer.Note}

abbrev sheet (n : ThroughLayer.Note) := SingleStress.story (ticket n)
abbrev picture (n : ThroughLayer.Note) := SingleStress.pic (ticket n)
abbrev seaLoad (n : ThroughLayer.Note) := (perform (ticket n)).offer

omit [EngineLaw] [Play] [Riff] [EngineSpec] in
lemma checked (hn : n ∈ ThroughLayer.noteSet) : SingleStress.Exact (ticket n) :=
  SingleStress.EulerLaw.exact (admitted hn).valid

omit [MovingLoop.Wind] [Meter] [Cavity.Reference]
  [SingleStress.EulerLaw] [Play] [Riff] [EngineSpec] in
lemma seaLoad_valid (hn : n ∈ ThroughLayer.noteSet) : BankJump.Valid false (seaLoad n) :=
  (perform_lit (admitted hn).valid).offer_valid

omit [MovingLoop.Wind] [Meter] [Cavity.Reference]
  [SingleStress.EulerLaw] [Play] [Riff] [EngineSpec] in
lemma seaLoad_rig : RigOn seaLoad ThroughLayer.noteSet :=
  fun _ hd hm => (perform_disc (ticket_rig hd hm)
    (fun _ hz => (admitted (hm _ hz)).valid)).offer

omit [Cavity.Reference] [SingleStress.EulerLaw] in
lemma hear_eq (hn : n ∈ ThroughLayer.noteSet) (b i f) {x} (hx : x ∈ plain.dom) :
    Packet.ev x ((logbook n b i).hear b i f) =
      Packet.ev (x, (dial b i).angle (logbook n b i).note.phase x) f :=
  (dial b i).sample_apply
    (((perform_lit (admitted hn).valid).work b i).price.phase_le) f hx

-- Steadiness by comparison of connected data, so analytic even
-- after sampling the phase.
private lemma sheet_rig : RigOn sheet ThroughLayer.noteSet := by
  intro p hp hm
  apply SingleStress.EulerLaw.disc (ticket_rig hp hm)
    (fun _ hz => (admitted (hm _ hz)).valid)
  intro z hz b i
  apply ((admitted (hm z hz)).phase_sub
    (admitted (hm 0 (by simp))) b i).trans
  trop []

/-! ### Tale in new frame -/

wvariable Iced EmissionCurve.Props MovingLoop.Room
variable [PagesTheory]

/-- Raw recut for layer fields (similarly `catchLine` on the rim). -/
def haul (f : SingleStress.Volume) : Fleet :=
  fun b i => Packet.recut SpanQ (pastQ rewind) (f b i)

def catchLine (f : SingleStress.Leaf) : Base :=
  Packet.recut win.slab lee f

def rim (r : Rim SingleStress.Leaf) : Rim Base :=
  .mk (units.len⁻¹ • (catchLine r.h - units.shift))
    ((units.speed^2)⁻¹ • catchLine r.p)

/-- Recut the fields for the new frame. Some entries here need no
recut; in particular the vertical-label speed has already vanished
in the quiet window. -/
def ferry (f : Story SingleStress.Leaf SingleStress.Volume) : Tale :=
  .mk (.mk (units.time • (page.lift units.Ji * haul f.film.u)) 0 0
      ((units.len^3)⁻¹ • (page.lift units.J * haul f.film.m))
      (units.len⁻¹ • (haul f.film.h - page.lift units.shift))
      ((units.speed^2)⁻¹ • haul f.film.p))
    (.mk 0 1 0 (units.len • haul f.thread.k))
    (rim f.inner) (rim f.outer)

/-- Launch story in flight frame. -/
def tale (n : ThroughLayer.Note) := ferry (sheet n)

omit [Choir] [Protocol] [Meter] [BankJump] [Engine] [Cavity.Reference] [SingleStress.EulerLaw]
  [Pedal] [Capacity] [Score] [PedalLaw] [EngineLaw] [Play] [Riff] [EngineSpec] in
private lemma ferry_back (f : Story SingleStress.Leaf SingleStress.Volume) :
    units.story page (ferry f) =
    .mk (.mk (haul f.film.u) 0 0 (haul f.film.m) (haul f.film.h) (haul f.film.p))
      (.mk 0 1 0 (haul f.thread.k))
      (f.inner.via catchLine) (f.outer.via catchLine) := by
  have ji : page.lift units.J * page.lift units.Ji = 1 := by
    rw [← page.lift_mul, J_inv, page.lift_one]
  have v := speed_ne
  unfold UnitsOf.speed at v
  dsimp only [UnitsOf.story, UnitsOf.film, UnitsOf.thread, UnitsOf.height, UnitsOf.rim,
    UnitsOf.speed, ferry, rim, Story.mk, Story.film, Story.thread, Story.inner, Story.outer,
    Film.mk, Film.u, Film.v, Film.w, Film.m, Film.h, Film.p,
    Thread.mk, Thread.wx, Thread.wa, Thread.wq, Thread.k,
    Rim.mk, Rim.h, Rim.p, Rim.via, UnitsOf.via]
  simp only [smul_zero, mul_zero, smul_inv_smul₀ len_ne, sub_add_cancel,
    smul_inv_smul₀ (pow_ne_zero _ v), inv_smul_smul₀ len_ne,
    mul_smul_comm, inv_smul_smul₀ time_ne, smul_inv_smul₀ (pow_ne_zero _ len_ne),
    ← mul_assoc, ji, (mul_comm ..).trans ji, one_mul]

wvariable Choir.Law LayoutBounds SkylineLaw Calibrated
variable [Memory.Theory]

omit [PagesTheory] [Cavity.Reference] [SingleStress.EulerLaw] in
/-- Any layer packet admitting a lift is admissible for recutting:
probe-control of its coefficients along the return map. -/
lemma layer_adapts (hn : n ∈ ThroughLayer.noteSet) {f} (hf : SingleStress.Lift (ticket n) f) (b i) :
    Packet.Adapts SpanQ (pastQ rewind) (f b i) := by
  obtain ⟨e, ce, he⟩ := hf.extension b i
  refine .of_fits fun j => layer_fit (latched b i hn) ce j (f b i j).reg ?_
  intro z hz
  rw [he]
  exact DFunLike.congr_fun (hear_eq hn b i _ hz) j

omit [Choir] [Protocol] [Meter] [BankJump] [Engine] [Cavity.Reference]
  [SingleStress.EulerLaw] [Pedal] [Capacity] [Score] [PedalLaw] [EngineLaw] [Play]
  [Riff] [EngineSpec] [PagesTheory] [Skyline] [Choir.Law] [Layout] [LayoutBounds]
  [ChargingGeometry.Selected] [SkylineLaw] [Calibrated] [Memory.Theory] in
private lemma clean_adapts {f} (hf : Clean false f) :
    Packet.Adapts win.slab lee (SingleStress.simple f) := by
  have fit := skin_fit hf.toSilk
  refine ⟨Pack.single 0 (TrigonometricField.of _ fit), fun x hx => ?_⟩
  rw [Packet.ev_single, TrigonometricField.of_apply _ _ hx]
  exact (SingleStress.simple_eval _ (lee_skin hx)).symm

omit [EngineLaw] [Play] [Riff] [EngineSpec] [PagesTheory] [Skyline] [Choir.Law] [Layout]
  [LayoutBounds] [ChargingGeometry.Selected] [SkylineLaw] [Calibrated] [Memory.Theory] in
private lemma height_adapts (hn : n ∈ ThroughLayer.noteSet) (i) :
    Packet.Adapts win.slab lee ((sheet n).rim i).h := by
  rw [sheet, (checked hn).rise]
  exact clean_adapts ((checked hn).rise_clean i)

omit [EngineLaw] [Play] [Riff] [EngineSpec] [PagesTheory] [Skyline] [Choir.Law] [Layout]
  [LayoutBounds] [ChargingGeometry.Selected] [SkylineLaw] [Calibrated] [Memory.Theory] in
private lemma pressure_adapts (hn : n ∈ ThroughLayer.noteSet) (i) :
    Packet.Adapts win.slab lee ((sheet n).rim i).p := by
  obtain ⟨f, hf, e⟩ := (checked hn).rim_p i
  rw [sheet, e]
  exact clean_adapts hf

/-- The launch story agrees exactly with the old charging solution,
with units changed back and the clock rewound as needed. -/
lemma link {s} (hs : s ⊆ whole) (hn : n ∈ ThroughLayer.noteSet) :
    (pull s).StoryRel (sheet n) (units.story page (tale n)) := by
  have layer {f} (hf : SingleStress.Lift (ticket n) f) : (pull s).Layer f (haul f) :=
    fun x hx b i y hy q hq =>
      ((layer_adapts hn hf b i).ev (x := ((x, y), q)) ⟨⟨hs hx, hy⟩, hq⟩).symm
  have rim (i) : (pull s).RimRel ((sheet n).rim i) (((sheet n).rim i).via catchLine) :=
    ⟨fun _ hx => ((height_adapts hn i).ev (hs hx)).symm,
     fun _ hx => ((pressure_adapts hn i).ev (hs hx)).symm⟩
  have e := checked hn
  have w : (pull s).Layer (sheet n).film.w 0 := by
    refine pull_layer.mpr fun x hx b i y hy q hq => ?_
    have h := e.late _ ⟨lee_mem (hs hx), (lee_quiet (hs hx)).still.ge⟩ b i y hy q hq
    rw [RingHom.map_zero] at h ⊢
    exact h
  rw [tale, ferry_back]
  exact ⟨⟨layer e.lift_u, .zero, w, layer e.lift_m, layer e.lift_h, layer e.lift_p⟩,
    ⟨.zero, .one, .zero, layer e.lift_k⟩, rim .inner, rim .outer⟩

lemma sail_link (hn : n ∈ ThroughLayer.noteSet) :
    sail.StoryRel (sheet n) (units.story page (tale n)) :=
  link (fun _ hx => hx.1) hn

omit [Choir] [Protocol] [Meter] [BankJump] [Engine] [Cavity.Reference] [SingleStress.EulerLaw]
  [Pedal] [Capacity] [Score] [PedalLaw] [EngineLaw] [Play] [Riff] [EngineSpec] [EmissionCurve]
  [Iced] [EmissionCurve.Props] [MovingLoop.Room] [PagesTheory] [Skyline] [Choir.Law] [Layout]
  [LayoutBounds] [ChargingGeometry.Selected] [SkylineLaw] [Calibrated] [Memory.Theory] in
lemma maps_back : MapsTo (pastQ rewind) SpanQ.dom mike.dom :=
  fun _ hx => ⟨⟨lee_mem hx.1.1, hx.1.2⟩, hx.2⟩

omit [PagesTheory] [Cavity.Reference] [SingleStress.EulerLaw] in
private lemma haul_rig {f : ThroughLayer.Note → SingleStress.Volume}
    (d : RigOn f ThroughLayer.noteSet)
    (lift : ∀ n ∈ ThroughLayer.noteSet, SingleStress.Lift (ticket n) (f n)) :
    RigOn (fun n => haul (f n)) ThroughLayer.noteSet :=
  .pi fun b => .pi fun i => Packet.Adapts.rigOn maps_back ((d.apply b).apply i)
    (fun _ hn => layer_adapts hn (lift _ hn) b i)

omit [PagesTheory] [Skyline] [Choir.Law] [Layout] [LayoutBounds]
  [ChargingGeometry.Selected] [SkylineLaw] [Calibrated] [Memory.Theory] in
private lemma rim_rig (i) :
    RigOn (fun n => rim ((sheet n).rim i)) ThroughLayer.noteSet := by
  have d : RigOn (fun n => (sheet n).rim i) ThroughLayer.noteSet := by
    cases i
    · exact sheet_rig.snd.fst
    · exact sheet_rig.snd.snd
  have maps : MapsTo lee whole ear.dom := fun _ => lee_mem
  unfold rim Rim.mk
  exact .prodMk
    (.smul (.const _) (.sub
      (Packet.Adapts.rigOn maps d.fst fun _ hn => height_adapts hn i) (.const _)))
    (.smul (.const _) (Packet.Adapts.rigOn maps d.snd fun _ hn => pressure_adapts hn i))

omit [PagesTheory] in
lemma tale_rig : RigOn tale ThroughLayer.noteSet := by
  have d := sheet_rig.fst
  have u := haul_rig d.fst.fst.fst fun _ hn => (checked hn).lift_u
  have m := haul_rig d.fst.snd.fst fun _ hn => (checked hn).lift_m
  have h := haul_rig d.fst.snd.snd.fst fun _ hn => (checked hn).lift_h
  have p := haul_rig d.fst.snd.snd.snd fun _ hn => (checked hn).lift_p
  have k := haul_rig d.snd.snd.snd fun _ hn => (checked hn).lift_k
  unfold tale ferry Story.mk Film.mk Thread.mk
  refine .prodMk (.prodMk ?_ ?_) (.prodMk (rim_rig .inner) (rim_rig .outer))
  · exact .prodMk (.prodMk (.smul (.const _) (.mul (.const _) u)) (.const _))
      (.prodMk (.smul (.const _) (.mul (.const _) m))
        (.prodMk (.smul (.const _) (.sub h (.const _))) (.smul (.const _) p)))
  · exact .prodMk (.const _) (.prodMk (.const _) (.smul (.const _) k))

/-! ### Getting underway -/

lemma velocity (hn : n ∈ ThroughLayer.noteSet) :
    sail.TripL (SingleStress.V (ticket n)) (units.speed • page.velocity wall (tale n).film) := by
  rw [SingleStress.V_eq]
  exact sail_scales.velocity sail_wall (sail_link hn).film

section Laws

wvariable ProtocolLaw

/-- Tension coefficient in terminal units. -/
abbrev towrope (n : ThroughLayer.Note) := ThroughLayer.stringVol win.slab n.stress

omit [MovingLoop] [MovingLoop.Wind] [Choir] [Protocol] [Meter] [BankJump] [Engine]
  [Cavity.Reference] [SingleStress.EulerLaw] [Pedal] [Score] [PedalLaw] [EngineLaw] [Play]
  [Riff] [EngineSpec] [Floe] [EmissionCurve] [Iced] [EmissionCurve.Props] [MovingLoop.Room]
  [PagesTheory] [Choir.Law] [LayoutBounds] [Calibrated] [Memory.Theory] [ProtocolLaw] in
lemma towrope_rig : RigOn towrope ThroughLayer.noteSet :=
  fun _ hp _ => ThroughLayer.stringVol_disc hp.fst.fst.snd.snd

omit [Choir] [Protocol] [Meter] [BankJump] [Engine] [Cavity.Reference] [SingleStress.EulerLaw]
  [Pedal] [Capacity] [Score] [PedalLaw] [EngineLaw] [Play] [Riff] [EngineSpec] [EmissionCurve]
  [Iced] [EmissionCurve.Props] [MovingLoop.Room] [PagesTheory] [Choir.Law] [Layout] [LayoutBounds]
  [ChargingGeometry.Selected] [SkylineLaw] [Calibrated] [Memory.Theory] [ProtocolLaw] in
private lemma rope_grade (σ b i q) :
    units.accel * (ThroughLayer.string σ b i q : 𝓒) =
      σ * (Skyline.thread b i q : 𝓒)^2 := by
  change units.speed * (hStar : 𝓒)⁻¹ * _ = _
  rw [speed_eq, ← div_eq_mul_inv, ← map_div₀, ← RingHom.map_mul, ThroughLayer.string,
    ← mul_assoc, ChamberSolution.accel_mul, RingHom.map_mul, RingHom.map_pow]

omit [Meter] [BankJump] [Engine] [Cavity.Reference] [SingleStress.EulerLaw] [Score] [PedalLaw]
  [EngineLaw] [Play] [Riff] [EngineSpec] [EmissionCurve] [Iced] [EmissionCurve.Props]
  [MovingLoop.Room] [Choir.Law] [LayoutBounds] [Calibrated] [Memory.Theory] in
private lemma rope_load (n) :
    sail.Layer (SingleStress.weight (ticket n)) (units.accel • towrope n) := by
  apply pull_layer.mpr
  intro x hx b i y hy q hq
  have h : ((lee x, y), q) ∈ plain.dom := ⟨⟨lee_skin hx.1, hy⟩, hq⟩
  have k : ((x, y), q) ∈ SpanQ.dom := ⟨⟨hx.1, hy⟩, hq⟩
  rw [page.lev_smul, SingleStress.lev, pkt_lev, towrope, ThroughLayer.stringVol_spec _ _ _ k,
    SingleStress.weight]
  change n.stress • Packet.ev _ _ = units.accel • chip (ThroughLayer.string n.stress b i q)
  rw [audible_apply _ h, thread_apply _ _ h, ← chip_mul, ← RingHom.map_mul, rope_grade,
    RingHom.map_mul, chip_mul, algebraMap_smul]

lemma tale_laws (hn : n ∈ ThroughLayer.noteSet) :
    page.Laws launchPatch wall (towrope n) (tale n) :=
  sail_scales.laws sail_scales.valid sail_wall (sail_link hn) (rope_load n) (checked hn).laws

end Laws

/-! ## Velocity and density -/

section

omit [Choir] [Protocol] [Meter] [BankJump] [Engine] [Cavity.Reference] [SingleStress.EulerLaw]
  [Pedal] [Capacity] [Score] [PedalLaw] [EngineLaw] [Play] [Riff] [EngineSpec] [EmissionCurve.Props]
  [MovingLoop.Room] [PagesTheory] [Skyline] [Choir.Law] [Layout] [LayoutBounds]
  [ChargingGeometry.Selected] [SkylineLaw] [Calibrated] [Memory.Theory] [FarApart] in
private lemma past_add (x : TZYQ) :
    pastQ rewind (x + EmissionCurve.per • Frame.ez) = pastQ rewind x + Frame.ez := by
  simpa [pastQ, Frame.ez_prod] using lee_add x.1.1

omit [Cavity.Reference] [SingleStress.EulerLaw] [EmissionCurve.Props] [MovingLoop.Room] [PagesTheory]
  [Skyline] [Choir.Law] [ChargingGeometry.Selected] [SkylineLaw] [Calibrated] [Memory.Theory] in
private lemma there_read (hn : n ∈ ThroughLayer.noteSet) (s : Seat) (hs : s.pos ∈ launchPatch)
    (f : Reel → Echo) (l) :
    s.there (SingleStress.read (ticket n) f) l =
      sample s.b s.i n (f (logbook n s.b s.i)) l 1 s.coord := by
  rw [Seat.there_eq, sample, cross, pickUp_one]
  · exact DFunLike.congr_fun (hear_eq hn s.b s.i _ (maps_back s.ok)) l
  · exact rewind_launch hs.2.le

-- Velocity and density have parallel factorizations. Each is the
-- product of a fixed rail symbol, a scalar, and a charging reading
-- (itself a scalar times a sample).
section Fare
variable (c : 𝓒) {F : TrigonometricField win.slab} {a A} (v : Skin) (f : Reel → Echo)
  (μ : TZYQ → 𝓒) (d : 𝓒)

variable (hn : n ∈ ThroughLayer.noteSet) (st : EmissionCurve.Stamp F a A)
  (lift : SingleStress.Lift (ticket n) (SingleStress.ink v * SingleStress.read (ticket n) f))
  (factor : ∀ s : Seat, c * (a s.pos.2 : 𝓒) * v (lee s.pos) = μ s.coord / d)
include hn st lift factor

omit [Cavity.Reference] [SingleStress.EulerLaw] in
private lemma fare_coeff (s : Seat) (hs : s.pos ∈ launchPatch) (l) :
    s.here (c • (page.lift (Pack.single 0 F) *
      haul (SingleStress.ink v * SingleStress.read (ticket n) f))) l =
      μ s.coord * sample s.b s.i n (f (logbook n s.b s.i)) l 1 s.coord / d := by
  have ink : s.there (SingleStress.ink v) = chip (v (lee s.pos)) :=
    (s.there_eq _).trans (SingleStress.ink_eval _ _ _ (maps_back s.ok))
  have same {w} (hw : SingleStress.Lift (ticket n) w) : s.here (haul w) = s.there w := by
    rw [Seat.here_eq, Seat.there_eq]
    exact (layer_adapts hn hw _ _).ev s.ok
  rw [Seat.here_smul, RingHom.map_mul, Seat.here_lift, glimpse st s.mem, same lift,
    RingHom.map_mul, ink, chip_mul, chip_mul, smul_smul, smul_smul, factor s,
    Pack.smul_apply, there_read hn s hs, smul_eq_mul, div_mul_eq_mul_div]

-- Given a memory estimate on the expected formula for the coefficient
-- (less its background), deduce the desired budget on launch. We use
-- the rail symbol here to take care of reality and periodicity.
omit [Cavity.Reference] [SingleStress.EulerLaw] in
private lemma paid {g B} (hg : Aboard whole g B) (cr : star c = c) {C}
    (fee : ∀ b i x, x ∈ SpanQ.dom → ∀ l, Earn b i x l
      (fun z => μ z * sample b i n (f (logbook n b i)) l 1 z / d - g b i l z)
      (C (spot b i x))) :
    Aboard launchPatch
      (c • (page.lift (Pack.single 0 F) * haul
        (SingleStress.ink v * SingleStress.read (ticket n) f)) - g)
      C := by
  have r : Aboard whole (page.lift (Pack.single 0 F)) _ := (stamp st).lift.earn 0 (by simp)
  constructor
  · have h {w} (hw : SingleStress.Lift (ticket n) w) : star (haul w) = haul w := by
      funext b i
      exact (layer_adapts hn hw b i).real (congrFun (congrFun hw.real b) i)
    exact IsSelfAdjoint.sub (IsSelfAdjoint.smul cr (IsSelfAdjoint.mul r.real (h lift))) hg.real
  · intro b i
    have p := (layer_adapts hn lift b i).periodic maps_back past_add (lift.periodic b i)
    exact (((r.periodic b i).mul p).smul c).sub (hg.periodic b i)
  · intro t ht
    refine ⟨ht.2, fun l => (fee t.b t.i t.coord ht.2 l).congr ?_⟩
    filter_upwards [SpanQ.isOpen.mem_nhds ht.2,
      continuous_fst.fst.continuousAt (launch_patch.isOpen.mem_nhds ht.1)] with x hx hl
    have e := fare_coeff c v f μ d hn st lift factor ⟨spot t.b t.i x, hx⟩ hl l
    rw [Seat.here_eq] at e
    exact congrArg (· - g t.b t.i l x) e

end Fare

open MovingLoop in
omit [Choir] [Protocol] [Meter] [BankJump] [Engine] [Cavity.Reference] [SingleStress.EulerLaw]
  [Pedal] [Capacity] [Score] [PedalLaw] [EngineLaw] [Play] [Riff] [EngineSpec]
  [EmissionCurve] [Iced] [EmissionCurve.Props] [PagesTheory] [Skyline] [Choir.Law] [Layout]
  [LayoutBounds] [ChargingGeometry.Selected] [SkylineLaw] [Calibrated] [Memory.Theory] in
private lemma factors (s : Seat) :
    hStar * (dj s.pos.2)⁻¹ * (g (lee s.pos))⁻¹ = ratio (ξ s.pos.2) / vStar ∧
    (rStar^3)⁻¹ * dj s.pos.2 * g (lee s.pos) = (ratio (ξ s.pos.2))⁻¹ / rStar^2 := by
  have e : g (lee s.pos) = g (ChargingGeometry.calm, ξ s.pos.2) :=
    (lee_quiet s.mem).still.rest.g _
  have q : dj s.pos.2 * g (lee s.pos) = rStar / ratio (ξ s.pos.2) := by
    rw [e, dj, ratio, ← div_div, div_mul_cancel₀ _ (g_pos _).ne']
    exact (div_div_eq_mul_div ..).symm
  constructor
  · rw [mul_assoc, ← mul_inv, q, inv_div, ← mul_div_assoc, mul_comm]
    exact (div_div_eq_mul_div ..).symm
  · rw [mul_assoc, q, ← mul_div_assoc, pow_succ, mul_inv, mul_assoc,
      inv_mul_cancel₀ rStar_pos.ne', mul_one, div_eq_inv_mul, div_eq_mul_inv]

wvariable ScoreSpec

lemma u_aboard (hn : n ∈ ThroughLayer.noteSet) :
    Aboard launchPatch ((tale n).film.u - cruise) (fun _ => scalePowerNorm (-1.75)) := by
  refine paid hStar invG (·.v) scaleRatio vStar hn (symbol_inv.stamp _)
    (checked hn).lift_u (fun s => ?_) cruise_aboard (star_ofReal _)
    (fun _ _ _ hx => speed_earn hn hx)
  have e : invG (a := skin) (lee s.pos) = ((MovingLoop.g (lee s.pos))⁻¹ : 𝓡) :=
    (invG_apply (lee_skin s.mem)).trans (cOfReal_apply _)
  rw [e, ← RingHom.map_mul, ← RingHom.map_mul, (factors s).1, map_div₀]
  rfl

lemma m_aboard (hn : n ∈ ThroughLayer.noteSet) :
    Aboard launchPatch ((tale n).film.m - gratis n)
      (patches (fun _ => scalePowerNorm (-0.65)) (fun _ => scalePowerNorm (-1100))) := by
  refine paid (((rStar : 𝓒)^3)⁻¹) metric (·.note.D)
    (fun z => (scaleRatio z)⁻¹) ((rStar : 𝓒)^2) hn
    (symbol_dj.stamp _) (checked hn).lift_m (fun s => ?_)
    (background hn).budget (by rw [star_inv₀, star_pow, star_ofReal])
    (fun _ _ _ hx => mass_earn hn hx)
  have e : metric (a := skin) (lee s.pos) = MovingLoop.g (lee s.pos) :=
    metric_apply (lee_skin s.mem)
  rw [e, ← RingHom.map_pow, ← map_inv₀, ← RingHom.map_mul, ← RingHom.map_mul,
    (factors s).2, map_div₀, RingHom.map_pow, map_inv₀]
  rfl

end

/-! ## Height -/

lemma rimLink {s} (hs : s ⊆ whole) (hn : n ∈ ThroughLayer.noteSet) (i) :
    (pull s).RimRel ((sheet n).rim i) (units.rim ((tale n).rim i)) := by
  cases i
  · exact (link hs hn).inner
  · exact (link hs hn).outer

/-- The actual (real) scalar at the rim. -/
def level (n : ThroughLayer.Note) (i) (x : TZ) :=
  cre (SingleStress.rise (ticket n) i (lee x) - shift x.2) / rStar

omit [EmissionCurve] [Iced] [EmissionCurve.Props] [MovingLoop.Room] [PagesTheory]
  [Skyline] [Choir.Law] [Layout] [LayoutBounds] [ChargingGeometry.Selected]
  [SkylineLaw] [Calibrated] [Memory.Theory] [EngineLaw] [Play] [Riff] [EngineSpec] in
lemma level_old (hn : n ∈ ThroughLayer.noteSet) (i) {x} (hx : x ∈ whole) :
    oldHeight x.2 (level n i x) = Cavity.rise (seaLoad n) i (lee x) := by
  rw [oldHeight, level, mul_div_cancel₀ _ rStar_pos.ne',
    (checked hn).rise_at i (lee_skin hx), map_sub, cre_ofReal, cre_ofReal, sub_add_cancel]

private lemma level_ev (hn : n ∈ ThroughLayer.noteSet) (i) {x} (hx : x ∈ whole) :
    SingleStress.page.ev (lee x) ((sheet n).rim i).h =
      units.len • page.ev x ((tale n).rim i).h + chip (shift x.2) := by
  rw [pull_base.mp (rimLink subset_rfl hn i).h x hx]
  change page.ev _ (_ • _ + _) = _
  rw [RingHom.map_add, page.ev_smul, shift_ev hx]

lemma simple_level (hn : n ∈ ThroughLayer.noteSet) (i) :
    Packet.OfReal ((tale n).rim i).h (level n i) := by
  apply Packet.OfReal.of_ev
  intro x hx
  have rise : SingleStress.rise (ticket n) i (lee x) = oldHeight x.2 (level n i x) := by
    rw [level_old hn i hx]
    exact (checked hn).rise_at i (lee_skin hx)
  have e := level_ev hn i hx
  rw [sheet, (checked hn).rise] at e
  have g := e.symm.trans (SingleStress.simple_eval _ (lee_skin hx))
  rw [rise, oldHeight, RingHom.map_add, RingHom.map_mul,
    RingHom.map_add, RingHom.map_mul, chip_mul] at g
  exact smul_right_injective _ len_ne (add_right_cancel g)

omit [EmissionCurve.Props] [MovingLoop.Room] [PagesTheory] [Skyline]
  [Choir.Law] [Layout] [LayoutBounds] [ChargingGeometry.Selected] [SkylineLaw]
  [Calibrated] [Memory.Theory] [EngineLaw] [Play] [Riff] [EngineSpec] in
private lemma level_add (hn : n ∈ ThroughLayer.noteSet) (i) (x) :
    level n i (x + EmissionCurve.per • Frame.ez) = level n i x := by
  rw [level, level, lee_add, ((checked hn).rise_clean i).period]
  simp [Frame.ez_base, shift_periodic _]

lemma inner_plain (hn : n ∈ ThroughLayer.noteSet) :
    CylinderEvolution.Plain (tale n).inner.h (fun _ => scalePowerNorm (-0.85)) := by
  have s : Packet.OfReal (tale n).inner.h _ := simple_level hn .inner
  refine ⟨s.real, s.periodic (fun x _ _ => level_add hn .inner x), fun hx => ?_⟩
  rw [s.sole.single]
  refine .single_zero hx (.box (s.cjet hx ?_))
  have j := Calibrated.line (admitted hn) (lee_quiet hx)
  exact ((j.comp (glass hx).map).cre.div (.const rStar) rStar_pos.ne' le_rfl).mono (by trop [])

/-! Remaining thin even after the frame change. -/

lemma film_ev (hn : n ∈ ThroughLayer.noteSet) (s : Seat) :
    s.there (sheet n).film.h =
      units.len • s.here (tale n).film.h + chip (shift s.pos.2) := by
  have e : s.there (sheet n).film.h =
      s.here (units.len • (tale n).film.h + page.lift units.shift) :=
    s.same s.mem (link subset_rfl hn).film.h
  rw [e, RingHom.map_add, s.here_smul, s.here_lift, shift_ev s.mem]

private lemma inner_bound (hn : n ∈ ThroughLayer.noteSet) {x} (hx : x ∈ whole) :
    ‖page.ev x (tale n).inner.h‖ ≤ scalePowerNorm (-0.09) :=
  ((inner_plain hn).pays hx).ev.trans (by trop [])

private lemma h_bound (hn : n ∈ ThroughLayer.noteSet) (s : Seat) :
    ‖s.here (tale n).film.h‖ ≤ scalePowerNorm (-0.09) := by
  refine um_stay (inner_bound hn s.mem) ?_
  have h : ‖s.there ((sheet n).film.h - SingleStress.page.lift (sheet n).inner.h)‖ ≤
    scalePowerNorm (-1.1) :=
    (Page.norm_lev_le ..).trans (checked hn).thin
  have e := level_ev hn .inner s.mem
  rw [Story.rim, Story.rim] at e
  rw [RingHom.map_sub, film_ev hn, s.there_lift, e, add_sub_add_right_eq_sub, ← smul_sub,
    norm_smul] at h
  refine le_of_mul_le_mul_left ?_ (norm_pos_iff.mpr len_ne)
  apply h.trans
  change _ ≤ ‖(rStar : 𝓒)‖ * _
  trop []

private lemma layer_bound (hn : n ∈ ThroughLayer.noteSet) :
    ‖(tale n).film.h‖ ≤ scalePowerNorm (-0.09) := by
  refine norm_le_of_strip fun b i => Packet.norm_le_ev fun x hx => ?_
  have h := h_bound hn ⟨spot b i x, hx⟩
  rw [Seat.here_eq] at h
  exact h

private lemma rim_bound (hn : n ∈ ThroughLayer.noteSet) (i) :
    ‖((tale n).rim i).h‖ ≤ scalePowerNorm (-0.09) := by
  refine Packet.norm_le_ev fun x hx => ?_
  cases i
  · exact inner_bound hn hx
  · let s : Seat := ⟨⟨.outer, .rf, x, 0, Strip.rf.stop⟩,
      ⟨⟨hx, zero_mem_yBand⟩, Strip.rf.stop_mem⟩⟩
    have e : s.there (sheet n).film.h =
        SingleStress.page.ev (lee s.pos) ((sheet n).rim .outer).h :=
      ((checked hn).laws.mech.height _ (lee_mem hx)).outer
    rw [film_ev hn, level_ev hn _ s.mem] at e
    have h := h_bound hn s
    rw [smul_right_injective _ len_ne (add_right_cancel e)] at h
    exact h

/-! ## Fixing the branch -/

-- Exact strand factor identity transfers from charging.
private lemma radius (hn : n ∈ ThroughLayer.noteSet) (s : Seat) (hs : s.pos ∈ launchPatch) :
    s.here (page.r wall (tale n).film.h * (tale n).thread.k) = 1 := by
  have l := sail_link hn
  have g : sail.Layer (SingleStress.r (ticket n)) (units.len • page.r wall (tale n).film.h) :=
    sail_scales.r sail_wall l.film.h
  have k : sail.Layer (SingleStress.k (ticket n)) (units.len⁻¹ • (tale n).thread.k) := l.thread.k
  have e := g.mul k
  rw [smul_mul_assoc, mul_smul_comm, smul_inv_smul₀ len_ne, (checked hn).radius] at e
  exact (s.same hs e).symm.trans s.there.map_one

omit [Params] [FarApart] [MovingLoop] [MovingLoop.Wind] [Choir] [Protocol] [Meter]
  [BankJump] [Engine] [Cavity.Reference] [SingleStress.EulerLaw] [Pedal] [Capacity]
  [Score] [PedalLaw] [EngineLaw] [Play] [Riff] [EngineSpec] [Floe] [EmissionCurve] [Iced]
  [EmissionCurve.Props] [MovingLoop.Room] [PagesTheory] [Skyline] [Choir.Law] [Layout]
  [LayoutBounds] [ChargingGeometry.Selected] [SkylineLaw] [Calibrated] [Memory.Theory] in
private lemma near {H K : Pack Label 𝓒} {r n : 𝓒}
    (e : (chip r + H * chip n) * K = 1) (hr : 1 ≤ ‖r‖)
    (hn : ‖n‖ ≤ 1) (hH : ‖H‖ < 1) :
    ‖chip r * K - 1‖ < 1 := by
  have h : ‖1 - chip r * K‖ ≤ ‖H‖ * ‖chip r * K‖ := by
    rw [← e, add_mul, add_sub_cancel_left, mul_assoc, chip_mul, chip_mul]
    refine norm_mul_le_of_le le_rfl ?_
    rw [norm_smul, norm_smul]
    exact mul_le_mul_of_nonneg_right (hn.trans hr) (norm_nonneg _)
  rw [← um_eq_rel hH h, norm_one, mul_one] at h
  exact (um_symm h).trans_lt hH

omit [Params] [Scale] [FarApart] [MovingLoop] [MovingLoop.Wind] [Choir] [Protocol] [Meter]
  [BankJump] [Engine] [Cavity.Reference] [SingleStress.EulerLaw] [Pedal] [Capacity]
  [Score] [PedalLaw] [EngineLaw] [Play] [Riff] [EngineSpec] [Floe] [EmissionCurve] [Iced]
  [EmissionCurve.Props] [MovingLoop.Room] [PagesTheory] [Skyline] [Choir.Law] [Layout]
  [LayoutBounds] [ChargingGeometry.Selected] [SkylineLaw] [Calibrated] [Memory.Theory] in
private lemma reachable : scalePowerNorm (-0.09) < Column.reach := by
  unfold Column.reach
  trop []

lemma rim_reach (hn : n ∈ ThroughLayer.noteSet) (i) : ‖((tale n).rim i).h‖ < Column.reach :=
  (rim_bound hn i).trans_lt reachable

lemma branch (hn : n ∈ ThroughLayer.noteSet) : reel.Branch page launchPatch (tale n) := by
  have lt := reachable.trans Column.reach_lt_one
  refine ⟨fun i => (rim_bound hn i).trans_lt lt, (layer_bound hn).trans_lt lt, ?_⟩
  intro x hx b i y hy q hq
  let s : Seat := ⟨⟨b, i, x, y, q⟩, ⟨⟨hx.1, hy⟩, hq⟩⟩
  let H := (tale n).film.h
  let K := (tale n).thread.k
  have e : s.here ((page.lift wall.R + H * page.lift wall.nr) * K) = 1 :=
    radius hn s hx
  simp only [RingHom.map_mul, RingHom.map_add, s.here_lift, R_ev s.mem, nr_ev s.mem] at e
  change ‖s.here (page.lift wall.R * K - 1)‖ < _
  rw [RingHom.map_sub, RingHom.map_mul, s.here_lift, R_ev s.mem, RingHom.map_one]
  exact near e (by rw [norm_algebraMap']; exact EmissionCurve.one_le_r _)
    (by rw [norm_algebraMap']; exact (EmissionCurve.jet_nr _).norm) ((h_bound hn s).trans_lt lt)

end HarmonicTransfer.Seam

end

end OAI.MathematicalPhysics.NavierStokes
