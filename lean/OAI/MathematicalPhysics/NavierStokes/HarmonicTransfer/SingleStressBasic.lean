module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ChamberSolution.Report
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Cavity.Frame
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Cavity.Vacuum
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Pages
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Report
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Relations
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.PlayingChargingSolverWithReserves
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ThroughLayer.Note


open OAI.Analysis.AsymptoticField.AnalyticDisc OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer.SingleStress

open Analysis.AsymptoticField Set LayerCharging
open scoped FastPack

variable [Scale] [Params] [FarApart]

section
open FiberEquations

/-! ## Rings

`Leaf` for surface fields, `Volume` for interior fields. Packets encoding
angular dependence (here axisymmetric), *after* phase sampling.
Volume points are indexed by block and strip, point of a vertical tile of
the slab, and the skin point (time and longitudinal coordinate).
-/

abbrev Leaf := Packet ear
abbrev Volume := Stack Sound

namespace Fast

-- Specialized instance cache over FastPack, aligning especially
-- with the instance path in Page (over NormedCommRing).
attribute [local instance] FastPack.normedStarGroupForall

fast_pack Volume
fast_instances Leaf [NormedCommRing]

@[reducible] scoped instance (priority := high) :
    @NormedAlgebra 𝓒 Volume _
      (@SeminormedCommRing.toSeminormedRing _ NormedCommRing.toSeminormedCommRing) :=
  inferInstance

@[reducible] scoped instance (priority := high) :
    @NormedAlgebra 𝓒 Leaf _
      (@SeminormedCommRing.toSeminormedRing _ NormedCommRing.toSeminormedCommRing) :=
  inferInstance

end Fast
open scoped Fast

/-- Chronicle calculus for these rings. -/
def page : Page SkinPt Leaf Volume (Pack Label 𝓒) :=
  pktSample ear earY earQ (1, 0) (0, 1)

theorem page_sound [PagesTheory] : page.Sound :=
  pktSample_sound _ rfl rfl _ _

theorem lev (f : Volume) (x b i y q) :
    page.lev x b i y q f = Packet.ev ((x, y), q) (f b i) :=
  stripHom_apply ..

/-- Plain fields (trivial packet label). -/
def simple : Skin →L[𝓒] Leaf :=
  (Pack.singleL 𝓒 0).comp earCast

/-- Plain fields without vertical dependence. -/
def ink : Skin →L[𝓒] Volume :=
  page.lift.comp simple

theorem simple_eq (f : Skin) : simple f = Pack.single 0 (fromSkin f) := rfl

theorem simple_eval (f : Skin) {x} (hx : x ∈ skin.dom) :
    Packet.ev x (simple f) = Pack.embed (f x) := by
  rw [simple_eq, Packet.ev_single, fromSkin_apply (a := ear) f hx]
  rfl

theorem eval_lift (f : Leaf) (b i) {x} (hx : x ∈ mike.dom) :
    Packet.ev x (page.lift f b i) = Packet.ev (point x) f := by
  apply Pack.ext; intro j
  change TrigonometricField.fst (TrigonometricField.fst (f j)) x = _
  rw [TrigonometricField.fst_apply _ hx, TrigonometricField.fst_apply _ hx.1]
  rfl

theorem ink_eval (f : Skin) (b i) {x} (hx : x ∈ mike.dom) :
    Packet.ev x (ink f b i) = Pack.embed (f (point x)) :=
  (eval_lift (simple f) b i hx).trans (simple_eval f hx.1.1)

/-! ### Mouths: restrictions to a face (even in its collar) -/

structure Mouth where
  F : Face
  e : 𝓡
  hy : F.y ∈ yBand.dom
  he : ‖e‖ ≤ qBand.margin

namespace Mouth
variable (j : Mouth)

abbrev pt (x) := j.F.pt x j.e

def cell (b : Block) (i : Strip) : Volume →L[𝓒] Sound :=
  let u : Volume →L[𝓒] Strip → Sound := ContinuousLinearMap.proj b
  let v : (Strip → Sound) →L[𝓒] Sound := ContinuousLinearMap.proj i
  v.comp u

theorem maps : ear.Maps mike j.pt :=
  (Tile.Maps.id.prodMk (Tile.Maps.const (show j.F.y ∈ earY.dom from j.hy))).prodMk
    (Tile.Maps.const (show j.F.atQ j.e ∈ earQ.dom from j.F.atQ_mem j.he))

def lip : Volume →L[𝓒] Leaf :=
  (Pack.map (TrigonometricField.pull j.maps)).comp (cell j.F.block j.F.strip)

end Mouth

/-- The mouths at the two banks. -/
def endpt : Side → Mouth
  | .inner => ⟨.first, 0, zero_mem_yBand, Face.center_mem⟩
  | .outer => ⟨.last, 0, zero_mem_yBand, Face.center_mem⟩

/-! ## Reading the performance

Interpretations for actual solutions. Compare II A4.1, in our charging
(slot) units and using a different fixed parametrization:
`x` plays the role of `ξ`, `g` is still the reference metric factor
(now `ds = g dx`). Here we use `Q` for the global vertical label,
`dQ = pitch dq` vertically with the strip's `q` and signed `pitch`.
`y` is the signed area coordinate as in A4.1 (distinct from our
auxiliary y indexing copies of a strip).
-/

variable [MovingLoop] [MovingLoop.Wind]

/-- Reference loop with its transverse frame. -/
def backdrop : Wall Skin :=
  .mk radius (TrigonometricField.build _ fun p => (MovingLoop.Y p).2)
    (TrigonometricField.build _ fun p => (MovingLoop.nu p).1)
      (TrigonometricField.build _ fun p => (MovingLoop.nu p).2)

def wall : Wall Leaf := backdrop.via simple

variable [Choir] [Protocol] [Meter] [BankJump] [Engine]
variable (l : Load)

/-- Stress weight, including strength (`λ a_str`). -/
def weight : Volume :=
  fun b i => l.1 • audible (thread b i)

/-- Read a quantity by phase sampling. -/
def read (f : Reel → Echo) : Volume :=
  fun b i =>
    let d := (perform l).reel b i
    d.hear b i (f d)

/-- Evaluate chart symbol at area and slope. -/
def radial (f : MovingLoop.Off → 𝓡) := read l (·.read f)

/-- Through-primitive in `LayerCharging.Reel.psi`. -/
def psi := read l (·.psi)

/-- `D = ∂Q y`. -/
def width := read l (·.note.D)

/-- Integrated vorticity (`p`). -/
def shear := read l (·.note.u)

/-- Tangential coordinate speed in arclength units (`v`). -/
def speed := read l (·.v)

/-- Hamiltonian (`H`). -/
def flux := read l (·.flux)

/-- Transverse displacement. -/
def h := ink radius * radial l MovingLoop.hHat

/-- Radius. -/
def r := page.r wall (h l)

/-- Axial position. -/
def z := page.z wall (h l)

/-- Coordinate speed (`v/g`). -/
def u := ink invG * speed l

/-- Particle drift in local vertical label. -/
def w : Volume :=
  fun b i =>
    let d := (perform l).reel b i
    audible (d.note.wind (avgCo b i d.co))

def m := ink metric * width l

/-- Inverse length of the pushed angular generator (`1/r`). -/
def k := ink invR * radial l (fun q => (MovingLoop.rHat q)⁻¹)

/-- Physical velocity in cylindrical components,
by differentiating position along the flow. -/
def V := page.velocity wall (.mk (u l) 0 (w l) (m l) (h l) 0)

/-- Velocity one-form on meridian = differential of this + `g p dx`. -/
def primitive :=
  radial l MovingLoop.phiHat +
    (ink (BankJump.potential (perform l).offer) + psi l)

/-- `g p`. -/
def momentum := ink metric * shear l

/-- Fixing the pressure, also encoding the Hamiltonian law. -/
def pressure :=
  (V l).r * page.dtL (r l) + (V l).z * page.dtL (z l) -
  (2⁻¹ : 𝓒) • (V l).square - page.dtL (primitive l) +
  flux l - weight l * r l

def rim (i : Side) : Rim Leaf :=
  .mk ((endpt i).lip (h l)) ((endpt i).lip (pressure l))

/-- Package fields for the Chronicle. -/
def story : Story Leaf Volume :=
  .mk (.mk (u l) 0 (w l) (m l) (h l) (pressure l)) (.mk 0 1 0 (k l))
    (rim l .inner) (rim l .outer)

omit [Params] [FarApart] [MovingLoop] [MovingLoop.Wind]
  [Choir] [Protocol] [Meter] [BankJump] [Engine] in
private theorem velocity_ignores_pressure
    {X B L E : Type} [NormedCommRing B] [NormedAlgebra 𝓒 B]
    [NormedCommRing L] [NormedAlgebra 𝓒 L] [NormedCommRing E]
    (p : Page X B L E) (b : Wall B) (f : Film L) :
    p.velocity b (.mk f.u f.v f.w f.m f.h 0) = p.velocity b f := rfl

theorem V_eq : V l = page.velocity wall (story l).film :=
  velocity_ignores_pressure page wall (story l).film

/-- Total vacuum potential on the bank. -/
def traceφ (i : Side) : Skin :=
  let a := (perform l).offer
  let y := Cavity.bank a i
  indexHat MovingLoop.phiHat y (stride y) + Cavity.psiTrace a i

def traceV (i : Side) : Trip Leaf := (V l).via (endpt i).lip

/-- The rim's transverse displacement as a skin field. -/
def rise (i : Side) : Skin :=
  let y := Cavity.bank (perform l).offer i
  radius * indexHat MovingLoop.hHat y (stride y)

/-! ### Picture for archive -/

def patch : ChamberSolution.Patch Volume :=
  .mk (story l).film (story l).thread (V l)

/-- Real values. The angular variable isn't needed. -/
def value (b : Block) (i : Strip) (s : ChamberSolution.Site) (f : Volume) : 𝓡 :=
  cre (Packet.eval ((s.node.1, s.y), s.q) 0 (f b i))

/-- The patch as a packet over a single cell. -/
def strip (b : Block) (i : Strip) : ChamberSolution.Patch Sound :=
  (patch l).via fun f => f b i

variable [Cavity.Reference]

/-- Picture: virtual cells from the packet story, plus incident and vacuum. -/
def pic : ChamberSolution.Pic where
  cell b i s := (patch l).via (value b i s)
  inc t x := (MovingLoop.potential (t, x), cgrad univ (fun z => MovingLoop.potential (t, z)) x)
  branch i t := (Cavity.site (perform l).offer t).2 i
  vac t := (Cavity.site (perform l).offer t).1

/-! ## Euler laws (also for use by long flight) -/

/-- Properties for a sampled field extending to a lift.
In particular useful for caps on the quiet end. -/
structure Lift (f : Volume) : Prop where
  extension (b i) : ∃ e, ClearEcho false (dial b i) e ∧
    f b i = ((perform l).reel b i).hear b i e
  real : star f = f
  periodic (b i) : (f b i).Periodic Frame.ez
  axis : page.daL f = 0

/-- Variation of phase is small (for analytic dependence). -/
def Steady (f : 𝓡 → Load) : Prop :=
  ∀ z, ‖z‖ < 1 → ∀ b i,
    ‖((perform (f z)).reel b i).note.phase -
      ((perform (f 0)).reel b i).note.phase‖ ≤ scalePowerNorm (-10)

/-- Chronicle laws, rim and vacuum ties, and key structure of the story.
Note the `cell` statement holds even *off* the domain: there we also have
realness and independence of angle. -/
structure Exact : Prop where
  laws : page.Laws page.dom wall (weight l) (story l)
  meets (i) : page.Meets page.dom wall ((story l).rim i) (simple (traceφ l i)) (traceV l i)
  radius : r l * k l = 1
  quiet : page.Quiet page.dom (w l)
  late : page.Layer {x ∈ page.dom | 2/3 ≤ x.1} (w l) 0
  rise (i) : ((story l).rim i).h = simple (SingleStress.rise l i)
  rim_height (i) {n} : n ∈ ChamberSolution.nodes hours.dom →
    ((pic l).rim i n).h = Cavity.rise (perform l).offer i n.1
  rise_clean (i) : Clean false (SingleStress.rise l i)
  rise_at (i) {x} : x ∈ skin.dom →
    SingleStress.rise l i x = ↑(Cavity.rise (perform l).offer i x)
  rim_p (i) : ∃ f, Clean false f ∧ ((story l).rim i).p = simple f
  thin : ‖h l - page.lift (story l).inner.h‖ ≤ scalePowerNorm (-1.1)
  cell (b i s a) :
    (strip l b i).via (Packet.eval ((s.node.1, s.y), s.q) a) =
      ((pic l).cell b i s).via (algebraMap 𝓡 𝓒)
  traceφ (i) {n} : n ∈ ChamberSolution.nodes hours.dom →
    traceφ l i n.1 = ↑((pic l).total ChamberSolution.charge i n).1
  traceV (i) {n} : n ∈ ChamberSolution.nodes hours.dom →
    (traceV l i).via (Packet.ev n.1) =
      (Trip.cyl n.a ((pic l).total ChamberSolution.charge i n).2).via
        (fun x => Pack.embed (x : 𝓒))
  lift_u : Lift l (u l)
  lift_w : Lift l (w l)
  lift_h : Lift l (h l)
  lift_k : Lift l (k l)
  lift_m : Lift l (m l)
  lift_p : Lift l (pressure l)

/-- Charging solution packetwise, and its analytic dependence. -/
class EulerLaw : Prop where
  backdrop_eval {x} : x ∈ skin.dom →
    backdrop.via (TrigonometricField.ev x) = (ChamberSolution.charge.wall x).via (algebraMap 𝓡 𝓒)
  exact {slow red l} : Valid slow red l → Exact l
  disc {slow red} {f : 𝓡 → Load} :
    Disc f → (∀ z, ‖z‖ < 1 → Valid slow red (f z)) → Steady f →
    Disc (fun z => story (f z))

end

/-! ## Reading the vorticity directly from the sample

This law is after assembling cells into the stack; here phrased as a
conditional, at every spot of every successful interior realization
of the picture (in a trial displaying the archive).
-/

open ChamberSolution

section
open scoped Fast Matrix

variable [MovingLoop] [MovingLoop.Wind] [Choir] [Engine]

def foot (s : Spot) : SkinPt := (s.1.1, s.2 0)

/-- The pin locates a point in the stack. -/
def seat (p : StripGridPoint) (s : Spot) : PlainPt := ((foot s, p.y), (probe p s).q)

def hear (l : Load) (p : StripGridPoint) (f : LayerCharging.Reel → Echo) : Sound :=
  read l f p.block p.strip

def level (p : StripGridPoint) (s : Spot) (f : Sound) : 𝓡 :=
  cre (Packet.eval (seat p s) 0 f)

/-- `∂Q p` in the notation from A4.1. -/
def slope (l : Load) (p : StripGridPoint) (s : Spot) : 𝓡 :=
  level p s (dqS (hear l p (·.note.u))) / InteriorSeam.pitch p.strip

/-- Components of dQ ∧ dx. -/
def lon (i j : Fin 3) : 𝓡 :=
  (if i = 2 ∧ j = 0 then 1 else 0) - (if i = 0 ∧ j = 2 then 1 else 0)

def site (l : Load) (p : StripGridPoint) (s : Spot) : FreeFlightSignal.Site :=
  ⟨p.block, p.strip, (perform l).reel p.block p.strip, seat p s⟩

variable [Protocol]

/-- Explicit fields and pullback of vorticity. The simplified
formula `vel` for total velocity is only claimed late. -/
structure Formula (l : Load) (T : PhysicalLayer.Trial) (p : StripGridPoint) (s : Spot) : Prop where
  Y : T.Y s = MovingLoop.rev (s.2 1) (MovingLoop.chartY (foot s, level p s (hear l p (·.y))))
  J : T.J s = -(MovingLoop.g (foot s) * level p s (hear l p (·.note.D)))
  dY : dirDerivWithin univ (PhysicalLayer.ax 0) T.Y s = MovingLoop.rev (s.2 1) (site l p s).tangent
  vel : 13 / 20 ≤ s.1.1 → T.V s = MovingLoop.rev (s.2 1) (site l p s).vel
  spin : dirDerivWithin univ (PhysicalLayer.ax 1) T.Y s = swivel (T.Y s)
  angular : T.w s = asymptoticUnitVec 1
  curl (i j) :
    dirDerivWithin univ (PhysicalLayer.ax i) T.V s ⬝ᵥ dirDerivWithin univ (PhysicalLayer.ax j) T.Y s -
      dirDerivWithin univ (PhysicalLayer.ax j) T.V s ⬝ᵥ dirDerivWithin univ
        (PhysicalLayer.ax i) T.Y s =
    MovingLoop.g (foot s) * slope l p s * lon i j

variable [Skyline] [Meter] [BankJump] [Cavity.Reference]

class CurlLaw : Prop where
  formula {slow red l} {T : PhysicalLayer.Trial} {f : ChamberSolution.Reel} {p : StripGridPoint} {s} :
    Valid slow red l → PhysicalLayer.Interior T → f.Displays charge first id T →
    s ∈ T.full → f s.1.2 = pic l → p.Covers (s.2 2) → Formula l T p s

end

lemma onset_hi : Slot.onset ≤ LayerCharging.hours.hi := by
  rw [Slot.onset]
  exact sub_le_sub_left (by
    rw [div_eq_mul_inv, mul_comm]
    exact mul_le_mul_of_nonneg_right (by norm_num) Slot.t0_pos.le) _

lemma after_dom {x} (hi : x ≤ LayerCharging.hours.hi) :
    ChamberSolution.after ChargingGeometry.entry ∩ Iio x ⊆ LayerCharging.hours.dom := by
  have lo : LayerCharging.hours.lo =
    ChargingGeometry.entry := by norm_num [LayerCharging.hours, ChargingGeometry.entry]
  rintro t ⟨e, h⟩
  rcases e with e|e
  · exact ⟨t, ⟨lo.trans_le e, (mem_Iio.mp h).le.trans hi⟩, by
      rw [sub_self, norm_zero]; exact Real.exp_nonneg _⟩
  · refine ⟨LayerCharging.hours.lo, ⟨le_rfl, LayerCharging.hours.lo_le⟩, ?_⟩
    rw [lo]
    exact e.le.trans (show Slot.tiny ≤ scalePowerNorm (-10) by trop [])

lemma first_dom : ChamberSolution.first ⊆ LayerCharging.hours.dom := after_dom onset_hi

lemma seat_ok [Skyline] [MovingLoop] [MovingLoop.Wind]
    {T : PhysicalLayer.Trial} {f : ChamberSolution.Reel}
    (d : f.Displays ChamberSolution.charge ChamberSolution.first id T)
    {p : StripGridPoint} {s} (h : s ∈ T.full) (c : p.Covers (s.2 2)) : seat p s ∈ plain.dom := by
  obtain ⟨t, k⟩ := h
  rw [d.base] at t; rw [d.levels] at k
  exact ⟨⟨⟨first_dom t.1, trivial⟩, p.y_mem⟩, c.mem k⟩

omit [Params] [FarApart] in
lemma swivel_rev (a x) :
    swivel (MovingLoop.rev a x) = x.1 • Cavity.az a := by
  funext i
  fin_cases i <;> simp [swivel, MovingLoop.rev, Cavity.az]

/-! ## Provenance of the charging archive -/

open ThroughLayer

variable [Capacity] [Pedal] [Tune] [Harp]

/-- Actual loading at stress σ. -/
def load (p : Prompt) (σ : 𝓡) : Load :=
  preset (Harp.note (p.request σ)).gr σ

variable [MovingLoop] [MovingLoop.Wind] [Choir] [Protocol] [Engine]
variable [Meter] [BankJump] [Cavity.Reference]
variable [Prelude]

/-- Time window used for handing down the vacuum. -/
def longDays : Set 𝓡 := after ChargingGeometry.entry ∩ Iio LayerCharging.hours.hi

def bid (s : Prompt × 𝓡) := (perform (load s.1 s.2)).offer

/-- Charging at a prompt, and characterization of the reel (in
particular producing vacuum data for a later solve in `warm`). -/
class PreludeLaw : Prop where
  connected {p : Prompt} : p.OK → ∀ σ ∈ loose, Connected (load p σ)
  actual {p : Prompt} : p.OK → ∀ σ ∈ loose, Actual (load p σ)
  reel (p σ) : Prelude.reel p σ = pic (load p σ)
  rig_bid : RigOn bid (promptSet ×ˢ loose)
  valid_bid : ∀ s ∈ promptSet ×ˢ loose, BankJump.Valid false (bid s)
  warm {p : Prompt} : p.OK →
    let f := Prelude.reel p
    let B := base longDays
    (Gap.reference B).Good (f.vac, f.branch) ∧ Gap.Decays B f.vac

theorem PreludeLaw.idle [PreludeLaw] (p : Prompt) :
    Prelude.reel p.idle = Prelude.reel p := by
  funext σ
  rw [reel, reel]
  rfl

namespace PreludeLaw

variable [PreludeLaw]

theorem vac (p : Prompt) :
    (Prelude.reel p).vac = (Cavity.family (fun σ => bid (p, σ))).1 := by
  funext s
  rw [Reel.vac, reel]
  rfl

theorem branch (p : Prompt) :
    (Prelude.reel p).branch = (Cavity.family (fun σ => bid (p, σ))).2 := by
  funext i s
  rw [Reel.branch, reel]
  rfl

end PreludeLaw

variable [Skyline] [EmissionCurve] [ChamberSolution.Finale] [Annals] [ChamberSolution.Report]

/-- Charging fields of an actual archival report. -/
theorem _root_.OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ChamberSolution.News.charging
    [CurlLaw] [PreludeLaw]
    {q : Prompt} {s} {p : StripGridPoint} (n : News q) (h : q.OK)
    (hs : s ∈ (Report.left q).full) (hp : p.Covers (s.2 2)) :
    Formula (load q s.1.2) (Report.left q) p s :=
  CurlLaw.formula
    (PreludeLaw.connected h _ (disk_loose
      ((n.leftHead.base ▸ hs.1) : s.1 ∈ base first).2)).valid
    n.leftHead.toInterior n.firstEra.toDisplays hs (PreludeLaw.reel q _) hp

end HarmonicTransfer.SingleStress

/-! ## Coordinate conversion at charging and seam -/

namespace HarmonicTransfer

open Analysis.AsymptoticField MovingLoop
variable [Scale]

namespace FiberEquations.Trip

theorem rev_eq_cart (a v) : rev a v = cart a (.mk v.1 v.2 0) := by
  simp [rev, cart, r, z, Trip.a, mul_comm]

theorem cyl_rev (a v) : cyl a (rev a v) = .mk v.1 v.2 0 := by
  rw [rev_eq_cart, cyl_cart]

end FiberEquations.Trip
end HarmonicTransfer

end

end OAI.MathematicalPhysics.NavierStokes
