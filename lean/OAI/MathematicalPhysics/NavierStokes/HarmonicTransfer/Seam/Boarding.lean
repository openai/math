module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Seam.Quay
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TheyMeet
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.EmissionCurve.VacuumColumns
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Gap.Local
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.CylinderEvolution.Recorder

open OAI.Analysis.AsymptoticField.AnalyticDisc OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer.Seam

open Analysis.AsymptoticField Set Filter Topology Slot LayerCharging CylinderEvolution
open FiberEquations
open scoped FastPack FastFlight SingleStress.Fast

-- Progressive context: use common wiring dependencies in blocks.

section
variable [Scale]

/-- Packet reading at one angle. -/
private abbrev tick (a : 𝓡) : Pack Label 𝓒 →ₐ[𝓒] 𝓒 :=
  Pack.sector (Label.angles a 0)

end

private lemma via_twice {A B C : Type} (q : Air A) (f : A → B) (g : B → C) :
    (q.via f).via g = q.via (fun a => g (f a)) := rfl

namespace Atmosphere

open Memory (TZ)
open scoped Matrix

/-! ## Reading in the new frame -/

variable [Params] [Scale] [Floe] [MovingLoop] [MovingLoop.Wind] [EmissionCurve] [Iced] [FarApart]

abbrev Cloud := TZ × 𝓡
abbrev ceiling := win.slab.sky

def bar (t : 𝓡) : Gap.Panel := (slot (rewind t), 0)

def vane (x : Cloud) (a : 𝓡) : AsymptoticVector3 :=
  ![(lee x.1).2, a, oldHeight x.1.2 x.2]

/-- Corresponding cavity sample (angle 0) in charging units. -/
def scan (x : Cloud) : Gap.Spot := (bar x.1.1, vane x 0)

omit [EmissionCurve] [Iced] in
lemma open_window {x} (hx : x ∈ ceiling.dom) : bar x.1.1 ∈ Cavity.window 1 :=
  ⟨(lee_quiet hx.1).mem, norm_zero.trans_le zero_le_one⟩

variable [EmissionCurve.Props] [MovingLoop.Room]

omit [EmissionCurve] [Iced] [EmissionCurve.Props] in
private lemma lee_r {x} (hx : x ∈ whole) :
    MovingLoop.r (lee x) = MovingLoop.r (ChargingGeometry.calm, ξ x.2) :=
  (lee_quiet hx).still.r _

section

private lemma scan_height {x} (hx : x ∈ ceiling.dom) :
    JetBound (skyDir x.1) (fun y => oldHeight y.1.2 y.2) x
      (Column.reach * ‖MovingLoop.r (lee x.1)‖) := by
  have hi : JetBound (skyDir x.1) Prod.snd x Column.reach :=
    PositiveOrderJetBound.cjet (positiveOrderJetBound_snd (norm_zero.trans_le Column.reach_pos.le)
      (fun v h => show ‖v.2‖ ≤ Column.reach from le_of_lt h.2)) (le_of_lt hx.2)
  have hj := (shift_jet x.1.2).comp_snd (p := x.1) (R := chart.dir x.1) (by
    rw [chart_dir hx.1]
    exact fun _ h => le_trans h.2 (stretch_lt hx.1.1).le)
  refine (((JetBound.const _).mul hi).add (hj.comp_fst (fun _ h => h.1))).mono ?_
  rw [lee_r hx.1, norm_r_ξ]
  trop [EmissionCurve.one_le_r x.1.2]

lemma wide {x} (hx : x ∈ ceiling.dom) (a) :
    Cavity.Wide (lee x.1).1 (vane x a) := by
  have pos := MovingLoop.Room.r_pos (lee x.1)
  refine col_abs_lt (mul_pos (cpowN_pos _) pos).le ((scan_height hx).norm.trans_lt ?_)
  rw [Gap.norm_broad]
  exact mul_lt_mul_of_pos_right (Real.exp_lt_exp.mpr (by norm_num)) (norm_pos_iff.mpr pos.ne')

lemma scan_in {x} (hx : x ∈ ceiling.dom) :
    scan x ∈ Gap.wide (Cavity.window 1) :=
  ⟨open_window hx, wide hx 0⟩

end

omit [Floe] [MovingLoop] [MovingLoop.Wind] [Iced] [MovingLoop.Room] in
lemma sky_cap {x} (hx : x ∈ whole) : ceiling.cap ⊆ skyDir x :=
  prod_mono (slab_cap hx) subset_rfl

omit [FarApart] [EmissionCurve.Props] [MovingLoop.Room] in
lemma scan_regular : Regular scan := by
  have g := (regular_past regular_rewind).after (RegularOn.id (X := Cloud) (S := univ)).fst
  have b : Regular (fun x : Cloud => bar x.1.1) := g.fst.prod (.const _)
  refine b.prod (.pi (f := fun x => vane x 0) fun j => ?_)
  fin_cases j
  · exact g.snd
  · exact .const 0
  · exact ((RegularOn.const _).mul RegularOn.id.snd).add (regular_shift.after RegularOn.id.fst.snd)

lemma scan_map {x} (hx : x ∈ ceiling.dom) :
    PositiveOrderJetBound (skyDir x.1) scan x
      (Cavity.tubeCap false 1 (lee x.1).1 (lee x.1).2) := by
  have g := (glass hx.1).map.comp_fst (p := x) (R := skyDir x.1) (fun _ h => h.1)
  have z := PositiveOrderJetBound.const (Q := {y : 𝓡 | ‖y‖ ≤ 1}) (x := x) (P := skyDir x.1) 0
    (norm_zero.trans_le zero_le_one)
  refine ((g.fst.prod z).mono (fun _ h => h)).prod ?_
  let cap : Fin 3 → Set 𝓡 := ![{d | ‖d‖ ≤ ‖MovingLoop.g (lee x.1)‖⁻¹}, {d | ‖d‖ ≤ 1},
    {d | ‖d‖ ≤ ‖MovingLoop.r (lee x.1)‖}]
  refine (PositiveOrderJetBound.pi (R := cap) (f := fun y => vane y 0) (fun j => ?_)).mono
    (fun _ h => ⟨h 0, h 1, h 2⟩)
  fin_cases j
  · exact g.snd
  · exact z
  · exact ((scan_height hx).mono
      (mul_le_of_le_one_left (norm_nonneg _) Column.reach_lt_one.le)).map

variable [Layout] [ChargingGeometry.Selected] [Skyline] [SkylineLaw] [LayoutBounds] [Choir]
    [Choir.Law] [Protocol] [Meter] [BankJump] [Engine] [Cavity.Reference] [SingleStress.EulerLaw]
    [Pedal] [Capacity] [Score] [PedalLaw] [EngineLaw] [Play] [Riff] [EngineSpec] [Calibrated]
    [Cavity.RefGood]

def salt (n : ThroughLayer.Note) := Cavity.family fun _ => seaLoad n

def read (n : ThroughLayer.Note) (i) (x : Cloud) :=
  Seam.convert ((salt n).2 i (scan x))

/-- Read on a full chart collar (including angle). -/
def winds (n : ThroughLayer.Note) (i) (t : 𝓡) (y : AsymptoticVector3) :=
  Seam.convert ((salt n).2 i (bar t, coord y))

variable {n : ThroughLayer.Note}

omit [Floe] [EmissionCurve] [Iced] [EmissionCurve.Props] [MovingLoop.Room] [Layout]
  [ChargingGeometry.Selected] [Skyline] [SkylineLaw] [LayoutBounds] [Choir.Law]
  [Meter] [SingleStress.EulerLaw] [Play] [Riff] [EngineSpec] [Calibrated] in
lemma salt_good (hn : n ∈ ThroughLayer.noteSet) :
    Cavity.Joint false 1 (Cavity.window 1) (salt n) :=
  Cavity.RefGood.joint (c := Nscl) zero_lt_one (by trop []) (Disc.const _)
    (fun _ _ => seaLoad_valid hn) subset_rfl

section

omit [Meter] [SingleStress.EulerLaw] [Play] [Riff] [EngineSpec] [Calibrated] [Layout] [ChargingGeometry.Selected] [Skyline] [SkylineLaw] [LayoutBounds] [Choir.Law]

private lemma read_rig (i) {x} (hx : x ∈ ceiling.dom) :
    RigOn (fun n => read n i x) ThroughLayer.noteSet := by
  intro p hp h
  have d := Cavity.RefGood.branch_rig false i (open_window hx).1 (wide hx 0)
    (seaLoad_rig hp h) (fun z hz => seaLoad_valid (h z hz))
  simp only [read, Seam.convert, div_eq_mul_inv]
  exact (d.fst.mul (.const _)).prodMk ((Disc.const _).smul d.snd)

private lemma period (hn : n ∈ ThroughLayer.noteSet) (i) {x}
    (hx : x ∈ ceiling.dom) (hy : x + EmissionCurve.per • Frame.ez ∈ ceiling.dom) :
    read n i (x + EmissionCurve.per • Frame.ez) = read n i x := by
  unfold read scan
  have e : bar (x + EmissionCurve.per • Frame.ez).1.1 = bar x.1.1 := by
    simp [Frame.ez_prod, Frame.ez_base]
  rw [e]
  refine congrArg _ ((salt_good hn).per i (open_window hx) (by rw [← e]; exact wide hy 0)
    (wide hx 0) ?_ ?_)
  · simp [Gap.Like, Gap.label, vane, lee, past, Frame.ez_prod, Frame.ez_base, ξ_add]
  · simp [vane, oldHeight, Frame.ez_prod, Frame.ez_base, shift_periodic _]

private lemma reg (hn : n ∈ ThroughLayer.noteSet) (i) : RegularOn (read n i) ceiling.dom := by
  have h := ((salt_good hn).branch i).reg.comp
    (scan_regular.mono (subset_univ _)) (fun _ hx => scan_in hx)
  exact Inheritance.regular.after h

private lemma vjet (hn : n ∈ ThroughLayer.noteSet) (i) {x} (hx : x ∈ ceiling.dom) :
    JetBound (skyDir x.1) (fun y => (read n i y).2) x (scalePowerNorm (-1.93)) := by
  have h := (salt_good hn).tube_vel i (open_window hx) (wide hx 0)
  refine ((JetBound.const _).smul (h.comp (f := scan) (x := x) (scan_map hx))).mono ?_
  trop []

private lemma pjet (hn : n ∈ ThroughLayer.noteSet) (i) {x} (hx : x ∈ ceiling.dom) :
    JetBound (skyDir x.1) (fun y => (read n i y).1) x (scalePowerNorm (-0.90)) := by
  have h := (salt_good hn).tube_phi i (open_window hx) (wide hx 0)
  have e : ChargingGeometry.join ≤ (bar x.1.1).1 :=
    le_trans (by norm_num [ChargingGeometry.join]) (lee_quiet hx.1).still.ge
  rw [Cavity.psiAmp, ite_eq_left e] at h
  refine ((h.comp (f := scan) (x := x) (scan_map hx)).div (.const _)
    (mul_pos rStar_pos vStar_pos).ne' le_rfl).mono ?_
  trop []

end

/-! ## Packing the fields -/

def cloud (f : Cloud → 𝓡) : Sky :=
  realPkt ceiling f

private structure Plume (f : ThroughLayer.Note → Cloud → 𝓡) (A : ℝ) : Prop where
  simple {n : ThroughLayer.Note} : n ∈ ThroughLayer.noteSet → Packet.OfReal (cloud (f n)) (f n)
  high {n : ThroughLayer.Note} : n ∈ ThroughLayer.noteSet → High (cloud (f n)) (fun _ => A)
  rig : RigOn (fun n => cloud (f n)) ThroughLayer.noteSet

omit [Protocol] [Meter] [BankJump] [Engine] [Cavity.Reference] [SingleStress.EulerLaw]
  [Pedal] [Score] [PedalLaw] [EngineLaw] [Play] [Riff] [EngineSpec] [Calibrated]
  [Cavity.RefGood] [Floe] [MovingLoop] [MovingLoop.Wind] [Iced] [MovingLoop.Room] [Layout]
  [ChargingGeometry.Selected] [Skyline] [SkylineLaw] [LayoutBounds] [Choir] [Choir.Law] in
private lemma plume {f : ThroughLayer.Note → Cloud → 𝓡} {A : ℝ}
    (r : ∀ n ∈ ThroughLayer.noteSet, RegularOn (f n) ceiling.dom)
    (per : ∀ n ∈ ThroughLayer.noteSet, ∀ x ∈ ceiling.dom,
      x + EmissionCurve.per • Frame.ez ∈ ceiling.dom → f n (x + EmissionCurve.per • Frame.ez) = f n x)
    (jet : ∀ n ∈ ThroughLayer.noteSet, ∀ x ∈ ceiling.dom, JetBound (skyDir x.1) (f n) x A)
    (rig : ∀ x ∈ ceiling.dom, RigOn (fun n => f n x) ThroughLayer.noteSet) :
    Plume f A := by
  let g (n : ThroughLayer.Note) := TrigonometricField.build ceiling (fun x => f n x)
  have fit n (hn : n ∈ ThroughLayer.noteSet) : ceiling.Fits (fun x => f n x) :=
    ⟨(r _ hn).ofReal, A, fun x hx => (jet _ hn x hx).ofReal.mono_set (sky_cap hx.1)⟩
  have d : RigOn g ThroughLayer.noteSet :=
    TrigonometricField.rigOn_iff.mpr fun x hx =>
      ((rig x hx).map cOfRealCLM).congr fun _ hn =>
        (cOfRealCLM_apply _).trans (TrigonometricField.build_apply (fit _ hn) hx).symm
  have s n (hn : n ∈ ThroughLayer.noteSet) : Packet.OfReal (cloud (f n)) (f n) :=
    .pack (fit _ hn)
  refine ⟨s _, fun hn => ⟨(s _ hn).real, (s _ hn).periodic (per _ hn),
    fun hx => ?_⟩, d.map (Pack.singleL 𝓡 (0 : Label))⟩
  rw [(s _ hn).sole.single]
  exact .single_zero hx (.box ((s _ hn).cjet hx (jet _ hn _ hx)))

omit [Meter] [SingleStress.EulerLaw] [Play] [Riff] [EngineSpec] [Calibrated] [Layout]
  [ChargingGeometry.Selected] [Skyline] [SkylineLaw] [LayoutBounds] [Choir.Law] in
private lemma plume_φ (i) :
    Plume (fun n x => (read n i x).1) (scalePowerNorm (-0.90)) :=
  plume (fun _ hn => (reg hn i).fst)
    (fun _ hn _ hx hx' => congrArg _ (period hn i hx hx'))
    (fun _ hn _ => pjet hn i) (fun _ hx => (read_rig i hx).fst)

omit [Meter] [SingleStress.EulerLaw] [Play] [Riff] [EngineSpec] [Calibrated] [Layout]
  [ChargingGeometry.Selected] [Skyline] [SkylineLaw] [LayoutBounds] [Choir.Law] in
private lemma plume_v (i j) :
    Plume (fun n x => (read n i x).2 j) (scalePowerNorm (-1.93)) :=
  plume (fun _ hn => (reg hn i).snd.apply j)
    (fun _ hn _ hx hx' => by rw [period hn i hx hx'])
    (fun _ hn _ hx => (vjet hn i hx).apply j) (fun _ hx => (read_rig i hx).snd.apply j)

/-- Vacuum packets, sampled at the reference angle 0. -/
def gust (n : ThroughLayer.Note) (i : Side) : Air Sky :=
  .mk (cloud fun x => (read n i x).1) (.mk
    (cloud fun x => (read n i x).2 0)
    (cloud fun x => (read n i x).2 2)
    (cloud fun x => (read n i x).2 1))

section

omit [Meter] [SingleStress.EulerLaw] [Play] [Riff] [EngineSpec] [Calibrated] [Layout] [ChargingGeometry.Selected] [Skyline] [SkylineLaw] [LayoutBounds] [Choir.Law]

lemma gust_high (hn : n ∈ ThroughLayer.noteSet) (i) :
    Aloft (gust n i) (fun _ => scalePowerNorm (-0.90)) (fun _ => scalePowerNorm (-1.93)) :=
  ⟨(plume_φ i).high hn, (plume_v i 0).high hn, (plume_v i 2).high hn, (plume_v i 1).high hn⟩

lemma gust_rig : RigOn gust ThroughLayer.noteSet :=
  .pi fun i => .prodMk (plume_φ i).rig
    (.prodMk (plume_v i 0).rig (.prodMk (plume_v i 2).rig (plume_v i 1).rig))

lemma gust_da (hn : n ∈ ThroughLayer.noteSet) (i) : (gust n i).via Packet.da = 0 :=
  Prod.ext ((plume_φ i).simple hn).da
    (Prod.ext ((plume_v i 0).simple hn).da
      (Prod.ext ((plume_v i 2).simple hn).da ((plume_v i 1).simple hn).da))

end

omit [EmissionCurve] [Iced] [EmissionCurve.Props] [MovingLoop.Room] [Layout]
  [ChargingGeometry.Selected] [Skyline] [SkylineLaw] [LayoutBounds] [Choir]
  [Choir.Law] [Protocol] [Meter] [BankJump] [SingleStress.EulerLaw] [Score]
  [PedalLaw] [EngineLaw] [Play] [Riff] [EngineSpec] [Calibrated] [Cavity.RefGood] in
private lemma gust_angle (n : ThroughLayer.Note) (i) : (gust n i).All Packet.Angular :=
  ⟨.single 0 _, ⟨.single 0 _, .single 0 _, .single 0 _⟩⟩

/-! ### Evaluation and rotation -/

private def upright (z : 𝓡 × AsymptoticVector3) : Air 𝓡 :=
  .mk z.1 (.mk (z.2 0) (z.2 2) (z.2 1))

omit [Meter] [SingleStress.EulerLaw] [Play] [Riff] [EngineSpec] [Calibrated] [Layout]
  [ChargingGeometry.Selected] [Skyline] [SkylineLaw] [LayoutBounds] [Choir.Law] in
private lemma seen (hn : n ∈ ThroughLayer.noteSet) (i) {x} (hx : x ∈ ceiling.dom) :
    (gust n i).via (Packet.ev x) = (upright (read n i x)).via (fun c => chip c) :=
  Prod.ext (((plume_φ i).simple hn).ev hx)
    (Prod.ext (((plume_v i 0).simple hn).ev hx)
      (Prod.ext (((plume_v i 2).simple hn).ev hx) (((plume_v i 1).simple hn).ev hx)))

omit [Params] [Floe] [MovingLoop] [MovingLoop.Wind] [EmissionCurve] [Iced] [FarApart]
  [EmissionCurve.Props] [MovingLoop.Room] [Layout] [ChargingGeometry.Selected] [Skyline]
  [SkylineLaw] [LayoutBounds] [Choir] [Choir.Law] [Protocol] [Meter] [BankJump]
  [Engine] [Cavity.Reference] [SingleStress.EulerLaw] [Pedal] [Capacity] [Score]
  [PedalLaw] [EngineLaw] [Play] [Riff] [EngineSpec] [Calibrated] [Cavity.RefGood] in
private lemma upright_eq (z) : upright z = Air.cyl 0 z.1 z.2 := by
  simp [upright, Air.cyl, Trip.cyl]

omit [Floe] [MovingLoop] [MovingLoop.Wind] [EmissionCurve] [Iced] [FarApart]
  [EmissionCurve.Props] [MovingLoop.Room] [Layout] [ChargingGeometry.Selected] [Skyline]
  [SkylineLaw] [LayoutBounds] [Choir] [Choir.Law] [Protocol] [Meter] [BankJump]
  [Engine] [Cavity.Reference] [SingleStress.EulerLaw] [Pedal] [Capacity] [Score]
  [PedalLaw] [EngineLaw] [Play] [Riff] [EngineSpec] [Calibrated] [Cavity.RefGood] in
private lemma flat (a φ : 𝓡) (v : 𝓡 × 𝓡) :
    upright (Seam.convert (φ, MovingLoop.rev 0 v)) =
      Air.cyl a (Seam.convert (φ, MovingLoop.rev a v)).1
        (Seam.convert (φ, MovingLoop.rev a v)).2 := by
  simp only [upright_eq, Air.cyl, Seam.convert, ← Cavity.rev_smul, Trip.cyl_rev]

section

omit [Meter] [SingleStress.EulerLaw] [Play] [Riff] [EngineSpec] [Calibrated] [Layout] [ChargingGeometry.Selected] [Skyline] [SkylineLaw] [LayoutBounds] [Choir.Law]

private lemma turned (hn : n ∈ ThroughLayer.noteSet) (i) {t} {y : AsymptoticVector3}
    (hx : ((t, y 0), y 2) ∈ ceiling.dom) :
    upright (read n i ((t, y 0), y 2)) =
      Air.cyl (y 1) (winds n i t y).1 (winds n i t y).2 := by
  let x := ((t, y 0), y 2)
  obtain ⟨φ, v, E⟩ := Cavity.RefGood.spins (seaLoad_valid hn) (open_window hx).1 i _ _ (wide hx 0)
  have e : read n i x = _ := congrArg Seam.convert (E 0)
  have d : winds n i t y = _ := congrArg Seam.convert (E (y 1))
  rw [d, e, flat (y 1)]

lemma sky_slice (hn : n ∈ ThroughLayer.noteSet) (i) {t} {y : AsymptoticVector3}
    (hx : ((t, y 0), y 2) ∈ ceiling.dom) :
    EmissionCurve.pktSlice (gust n i) t y =
      (Air.cyl (y 1) (winds n i t y).1 (winds n i t y).2).via (algebraMap 𝓡 𝓒) := by
  have e := congrArg (fun q : Air _ => q.via (tick (y 1))) (seen hn i hx)
  simp only [via_twice, tick, ← Packet.eval_sector, chip, Pack.sector_embed, turned hn i hx] at e
  exact e

/-! ### Exact vacuum rules -/

lemma vacuum (hn : n ∈ ThroughLayer.noteSet) (i) :
    column.Vacuum launchPatch wall (gust n i) := by
  refine EmissionCurve.Bridge.angular_vacuum (fun _ hx => hx.1) (gust_angle n i) ?_
  intro t y hx hh
  have h : ((t, y 0), y 2) ∈ ceiling.dom := ⟨hx.1, hh⟩
  refine ⟨fun z => (winds n i t z).1, fun z => (winds n i t z).2, ?_, ?_⟩
  · let U : Set Gap.Spot := {(bar t, y)}
    have ho : IsOpen (Gap.wide (Cavity.window 1)) :=
      Gap.isOpen_wide (hours.tile.isOpen.prod
        (by simpa [Metric.closedBall] using
          IsUltrametricDist.isOpen_closedBall (0 : 𝓡) one_ne_zero))
    exact (Inheritance.transport (Y := fun s => EmissionCurve.chart s.2) (U := U)
      ((salt_good hn).branch i) ho
      (Gap.regular_chart.mono (subset_univ _)) coord Inheritance.coord_regular
      (mapsTo_singleton.mpr ⟨open_window h, wide h (y 1)⟩)
      (by rintro _ rfl; exact Inheritance.coord_chart (lee_quiet hx.1).still.rest)).harm
        (mem_singleton _)
  · have cont : Continuous (fun z : AsymptoticVector3 => ((t, z 0), z 2)) := by fun_prop
    filter_upwards [cont.continuousAt (ceiling.isOpen.mem_nhds h)] with z hz
    exact sky_slice hn i hz

end

/-! ## Traces

Compare new and old trace packets by reading the vacuum fields
on the graph at the same archival location. -/

private def shine (p : 𝓡 × AsymptoticVector3) := (upright p).via (fun c => chip c)

private def boost {A : Type} [SMul 𝓒 A] (q : Air A) : Air A :=
  ((units.len * units.speed) • q.1, units.speed • q.2)

omit [EmissionCurve] [Iced] [EmissionCurve.Props] [MovingLoop.Room] [Layout]
    [ChargingGeometry.Selected] [Skyline] [SkylineLaw] [LayoutBounds] [Choir] [Choir.Law]
    [Protocol] [Meter] [BankJump] [Engine] [Cavity.Reference] [SingleStress.EulerLaw] [Pedal]
    [Capacity] [Score] [PedalLaw] [EngineLaw] [Play] [Riff] [EngineSpec] [Calibrated]
    [Cavity.RefGood] in
private lemma shines (p) : boost (shine (Seam.convert p)) = shine p := by
  have times (a b : 𝓡) : (a : 𝓒) • chip b = chip ((a * b : 𝓡) : 𝓒) := by
    rw [RingHom.map_mul, RingHom.map_mul, chip_mul]
  have vel j : units.speed • chip ((Seam.convert p).2 j) = chip (p.2 j) := by
    simp only [speed_eq, times, Seam.convert, Pi.smul_apply, smul_eq_mul,
      mul_inv_cancel_left₀ vStar_pos.ne']
  refine Prod.ext ?_ (Prod.ext (vel 0) (Prod.ext (vel 2) (vel 1)))
  change ((rStar : 𝓒) * units.speed) • chip ((Seam.convert p).1) = chip p.1
  rw [speed_eq, ← RingHom.map_mul, times, Seam.convert,
    mul_div_cancel₀ _ (mul_pos rStar_pos vStar_pos).ne']

omit [Floe] [EmissionCurve] [Iced] [EmissionCurve.Props] [Layout] [ChargingGeometry.Selected]
    [Skyline] [SkylineLaw] [LayoutBounds] [Choir.Law] [SingleStress.EulerLaw] [Score]
    [PedalLaw] [EngineLaw] [Play] [Riff] [EngineSpec] [Calibrated] [Cavity.RefGood] in
lemma blank (n) {t} (h : Quiet t) (x) : (picture n).inc t x = 0 := by
  have g := h.still.rest.potential
  refine Prod.ext (g x) ?_
  change cgrad univ (fun z => MovingLoop.potential (t, z)) x = 0
  funext j
  simp only [cgrad, g, dirDerivWithin_const, Pi.zero_apply]

private def leeTotal (n : ThroughLayer.Note) (i) (x : TZ) :=
  (picture n).total ChamberSolution.charge i (lee x, 0)

omit [EmissionCurve] [Iced] [EmissionCurve.Props] [Layout] [ChargingGeometry.Selected]
    [Skyline] [SkylineLaw] [LayoutBounds] [Choir.Law] [EngineLaw] [Play] [Riff] [EngineSpec]
    [Calibrated] [Cavity.RefGood] in
private lemma old_wind (hn : n ∈ ThroughLayer.noteSet) (i) {x} (hx : x ∈ whole) :
    read n i (x, level n i x) = Seam.convert (leeTotal n i x) := by
  have e := (checked hn).rim_height i
    (show (lee x, 0) ∈ ChamberSolution.nodes hours.dom from (lee_quiet hx).mem)
  have q y : (picture n).inc (ChamberSolution.Node.t (lee x, 0)) y = 0 :=
    blank n (lee_quiet hx) _
  rw [leeTotal, ChamberSolution.Pic.total, q, add_zero,
    picture, e, read, scan, vane, level_old hn i hx]
  rfl

private def chime (n : ThroughLayer.Note) (i : Side) : Air Base :=
  (gust n i).via (column.eval ((tale n).rim i).h)

variable [PagesTheory] [Memory.Theory]

private lemma chime_ev (hn : n ∈ ThroughLayer.noteSet) (i) {x} (hx : x ∈ whole) :
    (chime n i).via (page.ev x) = shine (Seam.convert (leeTotal n i x)) := by
  have e := (simple_level hn i).ev hx
  have r := (Packet.norm_ev_le x _).trans_lt (rim_reach hn i)
  rw [e, norm_algebraMap'] at r
  have pin (p : Sky) :
      page.ev x (column.eval ((tale n).rim i).h p) = Packet.ev (x, level n i x) p :=
    Column.pkt_eval_apply Frame.et Frame.ez (rim_reach hn i) hx r e p
  rw [chime, via_twice]
  simp only [pin]
  rw [seen hn i (x := (x, level n i x)) ⟨hx, r⟩, old_wind hn i hx]
  rfl

private def old_chime (n : ThroughLayer.Note) (i : Side) : Air SingleStress.Leaf :=
  (SingleStress.simple (SingleStress.traceφ (ticket n) i), SingleStress.traceV (ticket n) i)

omit [PagesTheory] [Memory.Theory] [EmissionCurve] [Iced] [EmissionCurve.Props]
  [MovingLoop.Room] [Layout] [ChargingGeometry.Selected] [Skyline] [SkylineLaw] [LayoutBounds]
  [Choir.Law] [EngineLaw] [Play] [Riff] [EngineSpec] [Calibrated] [Cavity.RefGood] in
private lemma old_chime_ev (hn : n ∈ ThroughLayer.noteSet) (i) {x} (hx : x ∈ whole) :
    (old_chime n i).via (SingleStress.page.ev (lee x)) = shine (leeTotal n i x) := by
  have h : (lee x, 0) ∈ ChamberSolution.nodes hours.dom := (lee_quiet hx).mem
  rw [shine, upright_eq]
  have e := checked hn
  have hv := e.traceV i h
  -- Project explicitly to avoid expensive defeq.
  simp only [ChamberSolution.Node.a] at hv
  refine Prod.ext ?_ hv
  exact (SingleStress.simple_eval _ (lee_skin hx)).trans (congrArg chip (e.traceφ i h))

omit [EmissionCurve] [Iced] [EmissionCurve.Props] [MovingLoop.Room] [Layout]
  [ChargingGeometry.Selected] [Skyline] [SkylineLaw] [LayoutBounds] [Choir] [Choir.Law] [Protocol]
  [Meter] [BankJump] [Engine] [Cavity.Reference] [SingleStress.EulerLaw] [Pedal] [Capacity] [Score]
  [PedalLaw] [EngineLaw] [Play] [Riff] [EngineSpec] [Calibrated] [Cavity.RefGood] [Memory.Theory] in
private lemma boost_ev (q : Air Base) (x) :
    (boost q).via (page.ev x) = boost (q.via (page.ev x)) :=
  Prod.ext (page.ev_smul ..)
    (Prod.ext (page.ev_smul ..) (Prod.ext (page.ev_smul ..) (page.ev_smul ..)))

private lemma both (hn : n ∈ ThroughLayer.noteSet) (i) {x} (hx : x ∈ whole) :
    (old_chime n i).via (SingleStress.page.ev (lee x)) =
      (boost (chime n i)).via (page.ev x) := by
  rw [boost_ev, old_chime_ev hn i hx, chime_ev hn i hx, shines]

lemma traces (hn : n ∈ ThroughLayer.noteSet) (i) :
    column.Traces page launchPatch wall ((tale n).rim i) (gust n i) := by
  have r := rimLink (s := launchPatch) (fun _ hx => hx.1) hn i
  refine sail_scales.meets sail_scales.valid sail_wall r ?_ ⟨?_, ?_, ?_⟩
    ((checked hn).meets i)
  · exact fun x hx => congrArg Prod.fst (both hn i hx.1)
  · exact fun x hx => congrArg (fun p => p.2.1) (both hn i hx.1)
  · exact fun x hx => congrArg (fun p => p.2.2.1) (both hn i hx.1)
  · exact fun x hx => congrArg (fun p => p.2.2.2) (both hn i hx.1)

end Atmosphere

open ChamberSolution (Patch Node)
open scoped ChamberSolution.FastScroll
open Atmosphere

/-! ## Cell comparison

At a seat on the overlap, adding an angle to specify the archive
site, we read values on both sides. We check the printed cells are
packet readings turned into real numbers (`localize` and `remote`),
and have the required relation (`ice`).
-/

private lemma twice {A B C : Type} (p : Patch A) (f : A → B) (g : B → C) :
    (p.via f).via g = p.via (fun a => g (f a)) := rfl

section
variable [Scale]

private def toReal (a : 𝓡) (p : Pack Label 𝓒) := cre (tick a p)

section

private lemma toReal_chip (a b) : toReal a (chip b) = cre b :=
  congrArg cre ((tick a).commutes b)

private lemma toReal_smul (a b : 𝓡) (p) : toReal a ((b : 𝓒) • p) = b * toReal a p := by
  rw [toReal, map_smul, smul_eq_mul, ← Algebra.smul_def, map_smul]
  rfl

private lemma toReal_add (a) (p q) : toReal a (p + q) = toReal a p + toReal a q := by
  rw [toReal, map_add, map_add]; rfl

end

variable [Params] [FarApart]

private lemma patch (m : Node) (h : m ∈ ChamberSolution.nodes departure) : m.1 ∈ launchPatch :=
  ⟨⟨h.1, trivial⟩, h.2⟩

namespace Seat

variable (s : Seat) (a : 𝓡)

private abbrev site : ChamberSolution.Site := (((s.pos, a), s.y), s.q)

private abbrev localize (f : Fleet) := toReal a (s.here f)

private lemma play (f : Fleet) :
    s.localize a f = cre (win.slab.hearV f s.b s.i (s.site a)) :=
  congrArg cre (Recorder.lane_read f (s.pos, a) ⟨s.mem, trivial⟩ _ _ _ s.ok.1.2 _ s.ok.2)

variable [EmissionCurve] [EmissionCurve.Props] [PagesTheory]

private lemma printed_cell (t w air) :
    (printScroll t w air).cell s.b s.i (s.site a) =
      (Patch.mk t.film t.thread (page.velocity wall t.film)).via (s.localize a) := by
  rw [ChamberSolution.Scroll.cell, ChamberSolution.Scroll.panel, printed,
    show s.localize a = _ from funext (s.play a)]; rfl

variable (hs : s.pos ∈ launchPatch) [MovingLoop] [MovingLoop.Wind] [Floe]

private abbrev old := (s.site a).old ξ

private abbrev remote (f : SingleStress.Volume) := toReal a (s.there f)

include hs

omit [EmissionCurve] [EmissionCurve.Props] [PagesTheory] in
private lemma remote_eq (f) : s.remote a f = cre (Packet.eval
    (((s.old a).node.1, s.y), s.q) a (f s.b s.i)) := by
  rw [remote, there_eq, toReal, tick, ← Packet.eval_sector]
  change cre (Packet.eval ((lee s.pos, _), _) _ _) = _
  rw [lee_launch hs]; rfl

omit [EmissionCurve] [EmissionCurve.Props] [PagesTheory] in
private lemma agree {f g} (h : sail.Layer f g) : s.remote a f = s.localize a g :=
  congrArg (toReal a) (s.same hs h)

omit [EmissionCurve] [EmissionCurve.Props] in
private lemma times {f g} {c : 𝓡} (h : sail.Layer f ((c : 𝓒) • g)) :
    s.remote a f = c * s.localize a g := by
  rw [s.agree a hs h, localize, s.here_smul, toReal_smul]

wvariable Iced MovingLoop.Room

private lemma mass {f g} (h : sail.Layer f (units.len^3 • (page.lift units.Ji * g))) :
    s.remote a f = rStar^3 * ((dj s.pos.2)⁻¹ * s.localize a g) := by
  have e : units.len^3 = ((rStar^3 : 𝓡) : 𝓒) := (RingHom.map_pow ..).symm
  rw [s.agree a hs h, localize, s.here_smul, RingHom.map_mul, s.here_lift, Ji_ev s.mem, chip_mul,
    ← map_inv₀, e, toReal_smul, toReal_smul]

omit [MovingLoop.Room] in
private lemma twist {f g} (h : sail.Layer f (page.lift units.J * g)) :
    s.remote a f = dj s.pos.2 * s.localize a g := by
  rw [s.agree a hs h, localize, RingHom.map_mul, s.here_lift, J_ev s.mem, chip_mul, toReal_smul]

wvariable SingleStress.EulerLaw PedalLaw EngineLaw EngineSpec
wvariable Choir.Law LayoutBounds SkylineLaw Calibrated
variable [Memory.Theory] {n : ThroughLayer.Note}

omit [Iced] [MovingLoop.Room] [EngineLaw] [Play] [Riff] [EngineSpec] [Skyline]
  [Choir.Law] [Layout] [LayoutBounds] [ChargingGeometry.Selected] [SkylineLaw]
  [Calibrated] [Memory.Theory] [EmissionCurve] [EmissionCurve.Props] [PagesTheory] in
private lemma picture_cell (hn : n ∈ ThroughLayer.noteSet) :
    (picture n).cell s.b s.i (s.old a) = (SingleStress.patch (ticket n)).via (s.remote a) := by
  have h := congrArg (fun p : Patch 𝓒 => p.via cre) ((checked hn).cell s.b s.i (s.old a) a)
  dsimp only [SingleStress.strip] at h
  rw [twice, twice, twice] at h
  simp only [cre_ofReal] at h
  rw [show s.remote a = _ from funext (s.remote_eq a hs)]
  exact h.symm

omit hs in
private lemma height (hn : n ∈ ThroughLayer.noteSet) :
    s.remote a (sheet n).film.h = rStar * s.localize a (tale n).film.h + shift s.pos.2 := by
  rw [remote, film_ev hn, toReal_add, toReal_chip, cre_ofReal]
  exact congrArg (· + _) (toReal_smul ..)

omit [Choir] [Protocol] [Meter] [BankJump] [Engine] [Cavity.Reference] [SingleStress.EulerLaw]
  [Pedal] [Capacity] [Score] [PedalLaw] [EngineLaw] [Play] [Riff] [EngineSpec] [Skyline] [Choir.Law]
  [Layout] [LayoutBounds] [ChargingGeometry.Selected] [SkylineLaw] [Calibrated] [Memory.Theory] in
private lemma frozen
    {q t m u} (h : sail.StoryRel q (units.story page t))
    (v : sail.TripL m (units.speed • u))
    (z : s.remote a q.film.h = rStar * s.localize a t.film.h + shift s.pos.2) :
    Patch.IceRel (dj s.pos.2) (shift s.pos.2)
      ((Patch.mk q.film q.thread m).via (s.remote a))
      ((Patch.mk t.film t.thread u).via (s.localize a)) := by
  have k : sail.Layer _ (units.len⁻¹ • t.thread.k) := h.thread.k
  rw [show units.len⁻¹ = ((rStar⁻¹ : 𝓡) : 𝓒) from (map_inv₀ ..).symm] at k
  rw [speed_eq] at v
  exact ⟨z, s.mass a hs h.film.m,
    Prod.ext (Prod.ext (s.twist a hs h.thread.wx) (s.agree a hs h.thread.wa))
      (Prod.ext (s.agree a hs h.thread.wq) (s.times a hs k)),
    Prod.ext (s.times a hs v.r) (Prod.ext (s.times a hs v.z) (s.times a hs v.a))⟩

private lemma ice (hn : n ∈ ThroughLayer.noteSet) (w air) :
    Patch.IceRel (dj s.pos.2) (shift s.pos.2) ((picture n).cell s.b s.i (s.old a))
      ((printScroll (tale n) w air).cell s.b s.i (s.site a)) := by
  rw [s.picture_cell a hs hn, s.printed_cell]
  exact s.frozen a hs (sail_link hn) (velocity hn) (s.height a hn)

end Seat

private lemma sky_print [EmissionCurve] (t w a) (i) {m : Node} {h}
    (hm : m ∈ ChamberSolution.nodes departure) (hh : h ∈ Column.heightTile.dom) :
    (printScroll t w a).readAir i m h = EmissionCurve.pktSlice (a i) m.t (m.atHeight h) := by
  have hmem : (m, h) ∈ stage.sky.dom := ⟨⟨(patch _ hm).1, trivial⟩, hh⟩
  have e (p : Sky) : win.slab.hearSky.play p (m, h) = Packet.eval (m.1, h) m.2 p :=
    Deck.play_eval _ _ hmem rfl
  exact Prod.ext (e _) (Prod.ext (e _) (Prod.ext (e _) (e _)))

end

/-! ## Agreement and boarding -/

section

variable [Params] [Scale] [FarApart] [MovingLoop] [MovingLoop.Wind] [Choir] [Protocol] [Meter]
    [BankJump] [Engine] [Cavity.Reference] [SingleStress.EulerLaw] [Pedal] [Capacity] [Score]
    [PedalLaw] [EngineLaw] [Play] [Riff] [EngineSpec] [Floe] [EmissionCurve] [Iced]

omit [SingleStress.EulerLaw] [Score] [PedalLaw] [EngineLaw] [Play] [Riff] [EngineSpec]
    [EmissionCurve] [Iced] in
private lemma winds_eq (n i) {m : Node} (hm : m ∈ ChamberSolution.nodes departure) (h) :
    winds n i m.t (m.atHeight h) =
      Seam.convert ((picture n).branch i (slot m.t) (coord (m.atHeight h))) := by
  rw [winds, bar, rewind_launch hm.2.le]
  rfl

variable [EmissionCurve.Props] [MovingLoop.Room] [Skyline] [Choir.Law] [Layout] [LayoutBounds]
    [ChargingGeometry.Selected] [SkylineLaw] [Calibrated] [Cavity.RefGood] [PagesTheory]
    [Memory.Theory]

private lemma together {n} (hn : n ∈ ThroughLayer.noteSet) (w) :
    TheyMeet (picture n) (printScroll (tale n) w (gust n)) where
  cell b i s hs := by
    have h := patch _ hs.1
    let q : Seat := ⟨⟨b, i, s.node.1, s.y, s.q⟩, ⟨h.1, hs.2.1⟩, hs.2.2⟩
    exact q.ice s.a h hn _ _
  blank t ht := blank n <| by
    rw [← rewind_launch ht.2.le]
    exact rewind_quiet ht.1
  air i m hm h hh := by
    dsimp only
    rw [sky_print _ _ _ _ hm hh, sky_slice hn i ⟨(patch _ hm).1, hh⟩, winds_eq _ _ hm]
    rfl

/-- Agreement for each admissible note individually. -/
class Manifest [Route] : Prop where
  meet {n} : n ∈ ThroughLayer.noteSet → TheyMeet (picture n) (enter n)

wvariable ProtocolLaw ScoreSpec

/-- The launch as a function of the program. -/
def gate (n : ThroughLayer.Note) : Launch :=
  .mk (towrope n) (gratis n) (tale n) (gust n)

omit [PagesTheory] [ProtocolLaw] in
private lemma rig : RigOn gate ThroughLayer.noteSet :=
  (towrope_rig.prodMk gratis_rig).prodMk (tale_rig.prodMk gust_rig)

private lemma good (n) (hn : n ∈ ThroughLayer.noteSet) : (gate n).Good where
  basis := background hn
  exactOld := {
    laws := tale_laws hn
    branch := branch hn
    dry := rfl
    dryThread := rfl
    reach := rim_reach hn
    vacuum := vacuum hn
    traces := traces hn
  }
  u := u_aboard hn
  v := rfl
  m := m_aboard hn
  wx := rfl
  wa := rfl
  inner := inner_plain hn
  inner_da := (simple_level hn .inner).da
  air := gust_high hn
  air_da := gust_da hn

end

theorem board [PagesTheory] [Memory.Theory] :
    WStep
      (SingleStress.EulerLaw PedalLaw EngineLaw EngineSpec
        Iced EmissionCurve.Props MovingLoop.Room Choir.Law
        LayoutBounds SkylineLaw Calibrated Cavity.RefGood ProtocolLaw
        ScoreSpec Pilot Incident.LongLaw)
      (Route Route.Law Route.Melody Route.Weight Route.Formula : Manifest) := by
  filter_upwards with p
  intros
  obtain ⟨r, law, m, e⟩ := Pilot.board gate rig good
  refine ⟨r, law, m, ⟨?_⟩, ⟨?_⟩, ⟨?_⟩⟩
  · intro n hn
    rw [e]; rfl
  · intro n hn b i l x hx
    rw [e]
    exact gratis_formula hn b i l x hx
  · intro n hn
    rw [enter, e]
    exact together hn _

open ThroughLayer

theorem depart : WStep (SingleStress.PreludeLaw TuneOK HarpOK Manifest) (: Law) := by
  filter_upwards with p
  intros
  constructor
  intro q hq σ hσ
  rw [SingleStress.PreludeLaw.reel]
  exact Manifest.meet (hq.request hσ).note

end HarmonicTransfer.Seam

end

end OAI.MathematicalPhysics.NavierStokes
