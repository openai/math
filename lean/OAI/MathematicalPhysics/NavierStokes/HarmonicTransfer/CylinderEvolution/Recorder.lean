module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Pilot
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.CylinderEvolutionRates
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.FiberEquations.EquationTransfer
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.FiberEquations.Index
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Recover
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.FiberEquations.Vacuum
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ThroughLayer.SheetCirculation
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Resize
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.RestoringAngularDependence
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Steer
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Segment

/-!
# Recording the flight

Play by angular mode number. The page pull is a sector reading.
Since requested at every point, each agreement is global (the
target field is exactly the play). We use this for the flatness
conditions. This lets us record the layer laws in physical fields.
We record the vacuum similarly. Then bound plays in convenient
uniform budgets for the archive (tracking labels).
-/

open OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

-- Internal lemmas in a common ambient configuration.

@[expose] public noncomputable section
namespace HarmonicTransfer.CylinderEvolution
open Analysis.AsymptoticField Memory FiberEquations
open scoped FastPack FastFlight

/-! ## Transferring layer laws -/

section

open ChamberSolution ThroughLayer
open scoped FastScroll

variable [Scale] [Params] [FarApart] [EmissionCurve] [EmissionCurve.Props]

namespace Recorder

abbrev p := Scroll.page stage
abbrev c := Scroll.column stage
abbrev wallP := EmissionCurve.surface stage

abbrev listening := win.slab.hear
abbrev ground := listening.play
abbrev high := win.slab.hearSky.play
abbrev lane := win.slab.hearV

abbrev air (v : Air Sky) := v.via high
abbrev tale (s : Tale) := s.via ground lane

def pull : Pull page p where
  region := stage.dom
  map := Prod.fst
  read x := Pack.sector (Label.angles x.2 0)

section

omit [EmissionCurve] [EmissionCurve.Props]

theorem ground_read (f) : pull.Base f (ground f) :=
  fun _ hx => (listening.play_sector _ hx).symm

theorem lane_read (f) : pull.Layer f (lane f) :=
  fun x hx b i y hy q hq =>
    (win.slab.hearQ.play_sector (f b i) (x := ((x, y), q)) ⟨⟨hx, hy⟩, hq⟩).symm

theorem ground_eq {f g} (h : pull.Base f g) : ground f = g :=
  TrigonometricField.ext fun _ hx => (ground_read _ _ hx).symm.trans (h _ hx)

theorem lane_eq {f g} (h : pull.Layer f g) : lane f = g :=
  funext fun _ => funext fun _ => TrigonometricField.ext fun _ hx =>
    (lane_read _ _ hx.1.1 _ _ _ hx.1.2 _ hx.2).symm.trans (h _ hx.1.1 _ _ _ hx.1.2 _ hx.2)

theorem dh (d f) : ground (page.dh d f) = p.dh d (ground f) := by
  cases d
  · exact listening.play_pd (v := Face.et) rfl rfl rfl f
  · exact listening.play_pd (v := Face.ex) rfl rfl rfl f
  · exact listening.play_da (v := Face.ea) rfl rfl rfl f

theorem dhL (d f) : lane (page.dhL d f) = p.dhL d (lane f) := by
  funext b i
  cases d
  · exact win.slab.hearQ.play_pd (v := ((Face.et, 0), 0)) rfl rfl rfl (f b i)
  · exact win.slab.hearQ.play_pd (v := ((Face.ex, 0), 0)) rfl rfl rfl (f b i)
  · exact win.slab.hearQ.play_da (v := ((Face.ea, 0), 0)) rfl rfl rfl (f b i)

theorem dq (f) : lane (page.dq f) = p.dq (lane f) := by
  funext b i
  exact win.slab.hearQ.play_pd (v := (0, 1)) rfl rfl rfl (f b i)

end

omit [EmissionCurve.Props] in
private theorem copied {f f' g a}
    (h : EmissionCurve.Stamp (b := win.slab) f g a) (h' : EmissionCurve.Stamp (b := stage) f' g a) :
    pull.Base (Pack.single 0 f) f' := by
  intro x hx
  change Pack.sector (Label.angles x.2 0) (Packet.ev x.1 _) = f' x
  rw [Packet.ev_single, Pack.sector_single, map_zero, wave_zero, one_smul,
    h.apply hx.1, h'.apply hx]
  rfl

theorem wallRel : pull.WallRel wall wallP :=
  ⟨copied (EmissionCurve.stamp_R _) (EmissionCurve.stamp_R _),
    copied (EmissionCurve.stamp_Z _) (EmissionCurve.stamp_Z _),
   copied (EmissionCurve.stamp_nr _) (EmissionCurve.stamp_nr _),
     copied (EmissionCurve.stamp_nz _) (EmissionCurve.stamp_nz _)⟩

omit [EmissionCurve] [EmissionCurve.Props] in
theorem rimRel (r) : pull.RimRel r (r.via ground) :=
  ⟨ground_read _, ground_read _⟩

omit [EmissionCurve] [EmissionCurve.Props] in
theorem storyRel (s) : pull.StoryRel s (tale s) :=
  ⟨⟨lane_read _, lane_read _, lane_read _, lane_read _, lane_read _, lane_read _⟩,
   ⟨lane_read _, lane_read _, lane_read _, lane_read _⟩,
   rimRel _, rimRel _⟩

/-! ### Vacuum -/

def pass : Pass column c where
  region := stage.dom
  map := Prod.fst
  read x := (pull.read x).toRingHom
  left x := (pull.read x).toRingHom.comp (page.ev x.1)
  right := p.ev

section

omit [EmissionCurve] [EmissionCurve.Props]

theorem high_read (f) : pass.Sky f (high f) :=
  fun x hx y hy => (win.slab.hearSky.play_sector f (x := (x, y)) ⟨hx, hy⟩).symm

theorem high_eq {f g} (h : pass.Sky f g) : high f = g :=
  TrigonometricField.ext fun _ hx => (high_read _ _ hx.1 _ hx.2).symm.trans (h _ hx.1 _ hx.2)

theorem dx (f) : high (column.dx f) = c.dx (high f) :=
  win.slab.hearSky.play_pd (v := (Face.ex, 0)) rfl rfl rfl f

theorem da (f) : high (column.da f) = c.da (high f) :=
  win.slab.hearSky.play_da (v := (Face.ea, 0)) rfl rfl rfl f

theorem down (f) : high (column.dh f) = c.dh (high f) :=
  win.slab.hearSky.play_pd (v := (0, 1)) rfl rfl rfl f

end

/-! ### Transfer -/

variable [PagesTheory]

omit [EmissionCurve] [EmissionCurve.Props] in
theorem flat : pull.Flat where
  patch := p.patch_dom
  valid _ hx := hx.1
  dh d _ _ h := by rw [← ground_eq h, ← dh]; exact ground_read _
  dhL d _ _ h := by rw [← lane_eq h, ← dhL]; exact lane_read _
  dq h := by rw [← lane_eq h, ← dq]; exact lane_read _

theorem laws {a s} (h : page.Laws whole wall a s) :
    p.Laws stage.dom wallP (lane a) (tale s) :=
  flat.laws flat.valid wallRel (storyRel s) (lane_read _) h

omit [EmissionCurve] [EmissionCurve.Props] in
theorem flatAir : pass.Flat where
  lift {f g} h x hx y hy := by
    change pull.read x (column.ev x.1 y _) = _
    rw [column.ev_lift (p := page) hx.1 hy, c.ev_lift (p := p) hx hy]
    exact h _ hx
  tr h x hx := by
    change pull.read x (page.ev x.1 _) = p.ev x _
    rw [column.ev_tr hx.1, c.ev_tr hx]
    exact h _ hx _ Column.height_zero
  H x hx y hy := by
    change Pack.sector (Label.angles x.2 0) (Packet.ev (x.1, y) _) = c.H (x, y)
    rw [Column.pkt_H, Packet.ev_single, Pack.sector_single, map_zero,
      wave_zero, one_smul, Column.fld_H _ _ _ (x := (x.1, y)) ⟨hx.1, hy⟩,
      Column.fld_H _ _ _ (x := (x, y)) ⟨hx, hy⟩]
  dx h := by rw [← high_eq h, ← dx]; exact high_read _
  da h := by rw [← high_eq h, ← da]; exact high_read _
  dh h := by rw [← high_eq h, ← down]; exact high_read _
  smul z _ _ h := by rw [← ground_eq h, ← map_smul]; exact ground_read _
  cont_left _ := (Pack.continuous_sector _).comp (page.continuous_ev _)
  cont_right := p.continuous_ev

omit [PagesTheory] [EmissionCurve] [EmissionCurve.Props] in
theorem airRel (v) : pass.AirRel v (air v) :=
  ⟨high_read _, high_read _, high_read _, high_read _⟩

theorem vacuum {v} (h : column.Vacuum whole wall v) :
    c.Vacuum stage.dom wallP (air v) :=
  flatAir.vacuum ⟨wallRel.R, wallRel.Z, wallRel.nr, wallRel.nz⟩ (airRel _) flat.valid h

omit [EmissionCurve] [EmissionCurve.Props] in
theorem eval {x} (hx : ‖x‖ < Column.reach) (f) :
    pull.Base (column.eval x f) (c.eval (ground x) (high f)) :=
  flatAir.eval (ground_read _) (high_read _) hx ((listening.norm_play_le x).trans_lt hx)

theorem traces {i v} (hi : ‖i.h‖ < Column.reach)
    (h : column.Traces page whole wall i v) :
    c.Traces p stage.dom wallP (i.via ground) (air v) := by
  refine flat.meets (s := whole) flat.valid wallRel (rimRel i) ?_ ?_ h
  · exact eval hi _
  · exact ⟨eval hi _, eval hi _, eval hi _⟩

end Recorder

open Recorder

/-- Playing the velocity. For comparison to the charging picture
in the quiet launch. -/
theorem printed [PagesTheory] (t w a) :
    (printScroll t w a).velocity = (page.velocity wall t.film).via win.slab.hearV := by
  symm
  have h := flat.velocity wallRel (storyRel t).film
  exact Prod.ext (lane_eq h.r) (Prod.ext (lane_eq h.z) (lane_eq h.a))

end

/-! ## Bounds for the archive -/

theorem pi_norm_mono {X Y I : Type} [NormedAddCommGroup X] [NormedAddCommGroup Y]
    [Fintype I] {f : I → X} {g : I → Y} (h : ∀ i, ‖f i‖ ≤ ‖g i‖) : ‖f‖ ≤ ‖g‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => (h i).trans (norm_le_pi_norm g i)

variable [Scale] [cfg : Params] [FarApart] [EmissionCurve] [EmissionCurve.Props]

/-!
## Simple uniform bounds on the entirety of the story
-/

namespace Balance
variable [Layout] [LayoutBounds]

abbrev top (f : Base) := Fit (fun _ => f) (fun _ => loss)
abbrev bottom (f : Fleet) := Fit (fun _ => f) (fun _ => loss)

private theorem from_offset {f g} (h : bottom (f - g)) (k : bottom g) : bottom f := by
  rw [← sub_add_cancel f g]
  exact h.add' k

variable [PagesTheory] [Differential]

theorem k_full {k} (hk : bottom (page.lift reel.wall.R * k - 1)) : bottom k := by
  have u := from_offset hk (Fit.one.padL (by toll))
  have e : page.lift reel.ri * (page.lift reel.wall.R * k) = k := by
    rw [← mul_assoc, ← page.lift_mul, mul_comm reel.ri, level.ri, page.lift_one, one_mul]
  rw [← e]
  exact (ri_fit.lift.mul u).padL (by toll)

omit [PagesTheory] [Differential] in
private theorem lane {f : Fleet} {a} (h : Aboard whole f a)
    (u : ∀ p : Site, limits p.pos → a p ≤ loss) : bottom f :=
  (Fit.const (x := f) h).padL u

omit [Layout] [LayoutBounds] [PagesTheory] [Differential] in
private theorem surface {f : Base} {a} (h : Plain f a)
    (u : ∀ x, limits x → a x ≤ loss) : top f :=
  (Fit.const (x := f) h).pad u

omit [PagesTheory] [Differential] in
private theorem dry {f} (e : f = 0) : bottom f := by
  rw [e]
  exact Fit.zero.padL (by toll)

abbrev Light (s : Tale) := Storywise top bottom s

theorem light {l : Launch} {s : Song} (hl : l.Good) (hs : s.Good l) : Light s.story where
  u := from_offset (lane hs.film.u (by toll)) free_fit
  v := lane hs.film.v (by toll)
  w := dry hs.solution.dry
  m := from_offset
    (lane hs.film.m (by intro p hp; unfold strayMass patches; split <;> trop [hp]))
    (lane hl.basis.budget (by intro p _; unfold patches; split <;> trop []))
  h := lane hs.film.h (by toll)
  pressure := lane hs.film.press (by toll)
  wx := lane hs.film.wx (by toll)
  wa := from_offset (lane hs.film.wa (by toll)) (Fit.one.padL (by toll))
  wq := dry hs.solution.dryThread
  k := k_full (lane hs.film.k (by toll))
  rimH b := surface (hs.film.height b) (by toll)
  rimP b := surface (hs.film.rimPress b) (by toll)

end Balance

/-!
## Fitness for the archive
-/

open ChamberSolution ThroughLayer
open scoped FastScroll

omit [Scale] [EmissionCurve] [EmissionCurve.Props] in
theorem charge : loss ≤ Real.exp (cfg.B 190) := by trop []

namespace Recorder

omit [EmissionCurve] [EmissionCurve.Props] in
theorem lane_norm (f) : ‖lane f‖ ≤ ‖f‖ :=
  pi_norm_mono fun b => pi_norm_mono fun i => win.slab.hearQ.norm_play_le (f b i)

open Balance

private theorem top_le {f} (h : Balance.top f) : ‖ground f‖ ≤ loss :=
  (listening.norm_play_le _).trans h.norm_const

variable [Layout]

section

variable [LayoutBounds]

theorem bottom_le {f} (h : bottom f) : ‖lane f‖ ≤ loss :=
  (lane_norm _).trans h.norm_const

private theorem poised_lane {f} (h : bottom f) (b i) :
    Scroll.Poised (lane f b i) :=
  have e : Aboard whole f (fun _ => loss) := h.earn 0 (by simp)
  ⟨win.slab.hearQ.play_real (e.reality b i),
   win.slab.hearQ.play_zPeriodic rfl rfl rfl (e.periodic b i),
   (win.slab.hearQ.play_trig (v := (((0, 1), 0), 0)) rfl rfl rfl _).turn (by
     simp only [Prod.smul_mk, smul_zero, smul_eq_mul, mul_one, mul_zero])⟩

theorem poised {s} (h : Light s) :
    Storywise (fun _ => True) (fun f => ∀ b i, Scroll.Poised (f b i)) (tale s) :=
  Storywise.of_all (fun j => by
    rw [tale, Story.cell_via]
    exact poised_lane (h.cell j)) (fun _ => trivial)

theorem slim {s} (h : Light s) : ‖tale s‖ ≤ loss := by
  simp only [tale, Story.norm_le_iff, Story.cell_via, Story.base_via]
  exact ⟨fun j => bottom_le (h.cell j), fun j => top_le (h.base j)⟩

theorem short {f} (h : Aboard whole f (layers (decay 0.80))) :
    ‖lane f‖ < ‖EmissionCurve.width‖ :=
  have j : Fit (fun _ => (f : Fleet)) (fun _ => scalePowerNorm (-0.0008)) :=
    (Fit.const (x := (f : Fleet)) h).padL (by toll)
  ((lane_norm _).trans j.norm_const).trans_lt (by trop [])

end

omit [EmissionCurve] [EmissionCurve.Props] [Layout] in
theorem rim (s i) : (tale s).rim i = (s.rim i).via ground :=
  by cases i <;> rfl

variable [Skyline] [ChargingGeometry.Selected] [SkylineLaw]

omit [EmissionCurve] [EmissionCurve.Props] in
theorem string_read (σ b i) {x} (hx : x ∈ stage.qSlab.dom) :
    lane (stringVol win.slab σ) b i x = string σ b i x.2 := by
  let d := win.slab.hearQ
  refine (d.play_sector (stringVol _ σ b i) hx).trans ?_
  rw [stringVol_spec _ _ _ (d.dom hx), Pack.sector_single, map_zero, wave_zero, one_smul]
  rfl

end Recorder

namespace Song.Good

open Recorder
variable [Layout] [LayoutBounds] [Differential] [PagesTheory]
    {l} {s : Song} (h : s.Good l)
include h

omit [Differential] [PagesTheory] in
theorem dry : (tale s.story).film.w = 0 :=
  (congrArg lane h.solution.dry).trans (map_zero _)

omit [Differential] [PagesTheory] in
private theorem zero (b i x) : (tale s.story).film.w b i x = 0 := by
  rw [h.dry]
  rfl

theorem slim (hl : l.Good) : (s.scroll l).Slim :=
  (Recorder.slim (Balance.light hl h)).trans charge

variable [Skyline] [ChargingGeometry.Selected] [SkylineLaw]

theorem sound (hl : l.Good) {σ} (he : l.weight = stringVol win.slab σ) :
    (s.scroll l).Sound σ where
  laws := laws h.solution.laws
  traces i := by
    change c.Traces p stage.dom wallP ((tale s.story).rim i) _
    rw [Recorder.rim]
    exact traces (h.solution.reach i) (h.solution.traces i)
  poised := poised (Balance.light hl h)
  realAir i :=
    let a := h.air.size i
    let d := win.slab.hearSky
    ⟨d.play_real a.φ.real, d.play_real a.r.real, d.play_real a.z.real, d.play_real a.ang.real⟩
  height := short h.film.h
  rim i := by
    change ‖((tale s.story).rim i).h‖ < _
    rw [Recorder.rim]
    exact (listening.norm_play_le _).trans_lt (h.solution.reach i)
  coefficient b i _ hx := by
    change lane l.weight b i _ = _
    rw [he]
    exact string_read σ b i hx
  quiet b i _ _ _ := h.zero ..
  marker b i _ _ _ _ := h.zero ..
  speed := Scroll.velocity_bound _ floor_long
    ((Recorder.slim (Balance.light hl h)).trans (by trop []))
  density := (bottom_le (Balance.light hl h).m).trans (by trop [])

end Song.Good

/-!
## Steering labels through the long flight

Ferry criterion for physical fields in the scroll coordinates. On a
fixed-time horizontal slice the coordinate drift differs from its
free-stream profile by a decaying amount. The field tile supplies
the auxiliary derivative bounds for interpolation.
-/

open Set Matrix Recorder

namespace Steering

abbrev TimeSet := win.tile.dom
abbrev Space := qBand.space
abbrev whereAt (y t x) := Site.ofVec t y x

omit [EmissionCurve] [EmissionCurve.Props] in
private theorem window : Steer.Window stage TimeSet where
  op := win.tile.isOpen
  ord := win.ordConnected
  span _ ht := (upper ht).trans (by trop [])
  dom _ h := ⟨⟨h, trivial⟩, trivial⟩
  wide hx ha :=
    have w : Steer.width ≤ ‖K‖⁻¹ := by trop []
    ⟨⟨win.tile.zero_mem_cap, hx.trans w⟩, ha.trans w⟩
  radius := by change _ ≤ ‖ns (-2)‖; trop []

abbrev sample (b i y) (f : Fleet) (t x) := cre (lane f b i (whereAt y t x))

variable (b : Block) (i : Strip) {y} (hy : y ∈ yBand.dom)
include hy

variable [Layout] [LayoutBounds] [Differential] [PagesTheory]
  {t} (ht : t ∈ TimeSet)
include ht

omit [Differential] [PagesTheory] in
private theorem bound {f a} (h : Aboard whole f (layers a)) {x} (hx : x ∈ Space) :
    ‖sample b i y f t x‖ ≤ a (t, x 0) :=
  let s : Site := ⟨b, i, (t, x 0), y, x 2⟩
  have good : s.Valid := ⟨⟨ht, trivial⟩, ⟨⟨ht, trivial⟩, hy⟩, hx⟩
  (norm_cre_le _).trans
    (win.slab.hearQ.norm_play_apply_le (window.mem hy ht hx) (h.pays good).norm)

omit ht hy [EmissionCurve] [EmissionCurve.Props] [Differential] [PagesTheory] in
theorem cruise_site {x} (hx : x ∈ stage.qSlab.dom) :
    lane cruise b i x = (Itin.lab b i).v x.2 := by
  refine (win.slab.hearQ.play_sector (Itin.lab b i).proto hx).trans ?_
  rw [Atlas.proto, Packet.ev_single, Atlas.protoFld_apply _ (win.slab.hearQ.dom hx),
    Pack.sector_single, map_zero, wave_zero, one_smul]
  rfl

variable {l} {s : Song} (h : s.Good l)
include h

omit [Differential] [PagesTheory] in
private theorem glides {x} (hx : x ∈ Space) :
    Steer.Glides ((s.scroll l).drift b i y t x) ((Itin.lab b i).v (x 2)) t := by
  have n : 0 ≤ decay 1.67 (t, x 0) := Real.rpow_nonneg (norm_nonneg _) _
  have le : decay 1.67 (t, x 0) ≤ Steer.tail t := by trop [lower ht]
  constructor
  · have u := bound b i hy ht (a := decay 1.67) h.film.u hx
    unfold sample at u
    rw [map_sub, Pi.sub_apply, Pi.sub_apply, TrigonometricField.sub_apply, map_sub,
      cruise_site b i (window.mem hy ht hx), cre_ofReal] at u
    exact u.trans le
  · exact (bound b i hy ht (a := fun p => decay 1.67 p / rad p ^ 2) h.film.v hx).trans
      ((div_le_self n (one_le_pow₀ (EmissionCurve.one_le_r _))).trans le)
  · change cre ((tale s.story).film.w b i _) = _
    rw [h.dry]
    exact map_zero _

omit ht hy

theorem ferries (hl : l.Good) : (s.scroll l).Ferries TimeSet :=
  fun b i _ hy => (window.ferries hy (h.slim hl) (Itin.lab b i).v
    (fun _ ht _ hx => glides b i hy ht h hx)).mono .rfl (by trop [])

end Steering

end HarmonicTransfer.CylinderEvolution

end

end OAI.MathematicalPhysics.NavierStokes
