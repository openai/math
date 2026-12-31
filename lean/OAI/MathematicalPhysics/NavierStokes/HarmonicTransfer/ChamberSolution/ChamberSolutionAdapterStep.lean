module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.SingleStressBasic
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Retention
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TheyMeet
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ThroughLayer.VacuumOfShortConstruction
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ChamberSolution.Adapter
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ChamberSolution.Splice
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ChamberSolution.StripEquations
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Resize
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Seam.Clock
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TFast

/-!
# Assembling the terminal reel

Paper II A14–17, using the generic reading results of `Adapter`.

* Long and short: stages and seam identities. Pass density all
  the way through short, in preparation for impulse.
* Impulse and its seam; precise retention also in the idle case.
* Certify all three in turn (vacuum inheritance starting from
  the A4–6 vacuum).
* Switch twice and verify the resulting reel and its provenance.

Steps `beforeStep` (before impulse) and `finaleStep` (after).
-/

open OAI.Analysis.AsymptoticField.AnalyticDisc OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.Analysis.AsymptoticField.SmoothRepresentative
open scoped OAI.Analysis.AsymptoticField.StandardScale OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section
namespace HarmonicTransfer.ChamberSolution

open Analysis.AsymptoticField ThroughLayer

namespace Adapter

open Set FiberEquations Impulse
open scoped FastCol FastPack FastScroll

/-! ## Times and domains -/

variable [Scale]

abbrev shortI := Segment.full.tile.dom

theorem short_nodes : nodes shortI ⊆ Segment.full.flimsy.dom :=
  fun _ h => ⟨⟨h, trivial⟩, trivial⟩

theorem tubeReach {y} (hy : y ∈ tube) : ‖y 2‖ < Column.reach := by
  have := norm_mono (abs_nonneg _) hy.le
  rw [norm_abs_eq_norm] at this
  exact this.trans_lt (by tfast)

variable [Params]

theorem kick_nodes : nodes clock.dom ⊆ tile.dom := fun _ h => mem_tile.mpr h

abbrev baseTimes := late ∩ Iio start

section
variable [EmissionCurve]

theorem splice_sync {I c} {f g h : Reel}
    (l : f.Sync (I ∩ Iic c) h) (r : g.Sync (I ∩ Ioi c) h) :
    (f.splice c g).Sync I h := by
  apply Reel.Sync.of_singletons
  intro t ht σ hσ
  rw [Reel.splice]
  refine (Pic.Sync.select _ t).trans ?_
  split
  · exact (l σ hσ).mono (singleton_subset_iff.mpr ⟨ht, by assumption⟩)
  · exact (r σ hσ).mono (singleton_subset_iff.mpr ⟨ht, lt_of_not_ge (by assumption)⟩)

end

theorem switch_dawn : Switch changeover (-Dawn) shortTimes late where
  left := open_late.inter (OpenRep.Iio _)
  right := shortTimes_open
  left_ord := ord_late.inter ordConnected_Iio
  right_ord := ord_late.inter ordConnected_Ioi
  out_ord := ord_late
  left_sub := inter_subset_left
  right_sub := inter_subset_left
  before := fun _ h => ⟨h.1, Overlap.of_le h.2⟩
  after := fun _ h => ⟨h.1, FocusingFixedPoint.start_lt_dawn.trans_le h.2⟩

variable [FarApart]

/-- Agreement will extend through `start`, but for
certification we'll hand over to impulse a little earlier. -/
theorem switch_coda : ∃ t, Switch baseTimes t clock.dom late := by
  obtain ⟨c, hc, cs⟩ := mem_closure_iff.mp
    (show start ∈ closure (Iio start) by rw [closure_Iio]; exact le_rfl)
    _ clock.isOpen start_mem
  exact ⟨c, {
    left := open_late.inter (OpenRep.Iio _)
    right := clock_open
    left_ord := ord_late.inter ordConnected_Iio
    right_ord := clock_ord
    out_ord := ord_late
    left_sub := inter_subset_left
    right_sub := clock_late
    before := fun _ h => ⟨h.1, lt_of_le_of_lt h.2 cs⟩
    after := fun t h => (le_total t start).elim
      (fun ht => clock_ord.out hc start_mem ⟨h.2, ht⟩) (clock_of h.1)
  }⟩

theorem past {t} (ht : t ∈ shortI) : freeze t ∈ CylinderEvolution.win.tile.dom :=
  longTimes_mem (freeze_long ht)

theorem back {t} (ht : t ∈ CylinderEvolution.win.tile.dom) :
    CylinderEvolution.zeta t ∈ Seam.departure :=
  ⟨CylinderEvolution.zeta_mem ht,
    (CylinderEvolution.zeta_lt_hold _).trans CylinderEvolution.hold_lt_covered⟩

theorem long_nodes : nodes CylinderEvolution.win.tile.dom ⊆ CylinderEvolution.stage.dom :=
  fun _ h => ⟨⟨h, trivial⟩, trivial⟩

open LayerCharging in
theorem warm_day {t} (ht : t ∈ CylinderEvolution.win.tile.dom) :
    Slot.slot (CylinderEvolution.zeta t) ∈ SingleStress.longDays := by
  have lo : ChargingGeometry.entry ≤ (2 / 3 : 𝓡) := by norm_num [ChargingGeometry.entry]
  exact ⟨after_of_le (lo.trans (Seam.Quiet.zeta ht).still.ge), (Seam.Quiet.zeta ht).lt_hi⟩

/-! ## Tools -/

variable [Capacity]

omit [FarApart] in
@[elab_without_expected_type]
theorem listen {E : Type} [NormedAddCommGroup E] [NormedSpace 𝓡 E]
    {f : Request → E} (h : RigOn f requestSet) :
    RigOn (fun x => f (x.1.request x.2)) probes :=
  fun _ d e => h (d.fst.fst.fst.prodMk (d.fst.fst.snd.prodMk d.snd))
    (fun _ hz => Prompt.OK.request (e _ hz).1 (e _ hz).2)

variable [EmissionCurve] [Skyline]

/-- Certification from exact matches on two overlapping windows. -/
theorem join [EmissionCurve.Props]
    {I I' c J K C D E} {f g h : Prompt → Reel} (sw : Switch I c J K)
    (l : Season f I' C) (r : Season g J D) (sub : I ⊆ I')
    (el : ∀ {q : Prompt}, q.OK → (h q).Sync I (f q))
    (er : ∀ {q : Prompt}, q.OK → (h q).Sync J (g q))
    (hc : 1 ≤ C) (hd : 1 ≤ D) (le : C * D ≤ E) :
    Season h K E where
  phase hq := sw.phase (l.phase hq) (r.phase hq) sub (el hq) (er hq) hc hd le
  rig ht x hx := (sw.cover ht).elim
    (fun a => (l.rig (sub a) x hx).congr fun _ hz => ((el hz.1 _ hz.2).vac a hx).symm)
    (fun a => (r.rig a x hx).congr fun _ hz => ((er hz.1 _ hz.2).vac a hx).symm)

/-! ## Long flight -/

variable [Tune] [Harp] [CylinderEvolution.Route]

abbrev longScroll (q : Prompt) (σ) := CylinderEvolution.scroll (Harp.note (q.request σ))
abbrev longJump (q : Prompt) (σ) := CylinderEvolution.addendum (Harp.note (q.request σ))

variable [TuneOK] [HarpOK] [CylinderEvolution.Route.Palimpsest]

theorem trip {q : Prompt} (hq : q.OK) {σ} (hσ : σ ∈ loose) :
    CylinderEvolution.Voyage (Harp.note (q.request σ)) :=
      CylinderEvolution.voyage _ (hq.request hσ).note

variable [MovingLoop] [MovingLoop.Wind] [Seam.Floe] [Prelude] [Seam.Law]

theorem long_tracks : Tracks longScroll (fun q => q.slow.veil) longOld longJump where
  mem := long_nodes
  post hq σ hσ :=
    let v := trip hq hσ
    ⟨v.sound, v.sound.of_slim v.slim CylinderEvolution.floor_long, v.ferries⟩
  accounts {q} hq σ hσ i n hn h hh := by
    -- Total = inherited + jump + slow incident; the incoming reading in
    -- the play law is precisely the inherited branch.
    have a : Scroll.earth n.a
        ((CylinderEvolution.enter (Harp.note (q.request σ))).readAir i
          ((CylinderEvolution.zeta n.t, n.x), n.a) h) =
        (longOld q).2 i ((n.t, σ), n.atHeight h) := by
      rw [(Seam.Law.meet hq σ hσ).air i (back hn) h hh]
      exact Scroll.earth_cyl n.a _ _
    rw [longScroll, (trip hq hσ).play.earth i hn hh, a, one_smul]
    exact add_right_comm _ _ _
  story := (listen (CylinderEvolution.rig_scroll.comp Harp.rig_note Harp.maps_note)).fst
  jump := listen (CylinderEvolution.rig_addendum.comp Harp.rig_note Harp.maps_note)

variable [PagesTheory] [EmissionCurve.Props] [Incident.StreamLaw]

-- Compare reel cells to scroll cells, without unfolding field readings.
attribute [local irreducible] Scroll.cell

/-- Quiet charging-to-long handoff. -/
theorem follows_long {q : Prompt} (hq : q.OK) :
    (longReel q).Follows Seam.ξ Seam.dj Seam.shift charge (Prelude.reel q) overlap := by
  intro σ hσ
  have iw : overlap ⊆ CylinderEvolution.win.tile.dom :=
    overlap_changeover.trans (changeover_long.trans longTimes_mem)
  have od : overlap ⊆ Seam.departure :=
    fun _ ht => ⟨iw ht, (overlap_early ht).trans CylinderEvolution.overlap_lt_covered⟩
  have ol : overlap ⊆ CylinderEvolution.overlapTimes := fun _ ht => ⟨iw ht, overlap_early ht⟩
  have meet := Seam.Law.meet hq σ hσ
  have cells (u i) {s} (hs : s ∈ sites overlap) :
      Patch.IceRel (Seam.dj s.x) (Seam.shift s.x)
        ((Prelude.reel q σ).cell u i (s.old Seam.ξ)) ((longReel q σ).cell u i s) := by
    have op : IsOpen CylinderEvolution.overlapTimes :=
      CylinderEvolution.win.tile.isOpen.inter isOpen_Iio
    have hm : nodes CylinderEvolution.overlapTimes ⊆ CylinderEvolution.stage.dom :=
      (nodes_mono inter_subset_left).trans long_nodes
    have eq := Scroll.cell_agree (p := longScroll q σ)
      (q := CylinderEvolution.enter (Harp.note (q.request σ)))
      (by rw [op.interior_eq]; exact subset_closure)
      hm hm (trip hq hσ).seam u i (sites_mono ol hs)
    rw [show (longReel q σ).cell = (longScroll q σ).cell from rfl, eq]
    exact meet.cell u i (sites_mono od hs)
  refine ⟨cells, ?_⟩
  intro i n hn
  let h := ((longReel q σ).rim i n).h
  have hh : ‖h‖ < Column.reach :=
    (trip hq hσ).sound.rim_lt rfl i (long_nodes (nodes_mono iw hn))
  have coord : Seam.coord (n.atHeight h) =
      (n.old Seam.ξ).atHeight ((Prelude.reel q σ).rim i (n.old Seam.ξ)).h := by
    have he : ((Prelude.reel q σ).rim i (n.old Seam.ξ)).h = Seam.oldHeight n.x h := by
      cases i
      · exact (cells .inner .lf (inner_mem hn)).h
      · exact (cells .outer .rf (outer_mem hn)).h
    rw [he]
    rfl
  have inherited : (longOld q).2 i ((n.t, σ), n.atHeight h) =
      Seam.convert ((Prelude.reel q σ).total charge i (n.old Seam.ξ)) := by
    rw [Pic.total, show (n.old Seam.ξ).t = Slot.slot n.t from rfl,
        meet.blank _ (od hn), add_zero, ← coord]
    change Seam.convert ((Prelude.reel q σ).branch i (Slot.slot (CylinderEvolution.zeta n.t)) _) = _
    rw [CylinderEvolution.zeta_overlap (overlap_early hn).le]
  have e : (longReel q σ).total rail i n = (longOld q).2 i ((n.t, σ), n.atHeight h) := by
    have hj := ((trip hq hσ).blank n.t (ol hn)).shore (iw hn) i (y := n.atHeight h) hh
    change _ + EmissionCurve.Shoal.shore cre i
      (CylinderEvolution.addendum (Harp.note (q.request σ))) (n.t, n.atHeight h) +
      spate q.slow.veil n.t _ = _
    rw [hj, Incident.StreamLaw.spate_slow_zero _ hq.slow hn.1.2.le, add_zero, add_zero]
  rw [e, inherited]
  exact (smul_inv_smul₀ Slot.vStar_pos.ne' _).symm

/-! ## Short stage and positivity -/

-- Keep a common section context (in these file-local lemmas)
-- as we step through the remaining stages.

variable [Short] [Layout] [ShortOK] [ShortSeam] [ShortFerries]

abbrev shortScroll (q : Prompt) (σ) := Short.scroll .full (q.request σ)
abbrev shortJump (q : Prompt) (σ) := Short.addendum .full (q.request σ)

omit [PagesTheory] [EmissionCurve.Props] in
theorem short_tracks : Tracks shortScroll (fun q => q.slow.veil) shortOld shortJump where
  mem := short_nodes
  post hq σ hσ :=
    let g := (hq.request hσ).good .full
    ⟨g.sound, g.sound.of_slim g.slim floor_short, ShortFerries.ferries (hq.request hσ)⟩
  accounts {q} hq σ hσ i n hn h hh := by
    let m : Node := ((freeze n.t, n.x), n.a)
    let pt := rail.place n h
    have a : Scroll.earth n.a
        ((Short.older (q.request σ)).readAir i m h) =
        (longReel q σ).branch i (freeze n.t) (n.atHeight h) + spate q.slow.veil (freeze n.t) pt :=
      long_tracks.accounts hq σ hσ i m (past hn) h hh
    rw [shortScroll, (ShortSeam.play (hq.request hσ) .full).earth i hn hh, a, smul_add,
      add_assoc (_ • (longReel q σ).branch ..)]
    rw [add_right_comm]
    exact congrArg (_ + ·) (Incident.StreamLaw.spate_change hq.slow n.t pt).symm
  story := listen (ShortOK.story .full)
  jump := listen (ShortOK.jump .full)

omit [TuneOK] [HarpOK] [CylinderEvolution.Route.Palimpsest]
  [Seam.Law] [Incident.StreamLaw] [ShortFerries] in
/-- Exact agreement on overlap: `freeze` is still identity
and the latest jump blank. -/
theorem short_sync {q : Prompt} (hq : q.OK) :
    (shortReel q).Sync (shortI ∩ {t | ThroughLayer.Overlap t}) (longReel q) := by
  intro σ hσ
  let J := shortI ∩ {t | ThroughLayer.Overlap t}
  have adj {t} (ht : t ∈ J) : ThroughLayer.Adjacent t := Overlap.adjacent ht.2
  have op : IsOpen J := Segment.full.tile.isOpen.inter Overlap.openSet
  have jl : J ⊆ CylinderEvolution.win.tile.dom := fun _ ht => by
    simpa [(adj ht).freeze_eq] using past ht.1
  have js : nodes J ⊆ Segment.full.flimsy.dom :=
    (nodes_mono inter_subset_left).trans short_nodes
  have jm : nodes J ⊆ Segment.full.overlap := fun _ hn => ⟨js hn, hn.2⟩
  have hr := hq.request hσ
  have blank {t} (ht : t ∈ J) : (shortJump q σ).Blank t :=
    fun x a => (hr.good _).blank _ (jm ht)
  exact {
    alike := Scroll.cell_agree (p := shortScroll q σ) (q := longScroll q σ)
      (by rw [op.interior_eq]; exact subset_closure)
      js ((nodes_mono jl).trans long_nodes)
      ((ShortSeam.seam hr _).mono jm)
    inc := fun _ => rfl
    vac := fun {t} ht x hx => by
      change freezeSpeed t • (longReel q σ).vac (freeze t) x +
        (shortJump q σ).current t x = _
      rw [(blank ht).current ht.1 hx, add_zero, (adj ht).freezeSpeed_eq,
        (adj ht).freeze_eq, one_smul]
    branch := fun i {t} ht y hy => by
      change freezeSpeed t • (longReel q σ).branch i (freeze t) y +
        EmissionCurve.Shoal.shore cre i (shortJump q σ) (t, y) = _
      rw [(blank ht).shore ht.1 i (tubeReach hy), add_zero, (adj ht).freezeSpeed_eq,
        (adj ht).freeze_eq, one_smul]
  }

/-- Pass density from charging to the entire short stage.
Use stamps and seam identities alone. -/
theorem before [FirstLaw] [Seam.Iced] [MovingLoop.Room] : Impulse.Before where
  positive {r} hr u i _ hs := by
    let q : Prompt := ((r.slow, r.target), 0)
    have hq : q.OK := ⟨hr.slow, hr.target, Match.Kick.ok_zero⟩
    have loose' : r.stress ∈ loose := hr.stress
    have hs₀ := FirstLaw.handoff hq _ loose' _ (follows_long hq _ loose') term_seam_overlap
    have cost : 1 ≤ fare := by tfast
    have runL : Run CylinderEvolution.win.tile.dom :=
      ⟨CylinderEvolution.win.tile.isOpen, CylinderEvolution.win.ordConnected⟩
    have tl := overlap_changeover term_seam_overlap
    have dense := (long_tracks.stamp hq loose').sustain runL cost (long_mem tl.1 tl.2) hs₀
    have daw : ThroughLayer.Overlap (-Dawn) := .of_le le_rfl
    have dt : -Dawn ∈ shortI := short_mem late_change FocusingFixedPoint.start_lt_dawn.le
    have sync := (short_sync hq _ loose').symm.alike
    have hand := dense.transfer (sync.mono (singleton_subset_iff.mpr ⟨dt, daw⟩))
      (singleton_subset_iff.mpr (long_mem late_change daw)) le_rfl
    have runS : Run shortI := ⟨Segment.full.tile.isOpen, Segment.full.win.ordConnected⟩
    exact ((short_tracks.stamp hq loose').sustain runS cost dt hand).positive u i
      ⟨hs.1.1.1.1, hs.1.2, hs.2⟩

/-! ## Impulse -/

variable [Record] [RecordOK]

omit [PagesTheory] [EmissionCurve.Props] in
theorem kick_tracks :
    Tracks Record.scroll (fun q => q.trial.veil) (fun q => (shortReel q).wet) Record.jump where
  mem := kick_nodes
  post hq σ hσ :=
    let g := RecordOK.good hq hσ
    ⟨g.sound, g.calibre, g.ferries⟩
  accounts {q} hq σ hσ i n hn h hh := by
    have a : Scroll.earth n.a ((older q σ).readAir i ((id n.t, n.x), n.a) h) =
        (shortReel q σ).branch i n.t (n.atHeight h) + spate q.slow.veil n.t (rail.place n h) :=
      short_tracks.accounts hq σ hσ i n (clock_short hn) h hh
    rw [(RecordOK.good hq hσ).play.earth i hn hh, a, one_smul, add_assoc
      ((shortReel q σ).branch ..), add_right_comm]
    exact congrArg (_ + ·) (Incident.StreamLaw.spate_trial q.trial n.t (rail.place n h)).symm
  story := RecordOK.story
  jump := RecordOK.jump

omit [TuneOK] [HarpOK] [CylinderEvolution.Route.Palimpsest]
  [Seam.Law] [Layout] [ShortOK] [ShortSeam] [ShortFerries] in
/-- Agreement through nominal switch time and even after, in the idle case. -/
theorem kick_sync {q : Prompt} (hq : q.OK) :
    (kickReel q).Sync (common q) (shortReel q) := by
  intro σ hσ
  have sub : common q ⊆ clock.dom := fun _ h => h.1
  have dense : common q ⊆ closure (interior (common q)) := by
    rintro t ⟨ht, h | h⟩
    · have inc : clock.dom ∩ Iio start ⊆ interior (common q) :=
        interior_maximal (fun _ hh => ⟨hh.1, Or.inl (le_of_lt hh.2)⟩)
          (clock.isOpen.inter isOpen_Iio)
      exact closure_mono inc (clock.isOpen.inter_closure ⟨ht, by rwa [closure_Iio]⟩)
    · have inc : clock.dom ⊆ interior (common q) :=
        interior_maximal (fun _ hh => ⟨hh, Or.inr h⟩) clock.isOpen
      exact subset_closure (inc ht)
  have g := RecordOK.good hq hσ
  exact {
    alike := Scroll.cell_agree (p := Record.scroll q σ) (q := shortScroll q σ)
      dense ((nodes_mono sub).trans kick_nodes)
      ((nodes_mono (sub.trans clock_short)).trans short_nodes) g.seam
    inc := fun ht => funext fun x => Incident.StreamLaw.spate_idle x hq.trial ht.2.symm
    vac := fun {t} ht x hx => by
      rw [kick_vac, (g.blank t ht).current ht.1 hx, add_zero]
    branch := fun i {t} ht y hy => by
      change (shortReel q σ).branch i t y +
        EmissionCurve.Shoal.shore cre i (Record.jump q σ) (t, y) = _
      rw [(g.blank t ht).shore ht.1 i (tubeReach hy), add_zero]
  }

/-! ## Vacuum inheritance -/

open LayerCharging

variable [MovingLoop.Room] [Seam.Iced]
  [Pedal] [Choir] [Protocol] [Engine] [Meter] [BankJump] [Cavity.Reference]
  [SingleStress.PreludeLaw] [Cavity.RefGood]

omit [Short] [Layout] [ShortOK] [ShortSeam] [ShortFerries] [Record] [RecordOK] in
/-- Pull the original exterior and branches by quiet inheritance.
`SingleStress.PreludeLaw.warm` already gives this whole vacuum good;
for exterior analyticity we also use its specific construction. -/
theorem long_season : Season longReel longTimes fare := by
  refine long_tracks.season longTimes_open longTimes_mem
    (fun hq => Incident.StreamLaw.slow hq.slow) ?_ ?_
  · intro q hq
    let π (s : Gap.Panel) := (Slot.slot (CylinderEvolution.zeta s.1), s.2)
    have reg : RegularOn π (base longTimes) :=
      ((RegularOn.const _).add ((CylinderEvolution.regular_zeta.comp RegularOn.id.fst
        (fun _ _ => trivial)).mul (.const _))).prod RegularOn.id.snd
    have maps : MapsTo π (base longTimes) (base SingleStress.longDays) :=
      fun _ h => ⟨warm_day (longTimes_mem h.1), h.2⟩
    obtain ⟨good, decay⟩ := SingleStress.PreludeLaw.warm hq
    exact ⟨Seam.Inheritance.good (open_base longTimes_open) reg maps
      (fun _ h => (Seam.Quiet.zeta (longTimes_mem h.1)).still.rest) good,
      Seam.Inheritance.decay maps decay⟩
  · intro t ht x _
    have s := Seam.Quiet.zeta (longTimes_mem ht)
    refine ((Seam.Inheritance.rig false s.mem s.still.rest x).comp
      SingleStress.PreludeLaw.rig_bid SingleStress.PreludeLaw.valid_bid).congr (fun z _ => ?_)
    rw [longOld, Reel.wet, SingleStress.PreludeLaw.vac, SingleStress.PreludeLaw.branch]
    rfl

omit [Record] [RecordOK] in
theorem short_season : Season shortReel shortTimes fare := by
  refine short_tracks.season shortTimes_open shortTimes_mem
    (fun hq => Incident.StreamLaw.slow hq.slow) ?_ ?_
  · intro q hq
    let π (s : Gap.Panel) := (freeze s.1, s.2)
    have maps : MapsTo π (base shortTimes) (base longTimes) :=
      fun _ h => ⟨freeze_long (shortTimes_mem h.1), h.2⟩
    have old := (long_season.phase hq).clear
    have pull := Gap.Collar.Good.pull maps
      ((regular_freeze.comp RegularOn.id.fst (fun _ _ => trivial)).prod RegularOn.id.snd) old.good
    refine ⟨Gap.Collar.Good.scale (EmissionCurve.Track.valid (open_base shortTimes_open)) pull
      (regular_freezeSpeed.comp RegularOn.id.fst (fun _ _ => trivial)), fun s hs => ?_⟩
    simpa only [smul_zero] using! (old.decay _ (maps hs)).const_smul (freezeSpeed s.1)
  · intro t ht x hx _ hd he
    exact (Disc.const (freezeSpeed t)).smul
      (long_season.rig (freeze_long (shortTimes_mem ht)) x hx hd he)

theorem kick_season : Season kickReel clock.dom fare := by
  refine kick_tracks.season clock_open .rfl
    (fun hq => Incident.StreamLaw.trial hq.trial (fun _ h => slot_mem h)) ?_
    (fun _ ht => short_season.rig (clock_shortTimes ht))
  intro q hq
  have old := (short_season.phase hq).clear
  exact ⟨Gap.Collar.Good.restrict old.good (base_mono clock_shortTimes),
    fun _ hp => old.decay _ (base_mono clock_shortTimes hp)⟩

/-! ## Assembly -/

def middle (q : Prompt) : Reel := (longReel q).splice (-Dawn) (shortReel q)
def lastReel (q : Prompt) : Reel := (middle q).splice start (kickReel q)

omit [Skyline] [TuneOK] [HarpOK] [CylinderEvolution.Route.Palimpsest] [Seam.Law]
  [PagesTheory] [EmissionCurve.Props] [Incident.StreamLaw] [Layout] [ShortOK] [ShortSeam]
  [ShortFerries] [Record] [RecordOK] [MovingLoop.Room] [Seam.Iced] [Cavity.RefGood] in
theorem middle_idle (q : Prompt) : middle q.idle = middle q := by
  have l : longReel q.idle = longReel q := by
    unfold longReel longOld
    rw [SingleStress.PreludeLaw.idle]
  unfold middle shortReel shortOld
  rw [l]

section

variable {q : Prompt} (hq : q.OK)
include hq

omit [Record] [RecordOK] [MovingLoop.Room] [Seam.Iced] [Pedal] [Choir] [Protocol] [Engine]
  [Meter] [BankJump] [Cavity.Reference] [SingleStress.PreludeLaw] [Cavity.RefGood] [TuneOK]
  [HarpOK] [CylinderEvolution.Route.Palimpsest] [Seam.Law] [Incident.StreamLaw] [ShortFerries] in
theorem early : (middle q).Sync changeover (longReel q) :=
  splice_sync .refl ((short_sync hq).mono fun _ ht =>
    ⟨shortTimes_mem (switch_dawn.after ⟨ht.1.1, le_of_lt ht.2⟩), ht.1.2⟩)

omit [Record] [RecordOK] [MovingLoop.Room] [Seam.Iced] [Pedal] [Choir] [Protocol] [Engine]
  [Meter] [BankJump] [Cavity.Reference] [SingleStress.PreludeLaw] [Cavity.RefGood] [TuneOK]
  [HarpOK] [CylinderEvolution.Route.Palimpsest] [Seam.Law] [Incident.StreamLaw] [ShortFerries] in
theorem near : (middle q).Sync shortI (shortReel q) :=
  splice_sync ((short_sync hq).symm.mono fun _ ht => ⟨ht.1, Overlap.of_le ht.2⟩) .refl

section

omit [MovingLoop.Room] [Seam.Iced] [Pedal] [Choir] [Protocol] [Engine] [Meter] [BankJump] [Cavity.Reference] [SingleStress.PreludeLaw] [Cavity.RefGood] [TuneOK] [HarpOK] [CylinderEvolution.Route.Palimpsest] [Seam.Law] [ShortFerries]

theorem common_sync : (middle q).Sync (common q) (kickReel q) :=
  ((near hq).mono fun _ ht => clock_short ht.1).trans (kick_sync hq).symm

theorem kick : (lastReel q).Sync clock.dom (kickReel q) :=
  splice_sync ((common_sync hq).mono fun _ ht => ⟨ht.1, Or.inl ht.2⟩) .refl

theorem keep : (lastReel q).Sync (late ∩ {t | t ≤ start ∨ q.kick = 0}) (middle q) :=
  splice_sync .refl ((common_sync hq).symm.mono fun _ ht =>
    ⟨clock_of ht.1.1 (le_of_lt ht.2), ht.1.2⟩)

theorem firstHalf : (lastReel q).Sync (late ∩ Iic start) (middle q) :=
  (keep hq).mono fun _ ht => ⟨ht.1, Or.inl ht.2⟩

end

omit [MovingLoop.Room] [Seam.Iced] [Cavity.RefGood] [TuneOK] [HarpOK]
  [CylinderEvolution.Route.Palimpsest] [Seam.Law] [ShortFerries] in
theorem steady : (lastReel q.idle).Sync late (middle q) := by
  rw [← middle_idle q]
  exact (keep hq.idle).mono fun _ ht => ⟨ht, Or.inr rfl⟩

omit [MovingLoop.Room] [Seam.Iced] [Pedal] [Choir] [Protocol] [Engine] [Meter]
  [BankJump] [Cavity.Reference] [SingleStress.PreludeLaw] [Cavity.RefGood] [TuneOK]
  [HarpOK] [CylinderEvolution.Route.Palimpsest] [Seam.Law] [ShortFerries] in
theorem long : (lastReel q).Sync changeover (longReel q) :=
  ((firstHalf hq).mono fun _ ht =>
    ⟨ht.1, ((Overlap.early ht.2).neg.trans (clock_pos start_mem)).le⟩).trans (early hq)

omit [Skyline] [TuneOK] [HarpOK] [CylinderEvolution.Route.Palimpsest] [Seam.Law]
  [PagesTheory] [EmissionCurve.Props] [Layout] [ShortOK] [ShortSeam] [ShortFerries]
  [RecordOK] [MovingLoop.Room] [Seam.Iced] [Pedal] [Choir] [Protocol] [Engine]
  [Meter] [BankJump] [Cavity.Reference] [SingleStress.PreludeLaw] [Cavity.RefGood] in
theorem inc (σ t x) : (lastReel q σ).inc t x = spate q.trial.veil t x := by
  simp only [lastReel, Reel.splice, Pic.select]
  split
  next ht =>
    rw [Incident.StreamLaw.spate_idle x hq.trial (Or.inr ht)]
    simp only [middle, Reel.splice, Pic.select]
    split <;> rfl
  · rfl

end

/-- Matching over open overlaps: switch phases without having
to argue germ-by-germ about the splicing times here. -/
theorem finale : Season lastReel late lateFare := by
  have c : 1 ≤ fare := by tfast
  have m : Season middle late (fare * fare) :=
    join switch_dawn long_season short_season changeover_long
      early (fun hq => (near hq).mono shortTimes_mem) c c le_rfl
  obtain ⟨_, sw⟩ := switch_coda
  exact join sw m kick_season inter_subset_left
    (fun hq => (firstHalf hq).mono fun _ ht => ⟨ht.1, le_of_lt ht.2⟩)
    kick (by tfast) c (by tfast)

theorem closing :
    letI : Finale := ⟨lastReel⟩
    FinaleLaw ∧ Retention := by
  let : Finale := ⟨lastReel⟩
  constructor
  · exact {
      phase := finale.phase
      incident := fun hq σ _ t _ x => congrArg Prod.snd (inc hq σ t x)
      idle := fun hq σ hσ =>
        ((firstHalf hq).trans ((steady hq).symm.mono inter_subset_left) σ (disk_loose hσ)).alike
      follows := fun {q} hq σ hσ => by
        have small : (lastReel q σ).Within overlap :=
          fun b i _ hs => (finale.phase hq).within σ hσ b i _ ⟨(overlap_changeover hs.1).1, hs.2⟩
        have eq := (long hq).mono overlap_changeover σ hσ
        have f := follows_long hq σ hσ
        exact {
          cell := fun b i s hs => (eq.alike b i hs) ▸ f.cell b i hs
          vacuum := fun i n hn => (eq.total small hn rail i) ▸ f.vacuum i hn
        }
    }
  · exact {
      long := long
      short := fun hq =>
        ((firstHalf hq).mono fun _ ht => ⟨ht.1.1, ht.2⟩).trans ((near hq).mono fun _ ht => ht.1.2)
      idle := fun hq =>
        ((steady hq).mono inter_subset_left).trans ((near hq).mono inter_subset_right)
      kick := kick
      rig := fun ht => finale.rig ht _
    }

end Adapter

public theorem beforeStep [FiberEquations.PagesTheory] :
    WStep (Seam.Law CylinderEvolution.Route.Palimpsest ShortSeam ShortOK ShortFerries TuneOK HarpOK
      MovingLoop.Room Seam.Iced EmissionCurve.Props Incident.StreamLaw FirstLaw)
      (: Impulse.Before) := by
  filter_upwards with p
  intros
  exact Adapter.before

public theorem finaleStep [FiberEquations.PagesTheory] :
    WStep (Seam.Law CylinderEvolution.Route.Palimpsest ShortSeam ShortOK ShortFerries TuneOK HarpOK
      EmissionCurve.Props Seam.Iced Cavity.RefGood MovingLoop.Room
      SingleStress.PreludeLaw Incident.StreamLaw Impulse.RecordOK)
      (Finale FinaleLaw : Retention) := by
  filter_upwards with p
  intros
  let : Finale := ⟨Adapter.lastReel⟩
  obtain ⟨hfin, hret⟩ := Adapter.closing
  exact ⟨inferInstance, hfin, hret⟩

end HarmonicTransfer.ChamberSolution

end

end OAI.MathematicalPhysics.NavierStokes
