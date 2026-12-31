module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Cubic.Laurent.Suite
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Bell.Theory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Opal
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.GeoTorReel
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Einstein

/-!
# Window geometry and phases of the packet

Here we access the phase geometry (Bell, Porch etc.) of a Day for our packet.
This produces `Clef`, i.e. the raw estimates used in file `Pitch`.

Also:
* Build the phases as signals (Tone), with tracking across packets.
* Access some more background geometry: metric, inverse estimates, windows
  and support stability.
* Verify the symbolic inversion hypothesis used in gauge straightening.
  For this we also parameterize over a transverse bound of 0.9.
  Result: `Tune.tuning` sets the stage for working with suites.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Cubic.Laurent

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open scoped FastAdd
open scoped RealArith

open ZoomCalc

variable [Zoom]

open scoped Matrix

namespace Tune

theorem by_row [ArcTheory] {f : KV 4 → K} {x} (h : HolAt f x) (v) :
    difZ f x v = Bell.row f x ⬝ᵥ v := by
  rw [dotProduct_comm]
  simp only [dotProduct, Bell.row, ← smul_eq_mul, ← h.difZ_dir_smul, ← h.difZ_dir_sum]
  simp only [← Pi.single_smul, smul_eq_mul, mul_one, Finset.univ_sum_single]

variable {d : Day} (p : Packet d)

include p in
theorem plain : d.booth.Plain :=
  Booth.plain_of_stage p.sound.good p.sound.hues

include p in
theorem plump [Bell.Theory] : d.Plump :=
  Bell.Theory.plump p.sound

include p in
theorem windows [Bell.WindowTheory] : d.booth.Windows :=
  p.sound.ground.windows

theorem song [Bell.Theory] : d.CrestSong p.m :=
  (Bell.Theory.crests p.sound).song p.eligible.slot p.eligible.even p.eligible.mirror

theorem verse [Bell.Theory] (i s) : d.CrestVerse p.m i (p.J i) s :=
  (song p).verse i (p.eligible.clock i) s

theorem cushion [Bell.Theory] (s) : d.Cushion p.pen s :=
  (plump p).cushion p.tilt s

theorem crest_le : p.ice.pad ≤ (d.crestMesh p.m).pad :=
  Mesh.pad_mono (Mesh.cord_le_disc.trans (Mesh.disc_mono p.pitch_lt.le .rfl))

variable [Catalyst.Theory]

theorem bell_le : p.ice.pad ≤ d.soloIce.pad :=
  Mesh.pad_mono (Mesh.cord_le_disc.trans (Mesh.disc_mono p.rate_bounds.1 .rfl))

theorem chord_int [Bell.WindowTheory] : IntK p.m.chord :=
  ((windows p).ring.mp p.slot.chord).1

variable [Bell.Theory]

theorem verse_shift {j} (hj : j ∈ p.S.set) (i s) :
    d.CrestVerse (replaceDil p.m j) i (p.J i) s :=
  ((Bell.Theory.crests p.sound).song (p.eligible.replace_mem hj)
    p.eligible.even p.eligible.mirror).verse i (p.eligible.clock i) s

theorem fringe_U (s) : Fringe p.ice.pad 0 (p.U s) :=
  (cushion p s).U_soft.soft.restrict (bell_le p)

variable [Bell.WindowTheory]

theorem close {s x} (h : d.booth.Opal p.m.chord (3/4) (p.pen.q s x)) :
    d.booth.Close d.ret (p.pen.q s x) :=
  (cushion p s).listen (chord_int p)
    ((windows p).opal_mono (by norm_num : (3/4 : K) ≤ 0.95)
      (((cushion p s).opal ..).mp h))

omit [Catalyst.Theory] in
theorem listening {x} (hx : z x = 0) {i} (h : d.booth.silk p.m i x ≠ 0) (s) :
    d.listening s p.m.chord x := by
  have a : d.booth.window p.m.chord (d.booth.qWall x) ≠ 0 := by
    intro e; exact h (by simp only [Booth.silk, e, zero_smul])
  unfold Day.listening
  rw [(plump p).q_wall s hx]
  exact (windows p).opal ((windows p).near_mono (by norm_num : (2/5 : K) ≤ 0.95)
    ((windows p).window_out a))

variable [SpoolTheory]

theorem pot_eq {j x} (hj : j ∈ p.S.set) (hx : x ∈ Yard) (i s) :
    p.pot i j x =
      (0, (KC.I * (p.S.a j : KC)^2 * KC.wave (p.legPhase i s j (atWall x))) •
        Tint.wash (d.booth.silk p.m i (atWall x))) := by
  simp only [Packet.pot, Day.chordRaw, map_zero, zero_add, Packet.lab, label_leaf]
  change (0, (KC.I * (p.S.a j : KC)^2 * KC.wave _) •
      Tint.wash (d.booth.silk p.m i (atWall x))) = _
  by_cases e : d.booth.silk p.m i (atWall x) = 0
  · have h : (Tint.wash (0 : Sq 3 K) : Sq 3 KC) = 0 := by apply Tint.ext <;> simp
    rw [e, h, smul_zero, smul_zero]
  · have w := p.beltYard.z_set hx (anchor_zero wallFee_pos)
    have l : p.legPhase i s j (atWall x) = d.booth.wallPhase d.now 1
        (label p.idx j i) (atWall x) :=
      (verse_shift p hj i s).wall w (listening p w e s)
    rw [l]

end Tune

/-! ## The window and polarization -/

namespace Tune
open Tor AxK

variable {d : Day} (p : Packet d)

include p in
private theorem fringe_window [Bell.WindowTheory] (j) :
    Fringe (Mesh.disc 0 Set.univ).pad 0 (d.booth.window j) where
  lift := LiftsOn.comp (f := fun x => (j, x)) (p := Function.uncurry d.booth.window)
    (windows p).window_lifts (.pair (.const j) .id) (fun _ _ => trivial)
  price {q} _ :=
    let ⟨a, b⟩ := (windows p).window_mem j q
    Price.one.of_le a b
  arc {g} h :=
    have k : Low 0 d.booth.pitch := by
      have n := p.sound.ground.ticks.pitch_pos.ne'
      simpa using (p.sound.ground.frugal.pitch.inv (inv_ne_zero n))
    (windows p).window_hol j (g 0) k h.plot.1 h.plot.2

variable [Catalyst.Theory]

private theorem ti : Light p.yard.pad 0 (fun x => x 0) :=
  (((Light.id (S := Yard)).apply 0).comp
    (.of_le (Mesh.pad_mono Mesh.cord_le_disc))).mono p.rate_pos.le

variable [ArcTheory]

private theorem qi : Light p.yard.pad 0 (d.pencil.q false) := by
  have h : Fringe p.yard.pad 0 d.pencil.recv :=
    (p.sound.fleet.recv _).fringe_cord (le_trans (by rarith) p.rate_bounds.1)
  have g := ((fringe_light h).apply false).apply 0
  unfold Pencil.q
  simpa only [Pencil.recv, Pi.sub_apply, sub_add_cancel] using g.add (ti p)

private theorem rotator [ElemTheory] (i) :
    Fringe p.yard.pad 0 (fun x => ksp (rot (d.booth.yaw * x 0 / d.booth.lam)
      (ktx 0 (p.m.pol i)))) := by
  have k : Low 0 d.booth.lam :=
    have h : Low 0 (1/2 : K) := by
      simpa only [sub_zero] using (ExactPrice.one (A := K)).low.div (Price.ofNat 2) (by norm_num)
    h.of_abs_le (by
      rw [abs_of_pos (by norm_num : 0 < (1/2 : K))]
      exact (le_trans (by norm_num) p.sound.ground.ticks.lam_mem.1).trans (le_abs_self _))
  have a : Light p.yard.pad 0 (fun x => d.booth.yaw * x 0 / d.booth.lam) := by
    simp only [mul_div_right_comm d.booth.yaw _ d.booth.lam]
    have m : Price 0 d.booth.yaw := p.sound.ground.frugal.data 9
    exact (ti p).const_mul ((m.div k).mono (by norm_num))
  have c := a.cos le_rfl
  have s := a.sin le_rfl
  have z (j : Fin 3) : Tor.Star p.yard.pad 0 (fun _ => p.m.pol i j) :=
    .const (p.slot.taste_price.2.2 i j)
  refine (((c.mul (z 0)).sub (s.mul (z 1))).vector
    ((s.mul (z 0)).add (c.mul (z 1))) (z 2)).fringe.congr fun _ _ => ?_
  funext j; fin_cases j <;> rfl

theorem silk [ElemTheory] [SpoolTheory] [Bell.Theory] [Bell.WindowTheory] (i) :
    Fringe p.yard.pad 0 (fun x => d.booth.silk p.m i (atWall x)) := by
  have w := (fringe_window p p.m.chord).comp ((qi p).map (fun _ _ => trivial))
  have r := rotator p i
  refine (((w.smul (r.vecMulVec r)).mono (by norm_num)).comp p.map_wall).congr
    fun x hx => ?_
  simp only [atWall, Booth.silk,
    (plump p).q_wall false (p.beltYard.z_set hx (anchor_zero wallFee_pos))]

/-! ## Package the phase estimates -/

variable [ElemTheory] [SpoolTheory] [Bell.Theory] [Bell.WindowTheory] [IntegrationTheory]

theorem clef : p.Pitch where
  reelCozy := (plain p).cozy (abs_le.mpr p.ret_mem) p.rate_pos.le
  map_seat := (plain p).seat_map_ice (abs_le.mpr p.ret_mem) p.rate_pos.le
  U := fringe_U p
  B i s := ((verse p i s).snd.restrict (bell_le p)).mono (by norm_num)
  C i s := ((verse p i s).thd.restrict (bell_le p)).mono (by norm_num)
  dU s x hx l v := by
    have e : Bell.row (p.U s) x = _ := (cushion p s).row_U hx (close p l)
    rw [by_row ((fringe_U p s).holAt p.wideIce.cozy hx), e]
  wall_U hx s t :=
    congrArg d.booth.u (((plump p).q_tilt _ s hx).trans ((plump p).q_tilt _ t hx).symm)
  wall_leg _ hx i s t := (verse p i s).meets _ t hx
  silk := silk p
  wall_pot := pot_eq p
  total s := ((song p).wave_total s).restrict (crest_le p)
  tilt hj i s := (verse_shift p hj i s).wave.restrict (crest_le p)

end Tune

omit [Zoom] in
theorem makeClef [Catalyst.Theory] [ArcTheory] [ElemTheory] [IntegrationTheory]
    [Bell.Theory] [Bell.WindowTheory] [SpoolTheory] : Clef :=
  ⟨fun p => Tune.clef p⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.G.Cubic.Laurent.makeClef

/-! ## Tracking the tilted phases across slots -/

namespace Tune

open Ultra in
private theorem testi {x y : K} (h : IntK x) (k : IntK y) {a b : Hy ℝ}
    (u : Reads x a) (v : Reads y b) : Ev (|a-b| < 1/2 ↔ x=y) := by
  have m := (u.sub v).abs
  have half : Reads (1/2 : K) (1/2) := Reads.one.div (.ofNat 2) (by norm_num)
  by_cases e : x=y
  · exact (m.ev_lt half (by rw [e, sub_self, abs_zero]; norm_num)).mono
      fun f => iff_of_true f e
  have g : 1 ≤ |x-y| := by
    rcases lt_or_gt_of_ne e with l|l
    · rw [abs_of_neg (sub_neg.mpr l), neg_sub]
      exact le_sub_iff_add_le'.mpr (h.add_one_le k l)
    · rw [abs_of_pos (sub_pos.mpr l)]
      exact le_sub_iff_add_le'.mpr (k.add_one_le h l)
  exact (half.ev_lt m (lt_of_lt_of_le (by norm_num) g)).mono fun f => iff_of_false f.not_gt e

open Ultra in
theorem flags_snap : Catalyst.Flags Tilt.snap {x | ∀ i, IntK (x i)} := by
  refine ⟨fun [UIdx] a i => if |a i - 1| < 1/2 then some true
        else if |a i - -1| < 1/2 then some false else none,
     fun {x} hx {a} ha => ?_⟩
  have coord (i : Fin 3) : Ev
      ((if |a i - 1| < 1/2 then some true
        else if |a i - -1| < 1/2 then some false else none) = Tilt.snap x i) :=
    (ev_and.mpr ⟨testi (hx i) .one (ha.apply i) .one,
      testi (hx i) IntK.one.neg (ha.apply i) Reads.one.neg⟩).mono
      fun ⟨e, f⟩ => by simp only [Tilt.snap, e, f]
  simp only [funext_iff, Fin.forall_fin_succ, Fin.forall_fin_zero, and_true, ev_and]
  exact ⟨coord _, coord _, coord _⟩

variable {d : Day}

private abbrev sampleSpace (d : Day) := roster d ×ˢ stage d

private abbrev who (l : Loop d) (a : (Index × K) × KV 4) := l.pick a.1.1

private theorem lift_m (l : Loop d) : LiftsOn (fun a => (who l a).m) (sampleSpace d) :=
  LiftsOn.id.fst.fst.fst.congr (fun _ ha => congrArg Prod.fst (l.index _ ha.1.1).symm)

variable [Catalyst.Theory]

theorem ell_int (p : Packet d) (i) : IntK (p.m.ell i) := by
  have h := p.slot.taste
  rw [Catalyst.tastes, gridBoxZ_set_prod] at h
  exact (mem_gridBoxZ_set_k.mp (mem_gridBoxZ_set_pi.mp h.1 i)).1

theorem track_tilt {A A₀ : Type} [Reps A A₀] {f : Tilt → KV 4 → A}
    (h : ∀ t, LiftsOn (f t) (stage d)) :
    Tracks (fun (p : Packet d) _ => f p.tilt) := by
  intro l
  have k : Catalyst.Flags (fun a => (who l a).tilt) (sampleSpace d) :=
    flags_snap.comp ((lift_m l).fst.snd.snd.fst) (fun _ _ => ell_int _)
  exact k.split fun t => ((h t).comp (.snd .id) (fun _ ha => ha.1.2)).congr
    (fun a ha => congrArg (f · a.2) ha.2.symm)

omit [Catalyst.Theory] in
private theorem dot {A A₀ : Type} [Reps A A₀] {S : Set A} {f g : A → KV 3}
    (h : LiftsOn f S) (k : LiftsOn g S) : LiftsOn (fun x => f x ⬝ᵥ g x) S :=
  LiftsOn.sum (fun i _ => (h.apply i).mul (k.apply i))

variable [Bell.Theory]

theorem track (h : Ready d) (s i) : Tracks (φ1 d s i) := by
  intro l
  let c := (Bell.Theory.plump h.sound).cushion
  let P := who l
  let D := sampleSpace d
  have hu : LiftsOn (fun a => (P a).U s a.2) D :=
    track_tilt (fun t => (c t s).U_soft.soft.lift) l
  have y : LiftsOn (fun a => (P a).pen.y s a.2) D :=
    track_tilt (fun t => (c t s).y_soft.soft.lift) l
  have lens : LiftsOn (fun a => Bell.lens d.g (P a).pen s a.2) D :=
    track_tilt (fun t => (c t s).lens_soft.soft.lift) l
  have v : LiftsOn (fun a => (P a).m.tilt) D := (lift_m l).fst.snd.snd.snd.fst
  have κ : LiftsOn (fun a => (P a).κ) D :=
    h.kit.wave.comp (lift_m l) (fun _ _ => (P _).eligible.slot)
  have j : LiftsOn (fun a => (P a).J i) D :=
    (lifts_clocks (LiftsOn.id.fst.fst.snd.congr
      (fun _ ha => congrArg Prod.snd (l.index _ ha.1.1).symm))).apply i
  have t : LiftsOn (fun a => (P a).S.a a.1.2) D :=
    h.samples.a_lift.comp (.snd (.fst .id)) (fun _ ha => ha.1.2)
  have launch : LiftsOn (fun a => (P a).launch s a.2) D :=
    let b := (lift_m l).snd.fst.snd
    let f := (Catalyst.Theory.boxes ..).via_index.comp (lift_m l)
      (fun _ _ => (P _).eligible.slot)
    ((b.fst.mul hu).add (dot b.snd y)).div (f.lift (boxTime 1)) fun _ _ => (mon_pos _).ne'
  have a : LiftsOn (fun a => (P a).A i s a.2) D := (LiftsOn.const _).mul hu
  have b : LiftsOn (fun a => (P a).B i s a.2) D := (LiftsOn.const _).mul (κ.sqrt.mul (dot v y))
  have w : LiftsOn (fun a => (P a).W s a.2) D := dot v (lens.mulVec v)
  have g : LiftsOn (fun a => if i = 0 then (P a).launch s a.2 else 0) D := by
    split_ifs
    · exact launch
    · exact .const _
  have c : LiftsOn (fun a => (P a).C i s a.2) D :=
    (g.add (j.mul ((LiftsOn.const _).mul hu))).add ((LiftsOn.const _).mul (κ.mul w))
  exact ((a.div (t.pow _) fun _ ha => pow_ne_zero _ ((P _).S.ne ha.1.2)).add
    (b.div t fun _ ha => (P _).S.ne ha.1.2)).add c

variable [SpoolTheory] [Clef] [ArcTheory]

private theorem phase_price (p : Packet d) (s i) {j x}
    (hj : j ∈ p.S.set) (hx : x ∈ stage d) :
    Price (-1) (p.legPhase i s j x) ∧
    ∀ v : KV 4, Price 0 v → Price (-1) (difZ (p.legPhase i s j) x v) := by
  have a := p.S.a_price hj
  let c := lambda i / (p.S.a j)^2
  have pc : Price (-1) c := ((Catalyst.Theory.triad.lambda_price i).price.div
    (a.pow 2).low).mono (by norm_num)
  let g y := p.B i s y / p.S.a j + p.C i s y
  have k : Fringe p.ice.pad (-0.8) g :=
    (((p.pitch.B i s).div (.const a.price) fun _ _ => a.low).mono (by norm_num)).add
      ((p.pitch.C i s).mono (by norm_num))
  have e : p.legPhase i s j = fun y => c • p.U s y + g y := by
    funext y; rw [Packet.legPhase, Packet.note, Packet.A, add_assoc, mul_div_right_comm]; rfl
  rw [e]
  have u := p.pitch.U s
  refine ⟨((pc.smul (u.price hx)).mono (by norm_num)).add ((k.price hx).mono (by norm_num)), ?_⟩
  intro v hv
  have z := p.wideIce.cozy
  have hol := u.holAt z hx
  rw [((HolAt.const c).smul hol).difZ_add (k.holAt z hx), hol.difZ_const_smul]
  have b := ((cushion p s).U_soft.slope v hv).price hx
  exact ((pc.smul b).mono (by norm_num)).add (((k.diff z hv).price hx).mono
    (show -1 ≤ -0.8 - wallFee by rw [wallFee]; norm_num))

theorem tone (h : Ready d) (s i) : Tone (φ1 d s i) where
  tempo p := ⟨p.A i s, fun q t => by rw [t.A]; exact q.leg_tempo i s⟩
  track := track h s i
  price {p j x} hj hx := (phase_price p s i hj hx).1
  dprice {p j x v} hj hx hv := (phase_price p s i hj hx).2 _ hv
  tile {p j} _ := fun _ hv _ _ => (verse p i s).period (p.S.a j) hv _

end Tune

/-! ## Background geometry and supports -/

namespace Tune

open Einstein

variable {d : Day} (p : Packet d) {x : KV 4}

theorem symm (h : Ready d) (x) : (sheet d x).IsSymm := by
  rw [sheet, wash_tensor]
  exact (h.sound.ground.symm x).map _

variable [SpoolTheory]

include p in
theorem dom (hx : x ∈ stage d) : x ∈ d.booth.Dom d.ret :=
  ice_disc_dom p.sound.ground.ticks p.sound.ground.frugal p.ret_mem hx p.ret_mem.2 mem_disc_self

variable [PorchTheory]

include p
theorem firm (hx : x ∈ stage d) : Porch.Firm x (d.g x) :=
  p.sound.ground.report.metric (dom p hx)

theorem det_sheet (hx : x ∈ stage d) : (sheet d x).det ≠ 0 := by
  rw [sheet, wash_tensor]
  change ((algebraMap K KC).mapMatrix _).det ≠ 0
  rw [← RingHom.map_det]
  exact (map_ne_zero _).mpr (firm p hx).det.ne_zero

theorem inv_sheet (hx : x ∈ stage d) :
    (sheet d x)⁻¹ = Tint.wash ((d.g x)⁻¹) := by
  rw [sheet, wash_tensor, wash_mat]
  apply Matrix.inv_eq_left_inv
  change (algebraMap K KC).mapMatrix _ * (algebraMap K KC).mapMatrix _ = 1
  rw [← map_mul, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (firm p hx).det.ne_zero),
    map_one]

variable [Catalyst.Theory]

omit [SpoolTheory] in
theorem report : Porch.Skin d.booth d.g d.fleet p.ice :=
  p.sound.ground.report.ice (le_trans (by rarith) p.rate_bounds.1) ⟨le_rfl, p.ret_mem.2⟩

theorem fringe_inv : Fringe p.ice.pad 0 (fun x => (sheet d x)⁻¹) :=
  (report p).inv.via_wash.congr (fun _ hx => (inv_sheet p hx).symm)

theorem metric (hx : x ∈ stage d) : EE.Spot.IsMetricAt (sheet d) x :=
  ⟨Cal.niceM_zoom.mpr (p.fringe_sheet.holAt p.wideIce.cozy hx),
   Filter.Eventually.of_forall (symm p.ready), det_sheet p hx⟩

omit p

omit [Catalyst.Theory] [SpoolTheory] [PorchTheory] in
theorem tile_sheet (h : Ready d) : Tiles d.booth.trueSpace (sheet d) :=
  fun _ hv x => congrArg Tint.wash (h.sound.ground.stored.tile
    (d.booth.space_true.trans hv) x)

theorem bedrock [Cal.ZoomTheory] [ArcTheory] [ElemTheory] : Bedrock d where
  metric p := metric p
  inverse := Rings.ofPacket fun p => Rings.fixed (fun q => fringe_inv q) fun _ hv x _ =>
    congrArg Inv.inv (tile_sheet p.ready hv x)
  vac := by
    intro p j x _ hx
    have a : x ∈ stage d := yard_subset_ice hx
    have c := p.wideIce.cozy
    rw [e0, sheet, ← wash_B (p.fringe_g.holAt c a) (p.beltIce.fringe_omega.holAt c a),
      p.sound.vac _ (yard_hall hx)]
    apply Tint.ext <;> simp

variable [Bell.WindowTheory]

include p in
omit [SpoolTheory] in
theorem sat_lit (s) : p.ice.Sat {x | lit d s p x} :=
  fun _ _ _ hy =>
    forall_congr' fun t => forall_congr' fun _ => p.sound.ground.opal_disc _ _ .flat t
      (le_trans (by rarith) p.rate_bounds.1) hy.1

theorem quiet_lit (s) : Quiet (lit d s) :=
  fun p _ hx h => Filter.eventually_of_mem (p.wideIce.cozy.nhds hx)
    fun _ hy k => h ((sat_lit p s hx hy).mp k)

theorem quiet_patch (s) : Quiet (patch d s) :=
  fun p _ hx h => Filter.eventually_of_mem (p.wideIce.cozy.nhds hx)
    fun _ hy k => h ⟨(sat_lit p s hx hy).mp k.1, (sat_yard hx hy).mp k.2⟩

omit [Catalyst.Theory] in
theorem plumb_patch (s) : Plumb (patch d s) :=
  fun p _ hx h => ⟨fun t a => (p.sound.ground.opal_atWall _ _ .flat t hx).mp (h.1 t a), hx⟩

include p in
omit [SpoolTheory] [PorchTheory] [Catalyst.Theory] in
theorem opal_lit (s) (h : lit d s p x) :
    d.booth.Opal p.m.chord (3/4) (p.pen.q s x) :=
  (p.sound.ground.opal_tilt _ _ _ _ _).mpr
    ((windows p).opal_mono (by norm_num) (h s rfl))

end Tune

/-! ## The straightening symbol

During straightening in a phase with principal part L·U, with
η=dU, a coordinate change with leading term v acts (up to the
scalar 2πiL) by adding η⊗w + w⊗η to the metric, w the covector
obtained by lowering v.

Here we invert this action on the contraction with T. We use the
explicit inverse, regularized away from the wave region.
-/

namespace Tune

/-- Negative inverse symbol, using r as reciprocal for η·T. -/
private def invSymbol (g : Form) (T η : Note) (C r : KC) : Form :=
  uncurl g⁻¹ T (C • η) (C⁻¹ * r)

private theorem inverse {g : Form} {T η : Note} {C : KC}
    (hs : g.IsSymm) (hd : g.det ≠ 0) (he : η ⬝ᵥ T ≠ 0) (hc : C ≠ 0) (u : Note) :
    kick g (C • η) (invSymbol g T η C (η ⬝ᵥ T)⁻¹ *ᵥ u) *ᵥ T = -u := by
  unfold invSymbol
  exact kick_uncurl hs (Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hd))
    (by rw [smul_dotProduct, smul_eq_mul, ← mul_inv, inv_mul_cancel₀ (mul_ne_zero hc he)]) u

private def recip (t : K) : K :=
  2 / (1 + K.smoothTransition (4*t-2) * (2*t-1))

private theorem recip_eq {t : K} (h : 0.9 ≤ t) : recip t = t⁻¹ := by
  have h' : 1 ≤ 4*t-2 := by linarith
  rw [recip, K.smoothTransition.one_of_one_le h', one_mul, add_sub_cancel,
    div_mul_eq_div_div, div_self (by norm_num), one_div]

private theorem fringe_recip [ArcTheory] [ElemTheory] {P : Pad (KV 4)} {f : KV 4 → K}
    (h : Fringe P 0 f) : Fringe P 0 (fun x => recip (f x)) := by
  have two : Fringe P 0 (fun _ => (2 : K)) := .const (.ofNat 2)
  have one : Fringe P 0 (fun _ => (1 : K)) := .const .one
  have a := ((((Fringe.const (.ofNat 4)).mul h).mono (zero_add _).ge).sub two).smoothTransition
  have b := ((two.mul h).mono (zero_add _).ge).sub one
  refine (two.div (one.add ((a.mul b).mono (zero_add _).ge))
    (fun x _ => ?_)).mono (sub_zero _).ge
  apply ExactPrice.one.low.of_abs_le
  rw [abs_one]
  refine (le_add_of_nonneg_right ?_).trans (le_abs_self _)
  rcases le_total (4*f x-2) 0 with u|u
  · rw [K.smoothTransition.zero_of_nonpos u, zero_mul]
  · exact mul_nonneg (K.smoothTransition.nonneg _) (by linarith)

private def coeff (L : K) := KC.I * (2 * (K.pi : KC)) * (L : KC)

private theorem two : ExactPrice 0 (2 : KC) := by
  rw [← KC.ofK_ofNat]
  exact (show ExactPrice 0 (2 : K) from
    ⟨.ofNat 2, ExactPrice.one.low.of_abs_le (by norm_num)⟩).ofK

private theorem coeff_price {L} (h : ExactPrice 0 L) : ExactPrice 0 (coeff L) := by
  simpa only [coeff, add_zero] using
    (ExactPrice.I.mul (two.mul ExactPrice.pi_const.ofK)).mul h.ofK

private theorem fringe_symbol [ArcTheory] {P : Pad (KV 4)}
    {g : KV 4 → Form} {T η C} {r : KV 4 → KC}
    (hg : Fringe P 0 (fun x => (g x)⁻¹))
    (hT : Fringe P 0 T) (he : Fringe P 0 η) (hc : ExactPrice 0 C)
    (hr : Fringe P 0 r) :
    Fringe P 0 (fun x => invSymbol (g x) (T x) (η x) C (r x)) := by
  have a := (Fringe.const hc.inv.price).mul hr
  have b := ((Fringe.const two.inv.price).mul a).smul
    (((Fringe.const hc.price).smul he).vecMulVec hT)
  have d := (Fringe.const Price.one).sub (b.mono (by norm_num))
  exact (hg.matMul (a.neg.smul d)).mono (by norm_num)

private def rayRow (d : Day) (t : Tilt) (s : Bool) :=
  Bell.row (d.through (d.fleet.pen t) s)

private def windMap (d : Day) (t : Tilt) (s : Bool) (L : K) (x : KV 4) : Form :=
  let η := rayRow d t s x
  invSymbol (sheet d x) (fork d x) (fun i => (η i : KC)) (coeff L)
    (recip (η ⬝ᵥ d.booth.T x))

variable {d : Day} (p : Packet d) (t : Tilt) (s : Bool) {L : K}

variable [SpoolTheory] [Bell.Theory]

include p in
private theorem row_tile : TilesOn d.booth.trueSpace (stage d) (rayRow d t s) :=
  fun _ hv _ hx => funext fun _ =>
    tile_diff p (u := d.through (d.fleet.pen t) s)
      (fun _ hw y _ => ((plump p).cushion t s).U_period hw y) _ hv hx

include p in
private theorem tile : TilesOn d.booth.trueSpace (stage d) (windMap d t s L) := by
  intro v hv x hx
  have e := p.sound.ground.T.tile (d.booth.space_true.trans hv) x
  have f : fork d (x+v) = fork d x := congrArg Tint.wash e
  simp only [windMap, e, f, tile_sheet p.ready hv, row_tile p t s hv hx]

variable [PorchTheory] [Catalyst.Theory] [ArcTheory] [ElemTheory]

private theorem fringe_map (h : ExactPrice 0 L) : Fringe p.ice.pad 0 (windMap d t s L) := by
  have e : Fringe p.ice.pad 0 (rayRow d t s) :=
    .pi fun i => (((plump p).cushion t s).U_soft.slope _ (price_axis i)).restrict (bell_le p)
  exact fringe_symbol (fringe_inv p) p.fringe_fork (.pi fun i => (e.apply i).ofK) (coeff_price h)
    (fringe_recip ((e.dot p.fringe_T).mono (by norm_num))).ofK

private theorem rings (h : ExactPrice 0 L) :
    Rings 0 0 0 0 (fun (p : Packet d) _ => windMap d p.tilt s L) where
  sings p := Sings.zero_phase.mpr (.fixed (fringe_map p _ s h))
  track l := track_tilt (fun t => (fringe_map (l.pick 0) t s h).lift) l
  tie q x hx := by
    refine ⟨(fun _ => windMap d q.tilt s L x), fun p he => ?_⟩
    rw [he.tilt]
    exact ((Shows.fixed (fringe_map p _ s h)).on_lens p.wideIce (ice_of_wall hx)).congr_left
      fun _ _ _ _ => by simp only [rebase, Pi.zero_apply, neg_zero, KC.wave_zero, one_smul]
  price {p} _ _ _ hx := (fringe_map p _ s h).price hx
  tile {p} _ _ := tile p _ s

/-- A transverse bound for the day's fleet. -/
def Transverse (d : Day) : Prop :=
  ∀ t i, ∀ x ∈ d.booth.Dom d.ret, d.booth.Close d.ret ((d.fleet.pen t).q i x) →
    0.9 ≤ (d.fleet.pen t).dq i x ⬝ᵥ d.booth.T x

variable [Bell.WindowTheory]

omit [ElemTheory] in
private theorem kick_wind (a : Transverse d) (h : ExactPrice 0 L)
    {x} (hx : x ∈ stage d) (k : lit d s p x) (u : Note) :
    kick (sheet d x) (beat (fun y => L * p.U s y) x)
      (windMap d p.tilt s L x *ᵥ u) *ᵥ fork d x = -u := by
  let y := rayRow d p.tilt s x
  let b : Note := fun i => (y i : KC)
  have ef : ((y ⬝ᵥ d.booth.T x : K) : KC) = b ⬝ᵥ fork d x := by
    have f i : fork d x i = (d.booth.T x i : KC) := Einstein.wash_scalar _
    simp only [dotProduct, KC.ofK_sum, KC.ofK_mul, f, b]
  have eb : beat (fun y => L * p.U s y) x = coeff L • b := by
    funext i
    have ei : Cal.D i (fun y => L * p.U s y) x = L * y i :=
      ((fringe_U p s).holAt p.wideIce.cozy hx).difZ_const_smul ..
    simp only [beat, ei, KC.ofK_mul, Pi.smul_apply, smul_eq_mul, b, coeff, mul_assoc]
  have e := close p (opal_lit p s k)
  have ey : y = p.pen.dq s x := (cushion p s).row_U hx e
  have zt : 0.9 ≤ y ⬝ᵥ d.booth.T x := ey.symm ▸ a _ _ _ (dom p hx) e
  have ne : b ⬝ᵥ fork d x ≠ 0 := ef ▸ (map_ne_zero (algebraMap K KC)).mpr
    (lt_of_lt_of_le (by norm_num) zt).ne'
  simp only [eb, windMap]
  rw [recip_eq zt, KC.ofK_inv, ef]
  exact inverse (symm p.ready x) (det_sheet p hx) ne (coeff_price h).ne_zero u

private theorem wind (a : Transverse d) (h : ExactPrice 0 L) {φ} (c : Tone φ)
    (showing : ∀ p : Packet d, Shows p.S p.ice.pad (-2) (φ p) (fun x => L * p.U s x)) :
    Wind (patch d s) φ :=
  ⟨c, quiet_patch s, plumb_patch s, _, rings s h,
   fun p => ⟨_, showing p, fun _ hx k => kick_wind p s a h hx k.1⟩⟩

variable [Clef] [Cal.ZoomTheory]

theorem tuning (r : Ready d) (a : Transverse d) : Tuning d s where
  toBedrock := bedrock
  first i := wind s a (Catalyst.Theory.triad.lambda_price i) (tone r s i)
    (fun p => (p.leg_tempo i s).shows)
  second i := by
    refine wind s a (Catalyst.Theory.triad.lambda_price i).neg
      ((tone r s (i+1)).add (tone r s (i+2))) fun p => ?_
    refine ((p.leg_tempo (i+1) s).add (p.leg_tempo (i+2) s)).shows.congr_right fun x _ => ?_
    rw [neg_mul]
    exact eq_neg_of_add_eq_zero_right ((Word.cyc _ i).symm.trans (p.sum_A s x))

end Tune

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Cubic.Laurent
