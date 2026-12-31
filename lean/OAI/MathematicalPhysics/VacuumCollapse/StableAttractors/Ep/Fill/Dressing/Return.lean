module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Fill.Dressing.Sill
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdRibbonTubeTariff
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.Sym.CalcSymbolLoss
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.ThirdWedgeUncutAlbumAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.SolverFrame
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseFacts
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.SixthStowPull
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Fill.NominalDefs
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.Case
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewRegular
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthCoordsAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBd
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcChord
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.VDom
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ladder.EpochRatePrice
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Returning from an assembly

Emit an actual field pair; compare assemblies for various trials as
needed in EXLow. Highlights:

* `Part`: either assembled field (wave `song` or slow residual `noise`).
* `encounter`: for comparing trial outputs at a point, we may assume
  the point lies on a tape for at least one trial. Thus get a **shared**
  `Ticket` query.
* `Step.stable`: stability of both assemblies.
* `early_song`, `collar_song`: retarded agreement of wave assemblies
  (the latter with the uncut construction).
* `emit`: finish a pair, retaining stability plus retarded agreement
  to all powers. `dock_precision`: comparison with filled nominal.

For stability we avoid differentiating the album construction in the
parameters: compare at fixed tape coordinates, *then* use spatial
derivatives. Work directly in master coordinates to avoid
complications near the chart boundaries.

For retardedness (and comparison back with the interior ropes),
an encounter early enough gives agreement (at that query)
of tape embeddings and agreement to all powers of wave data.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Fill.Dressing

set_option autoImplicit false
open scoped Accelerate FastAdditive

open scoped Dominance Price VDom
open ER Ribbon Screen Set Filter Topology Cyl
variable [Epoch]

section
variable {m m' : ℋ (Mat 4)} {u u' : ℋ (Ten ℝ)} {b c : ℝ}

lemma bd_linear {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (L : E →L[ℝ] F) {x : ℋ E}
    (h : H.Bd b x) : H.Bd b (L x) :=
  .of_dom (h.dom.clm L)

lemma frame_bd (hm : H.Bd 0 m) (hu : H.Bd b u) :
    H.Bd b (inFrame m u) :=
  (bd_linear packCLM ((bd_linear unpackCLM hu).pull hm)).mono (by simp)

lemma frame_shift (hm : H.Bd 0 m) (hu : H.Bd b (u'-u)) :
    H.Bd b (inFrame m u' - inFrame m u) :=
  (frame_bd hm hu).congr (Ev.all ((inFrame_linear _).map_sub _ _))

lemma frame_compare (hm : H.Bd 0 m) (hm' : H.Bd 0 m') (hu : H.Bd (-0.7) u)
    (dm : H.Bd (c+0.005) (m'-m)) (du : H.Bd (c-0.6) (u'-u)) :
    H.Bd (c-0.6) (inFrame m' u' - inFrame m u) := by
  apply (frame_shift hm' du).sub_tri
  have t := bd_linear unpackCLM hu
  apply (bd_linear packCLM
    (((hm'.tp.mm (t.mm dm)).mono (by price only)).add
      ((dm.tp.mm (t.mm hm)).mono (by price only)))).congr
  evt []
  rw [Mat.mm_sub, Mat.mm_sub, Mat.tp_sub, Mat.sub_mm, sub_add_sub_cancel]
  exact packCLM.map_sub _ _

end

/-! ## Scores -/

/-- A component in the X album. `chart` is `song` or `noise` respectively;
`slope` suffices for spatial comparison, `loss` for the trial dependence.
It's crucial that with `slow` the loss is *negative*. -/
inductive Part
| wave
| slow

namespace Part
variable (i : Part)

def stack (w : Trial) : ℋ (Kit.Lens → TenF) :=
  match i with
  | wave => rootWave w
  | slow => rootNoise w

def slope : ℝ := match i with
  | wave => 2
  | slow => 0.001

def loss : ℝ := match i with
  | wave => 2
  | slow => -0.59

def master (w : Trial) : ℋ TenF :=
  xAlbum.write (rope w) (i.stack w)

def chart (w : Trial) : ℋ Duo :=
  fun s => hearTen w s (i.stack w)

def value (w : Trial) : ℋ (Kit.Lens → TenF) :=
  fun l x => match i with
    | wave => (leaf w l).q x (gaze l x).2
    | slow => (leaf w l).η x

end Part

variable {T : ℋ ℝ} {w w' : Trial} {l : ℋ Kit.Lens} {x y : ℋ (X 4)} {s : Side}

section

variable [WallDay]

lemma Site.master_germ (r : Site T w l x) (i : Part) :
    Ev (i.master w =ᶠ[𝓝 (land w l x)]
      fun z => (xAlbum l).record (rope w l) (i.stack w l) (z - (xAlbum l).offset)) := by
  evt [r.toTrialOK.sound, r.ok, r.box] with snd ok box
  exact snd.here ok box _

omit [WallDay] in
lemma land_sub (w : Trial) [Cur] (l : Kit.Lens) (x : X 4) :
    land w l x - (xAlbum l).offset = (rope w l).emb x := add_sub_cancel_right _ _

namespace Site
variable (r : Site T w l x)
include r

lemma master_value (i : Part) :
    Ev (i.master w (land w l x) =
      (xAlbum l).tape x • inFrame ((rope w l).frm x).inv (i.value w l x)) := by
  evt [r.master_germ i, r.back] with e b
  simp only [e.self_of_nhds, land_sub]
  have g : i.stack w l = (rope w l).push (i.value w l) := by cases i <;> rfl
  rw [g]
  unfold Case.record Tube.push
  rw [b]
  rfl

lemma frame_val : H.Bd 0 ((rope w l).frm x).inv := by
  have h : ordinary.Dom ((rope w l).frm x).inv 1 :=
    (r.prod.bounds r.inside).2.1
  dominance only [h]

variable [Ladder]

lemma field_val (i : Part) : H.Bd (-0.7) (i.value w l x) := by
  obtain ⟨p, h, n⟩ := r.costs (.inl rfl)
  cases i
  · exact (p.kval.add (h.kval.mono (by norm_num))).mono (by norm_num)
  · exact n.kval.mono (by norm_num)

lemma master_blot (i : Part) : H.Sym i.slope (-0.798) (i.master w) (land w l x) := by
  have le : w.slope ≤ i.slope := by cases i <;> simp only [Part.slope] <;> price only [r.slope_cap]
  have g : H.Sym i.slope (-0.798) (i.stack w l) (pin w l x) := by
    cases i
    · exact (r.wave_blot (.inl rfl)).kmono (by norm_num)
    · exact relax (r.noise_blot (.inl rfl)) le (by norm_num)
  have p : Slide i.slope (fun z => z - (xAlbum l).offset) (land w l x) :=
    (Slide.self _ _).sub (.const _)
  exact (p.take ((r.mask_blot.kcost le).ksmul₀ g) (.all (land_sub ..))).congr (r.master_germ i)

end Site

variable [Ladder]

omit [WallDay] [Ladder] in
lemma chart_master (w : Trial) (m : Ev (maps s y)) (i : Part) :
    Ev (i.chart w s y = inFrame (jac (toMaster s) y) (i.master w (toMaster s y))) := by
  evt [m]
  unfold Part.chart hearTen listen
  rw [ite_eq_left m]
  rfl

/-- Spatial control is needed in a little neighborhood, since we
compare two return addresses in master coordinates. -/
lemma TrialOK.master_here (hw : TrialOK T w) (hy : Ev (y ∈ quay s)) (m : Ev (maps s y))
    (i : Part) {b : ℝ} {u : ℋ (X 4)} (d : H.Bd b (u - toMaster s y)) (hb : b < 0) :
    H.Bd (-0.798+i.slope+b) (i.master w u - i.master w (toMaster s y)) := by
  refine d.wander_lip fun z dz => ?_
  have hz : Fleck z (toMaster s y) := .of_not_lo (by dominance only [dz, hb])
  suffices h : H.Sym i.slope (-0.798) (i.master w) z from h.drift
  by_cases h : Ev (z ∈ xAlbum.zone (rope w))
  · obtain ⟨l, hl, x, hx, e⟩ := zone_ticket h
    have g := hw.halo hl hx
    have v : Sweep s l (x 3) y :=
      ⟨hy, m, g.toTick, (hz.symm.trans (Fleck.of_eq e)).trans g.near⟩
    have r : Site T w l x := ⟨hw, hl, hx, v.positive.le⟩
    exact (r.master_blot i).along_move (e.mono Eq.symm)
  · apply Gauge.Sym.zero.congr
    evt [hw.sound, Ev.not_iff.mpr h] with snd h
    exact snd.absent h _

end

/-! ## Stability -/

lemma encounter [WallDay] (hw : TrialOK T w) (hw' : TrialOK T w')
    (hy : Ev (y ∈ quay s)) (i : Part) :
    Ev (i.chart w' s y - i.chart w s y = 0) ∨
      ∃ (l : ℋ Kit.Lens) (x : ℋ (X 4)), Ticket l x ∧ Sweep s l (x 3) y ∧
        Ev (toMaster s y = land w l x ∨ toMaster s y = land w' l x) := by
  by_cases a : Ev (y ∈ seen w s)
  · obtain ⟨l, x, v⟩ := hw.entered hy a
    exact .inr ⟨@l, @x, v.toTicket, v.toSweep, v.place.mono fun e => .inl e⟩
  by_cases a' : Ev (y ∈ seen w' s)
  · obtain ⟨l, x, v⟩ := hw'.entered hy a'
    exact .inr ⟨@l, @x, v.toTicket, v.toSweep, v.place.mono fun e => .inr e⟩
  have cy := hy.mono fun h => quay_tube s h
  left
  evt [hw.unheard_ten cy (Ev.not_iff.mpr a) (i.stack w),
    hw'.unheard_ten cy (Ev.not_iff.mpr a') (i.stack w')] with e e'
  rw [Part.chart, Part.chart, e.self_of_nhds, e'.self_of_nhds, sub_self]

variable {c : ℝ}

omit [Epoch] in
lemma Part.rate (i : Part) (c : ℝ) :
    c-0.6 ≤ c+i.loss ∧ -0.798 + i.slope + (c + 0.005) ≤ c+i.loss := by
  cases i <;> simp only [Part.loss, Part.slope] <;> constructor <;> price only

namespace Step
variable [WallDay] [Ladder] (h : Step T w w' c)
include h

omit [Ladder] in
lemma steady (k : Ticket l x) :
    StableAt c x (rope w l) (leaf w l) (rope w' l) (leaf w' l) :=
  WallDay.screen.stable h.left h.right c h.small h.budget h.change _ _ k

/-- Stable value at the same tape coordinates in the two trials. -/
lemma stable_value (k : Ticket l x) (i : Part) :
    H.Bd (c-0.6) (i.master w' (land w' l x) - i.master w (land w l x)) := by
  have d := h.steady k
  have r : Site T w l x := ⟨h.left, k⟩
  have r' : Site T w' l x := ⟨h.right, k⟩
  have df : H.Bd (c-0.6) (i.value w' l x - i.value w l x) := by
    cases i
    · exact d.field _
    · exact d.noise
  have g := frame_compare r.frame_val r'.frame_val (r.field_val i) d.frame df
  apply ((r.tape.kval.smul g).mono (by price only)).congr
  evt [r.master_value i, r'.master_value i] with e e'
  rw [e, e', smul_sub]

/-- Back to Eulerian comparison: bring those two values to a common
master point, then transform to chart components. -/
lemma stable (hy : Ev (y ∈ quay s)) (i : Part) :
    H.Bd (c+i.loss) (i.chart w' s y - i.chart w s y) := by
  rcases encounter h.left h.right hy i with z|⟨l, x, k, v, e⟩
  · dominance only [z]
  have hc : c+0.005 < 0 := by price only [h.small]
  have shift : H.Bd (c+0.005) (land w' l x - land w l x) :=
    (h.steady k).emb.congr (.all (add_sub_add_right_eq_sub ..).symm)
  have d : H.Bd (c+0.005) (land w l x - toMaster s y) := by
    rcases Ev.or_iff.mp e with e|e <;> vdom [shift, e]
  have u := h.left.master_here hy v.maps i d hc
  have u' := h.right.master_here hy v.maps i (shift.sub_tri d) hc
  obtain ⟨a, b⟩ := i.rate c
  have g : H.Bd (c+i.loss) (i.master w' (toMaster s y) - i.master w (toMaster s y)) :=
    (u'.sub_flip.mono b).sub_tri (((h.stable_value k i).mono a).sub_tri (u.mono b))
  apply (frame_shift v.slide.jac.kval g).congr
  evt [chart_master w v.maps i, chart_master w' v.maps i] with p q
  rw [p, q]

end Step

/-! ## Retardedness -/

lemma song_inner (w : Trial) [Cur] :
    song w .inner = Part.wave.master w := hear_inner w _

omit [Epoch] in
lemma Gap.join {p q r : ℋ ℝ} (hp : Gap p r) (hq : Gap q r) :
    ∃ b : ℋ ℝ, Gap p b ∧ Gap q b ∧ Gap b r := by
  by_cases e : Ahead p q
  · obtain ⟨b, g, h⟩ := hq.between
    exact ⟨@b, e.gap g, g, h⟩
  · obtain ⟨b, g, h⟩ := hp.between
    exact ⟨@b, g, (show Gap q p from e).trans g, h⟩

section
variable [WallDay] [Ladder] {a : ℋ ℝ}

/-- Common step in a return to the incoming field or to an earlier
trial: if their tape matches ours, the assemblies agree to all powers. -/
lemma Site.match_song (r : Site T w l x) {g : ℋ Tube} {q : ℋ Fields} {u : ℋ TenF}
    (m : Match x g q (rope w l) (leaf w l))
    (hu : Ev (u (g.emb x + (xAlbum l).offset) = (xAlbum l).tape x •
      inFrame (g.frm x).inv (q.q x (gaze l x).2)))
    (hy : Ev (y = g.emb x + (xAlbum l).offset ∨ y = land w l x)) :
    H.Negl (song w .inner y - u y) := by
  intro c
  have d := frame_shift r.frame_val (m.field (gaze l x).2 c)
  apply ((r.tape.kval.smul d).mono (zero_add _).le).congr
  evt [r.master_value .wave, hu, hy, m.emb, m.frame] with k hu hy e f
  have e' : g.emb x + (xAlbum l).offset = land w l x := congrArg (· + _) e.symm
  rw [e'] at hu hy
  rw [hy.elim id id, song_inner, k, hu, f, smul_sub]
  rfl

lemma early_song (hw : TrialOK T w) (hw' : TrialOK T w')
    (ha : Ev (a ∈ Icc 1 30)) (hl : Ev (Late s a (w'.g - w.g)))
    (hy : Ev (y ∈ quay .inner)) (gap : Gap (gate s y) a) :
    H.Negl (song w' .inner y - song w .inner y) := by
  rcases encounter hw hw' hy .wave with z|⟨l, x, k, v, e⟩
  · change Ev (song w' .inner y - song w .inner y = 0) at z
    dominance only [z]
  -- Choose a cut for applying Screen, after y on our shared tape.
  have low : Gap 0.17 a :=
    (Gap.real (by norm_num : (0.17:ℝ) < 1)).ahead (.inl (ha.mono fun h => h.1))
  obtain ⟨b, p, h, q⟩ := gap.join low
  obtain ⟨t, ct⟩ := exists_cut s k.ok (a := b) (Ev.and h.le
    ((q.le.and ha).mono fun h => h.1.trans (h.2.2.trans (by norm_num))))
  have m := WallDay.screen.retarded hw hw' s a ha hl _ _ k _ _ ct q (ct.earlier v.halo p)
  have r : Site T w l x := ⟨hw, k⟩
  have r' : Site T w' l x := ⟨hw', k⟩
  apply r'.match_song m _ e
  evt [r.master_value .wave] with n
  rw [song_inner]
  exact n

end

/-! ## Comparison with uncut ropes through the collar -/

/-- Uncut data, guaranteed by `DeckAPI`. -/
class UReady : Prop where
  valid : (uReel tuned).Valid
  sound : Ev (album.Sound (uTubeOn tuned))

section
variable [WallDay]

lemma u_on (hl : Ev l.Ok) (hx : Ev (x ∈ (album l).box)) : On (rail l) x := by
  unfold On
  evt [hx, width_pos hl] with hx p
  exact ⟨hx.1, hx.2.1, hx.2.2.trans (sub_le_self _ p.le)⟩

lemma double_box (hl : Ev l.Ok) (hx : Ev (x ∈ (album l).box)) :
    Ev (x ∈ (xAlbum l).box) := by
  obtain ⟨_, _, _, p⟩ := book hl
  evt [hx, p]
  exact ⟨hx.1, hx.2.1, hx.2.2.trans (sub_le_sub p.order.le le_rfl)⟩

lemma collar_match {z : ℋ (X 4)} (hx : Ticket l x) (hz : Halo l (x 3) z)
    (early : Gap (startX .inner z) 31) :
    Match x (uTubeOn tuned l) (uFieldsOn tuned l) (rope first l) (leaf first l) := by
  obtain ⟨t, c⟩ := exists_cut .inner hx.ok (a := 31) (Ev.all (by norm_num))
  exact WallDay.screen.collar _ _ hx _ c (c.earlier hz early)

variable [UReady]

lemma u_product (hl : Ev l.Ok) :
    ((uReel tuned).reed l).InnerProduct (rail l) ((uReel tuned).seed l) :=
  Tide.shop.inner hl (UReady.valid.inner hl) (UReady.valid.seed hl)

abbrev u_place : ℋ (Kit.Lens → VecF) := album.place (uTubeOn tuned)

/-- If y covered in U, it is covered in X: smaller box, same
placement by the early match guarantee. -/
lemma collar_cross
    (hy : Ev (y ∈ quay .inner)) (early : Gap (startX .inner y) 31)
    (hu : Ev (y ∈ album.zone (uTubeOn tuned))) : Ev (y ∈ seen first .inner) := by
  obtain ⟨l, hl, x, hx, e⟩ := zone_ticket hu
  have hx' := double_box hl hx
  have sw : Sweep .inner l (x 3) y :=
    ⟨hy, Ev.all trivial, tick_of_box hl hx',
      (Fleck.of_eq e).trans ((u_product hl).footprint (u_on hl hx)).near⟩
  have m := collar_match ⟨hl, hx', sw.positive.le⟩ sw.halo early
  evt [m.emb, e, hl, hx'] with m e hl hx
  refine ⟨trivial, mem_iUnion.mpr ⟨l, mem_iUnion.mpr ⟨hl, x, hx, ?_⟩⟩⟩
  exact (congrArg (· + (xAlbum l).offset) m).trans e.symm

abbrev u_read : ℋ (Kit.Lens → TenF) :=
  fun l x => (uFieldsOn tuned l).q x (gaze l x).2

omit [WallDay] in
lemma u_note (hl : Ev l.Ok) (hx : Ev (x ∈ (album l).box)) :
    Ev (uWavesOn tuned (u_place l x) = (album l).tape x •
      inFrame ((uTubeOn tuned l).frm x).inv (u_read l x)) := by
  evt [UReady.sound, hl, hx] with snd hl hx
  let f := fun i => (uTubeOn tuned i).push (u_read i)
  refine (snd.here hl hx f).self_of_nhds.trans ?_
  have b := (snd.pocket l hl).left x hx
  change (uTubeOn tuned l).back _ = _ at b
  simp only [Album.place, add_sub_cancel_right, Case.record, f, Tube.push, b]
  rfl

variable [Ladder]

/-- If covered in X we also have coverage in U: the sweep is early,
so the query still lies in the smaller box. -/
lemma collar_entry (v : Visit Δ first .inner l x y)
    (early : Gap (startX .inner y) 31) :
    H.Negl (song first .inner y - uWavesOn tuned y) := by
  have m := collar_match v.toTicket v.halo early
  have g := v.halo.inner_room (early.le.mono fun h => h.trans (by norm_num))
  have box : Ev (x ∈ (album l).box) := by
    evt [g.width l, v.box] with t hx
    exact ⟨hx.1, hx.2.1, t⟩
  have e : Ev ((album l).tape x = (xAlbum l).tape x) := by
    obtain ⟨_, _, _, p⟩ := book v.ok
    evt [g.two_width l, width_pos v.ok, p] with t w p
    rw [(Case.tape_germ_openTape w (t.trans (sub_le_sub p.order.le le_rfl))).self_of_nhds,
        (Case.tape_germ_openTape (c := album l) w t).self_of_nhds]
    rfl
  apply v.match_song m _ (v.place.mono fun h => .inr h)
  evt [u_note v.ok box, e] with n e
  rw [← e]
  exact n

lemma collar_song (hy : Ev (y ∈ quay .inner)) (early : Gap (startX .inner y) 31) :
    H.Negl (song first .inner y - uWavesOn tuned y) := by
  by_cases h : Ev (y ∈ seen first .inner)
  · obtain ⟨l, x, v⟩ := first_ok.entered hy h
    exact collar_entry v early
  have z : Ev (song first .inner y - uWavesOn tuned y = 0) := by
    have hu := Ev.not_iff.mpr (mt (collar_cross hy early) h)
    have cy := hy.mono fun h => quay_tube _ h
    evt [first_ok.off_song cy (Ev.not_iff.mpr h), UReady.sound, hu] with g snd hu
    have u : uWavesOn tuned y = 0 :=
      (snd.absent hu (fun i => (uTubeOn tuned i).push (u_read i))).self_of_nhds
    rw [g.self_of_nhds, u]
    exact sub_self _
  dominance only [z]

end

/-! ## Payload, finishing and collar comparison -/

lemma curtain_one [Cur] {y : X 4} (h : 0.4 ≤ startX .inner y) :
    curtain .inner y = 1 :=
  Real.smoothTransition.one_of_one_le (by price only [h])

/-- Safe for return: on the cylinder and (for inner) past the inlet
shutter, by at least an inverse subpower. Includes the chamber. -/
structure Docked (y : ℋ (X 4)) (s : Side) : Prop where
  cyl : Ev (y ∈ tube 1)
  start : s = .inner → Gap 0.4 (startX .inner y)

lemma docked (cy : Ev (y ∈ tube 1)) (c : Ev (0.5 ≤ startX s y)) : Docked y s := by
  refine ⟨cy, ?_⟩
  rintro rfl
  exact (Gap.real (by norm_num : (0.4 : ℝ) < 0.5)).ahead (.inl c)

section
variable [Bed]

lemma curtain_blot (s : Side) (y : ℋ (X 4)) :
    H.Sym 0 0 (curtain s) y := by
  cases s
  · have h := (Bed.mark.start .inner).all_sym le_rfl y
    simp only [Real.rpow_zero] at h
    simp only [Scale.Sym, Real.rpow_zero]
    exact Case.sym_rise (h.drift.sub (.const _))
  · simp only [Scale.Sym, Real.rpow_zero]
    exact Gauge.Sym.fixed 1

lemma curtain_period (s : Side) : Ev (Periodic (curtain s) Δ) := by
  obtain ⟨_, p⟩ := passes
  evt [p]
  intro z
  cases s
  · simp only [curtain, (p.start _).time z]
  · rfl

lemma Docked.locality (h : Docked y s) :
    Ev (∀ᶠ z in 𝓝 y, curtain s z = 1 ∧ (z ∈ tube 1 → z ∈ quay s)) := by
  cases s with
  | outer => exact .all (Eventually.of_forall fun _ => ⟨rfl, id⟩)
  | inner =>
    obtain ⟨_, p⟩ := passes
    evt [p, (h.start rfl).lt] with p gate
    refine ((p.start_reg _ _ trivial).continuousAt.eventually (le_mem_nhds gate)).mono
      fun _ g => ⟨curtain_one g, fun k => ⟨k, le_trans (by norm_num) g⟩⟩

lemma Docked.quay (h : Docked y s) : Ev (y ∈ quay s) :=
  (h.locality.and h.cyl).mono fun k => k.1.self_of_nhds.2 k.2

lemma Docked.payload_germ (h : Docked y s) (w : Trial) :
    Ev (payload w s =ᶠ[𝓝 y] song w s) := by
  evt [h.locality] with k
  filter_upwards [k] with z hz
  rw [payload, hz.1, one_smul]

lemma docked_overlap (s : Side) (hy : Ev (y ∈ over)) : Docked y s := by
  obtain ⟨_, p⟩ := passes
  refine ⟨hy.mono fun h => h.2, fun _ => ?_⟩
  exact (Gap.real (by norm_num : (0.4 : ℝ) < 100)).ahead
    (.inl ((p.and hy).mono fun h => (h.1.overlap_far h.2).le))

lemma payload_overlap (w : Trial) (s : Side) : Ev (EqOn (payload w s)
    (pullTen (cross s) (payload w s.other)) over) := by
  refine Ev.forall_iff.mpr fun y => Ev.imp_iff.mpr fun hy => ?_
  have h : Ev (cross s y ∈ over) := hy.mono fun h => cross_over h
  evt [hy, (docked_overlap s hy).payload_germ w,
    (docked_overlap s.other h).payload_germ w] with hy e e'
  rw [e.self_of_nhds, song_overlap w s hy]
  exact congrArg (inFrame (jac (cross s) y)) e'.self_of_nhds.symm

lemma payload_off (w : Trial) (cy : Ev (y ∈ tube 1)) (hy : Ev (y ∉ quay s)) :
    Ev (payload w s =ᶠ[𝓝 y] 0) := by
  obtain ⟨_, p⟩ := passes
  evt [p, cy, hy]
  cases s with
  | outer => exact (hy cy).elim
  | inner =>
    have d : startX .inner y < 0.2 := lt_of_not_ge fun h => hy ⟨cy, h⟩
    filter_upwards [(p.start_reg .inner y trivial).continuousAt.eventually (gt_mem_nhds d)] with z hz
    change startX .inner z < 0.2 at hz
    have e : curtain .inner z = 0 :=
      Real.smoothTransition.zero_of_nonpos (by price only [hz])
    rw [payload, e, zero_smul]
    rfl

end

namespace TrialOK
variable [WallDay] [Ladder] (h : TrialOK T w)
include h

lemma packaged : Payload T (payload w) := by
  constructor
  · have hp (s : Side) : Ev (Periodic (payload w s) T) := by
      evt [h.period, h.period_song s, curtain_period s] with p g d
      obtain ⟨n, _, hn⟩ := p
      have d' : Periodic (curtain s) T := hn.symm ▸ d.nat_mul n
      intro z
      rw [payload, d' z, g z]
      rfl
    evt [hp .inner, hp .outer, payload_overlap w .inner, payload_overlap w .outer] with i o p q
    exact ⟨fun | .inner => i | .outer => o, fun | .inner => p | .outer => q⟩
  · intro s
    apply (View.band_zero_of (by norm_num)).mpr
    intro y cy
    by_cases hy : Ev (y ∈ quay s)
    · exact relax (((curtain_blot s y).kcost (by norm_num)).ksmul₀ (h.uniform hy).1)
        (by norm_num) (by norm_num)
    · exact Gauge.Sym.zero.congr (payload_off w cy (Ev.not_iff.mpr hy))

lemma emit_ok : Finish 0 5 T (w.g + payload w) (emit w) :=
  h.packaged.finish h

lemma emit_close (s : Side) :
    (View.of H (tube 1)).Band 0 5 (-0.7) (emit w s - w.g s) :=
  h.emit_ok.diff h.packaged s

lemma emit_overlap (s : Side) :
    (View.of H over).Null (emit w s - pullTen (cross s) (emit w s.other)) :=
  h.emit_ok.overlap (h.packaged.there h) s

/-- Finishing costs nothing here, in full jets. -/
lemma skin (hy : Docked y s) (r c : ℝ) :
    H.Sym r c (emit w s - (w.g s + song w s)) y := by
  apply (View.Null.bare_sym (d := View.of H (tube 1)) (h.emit_ok.change s) y
    hy.cyl r c).congr
  evt [hy.payload_germ w] with g
  filter_upwards [g] with z hz
  simp only [Pi.add_apply, Pi.sub_apply, hz]

lemma skin_val (hy : Docked y s) :
    H.Negl (emit w s y - (w.g s y + song w s y)) :=
  fun c => (h.skin hy 0 c).kval

end TrialOK

lemma Step.stable_emit [WallDay] [Ladder] (h : Step T w w' c) (hy : Docked y s) :
    H.Bd (c+2) (emit w' s y - emit w s y) := by
  have d : H.Bd (c+2) (song w' s y - song w s y) :=
    h.stable hy.quay .wave
  have k : H.Bd c (w'.g s y - w.g s y) := (h.change s).bd.all_val y
  vdom [d, k, h.left.skin_val hy, h.right.skin_val hy]

/-! ## Renewal tools -/

/-- Fleck neighborhood as test domain. -/
def flecks (x : ℋ (X 4)) : View H (X 4) := ⟨Fleck x, fun _ => 1⟩

lemma flecks_sub (x : ℋ (X 4)) : (flecks x).Sub (View.all H _) :=
  fun _ _ => ⟨trivial, .refl⟩

lemma flecks_reg (x : ℋ (X 4)) (r : ℝ) : (flecks x).Reg r := by
  intro y hy
  refine ⟨0, 1, by dominance only, Ev.all zero_lt_one, by dominance only, ?_⟩
  intro u hu b hb t ht _
  simp only [dist_zero_right] at hu
  have h : Fleck y (y + t • u) := by
    apply Fleck.of_not_lo
    vdom [hu, ht, (le_max_right r (0:ℝ)).trans_lt hb]
  exact ⟨Fleck.trans hy h, .refl⟩

lemma dock_near [Bed] (hx : Docked x .inner) {s : Side} (he : Ev (gate s x ≤ 40))
    (hy : Fleck x y) :
    Docked y .inner := by
  have g : Ev (rad x ≤ 0.7) := by
    obtain ⟨_, p⟩ := passes
    evt [p, hx.cyl, he] with p c he
    exact p.entry_inner s (le_trans c (by norm_num)) he
  exact ⟨(Gap.below (fleck_rad hy) g (by norm_num)).le,
    fun h => (hx.start h).ahead (.inr (fleck_gate .inner hy))⟩

/-! ## Retarded through all orders -/

section
variable [WallDay] [Ladder] {a : ℋ ℝ}
  (hw : TrialOK T w) (hw' : TrialOK T w')
  (ha : Ev (a ∈ Icc 1 30)) (hl : Ev (Late s a (w'.g - w.g)))
include hw hw' ha hl

lemma inner_recall (hx : Docked x .inner) (gap : Gap (gate s x) a) (r c : ℝ) :
    H.Sym r c (emit w' .inner - emit w .inner) x := by
  apply View.Null.bare_sym (d := flecks x) _ x (Fleck.refl _)
  apply (flecks_reg x 5).null
  · exact ⟨0, ((hw'.emit_ok.band _).sub (hw.emit_ok.band _)).restrict (flecks_sub x)⟩
  intro b y hy
  have k := dock_near hx ((gap.le.and ha).mono fun h => h.1.trans (h.2.2.trans (by norm_num))) hy
  have g : Gap (gate s y) a := Ahead.gap (.inr (fleck_gate s hy).symm) gap
  have e : Ev (w'.g .inner y = w.g .inner y) := by
    evt [hl, k.cyl, g.lt] with hl k lt
    exact sub_eq_zero.mp (hl y k lt)
  have f := early_song hw hw' ha hl k.quay g
  change H.g.Dom (emit w' .inner y - emit w .inner y) (1 * _)
  vdom [e, f, hw'.skin_val k, hw.skin_val k]

omit hw hw' ha hl [Ladder] in
lemma flip_outer (cx : Ev (x ∈ tube 1)) (hx : Ev (startX .outer x ≤ 30)) :
    Ev (x ∈ over) ∧
      Ev (gate .outer (cross .outer x) = startX .outer x) := by
  obtain ⟨_, p⟩ := passes
  rw [← Ev.and_iff]
  evt [p, cx, hx]
  have ho : x ∈ over := by
    refine ⟨le_of_not_gt fun lt => ?_, cx⟩
    price only [hx, (p.short x lt.le).2]
  refine ⟨ho, ?_⟩
  rcases p.mark_chart (s := .outer) cx (over_rad ho) with e|e
  · exact e.symm
  price only [e.1, hx]

lemma recall_side (hy : Docked y s)
    (gap : Gap (startX s y) a) (c : ℝ) :
    H.Sym 0 c (emit w' s - emit w s) y := by
  cases s with
  | inner => exact inner_recall hw hw' ha hl hy gap _ _
  | outer =>
    obtain ⟨overline, e⟩ := flip_outer hy.cyl
      ((gap.le.and ha).mono fun g => g.1.trans g.2.2)
    have gap' : Gap (gate .outer (cross .outer y)) a :=
      Ahead.gap (.inr (Fleck.of_eq e)) gap
    have dockline := docked_overlap .inner (overline.mono fun h => cross_over (s := .outer) h)
    have k := inner_recall hw hw' ha hl dockline gap' 0 c
    have p : H.Sym 0 c (pullTen (cross .outer) (emit w' .inner - emit w .inner)) y := by
      simp only [Scale.Sym, Real.rpow_zero] at k ⊢
      exact carry_over overline k
    have l {u : Trial} (hu : TrialOK T u) :
        H.Sym 0 c (emit u .outer - pullTen (cross .outer) (emit u .inner)) y :=
      View.Null.bare_sym (d := View.of H over) (hu.emit_overlap .outer) _ overline _ _
    simp only [pullTen_sub] at p
    exact ((l hw').along_trans p).along_trans
      ((l hw).neg.congr (.all (EventuallyEq.of_eq (neg_sub _ _).symm)))

end

/-! ## High precision collar -/

lemma pay_through {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℋ (X 4 → F)} {r a b : ℝ} {n : ℕ}
    (h : H.g.Sym n f y (fun _ => H.val ^ r) (H.val ^ a))
    (nn : 0 ≤ r) (budget : a + n*r ≤ b) :
    H.g.Sym n f y (fun _ => 1) (1 * H.val ^ b) :=
  (h.cash_out (by dominance only [nn])).mono (by dominance only [budget])

@[price_unfold] def precision : ℕ := 1_000_000 * lowX
@[price_unfold] def freight : ℝ := -1_000_000 * lowX

section
variable [WallDay] [Ladder] [UReady]

lemma dock_val (hy : Docked y .inner) (early : Gap (startX .inner y) 31) :
    H.Bd freight (emit first .inner y - gStar y) := by
  have hf : Ev (y ∈ cuff) := by
    evt [hy.cyl, (hy.start rfl).le, early.le] with cyl s e
    exact ⟨cyl, (by norm_num : (0.17:ℝ) ≤ 0.4).trans s, e.trans (by norm_num)⟩
  have d : H.Bd freight (first.g .inner y + uWavesOn tuned y - gStar y) :=
    root_foot.collar.wave.bd.of_val y hf
  vdom [d, first_ok.skin_val hy, collar_song hy.quay early]

lemma dock_precision (nom : Nominal)
    (hx : Docked x .inner) (early : Gap (startX .inner x) 31) :
    H.g.Sym precision (emit first .inner - gStar) x
      (fun _ => H.val ^ (8:ℝ)) (H.val ^ freight) := by
  have hm : Ev (gate .inner x ≤ 40) := early.le.mono fun h => h.trans (by norm_num)
  have hb : (flecks x).Bd freight (emit first .inner - gStar) := by
    intro y hy
    have a := dock_val (dock_near hx hm hy)
      (Ahead.gap (.inr (fleck_gate .inner hy).symm) early)
    change H.g.Dom (emit first .inner y - gStar y) (1 * _)
    dominance only [a]
  have lo : (flecks x).Low precision (freight + (precision:ℝ) * 8)
      (emit first .inner - gStar) := by
    apply View.Low.restrict _ (flecks_sub _)
    refine ((first_ok.emit_ok.band _ precision).grow ?_).sub ?_
    · rw [Nat.sub_zero, max_eq_left (by norm_num)]
      price only
    · intro y _
      refine pay_through (r := 4) (a := 0) ?_ (by norm_num) (by price only)
      have le : (precision : ℕ∞) ≤ ↑(root / 7 : ℕ) :=
        by exact_mod_cast (by price only : precision ≤ root / 7)
      simpa only [Real.rpow_zero] using! symKH ((nom.low y).lower le)
  simpa only [flecks, one_mul] using!
    (flecks_reg x 8).sym_of_low (by norm_num) hb lo x (Fleck.refl _)

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Fill.Dressing
