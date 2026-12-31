module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ContinuationToEmission.CoupledFeedback
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.StateSync
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.SyncJoin
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ThroughLayer.Segment.Frequency
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TFast
import OAI.Analysis.AsymptoticField.AnalyticDisc.RestrictedRegularity
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Rate

/-!
# Stitching the two stages

From Pre and emission states compatible on their early overlap,
we assemble a state on the whole segment and verify it inherits the
desired properties. Uses Pack.SyncJoin (for the assembly and pointwise
relations) and StateSync (compatibility of the ingredients in the laws).
For example, to transfer an equation we show the fields on both sides
are compatible, and use uniqueness of joining. See `result`.
-/

open OAI.Analysis.AsymptoticField.AnalyticDisc
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

public noncomputable section

namespace HarmonicTransfer

open Analysis.AsymptoticField ThroughLayer Segment Set
open scoped FastPack

variable [Scale]

namespace ContinuationToEmission.Stitching

theorem sheet : TimeJoin pre.slab slab full.slab seamTimes univ where
  left := isOpen_early
  right := isOpen_univ
  ni := NearlyInternalOn.id.fst
  split := by
    refine ⟨Time.start, Time.start + emissionTimescale, lt_add_of_pos_right _ (cpowN_pos _),
      fun x hx l => ?_, fun x hx l => ?_⟩
    · have he := early_start.shift_le (s := x.1) (sub_le_iff_le_add'.mpr l.le)
      exact ⟨⟨mem_pre hx.1 he, trivial⟩, he⟩
    · rcases cover_slab hx with ⟨_, ht⟩ | h
      · exact ⟨⟨Time.sub ⟨l.le, ht.neg.le.trans Time.stop_pos.le⟩, trivial⟩, trivial⟩
      · exact ⟨h.1, trivial⟩

-- Avoid costly defeq of domains of differently capped tiles.
private theorem domain (τ : Tile 𝓡) [FrameCap (τ.prod zTile)] :
    (τ.physTime.prod physAxis).dom = (τ.prod zTile).dom :=
  Set.ext fun _ => ⟨fun h => ⟨h.1, trivial⟩, fun h => ⟨h.1, trivial⟩⟩

theorem surface : TimeJoin pre.tile.physS physS full.tile.physS seamTimes univ := by
  have h : TimeJoin (pre.tile.physTime.prod physAxis) (physTime.prod physAxis)
      (full.tile.physTime.prod physAxis) seamTimes univ := by
    refine ⟨sheet.left, sheet.right, sheet.ni, ?_⟩
    simp only [physTime, domain]
    exact sheet.split
  exact (h.prod _).prod _

-- For kernel performance state cap/domain defeq at arbitrary segments
-- (without comparing the concrete Pre/full endpoints).
private theorem sheet_cap (s : Segment) : s.slab.cap = slab.cap := rfl

private theorem lane_domain (s : Segment) :
    s.tile.physS.qBand.tile.dom = physS.qBand.tile.dom := rfl

private theorem lane_cap (s : Segment) : s.tile.physS.qSlab.cap =
    physY.cap ×ˢ {q | ‖q‖ ≤ (preCap physS).radius} := rfl

private theorem lane_sub (s : Segment) : s.tile.physS.qSlab.cap ⊆ physQ.cap :=
  fun _ hx => ⟨hx.1, le_trans hx.2 s.tile.physS.qBand.radius_le⟩

theorem cell : TimeJoin pre.tile.physS.qSlab physQ full.tile.physS.qSlab seamTimes univ :=
  (surface.prod yBand.tile).prod_of_subset
    ((lane_domain full).trans (lane_domain pre).symm).subset (lane_domain full).subset

end ContinuationToEmission.Stitching

/-! ## Gauge transfer

Time/axial frequencies choose the Pre rate at every early time (which
indeed lies in Pre if in the full segment), and the emission rate only
at non-early times. Thus we retain the sharper rates even at early
times in emission.
-/

namespace Gauge
open ContinuationToEmission.Stitching (sheet)

private theorem zenv {τ σ : Tile 𝓡} {s : Set 𝓡}
    {f : TrigonometricField (τ.prod zTile)} {g : TrigonometricField (σ.prod zTile)}
    (h : TrigonometricField.Sync s f g) (w i) :
    TrigonometricField.Sync s (TrigonometricField.zenv w i f) (TrigonometricField.zenv w i g) := by
  intro x hxf hxg hs
  rw [TrigonometricField.zenv_apply_of_cap _ _ ?_ _ hxf,
    TrigonometricField.zenv_apply_of_cap _ _ ?_ _ hxg, h x hxf hxg hs]
  all_goals exact fun _ hx => hx.2

private theorem rate {p : TrigonometricField pre.slab}
    {e : TrigonometricField HarmonicTransfer.slab} {f : TrigonometricField full.slab}
    {v} {r rp re : 𝓡 × 𝓡 → ℝ}
    (sp : TrigonometricField.Sync {t | Early t} p f) (se : TrigonometricField.Sync univ e f)
    (hp : TrigonometricField.Rate v rp p) (he : TrigonometricField.Rate v re e)
    (hr : ∀ x ∈ full.slab.dom, 0 < r x)
    (hrp : ∀ x, Early x.1 → r x = rp x) (hre : ∀ x, ¬Early x.1 → r x = re x) :
    TrigonometricField.Rate v r f := by
  obtain ⟨ap, hp⟩ := hp
  obtain ⟨ae, he⟩ := he
  refine ⟨max ap ae, fun x hx => ?_⟩
  rcases cover_slab hx with ⟨hx', ht⟩ | ⟨hx', ht⟩
  · apply TrigonometricField.RateAt.mono_amp _ (hr x hx).le (le_max_left ..)
    rw [hrp x ht]
    exact (hp x hx').congr hx hx' (sp.eventuallyEq sheet.left hx' hx ht).symm
  · apply TrigonometricField.RateAt.mono_amp _ (hr x hx).le (le_max_right ..)
    rw [hre x ht]
    exact (he x hx').congr hx hx' (se.eventuallyEq sheet.right hx' hx trivial).symm

variable {p : ExteriorPotential.Sheet pre.tile} {e : Skt}
  {f : ExteriorPotential.Sheet full.tile} {A : ℝ}

/-- Stitch estimates across the two resolution regimes. -/
theorem Symbol.stitch (hp : Symbol .pre p A) (he : Wide e A)
    (sp : Packet.Sync {t | Early t} p f) (se : Packet.Sync univ e f) : Symbol .full f A where
  bound := sheet.norm_le_pkt ⟨sp, se⟩ hp.bound he.bound
  real := sheet.eq_pkt hp.real he.real ⟨sp.star, se.star⟩ ⟨sp, se⟩
  time {i} hi := by
    have h := (he.macro.t i).rate
    rw [TrigonometricField.tenv_zero_freq hi.ω_eq, Frame.et_base] at h
    refine rate (sp i) (se i) (hp.time hi) h (fun _ hx => t_pos hx.1) ?_ ?_
    all_goals intro x hx; simp [tFreq, Focusing, hx]
  space {i} hi := by
    have h := (he.macro.z i).rate
    rw [TrigonometricField.zenv_zero_freq (Width.κ_wide_low hi), Frame.ez_base] at h
    refine rate (sp i) (se i) (hp.space hi) h (fun _ hx => z_pos hx.1) ?_ ?_
    all_goals intro x hx; simp [zFreq, Focusing, hx]
    rfl
  high {i} hi x hx hz := by
    refine sheet.zero_at ⟨sp i, se i⟩ hx (fun hx' => hp.high hi x hx' hz) ?_
    intro hx'
    apply he.macro.core.eq_zero hx'
    exact (show ‖B‖ < scalePowerNorm 0.09 by tfast).trans_le (hz.trans
      (le_mul_of_one_le_right (norm_nonneg _) (Width.wide.one_lt_norm_κ hi).le))
  zHigh {i} hi :=
    rate (zenv (sp i) _ _) (zenv (se i) _ _)
      (hp.zHigh hi).fullRate (he.macro.z i).fullRate
      (fun _ _ => eRate_pos ..) (fun _ _ => rfl) (fun _ _ => rfl)

end Gauge

namespace ContinuationToEmission.Stitching

/-! ## Stitch state variables and base fields -/

/-- Whole state. -/
def state (p : State pre.tile) (e : State timeTile) : State full.tile :=
  ((fun i => sheet.packet (p.wall i) (e.wall i)),
    fun j b i => cell.field (p.field j b i) (e.field j b i))

def base (a : Base pre.tile) (b : Base timeTile) : Base full.tile :=
  fun i => sheet.packet (a i) (b i)

theorem sheet_seam {p e} (h : Packet.Sync seamTimes p e) :
    sheet.MatchPkt p e (sheet.packet p e) :=
  sheet.match_packet (h.mono inter_subset_left)
    (fun _ => .of_subset ((sheet_cap full).trans (sheet_cap pre).symm).subset)
    (fun _ => .of_subset (sheet_cap full).subset)

variable {p : State pre.tile} {e : State timeTile} {f : State full.tile}
  {a : Base pre.tile} {b : Base timeTile} {c : Base full.tile}

abbrev Aligned (p : State pre.tile) (e : State timeTile) (f : State full.tile) :=
  State.Sync seamTimes p f ∧ State.Sync univ e f

abbrev Based (a : Base pre.tile) (b : Base timeTile) (c : Base full.tile) :=
  Base.Sync seamTimes a c ∧ Base.Sync univ b c

theorem aligned (h : State.Sync seamTimes p e) : Aligned p e (state p e) := by
  have w i := sheet_seam (h.wall i)
  have l j b i := cell.match_field ((h.layer j b i).mono inter_subset_left)
    (.of_subset ((lane_cap full).trans (lane_cap pre).symm).subset) (.of_subset (lane_sub full))
  exact ⟨⟨fun i => (w i).1, fun j b i => (l j b i).1⟩,
    ⟨fun i => (w i).2, fun j b i => (l j b i).2⟩⟩

theorem based (h : Base.Sync seamTimes a b) : Based a b (base a b) :=
  ⟨fun i => (sheet_seam (h i)).1, fun i => (sheet_seam (h i)).2⟩

/-- Stitching carries compatible discs to discs. -/
theorem disc {p e f} (dp : Disc p) (de : Disc e)
    (h : ∀ z : 𝓡, ‖z‖ < 1 → Aligned (p z) (e z) (f z)) : Disc f := by
  change Disc (fun z => ((f z).wall, (f z).field))
  apply Disc.prodMk
  · refine Disc.pi fun i => sheet.disc_pkt (dp.fst.apply i) (de.fst.apply i) ?_
    exact fun z hz => ⟨(h z hz).1.wall i, (h z hz).2.wall i⟩
  · refine Disc.pi fun j => Disc.pi₂ fun b i => cell.disc
      ((dp.snd.apply j).apply₂ b i) ((de.snd.apply j).apply₂ b i) ?_
    exact fun z hz => ⟨(h z hz).1.layer j b i, (h z hz).2.layer j b i⟩

theorem disc_base {a b c} (da : Disc a) (db : Disc b)
    (h : ∀ z : 𝓡, ‖z‖ < 1 → Based (a z) (b z) (c z)) : Disc c :=
  Disc.pi fun i => sheet.disc_pkt (da.apply i) (db.apply i)
    (fun z hz => ⟨(h z hz).1 i, (h z hz).2 i⟩)

/-! ## Transfer -/

section Structure

variable (h : Aligned p e f) (ha : Based a b c)
include h ha

theorem valid (hp : p.Valid a) (he : e.Valid b) : f.Valid c := by
  constructor
  · intro d
    apply sheet.norm_le_pkt _ (hp.wall d) (he.wall d)
    exact ⟨(h.1.wall.y ha.1 d).sub .half, (h.2.wall.y ha.2 d).sub .half⟩
  · intro b i
    apply cell.norm_le _ (hp.layer b i) (he.layer b i)
    exact ⟨((TrigonometricField.Sync.ofNat 2).mul (h.1.layer .Y b i)).sub .one,
      ((TrigonometricField.Sync.ofNat 2).mul (h.2.layer .Y b i)).sub .one⟩

theorem conforms [Vacuum] [ExteriorPotential.SliceAPI] (hp : p.Conforms a) (he : e.Conforms b) :
    f.Conforms c := by
  have v := valid h ha hp.valid he.valid
  refine ⟨v, ?_, ?_, ?_⟩
  · constructor
    · exact surface.eq hp.moments.N he.moments.N
        ⟨(h.1.wall .N).playS, (h.2.wall .N).playS⟩
        ⟨.totalF (h.1.layer .m), .totalF (h.2.layer .m)⟩
    · exact surface.eq hp.moments.J he.moments.J
        ⟨(h.1.wall .J).playS, (h.2.wall .J).playS⟩
        ⟨.totalF h.1.j, .totalF h.2.j⟩
    · exact surface.eq hp.moments.G he.moments.G
        ⟨(h.1.wall .G).playS, (h.2.wall .G).playS⟩
        ⟨.totalF (h.1.g hp.valid v sheet.left), .totalF (h.2.g he.valid v sheet.right)⟩
  · funext b i
    exact cell.eq (congrFun (congrFun hp.Y b) i) (congrFun (congrFun he.Y b) i)
      ⟨h.1.layer .Y b i, h.2.layer .Y b i⟩
      ⟨sync_area (h.1.wall.y ha.1 _) (h.1.layer .m) b i,
        sync_area (h.2.wall.y ha.2 _) (h.2.layer .m) b i⟩
  · exact sheet.eq_pkt hp.gap he.gap
      ⟨h.1.wall.gap ha.1 hp.valid.wall v.wall sheet.left,
        h.2.wall.gap ha.2 he.valid.wall v.wall sheet.right⟩
      ⟨(h.1.wall .defect).red, (h.2.wall .defect).red⟩

end Structure

section Local

variable {s : Set (𝓡 × 𝓡)}

private theorem invisible {p e f} (hp : Invisible s p) (he : Invisible univ e)
    (h : sheet.MatchPkt p e f) : Invisible s f := by
  intro x hx hxs θ
  exact surface.zero_at ⟨h.1.playS, h.2.playS⟩ (Tile.physS_mem.mpr hx)
    (fun hy => hp x (Tile.physS_mem.mp hy) hxs θ)
    (fun hy => he x (Tile.physS_mem.mp hy) trivial θ)

private theorem hidden {p e f} (hp : Hidden s p) (he : Hidden univ e)
    (h : cell.Match p e f) : Hidden s f := by
  intro x hx hxs θ y hy q hq
  exact cell.zero_at h ⟨⟨Tile.physS_mem.mpr hx, hy⟩, hq⟩
    (fun h => hp x (Tile.physS_mem.mp h.1.1) hxs θ y hy q hq)
    (fun h => he x (Tile.physS_mem.mp h.1.1) trivial θ y hy q hq)

theorem quiet {p e f} (hp : Quiet s p) (he : Quiet univ e)
    (h : cell.Match p e f) : Quiet s f := by
  intro x hx hxs θ y hy q hq bd
  exact cell.zero_at h ⟨⟨Tile.physS_mem.mpr hx, hy⟩, hq⟩
    (fun h => hp x (Tile.physS_mem.mp h.1.1) hxs θ y hy q hq bd)
    (fun h => he x (Tile.physS_mem.mp h.1.1) trivial θ y hy q hq bd)

attribute [local irreducible] State.res State.stressRes in
theorem region [Vacuum] [ExteriorPotential.SliceAPI] (h : Aligned p e f) (ha : Based a b c)
    (vp : p.Valid a) (ve : e.Valid b)
    (hp : p.Local a s) (he : e.Local b univ) : f.Local c s := by
  have v := valid h ha vp ve
  have l := (h.1.wall .inner).sub (h.1.wall.pressure ha.1 vp.wall v.wall sheet.left .inner)
  have r := (h.2.wall .inner).sub (h.2.wall.pressure ha.2 ve.wall v.wall sheet.right .inner)
  have L := h.1.res vp v sheet.left
  have R := h.2.res ve v sheet.right
  have U := h.1.stressRes vp v sheet.left
  have V := h.2.stressRes ve v sheet.right
  exact {
    R := invisible hp.R he.R ⟨h.1.wall .defect, h.2.wall .defect⟩
    pz := invisible hp.pz he.pz ⟨l.gz, r.gz⟩
    pa := invisible hp.pa he.pa ⟨l.da, r.da⟩
    axial b i := hidden (hp.axial b i) (he.axial b i) ⟨(L b i).first, (R b i).first⟩
    angular b i := hidden (hp.angular b i) (he.angular b i) ⟨(L b i).second, (R b i).second⟩
    mass b i := hidden (hp.mass b i) (he.mass b i) ⟨(L b i).third, (R b i).third⟩
    wx b i := hidden (hp.wx b i) (he.wx b i) ⟨(U b i).wx, (V b i).wx⟩
    wa b i := hidden (hp.wa b i) (he.wa b i) ⟨(U b i).wa, (V b i).wa⟩
    wq b i := hidden (hp.wq b i) (he.wq b i) ⟨(U b i).wq, (V b i).wq⟩
    unit b i := hidden (hp.unit b i) (he.unit b i) ⟨(U b i).k, (V b i).k⟩
    quiet b i := quiet (hp.quiet b i) (he.quiet b i) ⟨h.1.layer .w b i, h.2.layer .w b i⟩ }

end Local

theorem Aligned.matchesLayer (h : Aligned p e f) (j b i) :
    cell.Match (p.field j b i) (e.field j b i) (f.field j b i) :=
  ⟨h.1.layer j b i, h.2.layer j b i⟩

theorem layer (h : Aligned p e f) (hp : p.LayerOK) (he : e.LayerOK) : f.LayerOK := by
  have m := h.matchesLayer
  exact {
    real j b i := cell.eq (hp.real j b i) (he.real j b i)
      ⟨(m j b i).1.star, (m j b i).2.star⟩ (m j b i)
    turns j b i := cell.periodic (m j b i) rfl (hp.turns j b i) (he.turns j b i)
    size j b i := cell.norm_le (m j b i) (hp.size j b i) (he.size j b i)
    detuned b i hd := cell.eq (hp.detuned b i hd) (he.detuned b i hd)
      (m .w b i) ⟨.zero, .zero⟩
    positive b i x hx := cell.point (m .k b i) hx (fun z => 0 < cre z)
      (hp.positive b i x) (he.positive b i x)
    far b i x hx hz :=
      ⟨cell.zero_at (m .w b i) hx
          (fun h => (hp.far b i x h hz).1) (fun h => (he.far b i x h hz).1),
        cell.zero_at (m .wq b i) hx
          (fun h => (hp.far b i x h hz).2) (fun h => (he.far b i x h hz).2)⟩ }

section
variable [Layout]

theorem rate (h : Aligned p e f) (hp : p.LayerRate) (he : e.LayerRate) : f.LayerRate where
  field j b i x hx := cell.jet (h.matchesLayer j b i) hx (fun _ z => z)
    (hp.field j b i x) (he.field j b i x)
  glide b i x hx :=
    ⟨cell.jet (h.matchesLayer .u b i) hx (fun v z => z - design b i v.2)
        (fun h => (hp.glide b i x h).1) (fun h => (he.glide b i x h).1),
      cell.jet (h.matchesLayer .v b i) hx (fun _ z => z)
        (fun h => (hp.glide b i x h).2) (fun h => (he.glide b i x h).2)⟩

end

section
variable [Vacuum] [ExteriorPotential.SliceAPI]
  (h : Aligned p e f) (ha : Based a b c)
include h ha

open Gauge.Symbol

theorem gauge (vp : p.Valid a) (ve : e.Valid b)
    (hp : Gauge.Ask .pre p.wall a) (he : Gauge.WideAsk e.wall b) :
    Gauge.Ask .full f.wall c := by
  have v := (valid h ha vp ve).wall
  have l := h.1.wall.flat ha.1 vp.wall v sheet.left
  have r := h.2.wall.flat ha.2 ve.wall v sheet.right
  exact {
    y d := stitch (hp.y d) (he.y d) (h.1.wall.y ha.1 d) (h.2.wall.y ha.2 d)
    bern d := stitch (hp.bern d) (he.bern d)
      (h.1.wall.bern ha.1 vp.wall v sheet.left d)
      (h.2.wall.bern ha.2 ve.wall v sheet.right d)
    pot d := stitch (hp.pot d) (he.pot d)
      (h.1.wall.pot ha.1 vp.wall v sheet.left d)
      (h.2.wall.pot ha.2 ve.wall v sheet.right d)
    rise d := stitch (hp.rise d) (he.rise d)
      (h.1.wall.rise ha.1 vp.wall v sheet.left d)
      (h.2.wall.rise ha.2 ve.wall v sheet.right d)
    flat d := stitch (hp.flat d) (he.flat d) (l d) (r d)
    out := stitch hp.out he.out (l _).flatPotOut (r _).flatPotOut
    G := stitch hp.G he.G (h.1.wall .G) (h.2.wall .G)
    R := stitch hp.R he.R (h.1.wall .defect) (h.2.wall .defect) }

/-- Transfer from Pre and emission, retaining all local laws. -/
theorem result [Layout]
    (hp : Along p a .pre p a) (he : Last e b) :
    Along p a .full f c where
  conforms := conforms h ha hp.conforms he.conforms
  region hl := region h ha hp.conforms.valid he.conforms.valid hl he.global_law
  layer := layer h hp.layer he.layer
  rate := rate h hp.rate he.rate
  gauge g := gauge h ha hp.conforms.valid he.conforms.valid g he.gauge

end

end ContinuationToEmission.Stitching

end HarmonicTransfer

end

end OAI.MathematicalPhysics.NavierStokes
