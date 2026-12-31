module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Impulse.Cargo
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ThroughLayer.Zone
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ThroughLayer.ShortMid
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.LaneTrack
public import OAI.MathematicalPhysics.NavierStokes.Singularities.Assembly.Notation
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TFast
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.PackPlay

/-! # From short scroll to impulse record -/

open OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.AsymptoticField.StandardScale OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer.Impulse
namespace Dock
open Analysis.AsymptoticField Set Filter Topology TrigonometricField FiberEquations
open EmissionCurve.Shoal (et ex ea)
open scoped FastPack
open ChamberSolution ThroughLayer
open scoped FastScroll FastEnds

/-!
## Either side of the short scroll

Off the central zone the short scroll is wide: ordinary macro
membership. The remaining condition is on its central restriction;
a texture there can be spliced with these ordinary macro fields.
-/

section

variable [Scale]

namespace Coast

abbrev dirs := stop.laneDirs hall.cap

section
variable (b : Block) (i : Strip) (x : Site)

def Seen (f : lobby.FVol) (A : ℝ) := JetBound dirs (f b i) x A

namespace Seen
variable {b i x} {f g} {A B : ℝ}

lemma mono (h : Seen b i x f A) (e : A ≤ B) : Seen b i x f B := JetBound.mono h e

lemma mul (h : Seen b i x f A) (k : Seen b i x g B) : Seen b i x (f * g) (A * B) :=
  JetBound.mul h k

lemma recover (h : Seen b i x (f - g) A) (k : Seen b i x g A) : Seen b i x f A := by
  rw [← sub_add_cancel f g]
  exact (JetBound.add h k).mono (max_le le_rfl le_rfl)

lemma zero : Seen b i x 0 opening := (JetBound.const (0 : 𝓒)).mono (by rw [norm_zero]; tfast)
lemma one : Seen b i x 1 opening := (JetBound.const (1 : 𝓒)).mono (by rw [norm_one]; tfast)
end Seen

variable {x} (hx : x ∈ lobby.qSlab.dom)
include hx

lemma see_snd {f : lobby.FVol} {g : 𝓡 → 𝓒} {A : ℝ}
    (h : JetBound {v | ‖v‖ ≤ 1} g x.2 A)
    (e : ∀ y ∈ lobby.qSlab.dom, f b i y = g y.2) :
    Seen b i x f A :=
  (h.comp_linear (x := x) (ContinuousLinearMap.snd ..)
    (fun _ hv => le_trans hv.2 lobby.qBand.radius_lt.le)).congr
      (mem_of_superset (lobby.qSlab.isOpen.mem_nhds hx) (fun y => e y))

lemma see_speed [Layout] [LayoutBounds] : Seen b i x stop.cruise opening :=
  (see_snd b i hx ((Itin.lab b i).jet _ hx.2).ofReal
    (fun _ hy => stop.cruise_apply b i hy)).mono
      (max_le (by tfast) (((Itin.lab b i).speed _ hx.2).trans (by tfast)))

variable [EmissionCurve]

lemma see {f M} (h : stop.OnLane hall.dom stop.farDirs f M) :
    Seen b i x f (M x.1.1) :=
  (h _ hx.1.1 _ _ _ hx.1.2 _ hx.2).mono_set
    (prod_mono (prod_mono (Segment.far_cap hx.1.1) Subset.rfl) Subset.rfl)

variable [Params] [FarApart] [EmissionCurve.Props] [Layout] [LayoutBounds]

lemma visible {s} (h : stop.EndBounds s) (j : Item) : Seen b i x (j.take s) opening := by
  have r : Seen b i x radius (rad x.1.1) :=
    ((high_stamp (EmissionCurve.stamp_R _) b i).jet hx).mono_set
      (fun _ hv => le_trans hv.1.1.1.2 (show ‖K‖⁻¹ ≤ EmissionCurve.span by tfast))
  have ri : Seen b i x recip (rad x.1.1)⁻¹ :=
    ((high_stamp (EmissionCurve.stamp_ri _) b i).jet hx).mono_set
      (fun _ hv => le_trans hv.1.1.1.2 (show ‖K‖⁻¹ ≤ EmissionCurve.span by tfast))
  have r1 : 1 ≤ rad x.1.1 := EmissionCurve.one_le_r _
  have t : cost (-0.4) / tide x.1.1 ≤ opening :=
    (div_le_self (by tfast) (le_trans (by tfast) (le_max_right ..))).trans (by tfast)
  cases j <;> rw [Item.take]
  · exact ((see b i hx h.u).mono t).recover (see_speed b i hx)
  · refine (r.mul (see b i hx h.v)).mono ?_
    rwa [mul_div_cancel₀ _ (zero_lt_one.trans_le r1).ne']
  · rw [h.w]; exact .zero
  · exact (ri.mul (see b i hx h.m)).mono
      ((mul_le_of_le_one_left (by tfast) (inv_le_one_of_one_le₀ r1)).trans (by tfast))
  · exact (see b i hx h.wx).mono (by tfast)
  · exact ((see b i hx h.wa).mono (by tfast)).recover .one
  · rw [h.wq]; exact .zero
  · exact ((see b i hx h.k).mono (by tfast)).recover .one
end

variable [EmissionCurve]

lemma exchange {s t} (e : stop.Seq (stop.zone Ends) s t)
    (j : Item) (b i) {x : Site} (hx : x ∈ lobby.qSlab.dom) (hx' : Ends x.x) :
    j.take s b i x = j.take t b i x := by
  have l := j.by_cell (fun f => stop.page.Layer (stop.zone Ends) (f s) (f t))
    e.cell (fun _ => .mul .refl) (fun _ => .mul .refl)
  have a := l _ ⟨hx.1.1, hx'⟩ b i _ hx.1.2 _ hx.2
  rwa [Segment.page, fld_lev, fld_lev, ev_apply, ev_apply] at a

variable [Params] [FarApart]

lemma mild {f A} {b i} (h : ∀ x ∈ lobby.qSlab.dom, Seen b i x f A) :
    loom.q.Mild (receiveL f b i) := by
  intro j
  refine rate_of_jet (D := fun _ => dirs) (fun _ _ => norm_K_pos)
    (fun x hx => JetBound.congr (h x (below hx)) (mem_of_superset (tile.qSlab.isOpen.mem_nhds hx)
      fun _ => receiveL_apply f b i)) ?_
  intro x _ s hs
  change ((s • loom.dir j, s • (0 : 𝓡)), s • (0 : 𝓡)) ∈ dirs
  rw [smul_zero]
  exact ⟨⟨horizontal_cap j _ hs, Tile.zero_mem_cap _⟩, Tile.zero_mem_cap _⟩

def zone {p} (hp : Broad p) : Zone loom where
  area := tile.dom ∩ {x | p x.1.2}
  sub := inter_subset_left
  isOpen := tile.isOpen.inter (hp.isOpen.preimage continuous_fst.snd)
  time x hx t ht := ⟨loom.time.set_mem hx.1 ht, by
    change p (x.1.2 + (t - loom.time.coord x) * 0)
    rw [mul_zero, add_zero]
    exact hx.2⟩
  along x hx i s hs := ⟨loom.step i hx.1 _, hp (by
    change ‖x.1.2 + (s • loom.dir i).1.2 - x.1.2‖ ≤ _
    rw [add_sub_cancel_left]
    exact le_trans (horizontal_cap i _ hs.le).1.2 (by tfast)) hx.2⟩

end Coast

variable [EmissionCurve] [Params] [FarApart]

abbrev center := (Coast.zone broad_mid).left yBand.tile
abbrev sides := (Coast.zone broad_ends).left yBand.tile
abbrev unrolled := Texture.major loom.y tile.qBand

lemma covers : tile.ySlab.dom ⊆ center.area ∪ sides.area := by
  intro x hx
  rcases mid_or_ends x.1.1.2 with h | h
  · exact .inl ⟨⟨hx.1, h⟩, hx.2⟩
  · exact .inr ⟨⟨hx.1, h⟩, hx.2⟩

/-- Use s localized to center patch, macro on sides. -/
def attached (s : Spine loom) : Spine loom where
  one b i := Texture.splice covers (s.one b i) unrolled

variable [Capacity] [Short]

abbrev here (s : Spine loom) (b i) := ((s.one b i).near center).alg

structure CentralStock (s : Spine loom) : Prop where
  size {r : Request} : r.OK → ∀ (j : Item) b i {x : Site}, x ∈ lobby.qSlab.dom →
    Mid x.x → ‖j.take (old r) b i x‖ ≤ opening
  weave {r : Request} : r.OK → ∀ (j : Item) b i, receiveL (j.take (old r)) b i ∈ here s b i
  wire {r : Request} : r.OK → ∀ b i, receiveL (cord r) b i ∈ here s b i

variable [Layout] [Skyline] [ShortOK]

lemma wire_sides {r : Request} (hr : r.OK) (b i) :
    receiveL (cord r) b i ∈ (unrolled.near sides).alg :=
  Weave.localized (Coast.mild (fun _ hx =>
    Coast.see_snd b i hx ((hr.good stop).wire_jet b i _ hx.2)
      (fun _ hy => stop.weight_apply _ b i hy))) (fun _ _ => rfl)

lemma CentralStock.loaded [EmissionCurve.Props] [LayoutBounds] {s} (h : CentralStock s) :
    Loaded (attached s) where
  size hr j := by
    obtain ⟨_, k, e⟩ := (hr.good stop).ends
    refine FiberEquations.norm_le_of_strip (fun b i => TrigonometricField.norm_le (fun x hx => ?_))
    rcases mid_or_ends (Site.x x) with m | m
    · exact h.size hr j b i hx m
    · rw [Coast.exchange e j b i hx m]
      exact JetBound.norm (Coast.visible b i hx k j)
  weave hr j b i := by
    obtain ⟨_, k, e⟩ := (hr.good stop).ends
    refine ⟨h.weave hr j b i, Weave.localized
      (Coast.mild (fun x hx => Coast.visible b i hx k j)) ?_⟩
    intro x hx
    have hy := (sides.left tile.qBand.tile).sub hx
    rw [receiveL_apply _ _ _ hy, receiveL_apply _ _ _ hy]
    exact Coast.exchange e j b i (below hy) hx.1.1.2
  wire hr b i := ⟨h.wire hr b i, wire_sides hr b i⟩

end

/-!
## Bringing in the cylinder

The boost and its jets. Can pull physical fields through
the rolled-up coordinates; and for *packet* fields the result
is mild.
-/

namespace Up

variable [Scale] [Params] [FarApart]

lemma emits {x : Site} (hx : x ∈ tile.qSlab.dom) : x.1.1.1.1 ∈ timeTile.dom :=
  let t := mem_tile.mp hx.1.1
  Segment.mem_last (clock_short t) (fun h => (clock_pos t).not_ge h.neg.le)

abbrev cap (r) := (Neck.box r r r ×ˢ yBand.tile.cap) ×ˢ qBand.tile.cap
abbrev extY (r) := (Neck.box r r r ×ˢ Neck.steps r) ×ˢ yBand.tile.cap
abbrev extQ (r) := extY r ×ˢ qBand.tile.cap

variable [EmissionCurve] [EmissionCurve.Props]

lemma boost (x : Site) {r : ℝ} (hr : 0 < r) (hs : r ≤ EmissionCurve.neck) :
    PositiveOrderJetBound (cap r) Short.up x (extQ r) :=
  Short.up_box ⟨hr.le, hr, hr.le, hs, mul_le_of_le_one_left hr.le (by tfast)⟩ x
    yBand.tile.zero_mem_cap qBand.tile.zero_mem_cap (Neck.zero_mem_steps hr.le)

lemma small (x) : PositiveOrderJetBound (cap ‖physK‖⁻¹) Short.up x physQ.cap :=
  boost x pcap_pos (by tfast)

omit [EmissionCurve.Props] in
lemma landing : MapsTo Short.up tile.qSlab.dom physQ.dom :=
  fun _ hx => Short.up_mem (τ := timeTile) (below hx) (emits hx)

lemma maps : tile.qSlab.Maps physQ Short.up := by
  have n : timeWidth ≤ ‖physK‖⁻¹ := by rw [timeWidth_eq]; tfast
  refine .of_cjetMap landing ?_ (fun x _ => (small x).mono_set (fun _ hv =>
    ⟨⟨⟨⟨le_trans hv.1.1.1.1 n, hv.1.1.1.2⟩, hv.1.1.2⟩, hv.1.2⟩,
      le_trans hv.2 (CellCap.radius_le (a := tile))⟩))
  exact Short.regular_up.mono (subset_univ _)

abbrev bring := pull maps

lemma apply (f) {x} (hx : x ∈ tile.qSlab.dom) : bring f x = f (Short.up x) :=
  pull_apply _ _ hx

lemma germ (f) {x} (hx : x ∈ tile.qSlab.dom) :
    bring f =ᶠ[𝓝 x] fun y => f (Short.up y) :=
  mem_of_superset (tile.qSlab.isOpen.mem_nhds hx) (fun _ => apply f)

lemma cheap (f : PhysQ) :
    Rate loom.q.time.dir (fun _ => raw) (bring f) := by
  refine rate_of_jet (fun _ _ => by tfast) (D := fun _ => cap ‖physK‖⁻¹)
    (fun x hx => ((f.jet (landing hx)).comp (small x)).congr (germ f hx)) ?_
  intro _ _ s hs
  change ((((s * 1, s * 0), s * 0), s * 0), s * 0) ∈ _
  rw [mul_one, mul_zero]
  have z := norm_zero (E := 𝓡) |>.trans_le pcap_pos.le
  exact ⟨⟨⟨⟨hs.trans (by tfast), z⟩, z⟩, Tile.zero_mem_cap _⟩, Tile.zero_mem_cap _⟩

lemma playback (g : Ypk) : loom.q.Mild (bring (fst g.playY)) := by
  intro i
  have j (x : Site) (hx : x ∈ tile.qSlab.dom) :
      JetBound (cap ‖K‖⁻¹) (bring (fst g.playY)) x ‖g‖ := by
    have k : JetBound (extY ‖K‖⁻¹) g.playY (Short.up x).1 ‖g‖ :=
      deckY.playJet (D' := ySlab.cap) (fun _ hv => ⟨hv.1.1.1, hv.2⟩)
        (fun _ hv => le_trans hv.1.1.2 (by tfast))
        (fun _ hv => le_trans hv.1.2 (by tfast))
        (landing hx).1
        (fun _ => (jet _ (deckY.dom (landing hx).1)).mono (Pack.norm_apply_le ..))
    have b := boost x (r := ‖K‖⁻¹) (by tfast) (by tfast)
    refine (k.comp (f := fun y => (Short.up y).1) (x := x)
      (b.clm (ContinuousLinearMap.fst 𝓡 _ _) (fun _ hv => hv.1))).congr ?_
    filter_upwards [tile.qSlab.isOpen.mem_nhds hx] with y hy
    exact (apply _ hy).trans (fst_apply _ (landing hy))
  refine rate_of_jet (D := fun _ => cap ‖K‖⁻¹) (fun _ _ => norm_K_pos) j ?_
  intro _ _ s hs
  change ((_, s * 0), s * 0) ∈ _
  rw [mul_zero]
  exact ⟨⟨horizontal_cap i _ hs, Tile.zero_mem_cap _⟩, Tile.zero_mem_cap _⟩

abbrev roof (v : Site) (b : 𝓡) : QSite :=
  (((((Frame.t v, b), v.1.1.2), 0), v.1.2), v.2)
abbrev rise (v : Site) := roof v (U * Frame.t v)

omit [FarApart] in
lemma slope (x v : Site) :
    dirDerivWithin univ v Short.up x = roof v
      (dirDerivWithin univ (Frame.z v) EmissionCurve.z (Frame.z x) + U * Frame.t v) :=
  (Short.cdat_up x v).eqn

abbrev creep (v : Site) : TrigonometricField tile.ySlab :=
  fst (TrigonometricField.pd v.1.1 (EmissionCurve.surface tile).Z)

lemma creep_mild (v : Site) : loom.y.Mild (creep v) :=
  (Cloth.Mild.pd (stamp_fit (EmissionCurve.stamp_Z tile)).mem _).fst

omit [Params] [FarApart] [EmissionCurve] [EmissionCurve.Props] in
lemma roof_add (v : Site) (b c : 𝓡) : roof v (b + c) = roof v c + b • Frame.ez := by
  change _ = roof v c + b • (((((0, 1), 0), 0), 0), 0)
  simp [roof, add_comm b c]

lemma chain (v) (f) :
    TrigonometricField.pd v (bring f) = bring
      (TrigonometricField.pd (rise v) f) + bring (dz f) * fst (creep v) := by
  refine TrigonometricField.ext (fun x hx => ?_)
  refine (pd_pull_apply maps _ _ hx).trans ?_
  rewrite [slope, roof_add, pd_add_dir, pd_smul_dir,
    TrigonometricField.add_apply, TrigonometricField.add_apply]
  refine congrArg₂ (· + ·) (apply _ hx).symm ?_
  rewrite [TrigonometricField.smul_apply, Algebra.smul_def, TrigonometricField.mul_apply]
  refine (mul_comm ..).trans (congrArg₂ (· * ·) (apply _ hx).symm ?_)
  exact ((fst_apply (creep v) hx).trans ((fst_apply _ hx.1).trans
    ((EmissionCurve.stamp_Z tile).pd_apply _ hx.1.1))).symm

end Up

/-!
## A spine from the cylinder

Carrier: boosted pullbacks within any track.
-/

namespace Up

variable [Scale] [Params] [FarApart] [EmissionCurve] [EmissionCurve.Props]

lemma vertical (f) :
    tile.qBand.prim (bring f) = bring (qBand.prim f) := by
  refine TrigonometricField.ext (fun ⟨x, q⟩ hx => ?_)
  rw [tile.qBand.prim_apply _ hx.1 hx.2, apply _ hx]
  refine (intervalIntegral_congr (fun s hs => apply f (x := (x, s))
    ⟨hx.1, qBand.ordConnected.uIcc_subset qBand.lo_mem hx.2 hs⟩)).trans ?_
  exact (qBand.prim_apply f (landing hx).1 (landing hx).2).symm

lemma edge_mild {g : Ypk} {f} (e : g.playY = slice qBand.hi f) :
    loom.y.Mild (slice tile.qBand.hi (bring f)) := by
  have h := (playback g).slice tile.qBand.hi
  rw [e] at h
  refine (show slice tile.qBand.hi (bring (fst (slice qBand.hi f))) =
    slice tile.qBand.hi (bring f) from ?_) ▸ h
  refine TrigonometricField.ext (fun x hx => ?_)
  have j : (x, tile.qBand.hi) ∈ tile.qSlab.dom := ⟨hx, tile.qBand.hi_mem⟩
  rw [slice_apply _ _ hx, slice_apply _ _ hx, apply _ j, apply _ j, fst_apply _ (landing j)]
  · exact slice_apply _ qBand.hi_mem (landing j).1
  all_goals exact j.2

section
omit [Params] [FarApart] [EmissionCurve] [EmissionCurve.Props]

abbrev oa : QSite := ((((0, 1), 0), 0), 0)
abbrev oy : QSite := ((0, 1), 0)
abbrev oq : QSite := (0, 1)

lemma by_parts (v : Site) (z) : roof v z =
    Frame.t v • Frame.et + z • Frame.ez + v.1.1.2 • oa + v.1.2 • oy + v.2 • oq := by
  change roof v z = Frame.t v • (((((1, 0), 0), 0), 0), 0) +
    z • (((((0, 1), 0), 0), 0), 0) + _ + _ + _
  simp [roof, oa, oy, oq]

lemma rise_fit {t f k} (h : TrackFit .wide t f k) (v : Site) :
    ∃ l, TrackFit .wide t (TrigonometricField.pd (rise v) f) l := by
  rw [rise, by_parts]
  simp only [pd_add_dir, pd_smul_dir]
  exact ⟨_, (((h.dt.smul _).add (h.dz.smul _)).add (h.da.smul _)).add (h.dy.smul _)
    |>.add (h.dq.smul _)⟩
end

abbrev carrier (b i) :=
  {u | ∃ f k, TrackFit .wide (HarmonicTransfer.track b i) f k ∧ bring f = u}

lemma spin {b i} {u} (h : u ∈ carrier b i) (v : Site) :
    Spun loom.y tile.qBand (carrier b i) (TrigonometricField.pd v u) := by
  obtain ⟨f, _, h, rfl⟩ := h
  rw [chain]
  obtain ⟨_, k⟩ := rise_fit h v
  exact .add (.of ⟨_, _, k, rfl⟩) (.mix ⟨_, _, h.dz, rfl⟩ (creep_mild v))

def spinny (b : Block) (i : Strip) : Rotor loom.y tile.qBand where
  carrier := carrier b i
  one := ⟨_, _, TrackFit.one, pull_one _⟩
  mul := by
    rintro _ _ ⟨_, _, h, rfl⟩ ⟨_, _, k, rfl⟩
    exact ⟨_, _, h.mul k, pull_mul ..⟩
  vertical := by
    rintro _ ⟨_, _, h, rfl⟩
    exact ⟨_, _, h.prim, (vertical _).symm⟩
  edge := by
    rintro _ ⟨_, _, h, rfl⟩
    obtain ⟨_, _, e⟩ := h.edge (.inr rfl)
    exact edge_mild e
  pd := spin
  cheap := by
    rintro _ ⟨_, _, _, rfl⟩
    exact cheap _

/-- Spine generated by cylinder pullbacks and macro factors. -/
def roller : Spine loom where
  one b i := (spinny b i).texture

abbrev axle (b i) := (roller.one b i).alg

lemma winds {b i} {f k} (h : TrackFit .wide (HarmonicTransfer.track b i) f k) :
    bring f ∈ axle b i :=
  (spinny b i).included ⟨_, _, h, rfl⟩

lemma winds_fst (b i) {f} (h : loom.Mild f) :
    fst (fst f) ∈ axle b i :=
  (roller.one b i).lift h.fst

lemma stow {b i} {f : lobby.FVol} {g} (h : g ∈ axle b i)
    (eqn : ∀ x : Site, x ∈ tile.qSlab.dom → Mid x.x → f b i x = g x) :
    receiveL f b i ∈ here roller b i :=
  Weave.localized h (fun x hx =>
    have m := (center.left tile.qBand.tile).sub hx
    (receiveL_apply _ _ _ m).trans (eqn x m hx.1.1.2))

end Up

end Dock
end HarmonicTransfer.Impulse

end

public section

/-!
## Reading the central scroll

On the mid patch, the primary items are cylinder fields up to the
frame change. This gives their size; on the impulse tile we also have
track membership, so can load them into the roller.

Together with the two sides, this loads the actual short scroll for
the impulse solve, giving `Record`.
-/

namespace HarmonicTransfer.Impulse.Dock
open Analysis.AsymptoticField TrigonometricField FiberEquations ThroughLayer ChamberSolution Up
open scoped FastPack FastScroll FastEnds

noncomputable section

namespace Item

def key : Item → ContinuationToEmission.LayerVar
  | .x => .u
  | .a => .v
  | .drift => .w
  | .m => .m
  | .wx => .wx
  | .wa => .wa
  | .wq => .wq
  | .k => .k

variable [Scale]

def bias : Item → 𝓒
  | .x => ↑U
  | _ => 0

lemma bias_le : ∀ j, ‖bias j‖ ≤ 1
  | .x => by rw [bias, norm_algebraMap']; tfast
  | .a | .drift | .m | .wx | .wa | .wq | .k => norm_zero.trans_le zero_le_one

variable [EmissionCurve]

def gain : Item → 𝓡 → 𝓡
  | .x | .wx => fun z => (EmissionCurve.g z)⁻¹
  | .a | .k => EmissionCurve.r
  | .m => fun z => (EmissionCurve.r z)⁻¹ * EmissionCurve.g z
  | .drift | .wa | .wq => fun _ => 1

variable [Params] [FarApart] [EmissionCurve.Props]

omit [FarApart] in
lemma gain_norm (j : Item) {z} (hz : Mid z) : ‖j.gain z‖ = 1 := by
  cases j <;> simp [gain, EmissionCurve.norm_g, hz.core.norm_r]

lemma formula {τ : Tile 𝓡} [FrameCap (τ.prod zTile)] [CellCap (τ.prod zTile)]
    {c : ContinuationToEmission.State τ} {s : stop.Tale} {b i} {x : Site}
    (hx : x ∈ lobby.qSlab.dom) (h : Short.Reads s c b i x)
    (j : Item) :
    j.take s b i x = j.gain (Short.axial x) *
      (c.field j.key b i (Short.up x) - j.bias) := by
  cases j <;> simp only [gain, bias, key, sub_zero, map_one, one_mul]
  · refine h.u.trans ?_
    rw [div_eq_mul_inv, map_inv₀]
    exact mul_comm ..
  · rw [take, product, radius_val _ _ hx, h.v]
  · exact h.w
  · rw [take, product, recip_val _ _ hx, h.m, map_mul, mul_assoc]
  · refine h.wx.trans ?_
    rw [div_eq_mul_inv, map_inv₀]
    exact mul_comm ..
  · exact h.wa
  · exact h.wq
  · rw [take, product, radius_val _ _ hx, h.k]

lemma tone (j : Item) : ∃ f, loom.Mild f ∧
    ∀ x ∈ tile.dom, f x = ↑(j.gain x.1.2) := by
  have g := EmissionCurve.stamp_g tile
  have r := EmissionCurve.stamp_R tile
  have ri := EmissionCurve.stamp_ri tile
  have s := EmissionCurve.stamp_gi tile
  cases j with
  | x | wx => exact ⟨_, (stamp_fit s).mem, fun _ => s.apply⟩
  | a | k => exact ⟨_, (stamp_fit r).mem, fun _ => r.apply⟩
  | m =>
    refine ⟨_, Cloth.Mild.mul (stamp_fit ri).mem (stamp_fit g).mem, fun x hx => ?_⟩
    rw [gain, TrigonometricField.mul_apply, ri.apply hx, g.apply hx, map_mul]
    rfl
  | _ => exact ⟨1, Cloth.Mild.const 1, fun _ _ => (map_one _).symm⟩

end Item

variable [Scale] [Params] [FarApart] [EmissionCurve] [EmissionCurve.Props]
  [Capacity] [Short] [Layout] {r : Request}

lemma wire_center [Skyline] [ShortOK] (hr : r.OK) (b i) :
    receiveL (cord r) b i ∈ here roller b i := by
  have k := hr.good stop
  have u : Rate 1 (fun _ => ‖B‖) (Short.wire r b i) :=
    rate_of_jet (fun _ _ => by tfast) (k.wire_jet b i)
      (fun _ _ s hs => show ‖s * 1‖ ≤ 1 by rw [mul_one]; exact hs.trans (by tfast))
  refine stow (winds (TrackFit.snd (k.valid.real b i) u)) (fun x hx _ => ?_)
  rw [Up.apply _ hx, snd_apply _ (landing hx)]
  exact stop.weight_apply _ _ _ (below hx)

variable [Harp] [HarpOK] [ContinuationToEmission.Prelude] [Vacuum]
  [FocusingFixedPoint.Solver] [Tune] [ContinuationToEmission.EmissionFeedback]
  [Meters] [Shade] [ElasticDrive.Demand] [ContinuationToEmission.BridgeOK]

lemma size_center [ShortMid] (hr : r.OK) (j : Item) (b i) {x : Site}
    (hx : x ∈ lobby.qSlab.dom) (hm : Mid x.x) :
    ‖j.take (old r) b i x‖ ≤ opening := by
  have h := ShortMid.reads hr stop b i x hx hm
  have n := ((ContinuationToEmission.BridgeOK.solves _ hr.call).along stop).layer.size j.key b i
  rw [j.formula hx h, norm_mul, norm_algebraMap', j.gain_norm hm, one_mul]
  rw [sub_eq_add_neg]
  exact (IsUltrametricDist.norm_add_le_max ..).trans (max_le
    ((norm_apply_le ..).trans (n.trans (by tfast)))
    (by rw [norm_neg]; exact j.bias_le.trans (by tfast)))

variable [ShortMid]

lemma load_center (hr : r.OK) (j : Item) (b i) :
    receiveL (j.take (old r)) b i ∈ here roller b i := by
  obtain ⟨_, m, p⟩ := j.tone
  have w := winds ((ContinuationToEmission.BridgeOK.solves _ hr.call).last.safe.layer j.key b i)
  have d : const j.bias ∈ axle b i := (axle b i).algebraMap_mem _
  refine stow ((axle b i).mul_mem (winds_fst b i m) ((axle b i).sub_mem w d))
    (fun x hx hm => ?_)
  rw [TrigonometricField.mul_apply, TrigonometricField.sub_apply,
    fst_apply _ hx, fst_apply _ hx.1, p _ hx.1.1,
    Up.apply _ hx, const_apply]
  exact j.formula (below hx) (ShortMid.emission hr b i x (below hx) hm (emits hx))

theorem central [Skyline] [ShortOK] : CentralStock roller :=
  ⟨size_center, load_center, wire_center⟩

end
end HarmonicTransfer.Impulse.Dock

/-!
## Corrected short history
-/

namespace HarmonicTransfer.Impulse

open Analysis.AsymptoticField ThroughLayer

theorem step [FiberEquations.PagesTheory] :
    WStep (FarApart LayoutBounds ContinuationToEmission.BridgeOK HarpOK ShortOK ShortMid Before
      EmissionCurve.Props Incident.KickLaw)
    (Record : RecordOK) := by
  filter_upwards with p
  intros
  exact Dock.central.loaded.stock.record

end HarmonicTransfer.Impulse

end

end OAI.MathematicalPhysics.NavierStokes
