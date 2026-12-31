module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Boundary
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Itin.PhaseAtlasesOnEachLane
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.FiberEquations.Index
import OAI.Analysis.AsymptoticField.JetScale
import OAI.Analysis.AsymptoticField.DirectionalJets
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TFast


open OAI.Analysis.AsymptoticField.AnalyticDisc OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace HarmonicTransfer.ThroughLayer

open Analysis.AsymptoticField Set FiberEquations
open scoped FastPack
variable [Scale]

/-!
## On the reference layer during the short evolutions

Conventions for the physical (rather than packet) histories, in laboratory
coordinates on the toroidal film. Input specifications for solving on the ends
of the short evolutions of Paper II A16.

* `SeedPair`: handoff data on a short overlap with the incoming flight.
* `Valley`: the region of overlap with the cylinder construction.
-/

/-- Base point and cell parameters (with block and strip indices suppressed). -/
abbrev Lane := (Face × 𝓡) × 𝓡

/-- String tension coefficient profile. -/
abbrev Cord := Block → Strip → TrigonometricField qBand.tile

structure Cord.Valid (a : Cord) : Prop where
  real (b i) : star (a b i) = a b i
  small (b i) : ‖a b i‖ ≤ scalePowerNorm (-1)

namespace Segment
variable (s : Segment)

abbrev Ground := TrigonometricField s.flimsy
/-- Scalars on the lane, indexed also by block and strip. -/
abbrev Bulk := s.flimsy.FVol
/-- Layer histories, including graph heights on the two rims. -/
abbrev Tale := Story s.Ground s.Bulk
end Segment

namespace FastEnds
variable (s : Segment)

@[reducible] scoped instance (priority := high) : NormedCommRing s.Ground := inferInstance
@[reducible] scoped instance (priority := high) :
    @NormedAlgebra 𝓒 s.Ground _ (@SeminormedCommRing.toSeminormedRing _
      NormedCommRing.toSeminormedCommRing) := inferInstance

@[reducible] scoped instance (priority := high) : NormedCommRing s.Bulk := inferInstance
@[reducible] scoped instance (priority := high) :
    @NormedAlgebra 𝓒 s.Bulk _ (@SeminormedCommRing.toSeminormedRing _
      NormedCommRing.toSeminormedCommRing) := FiberEquations.cacheFVol

fast_instances s.Tale [NormedAddCommGroup]
@[reducible] scoped instance (priority := high) :
    @NormedSpace 𝓡 s.Tale _ NormedAddCommGroup.toSeminormedAddCommGroup := inferInstance

end FastEnds

open scoped FastEnds

namespace Segment
variable (s : Segment)

abbrev page : Page Face s.Ground s.Bulk 𝓒 := FiberEquations.fld s.flimsy Face.et Face.ex Face.ea

def weigh : TrigonometricField qBand.tile →L[𝓒] TrigonometricField s.flimsy.qSlab :=
  TrigonometricField.snd.comp (TrigonometricField.restrict
    (a := s.flimsy.qBand.tile) (a' := qBand.tile) (Subset.refl _)
    (fun _ h => le_trans h (CellCap.radius_le (a := s.flimsy))))

def weight (a : Cord) : s.Bulk := fun b i => s.weigh (a b i)

/-- Guide for the meridional velocity (design velocity minus the large drift). -/
def cruise [Layout] : s.Bulk := s.weight fun b i =>
  TrigonometricField.build qBand.tile (fun q => (design b i q - U : 𝓡))

set_option backward.isDefEq.respectTransparency false in
theorem weight_apply (a : Cord) (b i) {x} (hx : x ∈ s.flimsy.qSlab.dom) :
    s.weight a b i x = a b i x.2 := by
  rw [weight, weigh, ContinuousLinearMap.comp_apply, TrigonometricField.snd_apply _ hx,
    TrigonometricField.restrict_apply _ _ _ hx.2]

theorem cruise_apply [Layout] [LayoutBounds] (b i) {x} (hx : x ∈ s.flimsy.qSlab.dom) :
    s.cruise b i x = ((Itin.lab b i).v x.2 : 𝓡) := by
  rw [cruise, weight_apply _ _ _ _ hx]
  refine TrigonometricField.build_apply ⟨(Itin.lab b i).reg.ofReal, max 1 ‖P‖, fun q h => ?_⟩ hx.2
  have jet := ((Itin.lab b i).jet _ h).mono
    (max_le_max le_rfl ((Itin.lab b i).speed _ h))
  exact jet.ofReal.mono_set fun _ h => le_trans h qBand.radius_lt.le

section
variable {s}

theorem bulk_bound {M : ℝ} (hM : 0 ≤ M) {f : s.Bulk} :
    ‖f‖ ≤ M ↔ ∀ b i x, x ∈ s.flimsy.qSlab.dom → ‖f b i x‖ ≤ M := by
  simp only [pi_norm_le_iff_of_nonneg hM]
  exact ⟨fun h b i _ _ => (TrigonometricField.norm_apply_le ..).trans (h b i),
    fun h b i => TrigonometricField.norm_le (h b i)⟩

theorem cruise_norm [Layout] [LayoutBounds] : ‖s.cruise‖ ≤ ‖P‖ :=
  (bulk_bound (norm_nonneg _)).mpr fun b i x hx => by
    rw [cruise_apply _ _ _ hx, norm_algebraMap, norm_one, mul_one]
    exact (Itin.lab b i).speed _ hx.2

end

/-! ### Laws on patches -/

abbrev Seq (region : Set Face) (u v : s.Tale) := s.page.StoryEq region u v
abbrev Aeq (region : Set Face) (a b : s.Atmosphere) := ∀ i, s.column.AirEq region (a i) (b i)

abbrev Plays [EmissionCurve] (region : Set Face) (a : Cord) :=
  s.page.Laws region s.weakSurface (s.weight a)

abbrev Touch [EmissionCurve] (region : Set Face) (u : s.Tale) (a : s.Atmosphere) (i : Side) :=
  s.weakColumn.Traces s.page region s.weakSurface (u.rim i) (s.weakenAir (a i))

abbrev Clear [EmissionCurve] (region : Set Face) (a : s.Atmosphere) :=
  ∀ i, s.column.Vacuum region s.surface (a i)

/-- Graphs stay in the collar. -/
structure Low (u : s.Tale) : Prop where
  bulk : ‖u.film.h‖ < Column.reach
  rim (i : Side) : ‖(u.rim i).h‖ < Column.reach

structure Dry (region : Set Face) (u : s.Tale) : Prop where
  w : s.page.Layer region u.film.w 0
  wq : s.page.Layer region u.thread.wq 0

/-- Keep and overlap patches on a segment. -/
def keep := {x ∈ s.skin.dom | Keep x.1.1}
def overlap := {x ∈ s.skin.dom | Overlap x.1.1}

abbrev laneDirs (D : Set Face) := (D ×ˢ yBand.tile.cap) ×ˢ s.flimsy.qBand.tile.cap

section
variable (region : Set Face) (D : Face → Set Face)

def OnBase (f : s.Ground) (M : Face → ℝ) :=
  ∀ x ∈ region, JetBound (D x) f x (M x)

def OnLane (f : s.Bulk) (M : Face → ℝ) :=
  ∀ x ∈ region, ∀ b i, ∀ y ∈ yBand.dom, ∀ q ∈ qBand.dom,
    JetBound (s.laneDirs (D x)) (f b i) ((x, y), q) (M x)

end

end Segment

/-! ### Incoming data -/

/-- Slow rates on the handoff interval. -/
def seamDirs (_ : Face) : Set Face :=
  {v | ‖v.1.1‖ ≤ ‖Dawn‖ / ‖B‖ ∧ ‖v.1.2‖ ≤ ‖Dawn‖ / ‖B‖ ∧ ‖v.2‖ ≤ ‖K‖⁻¹}

abbrev SeedPair := Segment.pre.Tale × Segment.pre.Atmosphere
abbrev History := ∀ s : Segment, s.Tale

namespace FastEnds

fast_instances Cord [NormedAddCommGroup]
@[reducible] scoped instance (priority := high) :
    @NormedSpace 𝓡 Cord _ NormedAddCommGroup.toSeminormedAddCommGroup := inferInstance

fast_instances SeedPair [NormedAddCommGroup]
@[reducible] scoped instance (priority := high) :
    @NormedSpace 𝓡 SeedPair _ NormedAddCommGroup.toSeminormedAddCommGroup := inferInstance

fast_instances History [NormedAddCommGroup]
@[reducible] scoped instance (priority := high) :
    @NormedSpace 𝓡 History _ NormedAddCommGroup.toSeminormedAddCommGroup := inferInstance

end FastEnds

section
variable [EmissionCurve]

abbrev Lane.ea : Lane := ((Face.ea, 0), 0)
abbrev rad (x : Face) := ‖EmissionCurve.r x.1.2‖

/-- Single-segment version of chord. -/
structure Tone {V : Type} {V₀ : ℕ → Type} [Model V V₀]
    [NormedAddCommGroup V] [NormedSpace 𝓡 V]
    [Frame V] {b : Tile V} (e : V) (f : TrigonometricField b) : Prop where
  real : star f = f
  periodic : f.ZPeriodic EmissionCurve.per
  trig : f.Trig e

namespace Segment

variable (s : Segment)

abbrev Toned (u : s.Tale) :=
  Storywise (Tone Face.ea) (fun f => ∀ b i, Tone Lane.ea (f b i)) u

abbrev Tuned (a : s.Atmosphere) := ∀ i, Airwise (Tone (Face.ea, 0)) (a i)

/-- Input estimates for starting the ends. -/
structure StartSmall [Layout] (region : Set Face) (D : Face → Set Face)
    (tale : s.Tale) : Prop where
  u : s.OnLane region D (tale.film.u - s.cruise) (fun _ => cost (-1.6))
  v : s.OnLane region D tale.film.v (fun x => cost (-1.6) / rad x)
  m : s.OnLane region D tale.film.m (fun _ => scalePowerNorm (-100))
  wx : s.OnLane region D tale.thread.wx (fun _ => cost (-0.5))
  wa : s.OnLane region D (tale.thread.wa - 1) (fun _ => cost (-0.5))
  k : s.OnLane region D (s.page.lift s.weakSurface.R * tale.thread.k - 1)
    (fun _ => cost (-0.5))
  rim (i : Side) : s.OnBase region D (tale.rim i).h (fun _ => cost (-0.7))

abbrev AirSmall (region : Set Face) (D : Face → Set Face) (a : s.Atmosphere) (M : ℝ) :=
  ∀ i, Airwise (fun f => s.OnSky region D f M) (a i)

end Segment

abbrev LaneChord (f : ∀ s : Segment, s.Bulk) :=
  ∀ b i, Chord Lane.ea (fun s => f s b i)

abbrev Sung (u : History) := StoryFamily (Chord Face.ea) LaneChord u

variable [Layout]

namespace SeedPair

open Segment

abbrev story (p : SeedPair) := p.1
abbrev air (p : SeedPair) := p.2

/-- Handoff data, with compatibility needed through `Keep`. -/
structure Good (p : SeedPair) (a : Cord) : Prop where
  valid : a.Valid
  tone : pre.Toned p.story
  tune : pre.Tuned p.air
  low : pre.Low p.story
  dry : pre.Dry pre.keep p.story
  laws : pre.Plays pre.keep a p.story
  vacuum : pre.Clear pre.keep p.air
  touch (i) : pre.Touch pre.keep p.story p.air i
  near : pre.StartSmall (pre.keep ∩ pre.zone Far) seamDirs p.story
  small : pre.AirSmall pre.keep seamDirs p.air (cost (-1.86))

end SeedPair

end

/-!
## Freezing

Extend initial data from the Keep interval by a time reparametrization
that becomes stationary. This gives us patches of layer solution on
the overlap, and a bona fide global reference vacuum; the latter
includes the factor of clock speed to preserve the kinematic condition
on the frozen rims.
-/

section
open Segment
variable {s : Segment}

def freezeFace (x : Face) : Face := ((freeze x.1.1, x.1.2), x.2)

theorem freezeFace_keep {x} (hx : x ∈ s.skin.dom) : freezeFace x ∈ pre.keep :=
  ⟨pre.skin_mem.mpr (Segment.mem_pre (s.freeze_mem hx.1.1) (early_freeze _)),
    freeze_keep _⟩

theorem freezeFace_overlap {x} (hx : x ∈ s.overlap) : freezeFace x = x := by
  unfold freezeFace
  rw [Overlap.adjacent hx.2 |>.freeze_eq]

theorem overlap_keep : s.overlap ⊆ pre.keep :=
  fun _ hx => freezeFace_overlap hx ▸ freezeFace_keep hx.1

namespace Hold
variable {x : Face}

private theorem fiber {X Y : Type} {X₀ Y₀ : ℕ → Type}
    [Model X X₀] [NormedAddCommGroup X] [NormedSpace 𝓡 X]
    [Model Y Y₀] [NormedAddCommGroup Y] [NormedSpace 𝓡 Y]
    {P : Set X} {Q : Set Y} {f : X → X} {a : X} {b : Y}
    (h : PositiveOrderJetBound P f a P) (z : 0 ∈ Q) :
    PositiveOrderJetBound (P ×ˢ Q) (fun x => (f x.1, x.2)) (a, b) (P ×ˢ Q) :=
  (h.comp_fst (fun _ h => h.1)).prod (positiveOrderJetBound_snd z fun _ h => h.2)

structure Dial (x : Face) (D : Set Face) : Prop where
  base : PositiveOrderJetBound D freezeFace x D
  speed : JetBound D (fun k => (freezeSpeed k.1.1 : 𝓒)) x 1

private abbrev width (r : ℝ) := {v : 𝓡 | ‖v‖ ≤ r}

private theorem dial (hx : x ∈ s.skin.dom) {D r d}
    (e : D = (width r ×ˢ width r) ×ˢ width d) (h : 0 < r ∧ r ≤ ‖Dawn‖ ∧ 0 ≤ d) :
    Dial x D := by
  have ht := norm_le hx.1.1
  subst D
  constructor
  · have j := (jet_freeze ht).map.narrow h.1 h.2.1 (div_mul_cancel₀ _ norm_dawn_pos.ne').le
    exact fiber (Q := width d)
      (fiber (Q := width r) j (norm_zero.trans_le h.1.le)) (norm_zero.trans_le h.2.2)
  · exact ((jet_freezeSpeed ht).ofReal.comp_fst
      (fun _ k => le_trans k.1 h.2.1)).comp_fst (fun _ k => k.1)

theorem seam_scale (hx : x ∈ s.skin.dom) : Dial x (seamDirs x) :=
  dial hx (by ext; exact and_assoc.symm) (by refine ⟨?_, ?_, ?_⟩ <;> tfast)

private theorem fine_scale (hx : x ∈ s.skin.dom) : Dial x s.flimsy.cap :=
  dial hx (by ext; exact s.flimsy_cap.trans and_assoc.symm) (by refine ⟨?_, ?_, ?_⟩ <;> tfast)

private theorem skin_scale (hx : x ∈ s.skin.dom) : Dial x s.skin.cap :=
  dial hx rfl (by refine ⟨?_, ?_, ?_⟩ <;> tfast)

def freezeLane (l : Lane) : Lane := ((freezeFace l.1.1, l.1.2), l.2)
def freezeSky (k : Face × 𝓡) := (freezeFace k.1, k.2)

theorem Dial.sky {D u} (h : Dial x D) :
    PositiveOrderJetBound (D ×ˢ Column.heightTile.cap) freezeSky (x, u)
      (D ×ˢ Column.heightTile.cap) :=
  fiber h.base Column.heightTile.zero_mem_cap

theorem Dial.lane {D y q} (h : Dial x D) :
    PositiveOrderJetBound (s.laneDirs D) freezeLane ((x, y), q) (s.laneDirs D) :=
  fiber (fiber h.base yBand.tile.zero_mem_cap) s.flimsy.qBand.tile.zero_mem_cap

private theorem reg_face {X : Type} {X₀ : ℕ → Type} [Model X X₀] [NormedAddCommGroup X]
    [NormedSpace 𝓡 X] {π : X → Face} {U : Set X} (j : RegularOn π U) :
    RegularOn (fun y => freezeFace (π y)) U :=
  ((regular_freeze.comp j.fst.fst (mapsTo_univ ..)).prod j.fst.snd).prod j.snd

section
variable (s)

theorem ice_maps : s.flimsy.Maps pre.flimsy freezeFace :=
  .of_cjetMap (fun _ hx => (freezeFace_keep hx).1) (reg_face RegularOn.id)
    (fun _ hx => (fine_scale hx).base)

theorem lane_maps : s.flimsy.qSlab.Maps pre.flimsy.qSlab freezeLane :=
  .of_cjetMap (fun _ hx => ⟨⟨(freezeFace_keep hx.1.1).1, hx.1.2⟩, hx.2⟩)
    (((reg_face RegularOn.id.fst.fst).prod RegularOn.id.fst.snd).prod RegularOn.id.snd)
    (fun _ hx => (fine_scale hx.1.1).lane)

theorem sky_maps : s.skin.sky.Maps pre.skin.sky freezeSky :=
  .of_cjetMap (fun _ hx => ⟨(freezeFace_keep hx.1).1, hx.2⟩)
    ((reg_face RegularOn.id.fst).prod RegularOn.id.snd)
    (fun _ hx => (skin_scale hx.1).sky)

def pace := TrigonometricField.build s.skin.sky fun k => freezeSpeed k.1.1.1

theorem pace_apply {k} (hk : k ∈ s.skin.sky.dom) : pace s k = freezeSpeed k.1.1.1 :=
  TrigonometricField.build_apply (a := s.skin.sky)
    ⟨(regular_freezeSpeed.comp RegularOn.id.fst.fst.fst (mapsTo_univ ..)).ofReal,
     1, fun _ hx => (skin_scale hx.1).speed.comp_fst (fun _ k => k.1)⟩ hk

abbrev base := TrigonometricField.pull (ice_maps s)

open ContinuousLinearMap in
def bulk : pre.Bulk →L[𝓒] s.Bulk :=
  ContinuousLinearMap.pi fun b =>
    (ContinuousLinearMap.pi fun i => (TrigonometricField.pull (lane_maps s)).comp
      (proj i)).comp (proj b)

def cloud := (ContinuousLinearMap.mul 𝓒 _ (pace s)).comp (TrigonometricField.pull (sky_maps s))

end

theorem base_apply (s : Segment) (f) {x} (hx : x ∈ s.skin.dom) :
    Hold.base s f x = f (freezeFace x) := TrigonometricField.pull_apply (ice_maps s) f hx

theorem bulk_apply (s : Segment) (f) (b i) {l} (hx : l ∈ s.flimsy.qSlab.dom) :
    Hold.bulk s f b i l = f b i (freezeLane l) :=
      TrigonometricField.pull_apply (lane_maps s) (f b i) hx

theorem cloud_apply (s : Segment) (f) {x h} (hx : (x, h) ∈ s.skin.sky.dom) :
    Hold.cloud s f (x, h) = freezeSpeed x.1.1 * (f (freezeFace x, h)) := by
  change pace s (x, h) * TrigonometricField.pull _ f (x, h) = _
  rw [pace_apply s hx, TrigonometricField.pull_apply _ _ hx]
  rfl

end Hold

/-- Frozen layer fields; a solution on overlap only. -/
def SeedPair.old (p : SeedPair) : History :=
  fun s => p.story.via (Hold.base s) (Hold.bulk s)

/-- Corresponding reference vacuum; carries a factor of clock speed. -/
def SeedPair.oldAir (p : SeedPair) : Atmosphere :=
  fun s i => (p.air i).via (Hold.cloud s)

/-- Estimates on the reference vacuum for its use outside this folder. -/
class Hold.Law [EmissionCurve] [Layout] : Prop where
  rig : RigOn SeedPair.oldAir univ
  chord {a p} : SeedPair.Good p a → ∀ i, PairedChord fun s => p.oldAir s i
  clear {a p} : SeedPair.Good p a → ∀ s : Segment, s.Clear s.skin.dom (p.oldAir s)
  far {a p} : SeedPair.Good p a →
    ∀ s : Segment, s.AirSmall s.skin.dom s.farDirs (p.oldAir s) (cost (-1.86))

/-! ### Compatibility of played fields at overlap -/

theorem weaken_apply (f) {x} (hx : x ∈ s.skin.dom) : s.weaken f x = f x :=
  TrigonometricField.restrict_apply _ _ _ hx

theorem weakenSky_apply (f) {x} (hx : x ∈ s.skin.sky.dom) : s.weakenSky f x = f x :=
  TrigonometricField.restrict_apply _ _ _ hx

private theorem weaken_same {z} (hz : z ⊆ s.skin.dom) (f) : SameSky z f (s.weakenSky f) :=
  fun x hx u hu => (weakenSky_apply (x := (x, u)) f ⟨hz hx, hu⟩).symm

theorem weaken_same_air {z} (hz : z ⊆ s.skin.dom) (a) : SameAir z a (s.weakenAir a) :=
  ⟨weaken_same hz _, weaken_same hz _, weaken_same hz _, weaken_same hz _⟩

theorem weaken_airEq {a b} {z} (hz : z ⊆ s.skin.dom) (h : s.column.AirEq z a b) :
    s.weakColumn.AirEq z (s.weakenAir a) (s.weakenAir b) :=
  have e {f g} (p : SameSky z f g) : SameSky z (s.weakenSky f) (s.weakenSky g) :=
    fun _ hx _ hu => (weaken_same hz f _ hx _ hu).symm.trans
      ((p _ hx _ hu).trans (weaken_same hz g _ hx _ hu))
  ⟨e h.φ, e h.r, e h.z, e h.ang⟩

/-- Read air at a collar point. -/
abbrev listen {a : Tile Face} (x : Face × 𝓡) (p : Air (TrigonometricField a.sky)) : Air 𝓒 :=
  p.via fun f => f x

theorem listen_add {a : Tile Face} (x : Face × 𝓡) (p q : Air (TrigonometricField a.sky)) :
    listen x (p + q) = listen x p + listen x q :=
  Prod.ext (TrigonometricField.add_apply ..) (Prod.ext (TrigonometricField.add_apply ..)
    (Prod.ext (TrigonometricField.add_apply ..) (TrigonometricField.add_apply ..)))

theorem listen_same {a b : Tile Face} {r}
    {p : Air (TrigonometricField a.sky)} {q : Air (TrigonometricField b.sky)}
    (e : SameAir r p q) {x h} (hx : x ∈ r) (hh : ‖h‖ < Column.reach) :
    listen (x, h) p = listen (x, h) q :=
  Prod.ext (e.φ _ hx _ hh) (Prod.ext (e.r _ hx _ hh)
    (Prod.ext (e.z _ hx _ hh) (e.ang _ hx _ hh)))

theorem listen_weaken {x} (hx : x ∈ s.skin.sky.dom) (p : s.Sky) :
    listen x (s.weakenAir p) = listen x p :=
  (listen_same (weaken_same_air (Subset.refl _) p) hx.1 hx.2).symm

theorem listen_oldAir {x h} (hx : (x, h) ∈ s.skin.sky.dom) (p : SeedPair) (i) :
    listen (x, h) (p.oldAir s i) =
      freezeSpeed x.1.1 • listen (freezeFace x, h) (p.air i) := by
  have e (f : TrigonometricField pre.skin.sky) :
      Hold.cloud s f (x, h) = freezeSpeed x.1.1 • f (freezeFace x, h) := by
    rw [Hold.cloud_apply _ _ hx, Algebra.smul_def]
  exact Prod.ext (e _) (Prod.ext (e _) (Prod.ext (e _) (e _)))

theorem same_old (p : SeedPair) (s : Segment) :
    SameStory s.overlap (p.old s) p.story := by
  apply SameStory.of_all
  · intro j x hx b i y hy q hq
    have hm : ((x, y), q) ∈ s.flimsy.qSlab.dom := ⟨⟨hx.1, hy⟩, hq⟩
    rw [SeedPair.old, Story.cell_via, Hold.bulk_apply _ _ _ _ hm,
      Hold.freezeLane, freezeFace_overlap hx]
  · intro j x hx
    rw [SeedPair.old, Story.base_via, Hold.base_apply _ _ hx.1, freezeFace_overlap hx]

end

/-! ## Second solution on the valley -/

abbrev tide (x : Face) := max ‖x.1.1‖ ‖emissionTimescale‖

abbrev coarseFee (x : Face) := min ‖physK‖ (cost 0.002 / tide x)

/-- Coarser rates, for comparison with a solution from the cylinder. -/
def coarseDirs (x : Face) : Set Face :=
  {v | ‖v.1.1‖ ≤ (coarseFee x)⁻¹ ∧ ‖v.1.2‖ ≤ (coarseFee x)⁻¹ ∧ ‖v.2‖ ≤ ‖physK‖⁻¹}

namespace Segment
variable (s : Segment)

abbrev RealStory (story : s.Tale) :=
  Storywise (fun f => star f = f) (fun f => ∀ b i, star (f b i) = f b i) story

abbrev RealAir (c : s.Atmosphere) := ∀ i, Airwise (fun f => star f = f) (c i)

variable [EmissionCurve] [Layout]

structure ValleyRates (story : s.Tale) : Prop where
  u : s.OnLane (s.zone Valley) coarseDirs (story.film.u - s.cruise)
    (fun x => cost 0.003 / tide x)
  v : s.OnLane (s.zone Valley) coarseDirs story.film.v (fun x => cost 0.003 / tide x)
  m : s.OnLane (s.zone Valley) coarseDirs story.film.m (fun _ => cost 10)
  wx : s.OnLane (s.zone Valley) coarseDirs story.thread.wx (fun _ => cost 0.01)
  wa : s.OnLane (s.zone Valley) coarseDirs story.thread.wa (fun _ => cost 0.01)
  k : s.OnLane (s.zone Valley) coarseDirs story.thread.k (fun _ => cost 10)
  inner : s.OnBase (s.zone Valley) coarseDirs story.inner.h (fun _ => cost 10)

/-- A second solution on the valley (a slightly wider region than the belt). -/
structure Across (a : Cord) (p : SeedPair) (story : s.Tale) (c : s.Atmosphere) : Prop where
  real : s.RealStory story
  realAir : s.RealAir c
  low : s.Low story
  dry : s.Dry (s.zone Valley) story
  laws : s.Plays (s.zone Valley) a story
  touch (i) : s.Touch (s.zone Valley) story c i
  vacuum : s.Clear (s.zone Core) c
  seedStory : s.Seq (s.zone Valley ∩ s.overlap) story (p.old s)
  seedAir : s.Aeq (s.zone Valley ∩ s.overlap) c (p.oldAir s)
  rate : s.ValleyRates story
  positive : ∀ x ∈ s.zone Valley, ∀ b i, ∀ y ∈ yBand.dom, ∀ q ∈ qBand.dom,
    0 < cre (story.thread.k b i ((x, y), q))
  small (i) : Airwise (fun f => ∀ x ∈ s.zone Valley, ∀ h ∈ Column.heightTile.dom,
    ‖f (x, h)‖ ≤ cost 10) (c i)

/-- The cylinder solution's jumps are small on the valley. -/
structure ValleyBounds (c : s.Atmosphere) : Prop where
  atm : Airwise (fun f => ∀ x ∈ s.zone Valley, ∀ h ∈ Column.heightTile.dom,
    ‖f (x, h)‖ ≤ cost (-1.82)) (c .outer - c .inner)
  jumpP : ∀ x ∈ s.zone Valley, ‖s.jumpP c x‖ ≤ cost (-1.82)
  jumpF : ∀ x ∈ s.zone Valley, ‖s.jumpF c x‖ ≤ cost (-1.82)

/-! ## Output specifications -/

/-- Global estimates for a story produced by the end solver. -/
structure EndBounds (story : s.Tale) : Prop where
  w : story.film.w = 0
  wq : story.thread.wq = 0
  u : s.OnLane s.skin.dom s.farDirs (story.film.u - s.cruise)
    (fun x => cost (-0.4) / tide x)
  v : s.OnLane s.skin.dom s.farDirs story.film.v (fun x => cost (-0.4) / tide x / rad x)
  h : s.OnLane s.skin.dom s.farDirs story.film.h (fun _ => cost (-0.5))
  height (i : Side) : s.OnBase s.skin.dom s.farDirs (story.rim i).h (fun _ => cost (-0.5))
  m : s.OnLane s.skin.dom s.farDirs story.film.m (fun _ => scalePowerNorm (-2))
  wx : s.OnLane s.skin.dom s.farDirs story.thread.wx (fun _ => cost (-0.2))
  wa : s.OnLane s.skin.dom s.farDirs (story.thread.wa - 1) (fun _ => cost (-0.2))
  k : s.OnLane s.skin.dom s.farDirs (s.page.lift s.weakSurface.R * story.thread.k - 1)
    (fun _ => cost (-0.1))
  positive : ∀ x ∈ s.skin.dom, ∀ b i, ∀ y ∈ yBand.dom, ∀ q ∈ qBand.dom,
    0 < cre (story.thread.k b i ((x, y), q))
  pressure : ‖story.film.p‖ ≤ scalePowerNorm 3
  rimPressure (i : Side) : ‖(story.rim i).p‖ ≤ scalePowerNorm 3

/-- Identification with a solution on the cylinder. -/
structure Crossed (story : s.Tale) (c : s.Atmosphere)
    (sol : s.Tale) (all : s.Atmosphere) : Prop where
  belt : s.Seq (s.zone Belt) story sol
  mid : s.Aeq (s.zone Mid) c all
  ends (i) : s.Touch (s.zone Ends) sol all i

end Segment

abbrev EndCue := Cord × SeedPair × Atmosphere

namespace FastEnds

fast_instances EndCue [NormedAddCommGroup]
@[reducible] scoped instance (priority := high) :
    @NormedSpace 𝓡 EndCue _ NormedAddCommGroup.toSeminormedAddCommGroup := inferInstance

end FastEnds

variable [EmissionCurve] [Layout]

namespace EndCue
variable (c : EndCue)

abbrev cord := c.1
abbrev seed := c.2.1
abbrev air := c.2.2

structure Valid : Prop where
  seed : c.seed.Good c.cord
  air : AtmosphereOK c.air
  norm (s : Segment) (i) : ‖c.air s i‖ ≤ scalePowerNorm 1
  init (s : Segment) : s.Aeq s.overlap (c.air s) (c.seed.oldAir s)

/-- Guarantees for a single solve of the ends.

Even with a trial vacuum, we have full laws on the ends and traces
with that vacuum on the inner rim. Outer-rim matching and consistency
with the cylinder are in `Crossed`; they use coupling and hence
are intended to apply at a fixed point. -/
structure Reply (sol : History) (echo : EchoEnd) : Prop where
  sung : Sung sol
  bounds (s : Segment) : s.EndBounds (sol s)
  init (s : Segment) : s.Seq (s.zone Ends ∩ s.overlap) (sol s) (c.seed.old s)
  plays (s : Segment) : s.Plays (s.zone Ends) c.cord (sol s)
  touch (s : Segment) : s.Touch (s.zone Ends) (sol s) (c.air s) .inner
  fits : echo.Fits (cost (-1.82))
  cross {s : Segment} {story cyl} : s.Across c.cord c.seed story cyl →
    s.Coupled echo (c.seed.oldAir s) cyl (c.air s) →
    s.Crossed story cyl (sol s) (c.air s)

end EndCue

/-- The end solver. -/
class EndPlay where
  sol : EndCue → History
  echo : EndCue → EchoEnd

class EndPlay.Law [EndPlay] : Prop where
  rig_sol : RigOn EndPlay.sol {c | c.Valid}
  rig_echo : RigOn EndPlay.echo {c | c.Valid}
  reply {c : EndCue} : c.Valid → c.Reply (EndPlay.sol c) (EndPlay.echo c)
  valley {a p} : SeedPair.Good p a → ∀ {s : Segment} {story cyl},
    s.Across a p story cyl → s.ValleyBounds cyl

/-- Cauchy uniqueness in the neck, here specialized to the unit cylinder ring.
No region enlargement; just require stability at fixed time. -/
class CollarLaw : Prop where
  ring {s : Segment} (z : Set Face) (hz : z ⊆ s.zone Core)
      (stable : ∀ x ∈ z, ∀ u v : 𝓡, ‖u‖ ≤ ‖K‖⁻¹ → ‖v‖ ≤ ‖K‖⁻¹ →
        x + ((0, u), v) ∈ z)
      {a b : s.Sky}
      (ha : s.column.Vacuum z s.surface a)
      (hb : s.column.Vacuum z s.surface b)
      (data : ∀ x ∈ z, a.φ (x, 1 - EmissionCurve.r x.1.2) = b.φ (x, 1 - EmissionCurve.r x.1.2) ∧
                          a.v.r (x, 1 - EmissionCurve.r x.1.2) =
                            b.v.r (x, 1 - EmissionCurve.r x.1.2)) :
    s.column.AirEq z a b

class EndBoxLaw : Prop where
  box : IsBox endBox
  scale {M M'} {e : EchoEnd} : e.Fits M → ∀ a : 𝓡, ‖a‖ * M ≤ M' → (a • e).Fits M'

end HarmonicTransfer.ThroughLayer

end

end OAI.MathematicalPhysics.NavierStokes
