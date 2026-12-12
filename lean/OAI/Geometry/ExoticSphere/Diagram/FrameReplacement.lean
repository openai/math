import OAI.Geometry.ExoticSphere.Diagram.BentTube
import OAI.Geometry.ExoticSphere.Diagram.TubePlacement
import OAI.Geometry.Skein.FramedCurve.Reframing

/-!
Adapted patches along a framed tube give the two changes of framing needed to reverse a strand.
-/

namespace OAI.Geometry.ExoticSphere

set_option genInjectivity false

noncomputable section

set_option backward.isDefEq.respectTransparency false
namespace Diagram.LocalCrossings
open Manifold.Gluing Manifold.TangentOrientation Manifold.Cutting
open Set Function Filter
open Skein.FramedFamily Skein.FramedCurve
open scoped _root_.Manifold ContDiff _root_.Topology

open Skein.TangleCategory Disk.Barrel
open Skein

open StrandType

variable {M : OpenManifold 3} {o : Orientation.Field M} {a : Ribbon M}

structure AdaptedPatch (a : Ribbon M) (K : Set M.X) (w : Frame M) : Prop where
  tidy : CompactFraming M w
  support : TangleCategory.support w = K
  good : ∀ x ∈ K, 0 < w x (a.v x) 0

lemma AdaptedPatch.add {K L : Set M.X} {w v} (m : AdaptedPatch a K w) (n : AdaptedPatch a L v)
    (d : Disjoint K L) : AdaptedPatch a (K ∪ L) (w+v) := by
  have k : Disjoint (Skein.TangleCategory.support w) (Skein.TangleCategory.support v) := by
    rwa [m.support, n.support]
  refine ⟨m.tidy.add n.tidy k, by rw [supp_join k, m.support, n.support], ?_⟩
  rintro x (i|i)
  · have z : x ∉ TangleCategory.support v := by rw [n.support]; exact Set.disjoint_left.mp d i
    rw [Pi.add_apply, zero_of_off z, add_zero]; exact m.good x i
  have z : x ∉ TangleCategory.support w := by rw [m.support]; exact Set.disjoint_right.mp d i
  rw [Pi.add_apply, zero_of_off z, zero_add]; exact n.good x i

variable {c : Chart o} [T2Space M.X]

lemma AttachesCoil.adaptedPatch {b : Bool} {t : CoilEmbedding o} (h : AttachesCoil c a b t)
    (sign : Bool) :
    AdaptedPatch a (entryComponent c a b) (t.orientedFrame (coilPlane 0) sign) := by
  rw [show coilPlane 0 = 0 from zip2_zero]
  have n : ‖(0 : Skein.Euclidean 2)‖ < 1 := by simp
  have ca := t.coilAt n sign
  refine ⟨t.tidy_orientedFrame zero_lt_one n _, ca.support.trans h.center, ?_⟩
  intro x m
  obtain ⟨z, rfl⟩ := h.center.symm ▸ m
  obtain ⟨r, p, v⟩ := h.sprout z
  have e := ca.first z (0,firstUnit)
  change t.orientedFrame _ _ (a := 1) (core t.f z)
    (derivAt SolidTorusChart M _ _ _) 0 = 1 at e
  rw [v, map_smul, PiLp.smul_apply, smul_eq_mul] at e
  exact pos_of_mul_pos_right (e.symm ▸ zero_lt_one) p.le

variable [SecondCountableTopology M.X]

lemma SplitThrough.rest (h : SplitThrough c a) :
    ∃ w, AdaptedPatch a (a.s \ (entryComponent c a false ∪ entryComponent c a true)) w ∧
      ∀ p ∈ outerBox.interior, MatchesStrandsAt ((boxChart c).read w) [] p := by
  obtain ⟨v, t, l⟩ := a.orient o
  let s := entryComponent c a false ∪ entryComponent c a true
  have wedge : ClopenInSupport v s := by
    constructor
    · exact t.compact.isClosed.inter ((h.compact_entryComponent false).union
          (h.compact_entryComponent true)).isClosed
    · rw [l.supp, show a.s \ s = (a.s \ entryComponent c a false) ∩
          (a.s \ entryComponent c a true) by
        unfold s; ext; simp; tauto]
      exact (closed_rest ..).inter (closed_rest ..)
  have k : TangleCategory.support (restrictFrame v sᶜ) = a.s \ s := by rw [restrictFrame_supp,l.supp]; rfl
  refine ⟨_, ⟨t.restrictFrame wedge.compl, k, ?_⟩, ?_⟩
  · intro x m
    rw [restrictFrame, piecewiseFrame_in sᶜ v 0 m.2]
    exact l.compatibleFrame.good _ m.1
  · intro p m
    apply MatchesStrandsAt.emptyList
    suffices p ∉ TangleCategory.support ((boxChart c).read (restrictFrame v sᶜ)) from zero_of_off this
    rw [(boxChart c).supp_iff m, k]
    rintro ⟨r, n⟩
    obtain ⟨b, w, _⟩ := h.bar_split (outerBox_interior_subset m) r
    cases b
    · exact n (.inl w)
    · exact n (.inr w)

lemma SplitThrough.upper (h : SplitThrough c a) :
    ∃ w, AdaptedPatch a (a.s \ entryComponent c a false) w ∧
      ∀ p ∈ outerBox.interior, MatchesStrandsAt ((boxChart c).read w) [topbar] p := by
  obtain ⟨v, n, page⟩ := h.rest
  obtain ⟨t, k⟩ := h.exists_coil_embedding true
  have top : AdaptedPatch a (entryComponent c a true) (t.strand topbar) :=
    k.adaptedPatch true
  have dis := Set.disjoint_left.mpr
    (show ∀ ⦃x⦄, x ∈ entryComponent c a true → x ∉ a.s \ (entryComponent c a false ∪ entryComponent c a true)
      from fun _ m r => r.2 (.inr m))
  have both := top.add n dis
  rw [show entryComponent c a true ∪ _ = a.s \ entryComponent c a false from ?_] at both
  · exact ⟨_, both, fun _ m => (TubeAttachment.read topbar k.tubeAttachment m).append
      (page _ m) m (by rw [top.support,n.support]; exact dis)⟩
  apply Subset.antisymm
  · rintro x (m|m)
    · exact ⟨entryComponent_sub _ _ _ m, Set.disjoint_right.mp h.disj m⟩
    exact ⟨m.1, fun l => m.2 (.inl l)⟩
  · rintro x ⟨z, w⟩
    by_cases l : x ∈ entryComponent c a true
    · exact .inl l
    exact .inr ⟨z, fun k => k.elim w l⟩

lemma SplitThrough.exists_initialFrame (h : SplitThrough c a) :
    ∃ d : AttachedChart o, d.chart = boxChart c ∧ ∃ s : ExteriorSupport d true, ∀ u,
      a.CompatibleFrame (s.strandFrame u) := by
  obtain ⟨t, k⟩ := h.exists_coil_embedding false
  obtain ⟨w, n, page⟩ := h.upper
  have dis : Disjoint t.image (TangleCategory.support w) := by rw [n.support]; exact k.disjoint_complement
  refine ⟨⟨_, _, k.tubeAttachment⟩, rfl, ⟨w, n.tidy, dis, page⟩, fun u => ?_⟩
  have both := (k.adaptedPatch u).add n (Set.disjoint_left.mpr (fun _ l r => r.2 l))
  rw [union_sdiff_self, union_eq_right.mpr (entryComponent_sub _ _ _)] at both
  exact ⟨both.support, both.good⟩

end Diagram.LocalCrossings

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

set_option genInjectivity false

noncomputable section

set_option backward.isDefEq.respectTransparency false
namespace Diagram.LocalCrossings
open Manifold.Gluing Manifold.TangentOrientation Manifold.Cutting
open Set Function Filter
open Skein.FramedFamily Skein.FramedCurve
open scoped _root_.Manifold ContDiff _root_.Topology

open Skein.TangleCategory Disk.Barrel
open Skein

abbrev normalProjection : ModelSpace LocalCrossings.CylinderModel →L[ℝ] Skein.Euclidean 2 :=
  (10 : ℝ) • ContinuousLinearMap.snd ℝ ℝ (Skein.Euclidean 2)

lemma normalProjection_apply (v) : LocalCrossings.normalProjection v = (10 : ℝ) • v.2 := rfl

lemma surj_normalProjection : Surjective normalProjection :=
  fun v => ⟨(0, (10 : ℝ)⁻¹ • v), smul_inv_smul₀ (show (10 : ℝ) ≠ 0 by norm_num) _⟩

lemma normalProjection_zero (v) : LocalCrossings.normalProjection v = 0 ↔ v.2 = 0 :=
  (smul_eq_zero_iff_right (show (10 : ℝ) ≠ 0 by norm_num))

lemma normalProjection_map (p) :
    SmoothAt LocalCrossings.CylinderModel (TangleCategory.Euclidean 2)
      LocalCrossings.normalProjection p ∧ derivAt LocalCrossings.CylinderModel
      (TangleCategory.Euclidean 2) LocalCrossings.normalProjection p = normalProjection := by
  let L : Skein.Euclidean 2 →L[ℝ] Skein.Euclidean 2 := (10 : ℝ) • ContinuousLinearMap.id ..
  have s :
      SmoothAt LocalCrossings.CylinderModel (TangleCategory.Euclidean 2) Prod.snd p := smoothAt_snd
  exact ⟨s.post _ L.contDiff _, by erw [s.d_post L _, d_snd]; rfl⟩

variable {M : OpenManifold 3} {o : Orientation.Field M}

lemma normalProjection_nice {w : Frame M} {a : Ribbon M} (fit : a.CompatibleFrame w)
    {g : LocalCrossings.CylinderModel.X → M.X} {x : ℝ}
      (k : Manifold.Orientation.PreservesOrientationAt rodDir o g (x, 0))
    (h : ∀ᶠ y in 𝓝 x, pullFrame LocalCrossings.CylinderModel g w (y, 0) =
        LocalCrossings.normalProjection) :
    RegularFrameAt M w (g (x, 0)) := by
  have i : LocalDiffeoAt LocalCrossings.CylinderModel M g (x, 0) := k.regular
  have ne : LocalCrossings.normalProjection ≠ 0 := fun e => by
    have s := surj_normalProjection; rw [e] at s
    obtain ⟨v, n⟩ := exists_ne (0 : Skein.Euclidean 2)
    obtain ⟨u, rfl⟩ := s v
    exact n rfl
  have m : ∀ᶠ y in 𝓝 x, core g y ∈ a.s := by
    filter_upwards [h] with y eq
    rw [← fit.supp]
    exact fun z => ne (eq.symm.trans (pullFrame_mono (b' := 0) z))
  have tube : Tube rodDir o (core g) g x := ⟨k, .rfl⟩
  have full := (a.curveSet.curve _ m.self_of_nhds).full tube.immersionAt
      (tendsto_nhdsWithin_iff.mpr ⟨tube.immersionAt.smoothAt.continuous, m⟩)
  have part : ∀ᶠ q in 𝓝[a.s] (core g x), (i.inv q).2 = 0 := by
    rw [← full]
    refine eventually_map.mpr ?_
    filter_upwards [(tendsto_id.prodMk_nhds tendsto_const_nhds).eventually i.left] with y e using
      congrArg Prod.snd e

  refine i.regular_of_pullback ⟨LocalCrossings.normalProjection, (normalProjection_map _).1, ?_⟩
  filter_upwards [i.continuous.eventually (eventually_nhdsWithin_iff.mp part), i.left,
      (continuous_fst.continuousAt (x := (x, (0 : Skein.Euclidean 2)))).eventually h]
    with ⟨u, v⟩ f e eq
  rw [normalProjection_zero]
  by_cases z : v = 0
  · subst v
    refine ⟨iff_of_true rfl (fun k => ne (eq.symm.trans k)), ?_⟩
    rw [eq]
    exact fun _ => ⟨surj_normalProjection, (normalProjection_map _).2⟩
  have n : g (u, v) ∉ TangleCategory.support w := by
    rw [fit.supp]
    exact fun j => z ((congrArg Prod.snd e).symm.trans (f j))
  have r : (u, v) ∉ TangleCategory.support (pullFrame LocalCrossings.CylinderModel g w) :=
    fun j => j (pullFrame_mono (b' := 0) (zero_of_off n))
  exact ⟨iff_of_false z r, fun k => (r k).elim⟩

structure SupportedInBox (g : BoxChart o outerBox) (a : Ribbon M) (S : Solid → Prop) : Prop where
  support_iff (p) : p ∈ outerBox.interior → (g.f p ∈ a.s ↔ S p)
  up (p) : p ∈ outerBox.interior → g.f p ∈ a.s →
    a.v (g.f p) = derivAt ambientSpace M g.f p Diagram.vertical

def StandardFrameAlong (w : Frame ambientSpace) (D : Bool → LocalCrossings.CylinderModel.X →
      Solid) :=
  ∀ b (x : ℝ), |x| < 17/20 → pullFrame LocalCrossings.CylinderModel (D b) w (x,0) = LocalCrossings.normalProjection

def ResolutionBoxes (w : Frame ambientSpace) (D : Bool → LocalCrossings.CylinderModel.X → Solid) :=
  ∀ b (x : ℝ), |x| < 17/20 → 1/2 < |x| → pullFrame LocalCrossings.CylinderModel (D b) w (x,0) = LocalCrossings.normalProjection

lemma mem_coreBox (p) : p ∈ coreBox.body ↔ |axisCoord p| ≤ 1/2 ∧ ‖normalCoords p‖ ≤ 1/2 := by
  simp [AxialBox.body, coreBox, AxialBox.dist_zero]

variable {S : Solid → Prop} {D : Bool → LocalCrossings.CylinderModel.X → Solid}
namespace FramedTubes
variable (h : FramedTubes S D)
include h

lemma field (b) (x : ℝ) : core (D b) x ∈ outerBox.interior ↔ |x| < 17/20 := by
  rw [mem_outerBoxInterior, and_iff_left ((h.short ..).trans_lt (by norm_num)),
      h.range_lt _ _ (by norm_num)]

lemma field_pos (g : BoxChart o outerBox) (b) {x : ℝ} (k : |x| < 17/20) :
    Manifold.Orientation.PreservesOrientationAt rodDir o (g.f ∘ D b) (x, 0) :=
  (h.pos b x).comp (g.pos ((h.field ..).mpr k))

lemma field_back (g : BoxChart o outerBox) (b) {x : ℝ} (k : |x| < 17/20) (w : Frame M) :
    pullFrame LocalCrossings.CylinderModel (D b) (g.read w) (x, 0) =
      pullFrame LocalCrossings.CylinderModel (g.f ∘ D b) w (x, 0) :=
  (LocalDiffeoAt.smoothAt (h.pos b x).regular).pullFrame_comp
    (LocalDiffeoAt.smoothAt (g.pos ((h.field ..).mpr k)).regular) w

lemma corrected (d : AttachedChart o) (b) {x : ℝ} (k : |x| < 17/20) :
    d.chart.f (core (D b) x) ∈ correction d ↔ |x| ≤ 1/2 := by
  rw [correction, d.chart.mem_area coreBox_within_outerBox ((h.field ..).mpr k),
    mem_coreBox, and_iff_left (h.short ..), h.range_le _ _ le_rfl]

variable {d : AttachedChart o} {a : Ribbon M} (r : SupportedInBox d.chart a S)
include r

lemma exists_core_coord {y} (n : y ∈ correction d) (m : y ∈ a.s) :
    ∃ (b:Bool) (x : ℝ), |x| < 17/20 ∧ d.chart.f (core (D b) x) = y := by
  rw [correction, d.chart.area] at n
  obtain ⟨p, k, rfl⟩ := n
  obtain ⟨b, x, rfl⟩ := (h.support_iff _).mp ((r.support_iff _ (coreBox_within_outerBox k)).mp m)
  exact ⟨_, _, (h.field ..).mp (coreBox_within_outerBox k), rfl⟩

lemma patched_standardFrameAlong {w : Frame M} (k : ResolutionBoxes (d.chart.read w) D) :
    ∃ v, Replaces d v w ∧ StandardFrameAlong (d.chart.read v) D ∧
      ∀ y ∈ correction d, y ∉ a.s → v y = 0 := by
  have one (y) :
      ∃ v : Frame M, (y ∉ correction d → v y = w y) ∧
        (∀ b (x : ℝ), |x| < 17/20 → d.chart.f (core (D b) x) = y →
          pullFrame LocalCrossings.CylinderModel (d.chart.f ∘ D b) v (x, 0) = LocalCrossings.normalProjection) ∧
        (y ∈ correction d → y ∉ a.s → v y = 0) := by
    by_cases n : y ∈ correction d; swap
    · refine ⟨w, fun _ => rfl, ?_, fun c => (n c).elim⟩
      rintro b x l rfl
      rw [← h.field_back _ _ l]
      exact k b x l (not_le.mp (mt (h.corrected d b l).mpr n))
    by_cases m : y ∈ a.s; swap
    · refine ⟨0, fun c => (c n).elim, ?_, fun _ _ => rfl⟩
      rintro b x l rfl
      exact (m ((r.support_iff _ ((h.field ..).mpr l)).mpr (h.stage ..))).elim
    obtain ⟨b, x, l, rfl⟩ := h.exists_core_coord r n m
    have i : LocalDiffeoAt _ _ _ _ := (h.field_pos d.chart b l).regular
    refine ⟨pullFrame M i.inv (fun _ => LocalCrossings.normalProjection), fun c => (c n).elim, ?_,
        fun _ c => (c m).elim⟩
    intro c u l' e
    obtain ⟨rfl, rfl⟩ := h.unique (d.chart.inj ((h.field ..).mpr l') ((h.field ..).mpr l) e)
    exact (i.pullFrame_inverse i.left).mpr rfl

  choose v e c z using one
  refine ⟨fun y => v y y, fun _ => e _, ?_, z⟩
  intro b x l
  rw [h.field_back _ _ l]
  exact (pullFrame_mono rfl).trans (c _ b x l rfl)

lemma patched_fit {a₀ : Ribbon M} (f : EqOn a₀.v a.v (correction d)ᶜ)
    {w : Frame M} (g : a₀.CompatibleFrame w) (k : ResolutionBoxes (d.chart.read w) D) :
    ∃ v, Replaces d v w ∧ StandardFrameAlong (d.chart.read v) D ∧ a.CompatibleFrame v := by
  obtain ⟨v, e, c, z⟩ := h.patched_standardFrameAlong r k
  have same (y) (n : y ∉ correction d) : y ∈ a₀.s ↔ y ∈ a.s := by
    rw [mem_support_iff, mem_support_iff, f n]
  have fit (y) (m : y ∈ a.s) : 0 < v y (a.v y) 0 := by
    by_cases n : y ∈ correction d
    · obtain ⟨b, x, l, rfl⟩ := h.exists_core_coord r n m
      rw [r.up _ ((h.field ..).mpr l) m, ← h.vector b x]
      change 0 < pullFrame LocalCrossings.CylinderModel (D b) (d.chart.read v) (x, 0)
        (0, firstUnit) 0
      rw [c b x l, normalProjection_apply]
      change (0 : ℝ) < 10 * firstUnit 0
      norm_num [firstUnit, zip2_fst]
    rw [e n, ← f n]; exact g.good _ ((same y n).mpr m)
  refine ⟨_, e, c, ?_, fit⟩
  ext y
  refine ⟨fun m => ?_, fun m off => by simpa [off] using fit y m⟩
  by_cases n : y ∈ correction d
  · exact by_contra (fun k => m (z y n k))
  rw [← same y n, ← g.supp]
  exact fun p => m ((e n).trans p)

lemma exists_replacement [T2Space M.X] {a₀ : Ribbon M} (f : EqOn a₀.v a.v (correction d)ᶜ)
    {w : Frame M} (t : CompactFraming M w) (g : a₀.CompatibleFrame w)
      (k : ResolutionBoxes (d.chart.read w) D) :
    ∃ v, CompactFraming M v ∧ Replaces d v w ∧ StandardFrameAlong (d.chart.read v) D ∧
      a.CompatibleFrame v := by
  obtain ⟨v, e, c, m⟩ := h.patched_fit r f g k
  refine ⟨_, ⟨?_, m.supp.symm ▸ a.compact⟩, e, c, m⟩
  intro y
  by_cases n : y ∈ correction d; swap
  · have cl : IsClosed (correction d) := (Chart.compact_area _).isClosed
    exact (t.frameRegularity y).congr ((show ∀ᶠ x in 𝓝 y, x ∉
          correction d from (cl.isOpen_compl.mem_nhds n)).mono
      fun _ i => (e i).symm)
  by_cases a' : y ∈ a.s
  · obtain ⟨b, x, l, rfl⟩ := h.exists_core_coord r n a'
    refine normalProjection_nice m (h.field_pos d.chart b l) ?_
    filter_upwards [(continuous_abs.continuousAt (x := x)).eventually (eventually_lt_nhds l)] with t
      lt
    rw [← h.field_back _ _ lt, c b t lt]
  apply regularFrameAt_blank
  rw [m.supp]
  exact a.compact.isClosed.isOpen_compl.mem_nhds a'

end FramedTubes

variable {a : Ribbon M} {c : Chart o}

lemma SupportInChart.supportedInBox (f : SupportInChart (9/10) c a S) :
    SupportedInBox (boxChart c) a S :=
  ⟨fun p k => f.support_iff p (outerBox_interior_subset k),
   fun p k => f.up p (outerBox_interior_subset k) (((mem_outerBoxInterior _).mp k).1.le.trans (by norm_num))⟩

lemma SupportInChart.thin (f : SupportInChart (9/10) c a S) (h : FramedTubes S D)
    {p} (m : p ∈ barrel) (z : 1/2 < ‖normalCoords p‖) : a.v (c.f p) = 0 :=
  a.zero _ (fun k => z.not_ge (h.small ((f.support_iff _ m).mp k)))

lemma SupportInChart.away (f : SupportInChart (9/10) c a S) (h : FramedTubes S D)
    {a₀} (s : SupportInChart (9/10) c a₀ ThroughLanes) (k : Away c a₀ a)
    {d : AttachedChart o} (e : d.chart = boxChart c) :
    EqOn a₀.v a.v (correction d)ᶜ := by
  intro y n
  by_cases z : y ∈ c.f '' {p ∈ barrel | |axisCoord p| ≤ 1/2}
  · obtain ⟨p, ⟨m, x⟩, rfl⟩ := z
    have b : 1/2 < ‖normalCoords p‖ := by
      refine not_le.mp (fun l => n ?_)
      rw [correction, d.chart.area, e]
      exact ⟨_, (mem_coreBox p).mpr ⟨x, l⟩, rfl⟩
    rw [s.thin framed_tubes m b, f.thin h m b]
  exact k z

lemma SupportedInBox.support {g : BoxChart o outerBox} (r : SupportedInBox g a S) {w}
    (f : a.CompatibleFrame w)
    {p} (k : p ∈ outerBox.interior) :
    p ∈ TangleCategory.support (g.read w) ↔ S p := by
  rw [g.supp_iff k, f.supp, r.support_iff p k]

lemma SupportedInBox.evaluation_positive {g : BoxChart o outerBox} (r : SupportedInBox g a S) {w}
    (f : a.CompatibleFrame w)
    {p} (k : p ∈ outerBox.interior) (m : p ∈ Skein.TangleCategory.support (g.read w)) : 0 <
      g.read w p Diagram.vertical 0 := by
  rw [g.supp_iff k, f.supp] at m
  have h := f.good _ m
  rw [r.up p k m] at h
  exact h

end Diagram.LocalCrossings

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

set_option genInjectivity false

noncomputable section

set_option backward.isDefEq.respectTransparency false
namespace Diagram.LocalCrossings
open Manifold.Gluing Manifold.TangentOrientation Manifold.Cutting
open Set Function Filter
open Skein.FramedFamily Skein.FramedCurve
open scoped _root_.Manifold ContDiff _root_.Topology

open Skein.TangleCategory Disk.Barrel
open Skein

open StrandType

abbrev lane (u b : Bool) := if b then topbar else low u

lemma lane_frameAlong (u b : Bool) (x : Solid) :
    (lane u b).frameAlong x =
    (10:ℝ) • Boundary.signedFrame (lane u b).sign (normalCoords x) := by cases b <;> rfl

def AxialGerm (u b : Bool) (G : LocalCrossings.CylinderModel.X → Solid) (x : ℝ) : Prop :=
  (Boundary.signedFrame (lane u b).sign) ∘ normalCoords ∘ G =ᶠ[𝓝 (x, 0)]
    (fun v => Boundary.signedFrame (lane u b).sign (strandCenter b) + v.2)

namespace AxialGerm

variable {u b : Bool} {G : LocalCrossings.CylinderModel.X → Solid} {x : ℝ} (h : AxialGerm u b G x)
include h

lemma atLane : (lane u b).On (G (x, 0)) := by
  have e : normalCoords (G (x, 0)) = strandCenter b :=
    (Boundary.signedFrame (lane u b).sign).injective
      (h.eq_of_nhds.trans (add_zero _))
  exact extPoint rfl (e.trans
    (show strandCenter b = horizontalNormal (lane u b).y by cases b <;> simp [lane,strandCenter,rowHeight,sideSign,y]))

lemma verticalVelocity (i : SmoothAt LocalCrossings.CylinderModel ambientSpace G (x, 0)) (v) :
    Boundary.signedFrame (lane u b).sign (normalCoords (derivAt LocalCrossings.CylinderModel
          ambientSpace G (x, 0) v)) = v.2 := by
  let L := (Boundary.signedFrame (lane u b).sign).toContinuousLinearMap
  have j := smoothAt_normalCoords (G (x, 0))
  have e := d_congr (A := LocalCrossings.CylinderModel) (B := TangleCategory.Euclidean 2) h
  have s :
      SmoothAt LocalCrossings.CylinderModel (TangleCategory.Euclidean 2) Prod.snd (x, 0) :=
        smoothAt_snd
  erw [(i.comp_smoothMap j).d_post L _, j.d_comp i,
      (smoothAt_const (B := TangleCategory.Euclidean 2) _).d_add s, d_const, d_snd, zero_add] at e
  rw [← d_normalCoords (G (x, 0))]
  exact DFunLike.congr_fun e v

lemma back_eq (i : SmoothAt LocalCrossings.CylinderModel ambientSpace G (x, 0))
    {w} (k : MatchesStrandsAt w (lanes true u) (G (x, 0))) :
    pullFrame LocalCrossings.CylinderModel G w (x, 0) = normalProjection :=
  DFunLike.ext _ _ fun v =>
    (k.frameAlong _ (by cases b <;> simp [lane, lanes, topLane]) h.atLane (derivAt LocalCrossings.CylinderModel ambientSpace G (x, 0) v)).trans
      (by rw [lane_frameAlong, h.verticalVelocity i]; rfl)

end AxialGerm

lemma straightTubeMap_normalCoord (b x v) :
    normalCoords (straightTubeMap b (x, v)) = strandCenter b + quarterTurn v :=
  normalCoord_axialPoint ..

lemma axialGerm_anchor {u b : Bool} (h : (lane u b).sign = true)
    {G : LocalCrossings.CylinderModel.X → Solid} {x : ℝ} (e : G =ᶠ[𝓝 (x, 0)] straightTubeMap b) :
    AxialGerm u b G x := by
  filter_upwards [e] with ⟨y, v⟩ k
  rw [comp_apply, comp_apply, k, h, straightTubeMap_normalCoord, map_add]
  congr 1
  simpa [Boundary.signedFrame_apply, quarterTurn_apply, zip2_fst, zip2_snd] using zip2_eta v

lemma axialGerm_turn {G : LocalCrossings.CylinderModel.X → Solid} {x : ℝ}
    (e : G =ᶠ[𝓝 (x, 0)] straightTubeMap false ∘ Prod.map Neg.neg flipUnit) :
    AxialGerm false false G x := by
  filter_upwards [e] with ⟨y, v⟩ k
  rw [comp_apply, comp_apply, k, comp_apply, Prod.map_apply, straightTubeMap_normalCoord, map_add]
  congr 1
  change Boundary.signedFrame false (quarterTurn (zip2 (v 0, -v 1))) = v
  simpa [Boundary.signedFrame_apply, quarterTurn_apply, zip2_fst, zip2_snd] using zip2_eta v

variable {M : OpenManifold 3} {o : Orientation.Field M} {d : AttachedChart o}
    {S : Solid → Prop} {D : Bool → LocalCrossings.CylinderModel.X → Solid} {u : Bool}

lemma ExteriorSupport.resolutionBoxes (s : ExteriorSupport d true) (h : FramedTubes S D)
    (l : ∀ b (x : ℝ), 1/2 < |x| → ∃ j, AxialGerm u j (D b) x) :
    ResolutionBoxes (d.chart.read (s.strandFrame u)) D := by
  intro b x m n
  obtain ⟨_, k⟩ := l b x n
  exact k.back_eq (LocalDiffeoAt.smoothAt (h.pos b x).regular)
    (s.type_strandFrame _ ((h.field b x).mpr m))

namespace BendProfile
variable (m : BendProfile)

lemma twistedTube_axialGerm (e b) (x : ℝ) (k : 1/2 < |x|) :
    ∃ j, AxialGerm true j (m.twistedTube e b) x := by
  have sign (j) : (lane true j).sign = true := by cases j <;> rfl
  have t : Tendsto Prod.fst (𝓝 (x, (0 : Skein.Euclidean 2))) (𝓝 x) :=
    continuous_fst.continuousAt
  rcases lt_abs.mp k with l|l
  · exact ⟨!b, axialGerm_anchor (sign _) ((t.eventually (eventually_ge_nhds l)).mono
      fun _ i => m.twistedTube_east _ _ _ _ (m.k_half.trans i))⟩
  have p : x < -m.parameter := by linarith [m.k_half]
  exact ⟨b, axialGerm_anchor (sign _) ((t.eventually (eventually_le_nhds p)).mono
    fun _ i => m.twistedTube_west _ _ _ _ i)⟩

lemma bentTube_axialGerm (b) (x : ℝ) (k : 1/2 < |x|) :
    ∃ j, AxialGerm false j (m.bentTube b) x := by
  rcases lt_abs.mp (show 1/2 < |sideSign b * x| by rwa [abs_mul,abs_sideSign,one_mul]) with l|l
  · exact ⟨true, axialGerm_anchor rfl (m.high_bentTube b x l)⟩
  · exact ⟨false, axialGerm_turn (m.low_bentTube b x (by linarith))⟩

lemma bentTube_side (e b) (x) : side e (core (m.bentTube b) x) ↔ b = e := by
  have k := m.parameter_pos.trans (m.bentTube_k b x)
  cases b <;> cases e <;> simp [sideSign, side] at * <;> linarith

lemma bentTube_G (b) (x : ℝ) :
    core (m.bentTube b) x ∈ innerBox.body ↔ x ∈ Icc (-(4/5)) (4/5) := by
  simp only [AxialBox.body, innerBox, mem_ofPred_eq, sub_zero, AxialBox.dist_zero]
  rw [and_iff_left ((m.bentTube_framedTubes.short ..).trans (by norm_num)),
    m.bentTube_framedTubes.range_le _ _ (by norm_num),abs_le]; rfl

lemma separates_components {s : ExteriorSupport d true} {r : ReversedPatch s}
    (script : ∀ p ∈ outerBox.interior, p ∈ TangleCategory.support (d.chart.read r.b) ↔ m.smoothingSupport p) :
    r.ComponentsSeparate := by
  rw [ReversedPatch.ComponentsSeparate, ComponentsSeparate, ite_eq_left rfl]
  constructor
  · rintro _ ⟨k, j⟩ z
    obtain ⟨b, x, rfl⟩ :=
      (m.bentTube_framedTubes.support_iff _).mp ((script _ (innerBox_within_outerBox k)).mp j)
    have w := m.parameter_pos.trans (m.bentTube_k b x)
    rw [z, mul_zero] at w; exact lt_irrefl _ w
  intro e
  have eq : {p ∈ r.restrictedSupport | side e p} =
      core (m.bentTube e) '' Icc (-(4/5)) (4/5) := by
    apply Subset.antisymm
    · rintro _ ⟨⟨k, j⟩, v⟩
      obtain ⟨b, x, rfl⟩ :=
        (m.bentTube_framedTubes.support_iff _).mp ((script _ (innerBox_within_outerBox k)).mp j)
      obtain rfl := (m.bentTube_side ..).mp v
      exact ⟨x, (m.bentTube_G ..).mp k, rfl⟩
    rintro _ ⟨x, h, rfl⟩
    have k := (m.bentTube_G e x).mpr h
    exact ⟨⟨k, (script _ (innerBox_within_outerBox k)).mpr (m.bentTube_support_iff ..)⟩,
        (m.bentTube_side ..).mpr rfl⟩
  rw [eq]
  exact isPreconnected_Icc.image _ (fun x _ =>
    (show ContinuousAt (core (m.bentTube e)) x from
      (m.here_on_bentTube e x).continuous.tendsto.comp (tendsto_id.prodMk_nhds tendsto_const_nhds)).continuousWithinAt)

end BendProfile

structure TwistedFrame (m : BendProfile) (e : Bool) (w : BarrelFrame) : Prop where
  support_iff (p) : p ∈ outerBox.interior → (p ∈ TangleCategory.support w ↔ m.crossingSupport e p)
  vertical (p) : p ∈ outerBox.interior → p ∈ TangleCategory.support w → 0 < w p Diagram.vertical 0
  standardFrameAlong : StandardFrameAlong w (m.twistedTube e)

structure FrameReplacement (s : ExteriorSupport d true) (m : BendProfile) (e : Bool) where
  framing : Frame M
  tidy : CompactFraming M framing
  replaces : Replaces d framing s.originalFrame
  twistedFrame : TwistedFrame m e (d.chart.read framing)

variable [T2Space M.X] {c : Chart o} {m : BendProfile} {e : Bool}
    {a p b : Ribbon M} {s : ExteriorSupport d true}

lemma CrossingAndResolution.frameReplacement (v : CrossingAndResolution (9/10) c m e a p b)
    (k : d.chart = boxChart c)
    (g : a.CompatibleFrame s.originalFrame) : ∃ t : FrameReplacement s m e,
      p.CompatibleFrame t.framing := by
  have h := m.realizes_tubes e
  have r : SupportedInBox d.chart p (m.crossingSupport e) := k.symm ▸ v.cross.supportedInBox
  obtain ⟨w, t, n, l, f⟩ :=
    h.exists_replacement r (v.cross.away h v.throughLanes v.crossing_agrees_off k) (s.tidy_strandFrame true) g
      (s.resolutionBoxes h (m.twistedTube_axialGerm e))
  exact ⟨⟨w, t, n, fun _ => r.support f, fun _ => r.evaluation_positive f, l⟩, f⟩

lemma CrossingAndResolution.reversedPatch (v : CrossingAndResolution (9/10) c m e a p b)
    (k : d.chart = boxChart c)
    (g : a.CompatibleFrame s.negativeFrame) : ∃ t : ReversedPatch s, t.ComponentsSeparate ∧
      b.CompatibleFrame t.b := by
  have h := m.bentTube_framedTubes
  have r : SupportedInBox d.chart b m.smoothingSupport := k.symm ▸ v.bent.supportedInBox
  obtain ⟨w, t, n, _, f⟩ :=
    h.exists_replacement r (v.bent.away h v.throughLanes v.smoothing_agrees_off k) (s.tidy_strandFrame false) g
      (s.resolutionBoxes h m.bentTube_axialGerm)
  exact ⟨⟨w, t, n, fun _ j l => ((r.support f j).mp l).2, fun _ => r.evaluation_positive f⟩,
    m.separates_components (fun _ => r.support f), f⟩

end Diagram.LocalCrossings

end

end OAI.Geometry.ExoticSphere
