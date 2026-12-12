import OAI.Geometry.Skein.FramedFamily.FramedPoints
import OAI.Geometry.Skein.FramingClass
import OAI.Geometry.Skein.PhasedRelations
import OAI.Geometry.Skein.SewingOperations

/-!
Slab charts preserve local framed diagrams and carry their relations into the cylinder.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Excision.BoundaryComparison
open Set Function Filter _root_.Topology
open scoped _root_.Manifold ContDiff
open Manifold.Gluing Manifold.Cutting Skein Skein.SeparatingCut
open Skein.TangleCategory Skein.EnhancedSewing Skein.FramedFamily

variable {S : Ambient} {a b : Boundary S} {α : PhasedBoundary a} {β : PhasedBoundary b}
  {W : OrientedAmbient}

abbrev ambientAtlas (S : Ambient) := Manifold.Orientation.planeAtlas 4 S.X

abbrev boundaryAtlas (S : Ambient) := Manifold.Orientation.planeAtlas 3 S.Y

structure SlabChart (a b : Boundary S) (W : OrientedAmbient) where
  f : W.X → S.X
  orientation : Orientation.Field W.toOpenManifold
  orientation_eq : orientation.field = W.dir
  pos : Manifold.Orientation.PreservesOrientation orientation (Manifold.Orientation.ofOrientedChart S.orientation) f
  inj : Injective f
  onto : range f = S.gap a.time b.time
  ne : Nonempty W.X

lemma readSheet {k : ℕ} {M : Type} [TopologicalSpace M]
    [ChartedSpace (Skein.Euclidean (k+2)) M] [IsManifold (𝓡 (k+2)) ∞ M]
    {p : FramedSubmanifold (Skein.Euclidean (k+2)) M k} {U : Set M} {u : M → Circle}
    (hu : Phases.PhaseOn p U u)
    {A : OpenManifold (k+2)} {f : A.X → M} (hf : ∀ x, LocalDiffeoAt A
        (Manifold.Orientation.planeAtlas (k+2) M) f x) :
    let w := pullFrame A (B := Manifold.Orientation.planeAtlas (k+2) M) f p.frame
    Neat A w ∧ CompatiblePhase .lifted w (f ⁻¹' U) (u ∘ f) := by
  intro w
  have mem x : x ∈ TangleCategory.support w ↔ f x ∈ p.support :=
    (hf x).supp_iff.trans p.frame_ne
  have neat : Neat A w := neat_iff.mpr fun x hx =>
    (hf x).pull (regularFrameAt_of_neat (neat_sheet _ p) _ ((hf x).supp_iff.mp hx))
  refine ⟨neat, ?_⟩
  apply (compatiblePhase_lit_iff (fun _ _ hx => regularFrameAt_of_neat neat _ hx)).mpr
  intro x hx
  have h := hu hx
  by_cases onw : x ∈ TangleCategory.support w
  · have onw' := (mem x).mp onw
    obtain ⟨n, hn⟩ := Phases.some_normal onw'
    have norm : NormalEquation w x (n ∘ f) := by
      have fs := (hf x).smoothAt.atPoint
      refine ⟨(hn.smooth.comp _ fs).of_le (by simp), ?_, ?_⟩
      · have hz := hn.vanish
        rw [nhdsWithin_univ] at hz
        exact ((hf x).continuous.eventually hz).mono fun y hy hw => hy ((mem y).mp hw)
      · erw [mfderiv_comp _ (hn.smooth.mdifferentiableAt (by simp))
            (fs.mdifferentiableAt (by simp)),
          hn.tangent]
        rfl
    exact (((regularFrameAt_of_neat neat x onw).phase onw norm).within
        _).sectionWithinAt_iff_ratio.mpr
      ((h.on_sheet onw' hn).comp ((hf x).continuous.continuousWithinAt) (fun _ => id))
  · apply ((phaseLine_off onw).within _).sectionWithinAt_iff_ratio.mpr
    rw [div_one]
    exact (h.off ((mem x).not.mp onw)).comp ((hf x).continuous.continuousWithinAt) (fun _ => id)

namespace SlabChart
variable (g : SlabChart a b W)

lemma localDiffeo (x) : LocalDiffeoAt W.toOpenManifold (ambientAtlas S) g.f x := g.pos.regular x

lemma emb : IsOpenEmbedding g.f :=
  .of_continuous_injective_isOpenMap g.pos.regular.contMDiff.continuous g.inj
    g.pos.regular.isOpenMap

lemma gap (x) : g.f x ∈ S.gap a.time b.time := g.onto ▸ mem_range_self _

def arc : PartialDiffeo W.toOpenManifold (ambientAtlas S) :=
  haveI := g.ne
  openPartialDiffeo isOpen_univ (fun x _ => g.localDiffeo x) (g.inj.injOn)

def inv : S.X → W.X := g.arc.symm

lemma target : g.arc.target = S.gap a.time b.time := (image_univ).trans g.onto

lemma left : LeftInverse g.inv g.f := fun _ => g.arc.left_inv trivial

lemma right {x} (hx : x ∈ S.gap a.time b.time) : g.f (g.inv x) = x :=
  g.arc.right_inv (g.target.symm ▸ hx)

lemma pos_inv {x} (hx : x ∈ S.gap a.time b.time) :
    Manifold.Orientation.PreservesOrientationAt (Manifold.Orientation.ofOrientedChart S.orientation)
      g.orientation g.inv x := by
  rw [← g.right hx]
  apply (g.pos.pointwise _).of_comp_right
  exact ((Manifold.Orientation.PreservesOrientation.identity _).pointwise _).germ
    (.of_forall fun _ => (g.left _).symm)

def hole (p : EmbeddedBall S.orientation) (hp : p.body ⊆ S.gap a.time b.time) : InputBall W where
  c := p.chart.trans g.arc.symm
  covers x hx := ⟨p.disk_subset_source hx, g.target.ge (hp ⟨x, hx, rfl⟩)⟩
  pos x hx := by
    have h := (Manifold.Orientation.posOn_iff _ _ _).mp p.preserves_orientation x hx.1
    rw [Manifold.Orientation.ofOrientedChart_standard] at h
    have e := h.comp (g.pos_inv (g.target ▸ hx.2))
    exact ⟨e.regular, (show _ = g.orientation.field _ from e.preserves).trans
        (congrFun g.orientation_eq _)⟩

def item (i : Slot S) (hi : i.Fits a.time b.time) : LabelledBall S.ballData W :=
  ⟨g.hole i.port hi, i.link, i.deg, i.label⟩

open scoped Classical in
def items : List (Slot S) → List (LabelledBall S.ballData W) :=
  List.filterMap (fun i => if h : _ then some (g.item i h) else none)

lemma items_append (l r) :
    g.items (l ++ r) = g.items l ++ g.items r :=
  List.filterMap_append

variable {i : Slot S}

lemma items_cons (h : i.Fits a.time b.time) (l) :
    g.items (i :: l) = g.item i h :: g.items l := by simp [items,h]

lemma mem_items {l j} : j ∈ g.items l ↔ ∃ i ∈ l, ∃ h, g.item i h = j := by
  simp [items]

lemma forall₂_items {T : Type} (R : T → LabelledBall S.ballData W → Prop)
    {l : List T} {m : List (Slot S)}
    (h : List.Forall₂ (fun t i => ∀ hi, R t (g.item i hi)) l m)
    (hm : ∀ i ∈ m, i.Fits a.time b.time) :
    List.Forall₂ R l (g.items m) := by
  induction h with
  | nil => exact .nil
  | cons h _ ih =>
    rw [items_cons _ (hm _ (.head ..))]
    exact .cons (h _) (ih fun i hi => hm i (.tail _ hi))

lemma germ (h : i.Fits a.time b.time) (z) (hz : z ∈ closedDisk 4) :
    g.f ∘ (g.item i h).c =ᶠ[𝓝 z] i.port.chart := by
  filter_upwards [(Manifold.PartialDiffeomorph.continuousAt i.port.chart
        (i.port.disk_subset_source hz)).eventually
    (S.gap_open.eventually_mem (h ⟨z, hz, rfl⟩))] with y hy using g.right hy

lemma body (h : i.Fits a.time b.time) :
    (g.item i h).body = g.f ⁻¹' i.port.body :=
  calc
    _ = g.inv '' i.port.body := (image_image ..).symm
    _ = _ := Subset.antisymm
      (by rintro _ ⟨x, hx, rfl⟩; exact show g.f _ ∈ i.port.body from (g.right (h hx)).symm ▸ hx)
      (fun x hx => ⟨_, hx, g.left x⟩)

lemma opening (h : i.Fits a.time b.time) :
    (g.item i h).opening = g.f ⁻¹' i.port.inside := by
  change (g.inv ∘ i.port.chart) '' disk 4 = _
  rw [image_comp]
  refine Subset.antisymm ?_ (fun x hx => ⟨_, hx, g.left x⟩)
  rintro _ ⟨x, hx, rfl⟩
  exact show g.f _ ∈ i.port.inside from
    (g.right (h (i.port.inside_sub hx))).symm ▸ hx

lemma apart {l : List (Slot S)} (h : l.Pairwise Slot.Apart)
    (hf : ∀ i ∈ l, i.Fits a.time b.time) :
    (g.items l).Pairwise LabelledBall.Disjoint := by
  induction h with
  | nil => exact .nil
  | cons h _ ih =>
    rw [items_cons _ (hf _ (.head ..))]
    refine .cons ?_ (ih fun i hi => hf i (.tail _ hi))
    intro j hj
    obtain ⟨i, hi, hf', rfl⟩ := g.mem_items.mp hj
    rw [LabelledBall.Disjoint, body, body]
    exact Disjoint.preimage _ (h i hi)

lemma back_chart (w : Frame (ambientAtlas S)) (h : i.Fits a.time b.time) (z)
    (hz : z ∈ closedDisk 4) :
    pullFrame (TangleCategory.Euclidean 4) (g.item i h).c (pullFrame W.toOpenManifold g.f w)
      =ᶠ[𝓝 z] pullFrame (TangleCategory.Euclidean 4) i.port.chart w :=
  ((localDiffeoAt_partialDiffeo (A := TangleCategory.Euclidean 4) (B := W.toOpenManifold) _
        ((g.item i h).covers hz)).smoothAt.pullFrame_near
    (g.localDiffeo _).smoothAt w).trans (pullFrame_congr _ (g.germ h z hz))

lemma frame_germ_eq {p : FramedSubmanifold AmbientSpace S.X 2} (m : i.Matches p) (z)
    (hz : z ∈ closedDisk 4) :
    pullFrame (TangleCategory.Euclidean 4) (B := ambientAtlas S) i.port.chart p.frame =ᶠ[𝓝 z]
      i.link.cone.frame := by
  by_cases e : z = 0
  · subst z
    filter_upwards [Metric.closedBall_mem_nhds (0 : AmbientSpace) zero_lt_one] with y hy
    by_cases e : y = 0
    · subst y
      erw [pullFrame_eq, p.frame_zero_off_support _ m.omitted,
          i.link.cone.frame_zero_off_support _ i.link.zero_not_mem_cone]
      try rfl
    exact (m.collar _ hy e).self_of_nhds
  exact m.collar z hz e

def diagram (p : RelativeFilling a b) : TangleCategory.Filling S.ballData W where
  w := pullFrame W.toOpenManifold (B := ambientAtlas S) g.f p.frame
  neat := neat_iff.mpr fun x hx => (g.localDiffeo x).pull
    (regularFrameAt_of_neat (neat_sheet _ p.sheet) _ ((g.localDiffeo x).supp_iff.mp hx))
  list := g.items p.slots
  pair := g.apart p.valid.apart p.valid.fits
  collar j hj z hz := by
    obtain ⟨i, hi, h, rfl⟩ := g.mem_items.mp hj
    exact (g.back_chart _ h z hz).trans (frame_germ_eq (p.valid.matchSlots _ hi) z hz)

lemma exterior_eq (p : RelativeFilling a b) :
    (g.diagram p).exterior = g.f ⁻¹' p.puncturedSlab := by
  ext x
  have hx := S.gap_subset_slab (g.gap x)
  change x ∉ (⋃ j ∈ g.items p.slots, j.opening) ↔ _ ∧ _
  rw [and_iff_right hx, mem_iUnion₂, mem_holes]
  refine not_congr ⟨?_, ?_⟩
  · rintro ⟨j, hj, jx⟩
    obtain ⟨i, hi, h, rfl⟩ := g.mem_items.mp hj
    rw [opening] at jx
    exact ⟨i, hi, jx⟩
  · rintro ⟨i, hi, h⟩
    exact ⟨_, g.mem_items.mpr ⟨i, hi, p.valid.fits _ hi, rfl⟩, by rwa [opening]⟩

lemma skin_eq (p : RelativeFilling a b) :
    (g.diagram p).exteriorSurface = g.f ⁻¹' exteriorSupport a b p.slots p.sheet := by
  rw [Filling.exteriorSurface, exterior_eq]
  ext x
  exact and_comm.trans (and_congr
    ((g.localDiffeo x).supp_iff.trans p.frame_ne) Iff.rfl)

lemma closed (p : RelativeFilling a b) : IsClosed (g.diagram p).exteriorSurface :=
  g.skin_eq p ▸ p.valid.bounded.isClosed.preimage g.emb.continuous

def framedDiagram (p : PhasedFilling α β) : PhasedDiagram .lifted S.ballData W where
  diagram := g.diagram p.rep
  phase := p.u ∘ g.f
  compatiblePhase := (g.exterior_eq p.rep).symm ▸ (@readSheet 2 S.X _ S.chartsX S.smoothX _ _ _ p.phase _ _ g.localDiffeo).2

lemma carries (p : PhasedFilling α β) : List.Forall₂ (fun i j =>
    j.lbl = ⟨i.link, i.deg, i.label⟩ ∧
    ∀ z ∈ closedDisk 4, g.f ∘ j.c =ᶠ[𝓝 z] i.port.chart)
    p.rep.slots (g.framedDiagram p).diagram.list :=
  g.forall₂_items _ (List.forall₂_same.mpr fun _ _ h => ⟨rfl, g.germ h⟩) p.rep.valid.fits

end SlabChart
end Excision.BoundaryComparison

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Excision.BoundaryComparison
open Set Function Filter _root_.Topology
open scoped _root_.Manifold ContDiff
open Manifold.Gluing Manifold.Cutting Skein Skein.SeparatingCut
open Skein.TangleCategory Skein.EnhancedSewing Skein.FramedFamily

variable {S : Ambient} {a b : Boundary S} {α : PhasedBoundary a} {β : PhasedBoundary b}
  {W : OrientedAmbient}

open Skein.RelativeFilling

namespace SlabChart

variable (g : SlabChart a b W)

lemma localDiffeo_inv {x} (h : x ∈ S.gap a.time b.time) :
    LocalDiffeoAt (ambientAtlas S) W.toOpenManifold g.inv x := (g.pos_inv h).regular

lemma slab (x) : g.f x ∈ S.slab a.time b.time := S.gap_subset_slab (g.gap _)

lemma compact (P : S.X → Prop)
    (ha : ∀ x, S.height x = a.time → ∀ᶠ y in 𝓝 x, P y)
    (hb : ∀ x, S.height x = b.time → ∀ᶠ y in 𝓝 x, P y) :
    ∃ K : Set W.X, IsCompact K ∧ ∀ x ∉ K, P (g.f x) := by
  let C := S.slab a.time b.time \ interior {x | P x}
  have hc : IsCompact C := (S.slab_closed.sdiff isOpen_interior).isCompact
  have sub : C ⊆ S.gap a.time b.time := fun y hy =>
    ⟨hy.1.1.lt_of_ne fun e => hy.2 (mem_interior_iff_mem_nhds.mpr (ha y e.symm)),
     hy.1.2.lt_of_ne fun e => hy.2 (mem_interior_iff_mem_nhds.mpr (hb y e))⟩
  refine ⟨_, hc.image_of_continuousOn (fun y hy =>
    (g.localDiffeo_inv (sub hy)).continuous.continuousWithinAt), fun x hx => ?_⟩
  by_contra h
  exact hx ⟨_, ⟨g.slab _, fun i => h (interior_subset i)⟩, g.left _⟩

section
variable (g : SlabChart a b W) {m : PositiveDiffeomorph S}
  (h : GeneratingRelation.SupportedIsotopy m (S.gap a.time b.time))

lemma diffeo_gap (r) {x} :
    h.isotopy.step r x ∈ S.gap a.time b.time ↔ x ∈ S.gap a.time b.time := by
  have fix (y) (hy : y ∉ S.gap a.time b.time) := (h.supported y hy).self_of_nhds r
  constructor
  · contrapose!; intro hy; rwa [fix _ hy]
  · intro hy; by_contra k
    rw [show h.isotopy.step r x = x from (h.isotopy.step r).injective (fix _ k)] at k
    exact k hy

def diffeo (r : ℝ) : W.atlas.Diffeo W.atlas :=
  let u := (show W.atlas.LocalDiffeo W.atlas (g.inv ∘ (h.isotopy.step r ∘ g.f)) from fun x =>
    (g.localDiffeo_inv ((diffeo_gap h r).mpr (g.gap x))).comp
      ((localDiffeoAt_diffeo (A := ambientAtlas S) (B := ambientAtlas S) (h.isotopy.step r) _).comp (g.localDiffeo x)))
  IsLocalDiffeomorph.diffeomorphOfBijective u (by
    have y x : g.f (g.inv (h.isotopy.step r (g.f x))) = _ :=
      g.right ((diffeo_gap h r).mpr (g.gap x))
    refine ⟨fun a b e => g.inj ((h.isotopy.step r).injective
      ((y a).symm.trans ((congrArg g.f e).trans (y b)))), fun x => ?_⟩
    obtain ⟨z, hz⟩ := (h.isotopy.step r).surjective (g.f x)
    obtain ⟨w, rfl⟩ : z ∈ range g.f :=
      g.onto.ge ((diffeo_gap h r).mp (hz.symm ▸ g.gap x))
    exact ⟨w, (congrArg g.inv hz).trans (g.left x)⟩)

lemma diffeo_end (x) : g.diffeo h 1 x = g.inv (m.f (g.f x)) := by rw [← h.isotopy.ends]; rfl

lemma sends_push (l : List (Slot S))
    (hl : ∀ i ∈ l, i.Fits a.time b.time) :
    List.Forall₂ (LabelledBall.Reparametrization (g.diffeo h 1)) (g.items l)
      (g.items (l.map (Slot.push m))) := by
  induction l with
  | nil => exact .nil
  | cons i l ih =>
    have hi := hl i (.head ..)
    rw [List.map_cons, g.items_cons hi, g.items_cons (hi.push _ _ h.isotopic.within)]
    refine .cons ⟨rfl, fun z hz => ?_⟩ (ih fun j hj => hl _ (.tail _ hj))
    filter_upwards [g.germ hi z hz] with t ht
    exact (g.diffeo_end h _).trans (congrArg (g.inv ∘ m.f) ht)

lemma moved (p : PhasedFilling α β) :
    (g.framedDiagram p).AmbientIsotopic (g.framedDiagram (p.push m h.isotopic.within)) := by
  have square : g.f ∘ g.diffeo h 1 = m.f ∘ g.f := funext fun x =>
    (congrArg g.f (g.diffeo_end h _)).trans
      (g.right (h.isotopic.within.mapsTo Subset.rfl (g.gap _)))
  refine ⟨g.diffeo h, ?_, ?_, ?_, ?_, g.sends_push h _ p.rep.valid.fits, ?_⟩
  · ext x
    change g.inv (h.isotopy.step 0 (g.f x)) = x
    rw [h.isotopy.starts]
    exact g.left _
  · intro z
    have e := h.isotopy.smooth.comp
      (contMDiff_fst.prodMk (g.pos.regular.contMDiff.comp contMDiff_snd))
    exact (g.localDiffeo_inv ((diffeo_gap h z.1).mpr (g.gap z.2))).smoothAt.atPoint.comp z (e z)
  · obtain ⟨K, hK, k⟩ := g.compact (fun x => ∀ t, h.isotopy.step t x = x)
      (fun x e => h.supported x (fun j => j.1.ne e.symm))
      (fun x e => h.supported x (fun j => j.2.ne e))
    exact ⟨K, hK, fun r x hx => (congrArg g.inv (k x hx r)).trans (g.left _)⟩
  · funext x
    let w : Frame (ambientAtlas S) := (p.push m h.isotopic.within).rep.frame
    rw [show (g.framedDiagram (p.push m h.isotopic.within)).diagram.w =
        pullFrame W.toOpenManifold g.f w from rfl]
    erw [(localDiffeoAt_diffeo (A := W.toOpenManifold) (B := W.toOpenManifold)
          (g.diffeo h 1) x).smoothAt.pullFrame_comp (g.localDiffeo _).smoothAt,
      square, ← (g.localDiffeo x).smoothAt.pullFrame_comp
        (localDiffeoAt_diffeo (A := ambientAtlas S) (B := ambientAtlas S) m.f _).smoothAt]
    apply pullFrame_mono (B := ambientAtlas S) (b := p.rep.frame)
    exact ContinuousLinearMap.ext fun v =>
      (p.rep.sheet.pushforward_frame_apply m.chart (x := g.f x) (by trivial) v).symm
  · intro x _
    change p.u (m.f.symm ((g.f ∘ g.diffeo h 1) x)) = p.u (g.f x)
    rw [square, comp_apply, m.f.symm_apply_apply]

end

lemma items_reparam {l r : List (Slot S)} (hl : ∀ i ∈ l, i.Fits a.time b.time)
    (hr : ∀ i ∈ r, i.Fits a.time b.time) (e : List.Forall₂ Slot.Reparam l r) :
    List.Forall₂ LabelledBall.Reparametrizes (g.items l) (g.items r) := by
  induction e with
  | nil => exact .nil
  | cons e _ ih =>
    obtain ⟨f, h, k⟩ := e
    rw [g.items_cons (hl _ (.head ..)), g.items_cons (hr _ (.head ..))]
    refine .cons ⟨?_, ?_, f, fun x => congrArg g.inv (h.boundary_eq x), ?_⟩
      (ih (fun _ hx => hl _ (.tail _ hx)) (fun _ hx => hr _ (.tail _ hx)))
    · rw [body, body, h.body]
    · rw [opening, opening, h.inside]
    · exact congrArg (fun i => (⟨i.link, i.deg, i.label⟩ : Label S.ballData)) k

lemma insert {p q : SeparatingCut.RelativeFilling a b} (h : RelativeFilling.PlugAt p q) :
    (g.diagram p).Insert (g.diagram q) := by
  have hp := p.valid.fits h.P.parent (by simp [h.first])
  let D : BallOperation S.ballData h.P.output := ⟨_, _, _, h.P.labels, h.P.ball⟩
  refine ⟨g.items h.l, g.items h.r, g.items h.P.children, (g.item h.P.parent hp).toInputBall,
    _, D, ?_, ?_, ?_, ?_, ?_⟩
  · change g.items _ = _
    rw [h.first,items_append,g.items_cons hp]
    rfl
  · change g.items _ = _
    rw [h.second, items_append, items_append, List.append_assoc]
  · apply g.forall₂_items
    · rw [show h.P.children = (List.finRange D.n).map
          h.P.child by simp [Substitution.children, D, List.finRange, comp_def]]
      rw [List.forall₂_map_right_iff, List.forall₂_same]
      exact fun _ _ _ => ⟨rfl, fun _ _ => .rfl⟩
    · exact fun i hi => q.valid.fits i (by simp [h.second, hi])
  · rw [opening]
    intro x hx
    apply pullFrame_mono (B := ambientAtlas S) (b := p.frame)
    exact h.unchange ⟨g.slab _, hx⟩
  · intro z hz
    refine (g.back_chart q.frame hp z (Metric.ball_subset_closedBall hz)).eq_of_nhds.trans ?_
    refine (pullFrame_mono (b' := h.P.insert.frame)
      (h.within.symm (show h.P.port.chart z ∈ _ from ⟨z, hz, rfl⟩))).trans ?_
    exact ContinuousLinearMap.ext (h.P.ball.surface.pushforward_frame_apply _
      (h.P.port.disk_subset_source (Metric.ball_subset_closedBall hz)))

variable {p q : PhasedFilling α β}

lemma keeps (e : p.AgreeOnSlab q) :
    (g.framedDiagram p).PhaseEqOnExterior (g.framedDiagram q) :=
  fun _ hx => e ((g.exterior_eq p.rep).le hx)

lemma frame_eq (e : EqOn p.rep.frame q.rep.frame (S.slab a.time b.time)) :
    (g.framedDiagram p).diagram.w = (g.framedDiagram q).diagram.w := by
  funext x
  apply pullFrame_mono (B := ambientAtlas S) (b := p.rep.frame)
  exact e (g.slab _)

open Skein.RelativeFilling.FreeModule

lemma respects_relation {V : Type} [AddCommGroup V] [Module ℂ V]
    (v : PhasedFilling α β → V) (hv : RespectsRelations g.framedDiagram v)
      (e : GeneratingRelation α β) :
    linearCombination v e.difference = 0 := by
  cases e with
  | @linearity c d p q r h e e' =>
    have hp := p.rep.valid.fits ⟨_, _, _, _⟩
      (h.first.symm ▸ List.mem_append_right _ (.head ..))
    rw [GeneratingRelation.difference, map_sub, map_add, map_smul, map_smul,
        linearCombination_basisVector, linearCombination_basisVector, linearCombination_basisVector,
        sub_eq_zero]
    refine hv.linearInLabel _ _ _ (g.items h.l) (g.items h.r) (g.hole h.port hp)
      _ _ h.x h.y c d (g.keeps e) (g.keeps e')
      (g.frame_eq h.fg) (g.frame_eq h.fk) ?_ ?_ ?_
    · change g.items _ = _
      rw [h.first,items_append,g.items_cons hp]
      rfl
    · change g.items _ = _
      rw [h.second, items_append, g.items_cons (i := ⟨_, _, _, h.x⟩) hp]
      rfl
    · change g.items _ = _
      rw [h.third, items_append, g.items_cons (i := ⟨_, _, _, h.y⟩) hp]
      rfl
  | @swap p q h e =>
    have hs := p.rep.valid.fits h.s (by simp [h.first])
    have ht := p.rep.valid.fits h.t (by simp [h.first])
    rw [GeneratingRelation.difference, map_sub, map_smul, linearCombination_basisVector,
        linearCombination_basisVector, sub_eq_zero]
    refine hv.gradedSwap _ _ (g.items h.l) (g.items h.r)
      (g.item _ hs) (g.item _ ht) (g.keeps e) (g.frame_eq h.fg) ?_ ?_
    · change g.items _ = _
      rw [h.first,items_append,g.items_cons hs,g.items_cons ht]
    · change g.items _ = _
      rw [h.second, items_append, g.items_cons ht, g.items_cons hs]
  | @reparametrize p q i f e =>
    rw [GeneratingRelation.difference, map_sub, linearCombination_basisVector,
        linearCombination_basisVector, sub_eq_zero]
    refine hv.reparametrize _ _ (g.keeps e)
      (g.items_reparam p.rep.valid.fits q.rep.valid.fits i.forall₂_reparametrized) (fun x hx => ?_)
    apply pullFrame_mono (B := ambientAtlas S) (b := p.rep.frame)
    exact f ((g.exterior_eq p.rep).le hx)
  | substitute h e =>
    rw [GeneratingRelation.difference, map_sub, linearCombination_basisVector,
        linearCombination_basisVector, sub_eq_zero]
    exact hv.insert _ _ (g.keeps e) (g.insert h)
  | isotopy p m h =>
    rw [GeneratingRelation.difference, map_sub, linearCombination_basisVector,
        linearCombination_basisVector, sub_eq_zero]
    exact hv.isotopy _ _ (g.moved h p)
  | @changePhase p q h =>
    rw [GeneratingRelation.difference, map_sub, linearCombination_basisVector,
        linearCombination_basisVector, sub_eq_zero]
    apply hv.phaseEquiv _ _ (congrArg g.diagram h.same)
    obtain ⟨K, hK, k⟩ := g.compact (fun x => h.θ x = 0) h.low h.high
    change PhaseEquivalentOn (g.diagram p.rep).exterior _ _
    rw [exterior_eq]
    exact ⟨h.θ ∘ g.f,
      h.regular.comp g.emb.continuous.continuousOn (fun _ => id),
      ⟨K, hK, fun x hx => by_contra fun i => hx (k x i)⟩,
      fun _ hx => h.eq hx⟩

lemma respects_pulled_relation {U V : Type} [AddCommGroup V] [Module ℂ V]
    (t : PhasedFilling α β → U) (form : U → PhasedDiagram .lifted S.ballData W)
    (eqn : form ∘ t = g.framedDiagram) (v : U → V) (hv : RespectsRelations form v)
      (e : GeneratingRelation α β) :
    linearCombination (v ∘ t) e.difference = 0 := by
  apply g.respects_relation
  rw [← eqn]
  exact ⟨fun _ _ => hv.isotopy _ _, fun _ _ => hv.phaseEquiv _ _,
    fun _ _ => hv.insert _ _, fun _ _ => hv.reparametrize _ _,
    fun _ _ => hv.gradedSwap _ _, fun _ _ _ => hv.linearInLabel _ _ _⟩

end SlabChart
end Excision.BoundaryComparison

end

end OAI.Geometry.ExoticSphere
