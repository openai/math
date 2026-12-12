import OAI.Geometry.Skein.BallGerm.GermComposition
import OAI.Geometry.Skein.CylinderMovie.MovieOperations
import OAI.Geometry.Skein.FramingTransport

/-!
Families of pictures determine movies with varying ends, including traces of paths and constant
movies.
-/

/-!
## Rolling basics and characterizing motion

Comparing movies with fixed ends/both varying.
-/

namespace OAI.Geometry.Skein.CylinderMovie

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

open Manifold.Gluing Manifold.Cutting Set Filter Function _root_.Topology _root_.Manifold
open Skein TangleCategory EnhancedSewing FramedFamily PhasedTangle BallGerm

variable {h : PhaseMode} {K : BallOperations}
variable {M N T : Manifold.Collars.CollaredPiece 2} {b : Background h M} {c : Background h N}
  {d : Background h T}
variable {k l : ℕ} {P : OpenManifold k} {Q : OpenManifold l} {s : Set P.X} {t : Set Q.X}
variable {B : Bool → Manifold.Collars.CollaredPiece 2} {e : ∀ i, Background h (B i)}
variable {x y z w : DecoratedTangle b}

lemma PictureFamily.const (a : Movie K x y) : PictureFamily P s (fun _ => a) where
  start := .const _
  finish := .const _
  regularFamily := a.admissible.const
  initialSlice := a.endCondition.initialSlice.mono fun _ h _ _ => h
  finalSlice := a.endCondition.finalSlice.mono fun _ h _ _ => h
  off := a.endCondition.off.mono fun _ h _ _ => h

section
variable {b b' : P.X → Background h M} {x y : ∀ p, DecoratedTangle (b p)}
  {x' y' : ∀ p, DecoratedTangle (b' p)}
variable {a : ∀ p, Movie K (x p) (y p)}

lemma PictureFamily.reparam (ha : PictureFamily P s a) {r : Q.X → P.X}
    (hr : SmoothChangeOn Q P t s r) : PictureFamily Q t (fun p => a (r p)) where
  start := ha.start.reparam hr
  finish := ha.finish.reparam hr
  regularFamily := ha.regularFamily.reparam hr
  initialSlice := ha.initialSlice.mono fun _ h p hp => h (r p) (hr.maps hp)
  finalSlice := ha.finalSlice.mono fun _ h p hp => h (r p) (hr.maps hp)
  off := ha.off.mono fun _ h p hp => h (r p) (hr.maps hp)

lemma PictureFamily.mono (ha : PictureFamily P s a) {s' : Set P.X} (hi : s' ⊆ s) :
    PictureFamily P s' a :=
  ha.reparam (r := id) ⟨hi, fun _ _ => smoothAt_id.smoothGermWithin⟩

/-- With the same varying ends, two rolling families agree off compact. -/
lemma PictureFamily.agree (ha : PictureFamily P s a) {a' : ∀ p, Movie K (x p) (y p)}
    (ha' : PictureFamily P s a') :
    ∀ᶠ z in cocompact (CylinderMovie.cylinder M).X, ∀ p ∈ s, (a p).val.field z =
      (a' p).val.field z :=
  three_ends.mpr
    ⟨(ha.initialSlice.and ha'.initialSlice).mono fun _ h z _ hp => (h.1 _ hp z).trans
        (h.2 _ hp z).symm,
     (ha.finalSlice.and ha'.finalSlice).mono fun _ h z _ hp => (h.1 _ hp z).trans (h.2 _ hp z).symm,
     (ha.off.and ha'.off).mono fun _ h z _ hp => (h.1 _ hp z).trans (h.2 _ hp z).symm⟩

lemma PictureFamily.compact_change (ha : PictureFamily P s a)
    {a' : ∀ p, Movie K (x p) (y p)}
    (hs : DiagramFamily h P s (fun p => ambientWeight (b p)) (fun p => (a' p).val))
    (he : ∀ᶠ z in cocompact (CylinderMovie.cylinder M).X, ∀ p ∈ s, (a' p).val.field z =
        (a p).val.field z) :
    PictureFamily P s a' := by
  obtain ⟨l, r, o⟩ := three_ends.mp he
  exact ⟨ha.start, ha.finish, hs,
    (l.and ha.initialSlice).mono fun _ h _ hp z => (h.1 z _ hp).trans (h.2 _ hp z),
    (r.and ha.finalSlice).mono fun _ h _ hp z => (h.1 z _ hp).trans (h.2 _ hp z),
    (o.and ha.off).mono fun _ h _ hp z => (h.1 z _ hp).trans (h.2 _ hp z)⟩

end

/-- Motion equals rolling at fixed ends. -/
lemma PictureFamily.motion {a : ℝ → Movie K x y} (ha : PictureFamily R unitIntervalSet a) :
    Motion h (ambientWeight b) (a 0).val (a 1).val :=
  ⟨_, rfl, rfl, ha.regularFamily, ha.agree (.const (a 0))⟩

lemma pictureFamily_motion_all {a g : Movie K x y}
    (hm : Motion h (ambientWeight b) a.val g.val) :
    ∃ k : ℝ → Movie K x y, k 0 = a ∧ k 1 = g ∧ PictureFamily R univ k := by
  obtain ⟨f, h₀, h₁, hf, hs⟩ := hm.all
  let k (t : ℝ) : Movie K x y :=
    ⟨f t, hf.admissible t trivial, (strip x y).change a.property.2 (hs.mono fun _ h => (h t).symm)⟩
  exact ⟨k, Subtype.ext h₀, Subtype.ext h₁,
    (PictureFamily.const a).compact_change hf (hs.mono fun _ h _ _ => h _)⟩

lemma motion_iff_pictureFamily {a g : Movie K x y} :
    Motion h (ambientWeight b) a.val g.val ↔
      ∃ k : ℝ → Movie K x y, k 0 = a ∧ k 1 = g ∧ PictureFamily R unitIntervalSet k := by
  constructor
  · intro h
    obtain ⟨k, l, r, h⟩ := pictureFamily_motion_all h
    exact ⟨k, l, r, h.mono (subset_univ _)⟩
  · rintro ⟨_, rfl, rfl, h⟩; exact h.motion

end

end OAI.Geometry.Skein.CylinderMovie

namespace OAI.Geometry.Skein.CylinderMovie

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

open Manifold.Gluing Manifold.Cutting Set Filter Function _root_.Topology _root_.Manifold
open Skein TangleCategory EnhancedSewing FramedFamily PhasedTangle BallGerm

variable {h : PhaseMode} {K : BallOperations}
variable {M N T : Manifold.Collars.CollaredPiece 2} {b : Background h M} {c : Background h N}
  {d : Background h T}
variable {k l : ℕ} {P : OpenManifold k} {Q : OpenManifold l} {s : Set P.X} {t : Set Q.X}
variable {B : Bool → Manifold.Collars.CollaredPiece 2} {e : ∀ i, Background h (B i)}
variable {x y z w : DecoratedTangle b}

/-- Rolling property on negatives. -/
structure MovieFamily (P : OpenManifold k) (s : Set P.X)
    {b : P.X → Background h M} (x y : ∀ p, DecoratedTangle (b p)) (a : P.X → Picture K M) :
      Prop where
  start : DecoratedTangleFamilyOn P s x
  finish : DecoratedTangleFamilyOn P s y
  regularFamily : DiagramFamily h P s (fun p => ambientWeight (b p)) a
  initialSlice : ∀ᶠ t in startFilter, ∀ p ∈ s, ∀ z, (a p).field (z, t) = still (x p) (z, t)
  finalSlice : ∀ᶠ t in endFilter, ∀ p ∈ s, ∀ z, (a p).field (z, t) = still (y p) (z, t)
  off : ∀ᶠ z in cocompact M.inside.X, ∀ p ∈ s, ∀ t, (a p).field (z, t) = still (x p) (z, t)

section
variable {b : P.X → Background h M} {x y : ∀ p, DecoratedTangle (b p)}
variable {a a' : P.X → Picture K M}

def MovieFamily.movie (ha : MovieFamily P s x y a) (p : P.X) (hp : p ∈ s) :
    Movie K (x p) (y p) :=
  ⟨a p, ha.regularFamily.admissible p hp, ha.initialSlice.mono (fun _ h => h _ hp),
    ha.finalSlice.mono (fun _ h => h _ hp), ha.off.mono (fun _ h => h _ hp)⟩

lemma MovieFamily.congr (ha : MovieFamily P s x y a) (eq : EqOn a a' s) :
    MovieFamily P s x y a' where
  start := ha.start
  finish := ha.finish
  regularFamily := ha.regularFamily.congr eq (fun _ _ => rfl)
  initialSlice := ha.initialSlice.mono fun _ h p hp => eq hp ▸ h p hp
  finalSlice := ha.finalSlice.mono fun _ h p hp => eq hp ▸ h p hp
  off := ha.off.mono fun _ h p hp => eq hp ▸ h p hp

lemma MovieFamily.with_off (ha : MovieFamily P s x y a) {z : ∀ p, DecoratedTangle (b p)}
    (hz : DecoratedTangleFamilyOn P s z) :
    ∀ᶠ q in cocompact M.inside.X, ∀ p ∈ s, ∀ t, (a p).field (q, t) = still (z p) (q, t) := by
  filter_upwards [ha.off, ha.start.agree hz] with q e h p hp t
  exact (e p hp t).trans (gaugePull_mono (h p hp))

lemma MovieFamily.agree (ha : MovieFamily P s x y a) {x' y' : ∀ p, DecoratedTangle (b p)}
    (ha' : MovieFamily P s x' y' a') :
    ∀ᶠ q in cocompact M.inside.X, ∀ p ∈ s, ∀ t, (a p).field (q, t) = (a' p).field (q, t) :=
  ((ha.with_off ha'.start).and ha'.off).mono fun _ h p hp t =>
    (h.1 p hp t).trans (h.2 p hp t).symm

variable {v : ∀ p, Movie K (x p) (y p)}

lemma PictureFamily.screen (h : PictureFamily P s v) :
    MovieFamily P s x y (fun p => (v p).val) :=
  ⟨h.start, h.finish, h.regularFamily, h.initialSlice, h.finalSlice, h.off⟩

lemma MovieFamily.toPictureFamily (h : MovieFamily P s x y (fun p => (v p).val)) :
    PictureFamily P s v :=
  ⟨h.start, h.finish, h.regularFamily, h.initialSlice, h.finalSlice, h.off⟩

end

lemma startFilter_tends : Tendsto Subtype.val startFilter (𝓝[unitIntervalSet] (0 : ℝ)) :=
  tendsto_nhdsWithin_iff.mpr
    ⟨tendsto_comap, Eventually.of_forall fun t => ⟨t.property.1.le, t.property.2.le⟩⟩

lemma endFilter_tends : Tendsto Subtype.val endFilter (𝓝[unitIntervalSet] (1 : ℝ)) :=
  tendsto_nhdsWithin_iff.mpr
    ⟨tendsto_comap, Eventually.of_forall fun t => ⟨t.property.1.le, t.property.2.le⟩⟩

lemma startFilter_near {p : OpenUnit → Prop} (h : ∀ᶠ t in startFilter, p t) :
    ∀ᶠ t in startFilter, ∀ᶠ u in 𝓝 t, p u := by
  obtain ⟨a, ha⟩ := eventually_startFilter.mp h
  exact eventually_startFilter.mpr ⟨a, fun t ht =>
    (show ∀ᶠ u in 𝓝 t, u < a from gt_mem_nhds ht).mono ha⟩

lemma endFilter_near {p : OpenUnit → Prop} (h : ∀ᶠ t in endFilter, p t) :
    ∀ᶠ t in endFilter, ∀ᶠ u in 𝓝 t, p u := by
  obtain ⟨a, ha⟩ := eventually_endFilter.mp h
  exact eventually_endFilter.mpr ⟨a, fun t ht =>
    (show ∀ᶠ u in 𝓝 t, a < u from lt_mem_nhds ht).mono ha⟩

structure MatchingEnds {X : Type*} (s : Set X) {Y : X → Type*}
    (f : ∀ p : X, ℝ → Y p) : Prop where
  left : ∀ᶠ t in 𝓝[unitIntervalSet] (0 : ℝ), ∀ p ∈ s, f p t = f p 0
  right : ∀ᶠ t in 𝓝[unitIntervalSet] (1 : ℝ), ∀ p ∈ s, f p t = f p 1

section
variable {X Z : Type*} {s : Set X} {Y : X → Type*} {f : ∀ p, ℝ → Y p}

lemma ConstantNearEnds.matchingEnds {g : ℝ → Z} (hg : ConstantNearEnds g) :
    MatchingEnds s (fun _ => g) :=
  ⟨hg.1.mono fun _ h _ _ => h, hg.2.mono fun _ h _ _ => h⟩

lemma MatchingEnds.map (hf : MatchingEnds s f) {Y' : X → Type*} (g : ∀ p, Y p → Y' p) :
    MatchingEnds s (fun p => g p ∘ f p) :=
  ⟨hf.left.mono fun _ h p hp => congrArg (g p) (h p hp),
   hf.right.mono fun _ h p hp => congrArg (g p) (h p hp)⟩

lemma MatchingEnds.transition (f : ∀ p, ℝ → Y p) : MatchingEnds s (fun p => f p ∘ transition) :=
  (constantNearEnds_transition id).matchingEnds.map f

lemma MatchingEnds.constant (x : ∀ p, Y p) : MatchingEnds s (fun p _ => x p) :=
  MatchingEnds.transition (fun p _ => x p)

end

lemma control_fst : SmoothChangeOn (P.prod R) P (s ×ˢ unitIntervalSet) s Prod.fst :=
  ⟨fun _ h => h.1, fun _ _ => smoothAt_fst.smoothGermWithin⟩

lemma control_snd : SmoothChangeOn (P.prod R) R (s ×ˢ unitIntervalSet) unitIntervalSet Prod.snd :=
  ⟨fun _ h => h.2, fun _ _ => smoothAt_snd.smoothGermWithin⟩

lemma control_zero :
    SmoothChangeOn P (P.prod R) s (s ×ˢ unitIntervalSet) (fun p => (p, (0 : ℝ))) :=
  ⟨fun _ h => ⟨h, le_rfl, zero_le_one⟩, fun _ _ => (smoothAt_id.pair
        (smoothAt_const _)).smoothGermWithin⟩

lemma control_one :
    SmoothChangeOn P (P.prod R) s (s ×ˢ unitIntervalSet) (fun p => (p, (1 : ℝ))) :=
  ⟨fun _ h => ⟨h, zero_le_one, le_rfl⟩, fun _ _ => (smoothAt_id.pair
        (smoothAt_const _)).smoothGermWithin⟩

lemma control_transition :
    SmoothChangeOn (P.prod R) (P.prod R) (s ×ˢ unitIntervalSet) (s ×ˢ unitIntervalSet)
      (fun z => (z.1, transition z.2)) :=
  let h := transition_change.comp (control_snd (P := P) (s := s))
  ⟨fun _ hz => ⟨hz.1, h.maps hz⟩, fun z hz => smoothAt_fst.smoothGermWithin.pair (h.smooth z hz)⟩

lemma control_open :
    SmoothChangeOn (P.prod openUnitInterval) (P.prod R) (Prod.fst ⁻¹' s) (s ×ˢ unitIntervalSet)
      (fun z => (z.1, z.2.val)) :=
  ⟨fun z h => ⟨h, z.2.property.1.le, z.2.property.2.le⟩,
    fun z _ => (smoothAt_fst.pair ((show LocalDiffeoAt openUnitInterval R Subtype.val
            z.2 from Manifold.Orientation.positive_pos_val.regular z.2).smoothAt.comp
      (A := P.prod openUnitInterval) (f := Prod.snd) (x := z) smoothAt_snd)).smoothGermWithin⟩

def ObjectPathWide (P : OpenManifold k) (s : Set P.X)
    {b : P.X → Background h M}
    {x y : ∀ p, DecoratedTangle (b p)}
    (j : ∀ p, ObjectPath (x p) (y p)) : Prop :=
  DecoratedTangleFamilyOn (P.prod R) (s ×ˢ unitIntervalSet) (fun z => (j z.1).curve z.2)

lemma ObjectPathWide.const (j : ObjectPath x y) : ObjectPathWide P s (fun _ => j) :=
  j.smoothFamily.reparam control_snd

section
variable {b : P.X → Background h M}
  {x y : ∀ p, DecoratedTangle (b p)} {j : ∀ p, ObjectPath (x p) (y p)}

lemma ObjectPathWide.wide (h : ObjectPathWide P s j) :
    DecoratedTangleFamilyOn (P.prod R) (s ×ˢ unitIntervalSet) (fun z => (j z.1).curve z.2) :=
  h

lemma ObjectPathWide.constant (hx : DecoratedTangleFamilyOn P s x) :
    ObjectPathWide P s (fun p => .constant (x p)) :=
  hx.reparam control_fst

lemma ObjectPathWide.start (h : ObjectPathWide P s j) : DecoratedTangleFamilyOn P s x :=
  (show (fun p => (j p).curve 0) = x from funext fun p => (j p).start) ▸
    h.wide.reparam control_zero

lemma ObjectPathWide.finish (h : ObjectPathWide P s j) : DecoratedTangleFamilyOn P s y :=
  (show (fun p => (j p).curve 1) = y from funext fun p => (j p).finish) ▸
    h.wide.reparam control_one

lemma ObjectPath.leftMatchingEnds (h : MatchingEnds s (fun p => (j p).curve)) :
    ∀ᶠ t : OpenUnit in startFilter, ∀ p ∈ s, (j p).curve t.val = x p :=
  (startFilter_tends.eventually h.left).mono fun _ h p hp => (h p hp).trans (j p).start

lemma ObjectPath.rightMatchingEnds (h : MatchingEnds s (fun p => (j p).curve)) :
    ∀ᶠ t : OpenUnit in endFilter, ∀ p ∈ s, (j p).curve t.val = y p :=
  (endFilter_tends.eventually h.right).mono fun _ h p hp => (h p hp).trans (j p).finish

end

def OperationPathWide (P : OpenManifold k) (s : Set P.X)
    {b : P.X → Background h M} {c : P.X → Background h N}
    {x y : ∀ p, Unary (b p) (c p)}
    (j : ∀ p, OperationPath (x p) (y p)) : Prop :=
  InsertionFamilyOn (P.prod R) (s ×ˢ unitIntervalSet) (fun z => (j z.1).curve z.2)

lemma OperationPathWide.const {x y : Unary b c} (j : OperationPath x y) :
    OperationPathWide P s (fun _ => j) :=
  j.smoothFamily.reparam control_snd

section
variable {b : P.X → Background h M} {c : P.X → Background h N}
  {x y : ∀ p, Unary (b p) (c p)} {j : ∀ p, OperationPath (x p) (y p)}

lemma OperationPathWide.wide (h : OperationPathWide P s j) :
    InsertionFamilyOn (P.prod R) (s ×ˢ unitIntervalSet) (fun z => (j z.1).curve z.2) :=
  h

lemma OperationPathWide.constant (hx : InsertionFamilyOn P s x) :
    OperationPathWide P s (fun p => .constant (x p)) :=
  hx.reparam control_fst

lemma OperationPathWide.start (h : OperationPathWide P s j) : InsertionFamilyOn P s x :=
  (show (fun p => (j p).curve 0) = x from funext fun p => (j p).start) ▸
    h.wide.reparam control_zero

lemma OperationPathWide.finish (h : OperationPathWide P s j) : InsertionFamilyOn P s y :=
  (show (fun p => (j p).curve 1) = y from funext fun p => (j p).finish) ▸
    h.wide.reparam control_one

lemma OperationPath.leftMatchingEnds (h : MatchingEnds s (fun p => (j p).curve)) :
    ∀ᶠ t : OpenUnit in startFilter, ∀ p ∈ s, (j p).curve t.val = x p :=
  (startFilter_tends.eventually h.left).mono fun _ h p hp => (h p hp).trans (j p).start

lemma OperationPath.rightMatchingEnds (h : MatchingEnds s (fun p => (j p).curve)) :
    ∀ᶠ t : OpenUnit in endFilter, ∀ p ∈ s, (j p).curve t.val = y p :=
  (endFilter_tends.eventually h.right).mono fun _ h p hp => (h p hp).trans (j p).finish

end

section
variable {b : P.X → Background h M} {c : P.X → Background h N}
    {x y : ∀ p, DecoratedTangle (b p)} {F G : ∀ p, Unary (b p) (c p)}
    {j : ∀ p, ObjectPath (x p) (y p)} {r : ∀ p, OperationPath (F p) (G p)}

lemma ObjectPathWide.flattenEnds (hj : ObjectPathWide P s j) :
    ObjectPathWide P s (fun p => (j p).flattenEnds) :=
  hj.wide.reparam control_transition

lemma OperationPathWide.applyUnaryObjectPath [T2Space P.X] (hr : OperationPathWide P s r)
    (hj : ObjectPathWide P s j) (ks : IsCompact s) :
    ObjectPathWide P s (fun p => (r p).applyUnaryObjectPath (j p)) :=
  letI : T2Space (P.prod R).X := inferInstanceAs (T2Space (P.X × ℝ))
  hr.wide.insert_familyOn (Q := P.prod R) .refl (ks.prod isCompact_Icc)
    (fun z _ => (j z.1).curve z.2) (fun _ => hj.wide)

lemma OperationPathWide.onAct [T2Space P.X] (hr : OperationPathWide P s r)
    (hx : DecoratedTangleFamilyOn P s x) (ks : IsCompact s) :
    ObjectPathWide P s (fun p => (r p).onAct (x p)) :=
  hr.applyUnaryObjectPath (.constant hx) ks

lemma OperationPath.onAct_matchingEnds (hr : MatchingEnds s (fun p => (r p).curve))
    (x : ∀ p, DecoratedTangle (b p)) :
    MatchingEnds s (fun p => ((r p).onAct (x p)).curve) :=
  hr.map (fun p f => applyUnary f (x p))

end

/-- The negative sweeping given slices, uniquely determined. -/
def sweptPicture (K : BallOperations) (x : OpenUnit → DecoratedTangle b) : Picture K M :=
  ⟨sweepField openUnitInterval (fun t => (x t).field), []⟩

lemma sweptPicture_traces (K : BallOperations) (x : OpenUnit → DecoratedTangle b) :
    Traces x (sweptPicture K x) :=
  ⟨rfl, slice_sweepField (T := openUnitInterval) (fun t => (x t).field)⟩

lemma sweptPicture_const : sweptPicture K (fun _ => x) = constantPicture K x :=
  GermDiagram.ext (sweepField_const openUnitInterval x.field) rfl

lemma still_traces (K : BallOperations) (x : DecoratedTangle b) :
    Traces (fun _ => x) (constantPicture K x) :=
  sweptPicture_const ▸ sweptPicture_traces K (fun _ => x)

lemma Traces.eq_sweptPicture {j : OpenUnit → DecoratedTangle b} {a : Picture K M}
    (m : Traces j a) (ha : Admissible h (ambientWeight b) a) :
    a = sweptPicture K j := by
  refine GermDiagram.ext (funext fun z => Eq.symm ?_) m.pins
  have hz : z ∉ a.centers := by rw [GermDiagram.centers,m.pins,centers_nil]; exact notMem_empty z
  exact sweepField_unique_scalar (ha.phaseCompatible z hz).regularFrame
    (Eventually.of_forall fun _ => congrFun (m.slices _) _)
    ((j z.2).compatible z.1).regularFrame.surjective

lemma sweptPicture_still (K : BallOperations) {j : OpenUnit → DecoratedTangle b} {q t}
    (he : ∀ᶠ u in 𝓝 t, (j u).field q = x.field q) :
    (sweptPicture K j).field (q, t) = still x (q, t) := by
  have ht := he.self_of_nhds
  refine (sweepField_static ?_).trans (gaugePull_mono ht)
  change ((j t).field q).frame ≠ 0 → ∀ᶠ u in 𝓝 t, ((j u).field q).frame ≠ 0
  rw [ht]
  exact fun h => he.mono fun u hu => hu.symm ▸ h

lemma ObjectPathWide.screen (K : BallOperations)
    {b : P.X → Background h M} {x y : ∀ p, DecoratedTangle (b p)}
    {j : ∀ p, ObjectPath (x p) (y p)}
    (hj : ObjectPathWide P s j) (hb : MatchingEnds s (fun p => (j p).curve)) :
    MovieFamily P s x y (fun p => sweptPicture K (fun t => (j p).curve t.val)) where
  start := hj.start
  finish := hj.finish
  regularFamily := diagramFamily_mk CompatibleGerms.nil (fun p hp z _ =>
    ((hj.wide.reparam control_open).compatible ((p, z.2), z.1) hp).sweep hp)
  initialSlice := by
    filter_upwards [startFilter_near (ObjectPath.leftMatchingEnds hb)] with t ht p hp q
    exact sweptPicture_still K (ht.mono fun _ h => congrArg (fun x => x.field q) (h p hp))
  finalSlice := by
    filter_upwards [endFilter_near (ObjectPath.rightMatchingEnds hb)] with t ht p hp q
    exact sweptPicture_still K (ht.mono fun _ h => congrArg (fun x => x.field q) (h p hp))
  off := by
    filter_upwards [hj.wide.agree (hj.start.reparam control_fst)] with q h p hp t
    exact sweptPicture_still K (Eventually.of_forall fun u =>
      h (p, u.val) ⟨hp, u.property.1.le, u.property.2.le⟩)

lemma MovieFamily.constantPicture (K : BallOperations) {b : P.X → Background h M}
    {x : ∀ p, DecoratedTangle (b p)} (hx : DecoratedTangleFamilyOn P s x) :
    MovieFamily P s x x (fun p => constantPicture K (x p)) :=
  ((ObjectPathWide.constant hx).screen K (MatchingEnds.constant x)).congr fun _
    _ => sweptPicture_const

theorem actual_trace (K : BallOperations) (j : ObjectPath x y) (hj : ConstantNearEnds j.curve) :
    ∃! t : Movie K x y, Traces (j.curve ∘ Subtype.val) t.val :=
  ⟨((ObjectPathWide.const (P := R) (s := univ) j).screen K hj.matchingEnds).movie (0 : ℝ) trivial,
    sweptPicture_traces K _, fun a m => Subtype.ext (m.eq_sweptPicture a.admissible)⟩

theorem actual_idle (K : BallOperations) (x : DecoratedTangle b) :
    ∃ a : Movie K x x, a.val = constantPicture K x :=
  ⟨(MovieFamily.constantPicture (P := R) (s := univ) K (.const x)).movie (0 : ℝ) trivial, rfl⟩

variable [HasMovieOperations]

lemma ObjectPath.run_val (K : BallOperations) (j : ObjectPath x y) (hj : ConstantNearEnds j.curve) :
    (j.traceMovie K hj).val = sweptPicture K (j.curve ∘ Subtype.val) :=
  (j.run_spec K hj).eq_sweptPicture (j.traceMovie K hj).admissible

lemma run_constant (K : BallOperations) (x : DecoratedTangle b) :
    (ObjectPath.constant x).traceMovie K (ObjectPath.constant_constantNearEnds x) = idle K x :=
  Subtype.ext ((ObjectPath.run_val ..).trans sweptPicture_const)

variable {b : P.X → Background h M} {x y : ∀ p, DecoratedTangle (b p)}
    {j : ∀ p, ObjectPath (x p) (y p)}

lemma PictureFamily.run (K : BallOperations) (hs : ∀ p, ConstantNearEnds (j p).curve)
    (hj : ObjectPathWide P s j) (hb : MatchingEnds s (fun p => (j p).curve)) :
    PictureFamily P s (fun p => (j p).traceMovie K (hs p)) :=
  ((hj.screen K hb).congr fun _ _ => (ObjectPath.run_val ..).symm).toPictureFamily

lemma PictureFamily.trace (K : BallOperations) (hj : ObjectPathWide P s j) :
    PictureFamily P s (fun p => (j p).trace K) :=
  .run K (fun p => (j p).flattenEnds_constantNearEnds) hj.flattenEnds (MatchingEnds.transition _)

end

end OAI.Geometry.Skein.CylinderMovie
