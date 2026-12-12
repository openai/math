import OAI.Geometry.Skein.Collar.SmoothFamilies
import OAI.Geometry.Skein.CylinderFamilies

/-!
The collar and rectangle formulas for the field of a band placement agree.
-/

namespace OAI.Geometry.Skein.Collar

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Manifold.Cutting Set Filter Function _root_.Topology
open EnhancedSewing PhasedTangle FramedFamily
open OAI.Geometry.Skein.Cylinder hiding pushConfig
open scoped Classical

namespace FiberLabels
variable {L X G : Type} [AddCommGroup G] [Finite L]

lemma Consistent.telescope {r : FiberLabels L X} (h : r.Consistent) (inj : Injective r.height)
    (f : X → G) (g : L → G)
    {v : Set L} {x} (read : r.HasLabel v x) :
    f (r.outerLabel false) + (∑ᶠ l, (g l - f (r.inputLabel l false))) =
    f x + ∑ᶠ l, (g l - f (r.inputLabel l (decide (l ∈ v)))) := by
  let := Fintype.ofFinite L
  simp only [finsum_eq_sum_of_fintype]
  let δ (w : Set L) (l : L) := g l - f (r.inputLabel l (decide (l ∈ w)))
  let a := f (r.outerLabel false) + (∑ l, (g l - f (r.inputLabel l false)))
  suffices hv : ∃ y, r.HasLabel v y ∧ a = f y + ∑ l, δ v l by
    obtain ⟨y, b, e⟩ := hv
    rw [← h.uniq b read]
    exact e
  refine v.toFinite.induction_to (C := fun w =>
    ∃ y, r.HasLabel w y ∧ a = f y + ∑ l, δ w l) ∅ (empty_subset _) ?_ ?_
  · exact ⟨_, r.west, by simp [a, δ]⟩
  rintro w hw ⟨y, d, e⟩
  obtain ⟨j, hj⟩ := exists_of_ssubset hw
  obtain ⟨i, hi, min⟩ := (v \ w).exists_min_image r.height (toFinite _) ⟨j, hj⟩
  have E : w = {l | r.height l < r.height i} := Set.ext fun l =>
    ⟨fun hl => lt_of_not_ge fun g => hi.2 (d.lowerSet g hl),
     fun (hl : _ < _) => by_contradiction fun hn => hl.not_ge (min _ ⟨read.lowerSet hl.le hi.1, hn⟩)⟩
  have E' : insert i w = {l | r.height l ≤ r.height i} := by
    rw [E]; ext l
    change (l = i ∨ r.height l < r.height i) ↔ r.height l ≤ r.height i
    rw [le_iff_eq_or_lt, inj.eq_iff]
  refine ⟨i, hi, r.inputLabel i true, E'.symm ▸ r.after i, ?_⟩
  have hδ :
      ∑ l ∈ Finset.univ.erase i, δ (insert i w) l =
      ∑ l ∈ Finset.univ.erase i, δ w l := by
    apply Finset.sum_congr rfl
    intro l hl
    simp [δ, (Finset.mem_erase.mp hl).1]
  rw [e, h.uniq d (E.symm ▸ r.before i),
    ← Finset.add_sum_erase _ (δ w) (Finset.mem_univ i),
    ← Finset.add_sum_erase _ (δ (insert i w)) (Finset.mem_univ i), hδ]
  simp [δ, hi.2, ← add_assoc]

end FiberLabels

variable {h : PhaseMode} {ι : Type} {X : ι → Manifold.Collars.OrientedManifold 2}
  {Y : Manifold.Collars.OrientedManifold 2}
variable {a : ∀ i, BoundaryData h (bandRegion (X i))} {b : BoundaryData h (bandRegion Y)}

abbrev BoundaryData.edges (b : BoundaryData h (bandRegion Y)) :=
  Boundary.labels (b.sideLabels false) (b.sideLabels true)

structure BandPlacement (a : ∀ i, BoundaryData h (bandRegion (X i)))
    (b : BoundaryData h (bandRegion Y)) where
  rectangles (i : ι) : Rect (X i) Y
  disjoint_ranges : Pairwise fun i j => Disjoint (range (rectangles i).placement.f) (range (rectangles j).placement.f)
  flow (y) : (fiberLabels a b (fun i => (rectangles i).stroke) y).Consistent

namespace BandPlacement
variable (s : BandPlacement a b)

def compatibleEmbeddings : CompatibleEmbeddings a b := ⟨_, s.disjoint_ranges, s.flow⟩

abbrev embeddingFiber (y : Y.X) := s.compatibleEmbeddings.Fiber y

abbrev placementClass (y : Y.X) := s.compatibleEmbeddings.fiberLabels y

theorem preimage_inj {y} : Injective (Preimage.i : s.embeddingFiber y → ι) := by
  rintro ⟨i, x, hx⟩ ⟨_, x', hx'⟩ rfl
  obtain rfl := (s.rectangles i).map.inj (hx.trans hx'.symm)
  rfl

abbrev pull (y : Y.X) (t : ℝ) : Fiber Y.toOpenManifold → Fiber (infiniteCylinder Y) :=
  pullFiber _ Prod.fst (y, t)

private theorem pullFiber_post {m n} {A : OpenManifold m} {B : OpenManifold n}
    (e : OpenInclusion A B) (x) (p) :
    pullFiber A e.f x (e.push p (e.f x)) = p x :=
  (congrFun (gaugePull_one ..) x).trans (congrFun (OpenInclusion.pull_push ..) x)

private theorem ray_localDiffeo (y : Y.X) (t : ℝ) (p) :
    constantInTime p (y, t) = BandPlacement.pull y t (p y) :=
  (congrFun (gaugePull_one ..) _).symm

private theorem push_pull {U : Manifold.Collars.OrientedManifold 2} (R : Rect U Y) (p) (x : U.X)
    (t : ℝ) :
    R.push (constantInTime p) (R.map.f x, t) =
    BandPlacement.pull (R.map.f x) t (send (R.stroke.localDiffeo x) (p x)) := by
  obtain ⟨w, rfl⟩ : ∃ w, R.interval.f w = t := ⟨_, R.interval.f_inv _⟩
  apply pullFiber_injective (R.post.smoothAt (x, w)).bij.2
  rw [show (R.map.f x, R.interval.f w) = R.post.f (x, w) from rfl]
  rw [show R.push = R.post.push from rfl, pullFiber_post, ray_localDiffeo]
  erw [pullFiber_comp (R.post.smoothAt (x, w)).smoothAt smoothAt_fst,
    ← pullFiber_comp smoothAt_fst (R.stroke.localDiffeo x).smoothAt, pullFiber_send]

private theorem push_pin {y} (l : s.embeddingFiber y) (t : ℝ) (c : Bool) :
    (s.rectangles l.i).push (constantInTime (labelField ((a l.i).sideLabels c))) (y, t) =
    BandPlacement.pull y t ((s.placementClass y).inputLabel l c) := by
  rcases l with ⟨i, x, rfl⟩
  cases c <;> exact push_pull ..

variable (u : ∀ i, Field (infiniteCylinder (X i)))

abbrev castField := glueMarks (fun i => (a i).edges) b.edges s.rectangles 0 u

def passed (y : Y.X) (t : ℝ) : Set (s.embeddingFiber y) :=
  {l | ((s.placementClass y).height l : ℝ) ≤ t}

def delta (y : Y.X) (t : ℝ) (l : s.embeddingFiber y) :=
  (s.rectangles l.i).push (u l.i) (y, t) -
    BandPlacement.pull y t ((s.placementClass y).inputLabel l (decide (l ∈ s.passed y t)))

theorem sweep [Finite ι] {y : Y.X} {t : ℝ} {v}
    (hv : (s.placementClass y).HasLabel (s.passed y t) v) :
    s.castField u (y, t) = BandPlacement.pull y t v + ∑ᶠ l, s.delta u y t l := by
  have : Finite (s.embeddingFiber y) := s.compatibleEmbeddings.finite_embeddingFiber y
  refine Eq.trans ?_ ((s.compatibleEmbeddings.flow y).telescope s.compatibleEmbeddings.inj
      (BandPlacement.pull y t)
    (fun l => (s.rectangles l.i).push (u l.i) (y, t)) hv)
  let := Fintype.ofFinite (s.embeddingFiber y)
  let := Fintype.ofFinite ι
  simp only [castField, glueMarks, zero_add, finsum_eq_sum_of_fintype, Pi.add_apply,
      Finset.sum_apply]
  apply congrArg₂ (· + ·)
  · exact ray_localDiffeo ..
  symm
  apply Fintype.sum_of_injective Preimage.i (s.preimage_inj (y := y))
  · intro i hi
    apply OpenInclusion.push_off
    rintro ⟨x, hx⟩
    exact hi ⟨⟨i, x.1, congrArg Prod.fst hx⟩, rfl⟩
  · intro l
    rw [map_sub, Pi.sub_apply]
    exact congrArg (_ - ·) (s.push_pin l t false).symm

theorem passed_west (y : Y.X) {t : ℝ} (h : t ≤ -1) :
    s.passed y t = ∅ :=
  Set.ext fun l => iff_of_false (not_le_of_gt (h.trans_lt
        ((s.placementClass y).height l).property.1)) id

theorem passed_east (y : Y.X) {t : ℝ} (h : 1 ≤ t) :
    s.passed y t = univ :=
  Set.ext fun l => iff_of_true (le_trans (le_of_lt ((s.placementClass y).height l).property.2) h)
    trivial

theorem passed_pass (y : Y.X) (t : Band) :
    s.passed y t = s.compatibleEmbeddings.below y t :=
  Set.ext fun l => by
    change l.bandEmbedding.mapBand 0 ≤ t ↔ (_ ∨ _ ∧ false = false)
    rw [le_iff_lt_or_eq]
    simp

variable {u}
variable (hu : ∀ i, FixedEnds (a i).edges (u i))
include hu

theorem delta_zero {y} {t : ℝ} (l : s.embeddingFiber y)
    (hm : ∀ w, (l.bandEmbedding.mapBand w : ℝ) ≠ t) :
    s.delta u y t l = 0 := by
  obtain ⟨w, rfl⟩ : ∃ w, (s.rectangles l.i).interval.f w = t :=
    ⟨_, (s.rectangles l.i).interval.f_inv _⟩
  unfold delta
  rw [sub_eq_zero, ← s.push_pin]
  rcases l with ⟨i, x, rfl⟩
  apply (s.rectangles i).post.push_mono (x := (x, w))
  rcases le_or_gt w (-1) with h|h
  · rw [decide_eq_false]
    · exact west_eq (hu i) _ h
    · exact not_le_of_gt ((s.rectangles i).interval.mono (h.trans_lt (by norm_num : (-1 : ℝ) < 0)))
  · have h' : 1 ≤ w := le_of_not_gt fun hw => hm ⟨w, h, hw⟩ rfl
    rw [decide_eq_true]
    · exact east_eq (hu i) _ h'
    · exact ((s.rectangles i).interval.mono (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) h')).le

variable [Finite ι]

theorem sweep_gap {y} {t : ℝ} {v}
    (hm : ∀ (l : s.embeddingFiber y) w, (l.bandEmbedding.mapBand w : ℝ) ≠ t)
    (hv : (s.placementClass y).HasLabel (s.passed y t) v) :
    s.castField u (y, t) = BandPlacement.pull y t v := by
  rw [s.sweep u hv]
  simp only [fun l => s.delta_zero hu l (hm l), finsum_zero, add_zero]

theorem cast_rest : FixedEnds b.edges (s.castField u) := by
  constructor
  · rintro ⟨y, t⟩ ht
    apply s.sweep_gap hu (v := (s.placementClass y).outerLabel false)
    · intro l w; exact (ht.trans_lt (l.bandEmbedding.mapBand w).property.1).ne'
    · rw [s.passed_west y ht]; exact (s.placementClass y).west
  · rintro ⟨y, t⟩ ht
    apply s.sweep_gap hu (v := (s.placementClass y).outerLabel true)
    · intro l w; exact ((l.bandEmbedding.mapBand w).property.2.trans_le ht).ne
    · rw [s.passed_east y ht]; exact (s.placementClass y).east

omit hu [Finite ι] in
private theorem compose_ray (y : Y.X) (t : Band) (i) :
    pullFiber (TangleCategory.cylinder Y) bandIncl (y, t) (BandPlacement.pull y t i) =
    send ((bandRegion Y).localDiffeo (y, t)) (extendConstant (bandRegion Y).surface (y, t) i) := by
  refine Eq.trans (pullFiber_comp (bandIncl_here (y, t)).smoothAt smoothAt_fst i) ?_
  exact (send_id (A := TangleCategory.cylinder Y) (y, t) (extendConstant (bandRegion Y).surface
        (y, t) i)).symm

theorem cast_gap (z : (TangleCategory.cylinder Y).X) (h : z ∉ s.compatibleEmbeddings.covered) :
    restrictBand (s.castField u) z = s.compatibleEmbeddings.gapField z := by
  obtain ⟨y, t⟩ := z
  have gm : s.castField u (y, t) = BandPlacement.pull y t (s.compatibleEmbeddings.gapLabel y t) :=
    s.sweep_gap hu (fun l w e => s.compatibleEmbeddings.miss_preimage h l w (Subtype.ext e))
      (by rw [s.passed_pass]; exact s.compatibleEmbeddings.reads_gapLabel _ _)
  rw [restrictBand, ← gaugePull_one, look_apply]
  refine Eq.trans (congrArg (pullFiber (TangleCategory.cylinder Y) bandIncl (y, t)) gm) ?_
  exact (compose_ray y t _).trans (s.compatibleEmbeddings.gapField_slot y t).symm

theorem cast_preimage {y} (l : s.embeddingFiber y) (w : Band) :
    s.castField u (y, l.bandEmbedding.mapBand w) = (s.rectangles l.i).push (u l.i)
      (y, l.bandEmbedding.mapBand w) := by
  let t := l.bandEmbedding.mapBand w
  let c := l.bandEmbedding.activePlacement (side w)
  have he : s.passed y t = (s.placementClass y).cut (some l) c :=
    (s.passed_pass y t).trans (s.compatibleEmbeddings.below_in l w)
  have hr : (s.placementClass y).HasLabel (s.passed y t) ((s.placementClass y).inputLabel l c) :=
    ⟨some l, c, he, rfl⟩
  have ed : decide (l ∈ s.passed y t) = c := by
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq, he]
    cases c <;> simp [FiberLabels.cut]
  rw [s.sweep u hr, finsum_eq_single _ l, delta, ed, add_sub_cancel]
  intro m ne
  apply s.delta_zero hu
  intro w'
  rcases lt_or_gt_of_ne (s.compatibleEmbeddings.inj.ne ne) with h|h
  · exact ne_of_lt (s.compatibleEmbeddings.earlier h w' w)
  · exact ne_of_gt (s.compatibleEmbeddings.earlier h w w')

theorem cast_read (i : ι) :
    gaugePull (TangleCategory.cylinder (X i)) (s.rectangles i).placement.f 1
      (restrictBand (s.castField u)) = restrictBand (u i) := by
  funext z
  rw [look_apply, restrictBand, restrictBand, ← gaugePull_one, look_apply]
  erw [pullFiber_comp (place_here (s.rectangles i).placement z).smoothAt (bandIncl_here _).smoothAt]
  erw [← pullFiber_comp (bandIncl_here z).smoothAt ((s.rectangles i).post.smoothAt _).smoothAt]
  rw [← gaugePull_one, look_apply]
  apply congrArg (pullFiber (TangleCategory.cylinder _) bandIncl z)
  have h : s.castField u ((s.rectangles i).post.f (bandIncl z)) =
      (s.rectangles i).push (u i) ((s.rectangles i).post.f (bandIncl z)) :=
    s.cast_preimage hu (y := (s.rectangles i).map.f z.1) ⟨i, z.1, rfl⟩ z.2
  exact (congrArg (pullFiber _ (s.rectangles i).post.f (bandIncl z)) h).trans (pullFiber_post ..)

theorem cast_trim :
    restrictBand (s.castField u) = s.compatibleEmbeddings.actOnField
      (fun i => restrictBand (u i)) :=
  ((s.compatibleEmbeddings.actOnField_eq_iff ..).mpr ⟨s.cast_read hu, fun _ => s.cast_gap hu _⟩).symm

end BandPlacement

namespace BandPlacement
variable [Finite ι] (s : BandPlacement a b)

def forget : BandPlacement (fun i => (a i).forget) b.forget where
  rectangles := s.rectangles
  disjoint_ranges := s.disjoint_ranges
  flow := s.compatibleEmbeddings.forget.flow

private theorem copy {d : ∀ i, Background h (X i).cylinder} {c : Background h Y.cylinder}
    (hd : d = fun i => (a i).background) (hc : c = b.background)
    {o : Insertion d c} (e : HEq o s.compatibleEmbeddings.op) :
    (∀ i, o.placements i = (s.rectangles i).placement) ∧ o.gauges = 1 ∧
    (∀ u, (o.insert u).field = s.compatibleEmbeddings.actOnField (fun i => (u i).field)) ∧
    HEq o.forget s.forget.compatibleEmbeddings.op := by
  subst c d
  obtain rfl := eq_of_heq e
  exact ⟨fun _ => rfl, rfl, fun _ => rfl, heq_of_eq s.compatibleEmbeddings.op_forget.symm⟩

private theorem tagged
    (ha : ∀ i, (a i).edges.signature = (a i).background)
    (hb : b.edges.signature = b.background)
    {o : Insertion (fun i => (a i).edges.signature) b.edges.signature}
    (e : HEq o s.compatibleEmbeddings.op) :
    GluingFormula s.rectangles 0 o := by
  obtain ⟨he, hg, hact, _⟩ := s.copy (funext ha) hb e
  refine ⟨he, ?_, fun hu => s.cast_rest hu, ?_⟩
  · intro x
    refine fixedEnds_ext (o.insert x).flat.fixedEnds (s.cast_rest (fun i => (x i).flat.fixedEnds))
      ?_
    refine Eq.trans ?_ (s.cast_trim (fun i => (x i).flat.fixedEnds)).symm
    simp only [restrictBand_act, hact]
  · intro u hu i
    rw [he, hg]
    exact s.cast_read hu i

theorem heq_plays
    (ha : ∀ i, (a i).edges.signature = (a i).background)
    (hb : b.edges.signature = b.background)
    {o : Insertion (fun i => (a i).edges.signature) b.edges.signature}
    (ho : Realizes s.rectangles 0 o) :
    HEq o s.compatibleEmbeddings.op := by
  obtain ⟨p, e⟩ : ∃ p : Insertion (fun i => (a i).edges.signature) b.edges.signature,
      HEq p s.compatibleEmbeddings.op := by
    erw [funext ha, hb]
    exact ⟨_, .rfl⟩
  suffices h : Realizes s.rectangles 0 p by rwa [ho.unique h]
  refine ⟨s.tagged ha hb e, ?_⟩
  exact s.forget.tagged (fun i => congrArg Background.forget (ha i))
    (congrArg Background.forget hb) (s.copy (funext ha) hb e).2.2.2

end BandPlacement

theorem CompatibleEmbeddings.heq_plays [Finite ι] {p q : ∀ i, SurfacePoints h (X i)}
    {x y : SurfacePoints h Y}
    (r : CompatibleEmbeddings (fun i => intervalLabels (p i) (q i)) (intervalLabels x y))
    {t : ∀ i, Rect (X i) Y} (ht : ∀ i, r.embeddings i = (t i).stroke)
    {o : Insertion (fun i => (Boundary.labels (p i) (q i)).signature)
        (Boundary.labels x y).signature}
    (ho : Realizes t 0 o) :
    HEq r.op o := by
  obtain ⟨g, apart, flow⟩ := r
  obtain rfl : g = _ := funext ht
  let s : BandPlacement (fun i => intervalLabels (p i) (q i)) (intervalLabels x y) :=
    ⟨t, apart, flow⟩
  exact (s.heq_plays (fun _ => Boundary.labels_signature ..) (Boundary.labels_signature ..) ho).symm

end

end OAI.Geometry.Skein.Collar
