import OAI.Geometry.Skein.Sector.AngularCharts

/-!
Compatibility under rotation and subdivision of angular sectors gives a well-defined evaluation of a
tube filling.
-/

namespace OAI.Geometry.Skein.Sector.Meridian

open scoped ContDiff _root_.Manifold _root_.Topology Function Real
open Function Set Filter Manifold.PartialDiffeomorph
noncomputable section

namespace Transport
open Skein SeparatingCut Region Arc BoundaryLink
open scoped Arc
variable {S : Ambient} {T : FramedTube S.X} {R : ℝ} (h : R < 1)

include h in
lemma meridian_eq_image (x : Circle) : meridian T R x = standard T '' ({x} ×ˢ closedTube R) := by
  ext y; constructor
  · rintro ⟨e, m⟩; rw [closedRegion_eq_image] at e; obtain ⟨y, k, rfl⟩ := e; exact mem_image_of_mem _
      ⟨(faceAngle_standard _ (product_subset_source T h k)) ▸ (show _ from m), k.2⟩
  rintro ⟨y, p, rfl⟩
  have g := product_subset_source T h ⟨(show y.1 ∈ univ from trivial), p.2⟩
  exact ⟨(mem_closedRegion_iff T h g).mpr p.2, (faceAngle_standard T g).trans p.1⟩

-- Movement near angle cut under perturb of cut level.
include h in
lemma locally_disjoint_meridian (t s : ℝ) {K : Set S.X} (p : IsCompact K)
    (e : Disjoint K (meridian T R (Circle.exp (t+s)))) :
    ∀ᶠ w in 𝓝 s, Disjoint K (meridian T R (Circle.exp (t+w))) := by
  let V := faceAngle T '' (K ∩ closedRegion T R)
  have o : IsClosed V :=
    ((p.inter_right (compact_closedRegion T R h).isClosed).image_of_continuousOn
    (fun y hy => (((standard T).symm.continuousAt (closedRegion_subset_target T h hy.2)).fst).continuousWithinAt)).isClosed
  let g : Circle.exp (t+s)∈ Vᶜ := by rintro ⟨x,k,r⟩; exact Set.disjoint_left.mp e k.1 ⟨k.2,r⟩
  let C : Continuous (fun k : ℝ => Circle.exp (t+k)) :=
    Circle.exp.continuous.comp (continuous_const.add continuous_id)
  filter_upwards [C.continuousAt.eventually (o.isOpen_compl.mem_nhds g)] with w wh
  exact Set.disjoint_left.mpr (fun x r p => wh ⟨x, ⟨r, p.1⟩, p.2⟩)

abbrev CutAngle := (levels : Type)
-- Use physical pi shift only on second independent cut.

def mainArc (t s : CutAngle) : Arc :=
  ⟨t.val, Real.pi+s.val, by linarith [s.prop.1,t.prop.2,Real.two_le_pi],
    by linarith [t.prop.1,s.prop.2,Real.two_le_pi]⟩

def translateArc (r : ℝ) (J : Band) : Arc :=
  ⟨r+J.lo, r+J.hi, add_lt_add_right J.lt r,
    by linarith [J.left.1,J.right.2,Real.two_le_pi]⟩

variable {W : Band}

include h in
lemma sector_eq_union_meridians (W : Band) (t : ℝ) :
    closedSector T (translateArc t W) R = ⋃ s ∈ Icc W.lo W.hi, meridian T R (Circle.exp (t+s)) := by
  ext x; rw [mem_closedSector T h, mem_iUnion₂]; constructor
  · rintro ⟨x', s, u, k⟩
    obtain ⟨a, b⟩ := (show t+W.lo ≤ s ∧ s ≤ t+W.hi from u)
    exact ⟨s-t, ⟨by linarith, by linarith⟩, x', show faceAngle T x = _ by rw [← k]; congr 1; abel⟩
  rintro ⟨s, u, k⟩; refine ⟨k.1, t+s, ⟨by change t+ _ ≤ _; linarith [u.1], by change _ ≤ t+_; linarith [u.2]⟩,
    (show faceAngle T x = _ from k.2).symm⟩

include h in
lemma meridian_subset_sector (W : Band) (t : ℝ) {s} (u : s ∈ Icc W.lo W.hi) :
    meridian T R (Circle.exp (t+s)) ⊆ closedSector T (translateArc t W) R := by
  rw [sector_eq_union_meridians h]; intro x k; exact mem_iUnion₂.mpr ⟨s, u, k⟩

include h in
lemma disjoint_ordered_sectors (U V : Band) (k : U.hi < V.lo) (t : ℝ) :
    Disjoint (closedSector T (translateArc t U) R) (closedSector T (translateArc t V) R) := by
  rw [sector_eq_union_meridians h, sector_eq_union_meridians h, Set.disjoint_left]
  intro x m g
  obtain ⟨u, m, p⟩ := mem_iUnion₂.mp m
  obtain ⟨v, g, a⟩ := mem_iUnion₂.mp g
  have z : t+u ∈ Arc.angleDomain t :=
    ⟨by linarith [(U.levels m).1, Real.two_le_pi], by linarith [(U.levels m).2, Real.two_le_pi]⟩
  have w : t+v ∈ Arc.angleDomain t :=
    ⟨by linarith [(V.levels g).1, Real.two_le_pi], by linarith [(V.levels g).2, Real.two_le_pi]⟩
  have j : Circle.exp (t+u) = Circle.exp (t+v) := (show faceAngle T x = _ from p.2).symm.trans a.2
  have e :=
    (chart t).injOn_source (show t+u ∈ (chart t).source from z) (show t+v ∈ (chart t).source from w)
      j
  linarith [m.2, g.1]

include h in
lemma disjoint_opposite_sectors (U V : Band) :
    Disjoint (closedSector T (translateArc 0 U) R) (closedSector T (translateArc π V) R) := by
  rw [sector_eq_union_meridians h, sector_eq_union_meridians h, Set.disjoint_left]
  intro x q p
  obtain ⟨u, k, q⟩ := mem_iUnion₂.mp q
  obtain ⟨v, b, p⟩ := mem_iUnion₂.mp p
  have g : Circle.exp (0+u) = Circle.exp (Real.pi+v) :=
    (show faceAngle T x = _ from q.2).symm.trans p.2
  rw [zero_add] at g
  exact (mainArc ⟨u, U.levels k⟩ ⟨v, V.levels b⟩).endL_ne_endR g

private lemma exists_bands_both_sides {u : ℝ} (p : u ∈ levels) (k : ℝ → Prop)
    (j : ∀ᶠ y in 𝓝 u, k y) :
    (∃ K : Band, K.hi < u ∧ ∀ y ∈ Icc K.lo K.hi, k y) ∧
      ∃ K : Band, K.hi = u ∧ ∀ y ∈ Icc K.lo K.hi, k y := by
  obtain ⟨l,r,c,v⟩ := mem_nhds_iff_exists_Ioo_subset.mp (inter_mem (isOpen_Ioo.mem_nhds p) (show {y| k y}∈𝓝 u from j))
  obtain ⟨s, a, b⟩ := exists_between c.1
  obtain ⟨t, f, g⟩ := exists_between b
  have w : Icc s u ⊆ levels ∩ {y|k y} := (fun y m => v (show _ from ⟨a.trans_le m.1,m.2.trans_lt c.2⟩))
  have e : Icc s t ⊆ levels ∩ {y|k y} := (Icc_subset_Icc le_rfl g.le).trans w
  exact ⟨⟨⟨_, _, f, e.trans inter_subset_left⟩, g, fun _ i => (e i).2⟩,
    ⟨⟨_, _, b, w.trans inter_subset_left⟩, rfl, fun _ i => (w i).2⟩⟩

include h in
lemma exists_avoiding_band {K : Set S.X} (k : K.Finite) (t : ℝ) :
    ∃ U : Band, Disjoint K (closedSector T (translateArc t U) R) := by
  let f := fun s => Circle.exp (t+s); have u : InjOn f levels := by
    intro i p j q w
    apply add_left_cancel (a := t)
    apply (chart t).injOn_source _ _ w
    · exact (show t+_ ∈ Arc.angleDomain
          t from ⟨by linarith [p.1, Real.two_le_pi], by linarith [p.2, Real.two_le_pi]⟩)
    exact (show t+_ ∈ Arc.angleDomain
        t from ⟨by linarith [q.1, Real.two_le_pi], by linarith [q.2, Real.two_le_pi]⟩)
  have q : ¬(f '' levels) ⊆ faceAngle T '' K := fun q =>
    (Ioo_infinite (show (-1 : ℝ) < 1 by norm_num)|>.image u) ((k.image _).subset q)
  obtain ⟨_, ⟨s, p, rfl⟩, j⟩ := not_subset.mp q
  obtain ⟨U, _, m⟩ :=
    (exists_bands_both_sides p _ (locally_disjoint_meridian h t s k.isCompact (T := T)
          (Set.disjoint_left.mpr
    (fun x p q => j ⟨x, p, q.2⟩)))).2
  use U; rw [sector_eq_union_meridians h]; exact Set.disjoint_iUnion_right.mpr fun i => Set.disjoint_iUnion_right.mpr (m i)

include h in
lemma exists_earlier_disjoint_band {K : Set S.X} (w : IsCompact K) (t : ℝ) {U V : Band}
    (e : Disjoint K (closedSector T (translateArc t U) R)) (f : Disjoint K
        (closedSector T (translateArc t V) R)) :
    ∃ W : Band, Disjoint K (closedSector T (translateArc t W) R) ∧ W.hi < U.lo ∧ W.hi < V.lo := by
  wlog p : U.lo ≤ V.lo generalizing U V
  · obtain ⟨J, q, u, v⟩ := this f e (le_of_not_ge p); exact ⟨J, q, v, u⟩
  obtain ⟨W, v, x⟩ :=
    (exists_bands_both_sides U.left _ (locally_disjoint_meridian h t U.lo w
          (e.mono_right (meridian_subset_sector h U t U.leftMem)))).1
  refine ⟨W, ?_, v, v.trans_le p⟩
  rw [sector_eq_union_meridians h]; exact Set.disjoint_iUnion_right.mpr fun i => Set.disjoint_iUnion_right.mpr (x i)

include h in
lemma exists_disjoint_band {K : Set S.X} (w : IsCompact K) (t : ℝ) (s : CutAngle)
    (e : Disjoint K (meridian T R (Circle.exp (t+s)))) :
    ∃ W : Band, s.val ∈ Icc W.lo W.hi ∧ Disjoint K (closedSector T (translateArc t W) R) := by
  obtain ⟨W, v, x⟩ := (exists_bands_both_sides s.prop _ (locally_disjoint_meridian h t s w e)).2
  refine ⟨W, v ▸ W.rightMem, ?_⟩
  rw [sector_eq_union_meridians h]; exact Set.disjoint_iUnion_right.mpr fun i => Set.disjoint_iUnion_right.mpr (x i)

variable (R) in
@[ext] structure CutData where
  firstAngle : CutAngle
  secondAngle : CutAngle
  firstLink : BoundaryLink R
  secondLink : BoundaryLink R

namespace CutData

def arc (i : CutData R) := mainArc i.firstAngle i.secondAngle

end CutData

def cutSystem (T : FramedTube S.X) {R : ℝ} (h : R < 1) :
    CutSystem (tubeRegion T R h) (CutData R) (Band × Band) where
  leftPart i := sector T h i.arc.complement i.secondLink i.firstLink
  rightPart i := sector T h i.arc i.firstLink i.secondLink
  gluing i := i.arc.completes_complement.gluing h
  cutLocus s := closedSector T (translateArc 0 s.1) R ∪ closedSector T (translateArc π s.2) R
  closed s := ((translateArc 0 s.1).isCompact_closedSector T h).isClosed.union ((translateArc π s.2).isCompact_closedSector T h).isClosed

variable (T)
include h

lemma vacates {j} {D : Region.Filling (tubeRegion T R h)} : (cutSystem T h).AvoidsCut D j ↔
    Disjoint (bodies D.slots) (closedSector T (translateArc 0 j.1) R) ∧ Disjoint (bodies D.slots)
      (closedSector T (translateArc π j.2) R) :=
  Set.disjoint_union_right

lemma obstruct (i : CutData R) (k : Band × Band) (x : i.firstAngle.val ∈ Icc k.1.lo k.1.hi)
    (y : i.secondAngle.val ∈ Icc k.2.lo k.2.hi) :
    (cutSystem T h).Separates i k := by
  change openRegion T R \ (_ ∪ _) ⊆ openSector T i.arc.complement R ∪ openSector T i.arc R
  rw [openRegion_diff_meridians h i.arc.completes_complement]; apply sdiff_subset_sdiff Subset.rfl
  apply union_subset_union _ (meridian_subset_sector h k.2 π y)
  change meridian T R (Circle.exp i.firstAngle.val) ⊆ closedSector T (translateArc 0 k.1) R
  simpa only [zero_add] using (meridian_subset_sector (T := T) h k.1 0 x)

lemma admissible_of_prepared
    (ready : ∀ (F : Region.Filling (tubeRegion T R h)) (k : Band × Band),
      (cutSystem T h).AvoidsCut F k → Nonempty ((cutSystem T h).PreparedCut F k)) :
    (cutSystem T h).Admissible where
  prepare _ _ := ready _ _
  avoids F k := by
    obtain ⟨G, w⟩ := exists_avoiding_band (T := T) h k 0; obtain ⟨H, u⟩ := exists_avoiding_band (T := T) h k π
    exact ⟨(G, H), Set.disjoint_union_right.mpr ⟨w, u⟩⟩
  exposed {i} F u := by
    obtain ⟨a, b⟩ := (splits_at_angles h i.arc.completes_complement F).mp u
    have j : Disjoint (bodies F.slots) (meridian T R (Circle.exp (0+i.firstAngle.val))) := by rw [zero_add]; exact a.avoids
    obtain ⟨J, t, q⟩ := exists_disjoint_band h (bodies_compact _) 0 i.firstAngle j
    obtain ⟨W, s, r⟩ := exists_disjoint_band h (bodies_compact _) π i.secondAngle b.avoids
    exact ⟨(J, W), Set.disjoint_union_right.mpr ⟨q, r⟩, obstruct T h i _ t s⟩
  spare F p t := by
    rename_i k j
    obtain ⟨A, B⟩ := Set.disjoint_union_right.mp (show Disjoint _ (_ ∪_) from p)
    obtain ⟨U, V⟩ := Set.disjoint_union_right.mp (show Disjoint _ (_ ∪_) from t)
    obtain ⟨X, x, α, β⟩ := exists_earlier_disjoint_band h (bodies_compact F.slots) 0 A U
    obtain ⟨Z, z, δ, γ⟩ := exists_earlier_disjoint_band h (bodies_compact F.slots) π B V
    have e (l : Band × Band) (i : X.hi < l.1.lo) (j : Z.hi < l.2.lo) :
        Disjoint ((cutSystem T h).cutLocus (X, Z)) ((cutSystem T h).cutLocus l) := by
      refine Set.disjoint_union_left.mpr ⟨Set.disjoint_union_right.mpr ⟨?_, ?_⟩,
          Set.disjoint_union_right.mpr ⟨?_, ?_⟩⟩
      exacts [disjoint_ordered_sectors h X l.1 i _, disjoint_opposite_sectors h X l.2, (disjoint_opposite_sectors h l.1 Z).symm, disjoint_ordered_sectors h Z l.2 j π]
    refine ⟨(X, Z), Set.disjoint_union_right.mpr ⟨x, z⟩, e k α δ, e j β γ⟩

end Transport

end

end OAI.Geometry.Skein.Sector.Meridian

namespace OAI.Geometry.Skein.Sector.Meridian.Transport

open scoped ContDiff _root_.Manifold _root_.Topology Function Real
open Function Set Filter Manifold.PartialDiffeomorph
noncomputable section

open Skein SeparatingCut Region Arc BoundaryLink
open SeparatingCut.Straightening
open scoped Arc SeparatingCut.Straightening
variable {S : Ambient} {T : FramedTube S.X} {R : ℝ} {h : R < 1}
variable (F : Region.Filling (tubeRegion T R h)) (s : Arc) {t : ℝ}

namespace TransverseCut

private abbrev closedProduct (u : Arc) (R : ℝ) := (u.extent ×ˢ closedTube R)

lemma open_subset_closed (t : Arc) : t.extent ×ˢ openTube R ⊆ TransverseCut.closedProduct t R :=
  Set.prod_mono Subset.rfl (openTube_subset_closedTube R)

lemma mem_openRegion {z} (e : z ∈ s.extent ×ˢ openTube R) : s.path T z ∈ openRegion T R := by
  rw [openRegion_eq_image]; exact mem_image_of_mem (standard T) (show (Circle.exp z.1, z.2) ∈ _ from ⟨trivial, e.2⟩)

include h in
lemma meridian_eq_image (s : Arc) (t : ℝ) :
    meridian T R (Circle.exp t) = s.path T '' ({t} ×ˢ closedTube R) := by
  rw [Transport.meridian_eq_image h]; ext x; constructor
  · rintro ⟨⟨p, q⟩, ⟨u, m⟩, rfl⟩
    cases show Circle.exp t = p from (show p = Circle.exp t from u).symm
    exact ⟨(t, q), ⟨rfl, m⟩, rfl⟩
  rintro ⟨⟨p, q⟩, ⟨u, m⟩, rfl⟩
  obtain rfl : t = p := (show p = t from u).symm
  exact ⟨(Circle.exp t, q), ⟨rfl, m⟩, rfl⟩

def pulledBackSheet :=
  (F.sheet.pushforward (s.path T).symm).onOpen (univ ×ˢ openTube R)
    (isOpen_univ.prod (isOpen_openTube R))

lemma pullback_frame {p} (e : p ∈ TransverseCut.closedProduct s R) :
    (pulledBackSheet F s).frame =ᶠ[𝓝 p] FrameField.pull (ℝ×SolidTorusModel) (s.path T) F.frame := by
  let c := s.path T
  let D := F.sheet.pushforward c.symm
  have t {q} (k : q ∈ c.source) : D.frame q = FrameField.pull (ℝ×SolidTorusModel) c F.frame q :=
    F.sheet.pushforward_frame c.symm k
  let L := (univ : Set ℝ) ×ˢ openTube R
  let u : IsOpen L := isOpen_univ.prod (isOpen_openTube R)
  have g := s.path_source T h e
  by_cases i : p.2 ∈ openTube R
  · refine EventuallyEq.trans ?_ (eventuallyEq_of_mem ((s.path T).open_source.mem_nhds g)
        (fun _ v => t v))
    filter_upwards [u.mem_nhds (show p ∈ L from ⟨trivial, i⟩)] with y v; exact D.onOpen_frame L u v
  have r := F.collar (c p) (by
    refine ⟨(s.closedSector_subset_closedRegion T) ?_, ?_⟩
    · rw [s.closedSector_eq_image T]; exact mem_image_of_mem _ e
    exact mt (mem_openRegion_iff T h (p := (Circle.exp p.1, p.2)) g.2).1 i)
  filter_upwards [c.open_source.mem_nhds g, (c.continuousAt g).eventually r] with y a b
  by_cases j : y ∈ L; exact (D.onOpen_frame L u j).trans (t a)
  have k : F.frame (s.path T y) = 0 := b
  erw [FrameField.pull, k, ContinuousLinearMap.zero_comp]
  exact D.onOpen_frame_not L u j

lemma mem_pullback {p} (e : p ∈ TransverseCut.closedProduct s R) :
    p ∈ (pulledBackSheet F s).support ↔ s.path T p ∈ F.sheet.support := by
  have v := s.path_source T h e
  have t :
      (F.sheet.pushforward (s.path T).symm).frame p = FrameField.pull (ℝ × SolidTorusModel)
        (s.path T) F.frame p :=
    F.sheet.pushforward_frame _ v
  rw [← FramedSubmanifold.frame_ne, (pullback_frame F s e).self_of_nhds, ← t,
      FramedSubmanifold.frame_ne]
  exact F.sheet.mem_pushforward _ v

lemma mem_openTube {z} (i : z ∈ (pulledBackSheet F s).support) : z.2 ∈ openTube R := by
  rw [pulledBackSheet, FramedSubmanifold.onOpen_support] at i; exact i.1.2

include h in
lemma meridian_subset_sector {t : ℝ} (v : t ∈ s.extent) :
    meridian T R (Circle.exp t) ⊆ closedSector T s R :=
  fun x e => (mem_closedSector T h s).mpr ⟨e.1, (show faceAngle T x = Circle.exp t from e.2).symm ▸
      mem_image_of_mem _ v⟩

variable (u : Disjoint (bodies F.slots) (s.closedSector T R))
include u
lemma compact_pulledBackSheet :
    IsCompact ( (Prod.fst ⁻¹' s.extent) ∩ (pulledBackSheet F s).support ) := by
  let J := F.sheet.support ∩ s.closedSector T R
  have j : IsCompact J := by
    have e :
        J = F.sheet.support ∩ ((tubeRegion T R h).carrier \ holes F.slots) ∩
          s.closedSector T R := by
      ext x; exact ⟨fun k => ⟨⟨k.1, s.closedSector_subset_closedRegion T k.2, fun i => Set.disjoint_left.mp u (holes_subset _ i) k.2⟩, k.2⟩, fun k => ⟨k.1.1, k.2⟩⟩
    rw [e]; exact F.bound.inter_right (s.isCompact_closedSector T h).isClosed
  let D := s.path T
  have k {x} (k : x∈ TransverseCut.closedProduct s R) : D x∈ s.closedSector T R := by rw [s.closedSector_eq_image T]; exact mem_image_of_mem _ k
  have e {x} (v : x ∈ s.closedSector T R) :
      x ∈ D.target ∧ D.symm x ∈ TransverseCut.closedProduct s R := by
    rw [s.closedSector_eq_image T] at v; obtain ⟨x, q, rfl⟩ := v; rw [(s.path T).symm_apply_apply (s.path_source T h q)]; exact ⟨D.mem_target (s.path_source T h q), q⟩
  have a : ((Prod.fst ⁻¹' s.extent) ∩ (pulledBackSheet F s).support) = D.symm '' J := by
    ext x; constructor
    · intro v
      have t :=
        open_subset_closed s (show x ∈ _ from ⟨(show x.1 ∈ s.extent from v.1),
              mem_openTube F s v.2⟩)
      exact ⟨D x, ⟨(mem_pullback F s t).mp v.2, k t⟩, D.symm_apply_apply (s.path_source T h t)⟩
    rintro ⟨x, i, rfl⟩; obtain ⟨t, m⟩ := e i.2; exact ⟨m.1, (mem_pullback F s m).mpr
      ((D.apply_symm_apply t).symm ▸ i.1)⟩
  rw [a]; exact j.image_of_continuousOn (D.symm.continuousOn.mono fun x i => (e i.2).1)

lemma exists_transverse_angle :
    ∃ t ∈ s.interiorInterval, Straightening.RegularSlice (pulledBackSheet F s) t := by
  let D := pulledBackSheet F s
  let K := Prod.fst ⁻¹' s.extent ∩ D.support
  have v :=
    Straightening.critical_values_bound Prod.fst Straightening.TimeSpace.sm_fst (K := K)
      (compact_pulledBackSheet F s u) (p := D) inter_subset_right
  have d : (2 : ENNReal)/3 < Module.finrank ℝ ℝ := by
    rw [Module.finrank_self, ENNReal.div_lt_iff] <;> norm_num
  obtain ⟨t, a, r⟩ :=
    (dense_compl_of_dimH_lt_finrank (v.trans_lt d)).exists_mem_open isOpen_Ioo
      (nonempty_Ioo.mpr s.pos)
  refine ⟨t, r, ⟨fun y h => ?_, fun y h => ?_⟩⟩
  · by_contra w; exact a ⟨(t, y), ⟨⟨Ioo_subset_Icc_self r, h⟩, h, w⟩, rfl⟩
  filter_upwards [(compact_pulledBackSheet F s u).isClosed.isOpen_compl.mem_nhds
      (show (t, y) ∈ Kᶜ from fun q => h q.2),
    (continuousAt_fst (p := (t, y))).eventually (isOpen_Ioo.mem_nhds r)] with z k g
  exact fun i => k ⟨Ioo_subset_Icc_self g, i⟩

end TransverseCut

end

end OAI.Geometry.Skein.Sector.Meridian.Transport

namespace OAI.Geometry.Skein.Sector.Meridian.Transport

open scoped ContDiff _root_.Manifold _root_.Topology Function Real
open Function Set Filter Manifold.PartialDiffeomorph
noncomputable section

open Skein SeparatingCut Region Arc BoundaryLink Region.Filling SeparatingCut.Straightening
  SeparatingCut.FrameField
open scoped Arc SeparatingCut.Straightening
variable {S : Ambient} {T : FramedTube S.X} {R : ℝ} {h : R < 1}
variable {F : Region.Filling (tubeRegion T R h)} {m : PositiveDiffeomorph S} {A : Set S.X}
    {B : BoundaryLink R} {t : Circle}

lemma disjoint_after_push (w : Disjoint (SeparatingCut.bodies F.slots) A) {D : Set S.X}
    (e : m.SupportedIn D)
    (p : Disjoint A D) (q) : Disjoint (SeparatingCut.bodies (F.push m q).slots) A := by
  rw [push_slots, push_bodies, Set.disjoint_left]
  rintro _ ⟨x, l, rfl⟩ f
  exact Set.disjoint_left.mp w l ((m.f.injective (e.apply (Set.disjoint_left.mp p f))).symm ▸ f)

lemma parallelNear_push (z : ParallelNear h t F B) (e : m.SupportedIn A)
    (p : Disjoint (meridian T R t) A) (q : m.SupportedIn (tubeRegion T R h).freeRegion) :
      ParallelNear h t (F.push m q) B :=
  ⟨disjoint_after_push z.avoids e p _, fun _ d => (e.fixed (Set.disjoint_left.mp p d) F.sheet).trans
      (z.germ _ d)⟩

namespace TransverseCut
variable (F) (s : Arc) (k : Disjoint (SeparatingCut.bodies F.slots) (s.closedSector T R))

private lemma hasBoundaryGerm (B : BoundaryLink R) (t : ℝ) (r : t ∈ s.extent)
    (w : m.SupportedIn (tubeRegion T R h).freeRegion)
    (q : ∀ y ∈ closedTube R, FrameField.pull (ℝ×SolidTorusModel) (s.path T)
        ((F.push m w).frame) =ᶠ[𝓝 (t, y)] Straightening.TimeSpace.prod B.link.frame) :
    HasBoundaryGerm T (Circle.exp t) (F.push m w).sheet B := by
  rw [HasBoundaryGerm, TransverseCut.meridian_eq_image (h := h) s]
  rintro x ⟨⟨v, y⟩, ⟨p, l⟩, rfl⟩
  cases show t = v from (show v = t from p).symm
  have g := s.path_source T h (show (t, y) ∈ _ from ⟨r, l⟩)
  apply ((s.path T).eventually_iff_comp g).mpr
  filter_upwards [q y l, (s.path T).open_source.mem_nhds g] with z t a
  apply DFunLike.ext
  intro v; obtain ⟨b, rfl⟩ := ((s.path T).tangentIso a).surjective v
  rw [Straightening.TimeSpace.prod_formula] at t
  exact (DFunLike.congr_fun t b).trans (B.read_angle a b).symm

include k in
set_option maxHeartbeats 130000 in
lemma exists_product_boundary (t : ℝ) (p : t ∈ s.interiorInterval)
    (w : RegularSlice (pulledBackSheet F s) t) :
    ∃ (A : BoundaryLink R), A.link = w.strand ∧ ∃ (m : PositiveDiffeomorph S)
      (hs : m.IsotopicIn (s.closedSector T R ∩ openRegion T R)),
      ParallelNear h (Circle.exp t) (F.push m (show m.SupportedIn
            (tubeRegion T R h).freeRegion from hs.within.mono inter_subset_right)) A := by
  have r : t ∈ s.extent := Ioo_subset_Icc_self p
  let A : BoundaryLink R :=
    ⟨w.strand, fun x i => mem_openTube F s (z := (t, x)) ((w.strand_mem _).mp i), w.closed⟩
  obtain ⟨m, e, f, d, q⟩ :=
    realize_by_isotopy (V := openTube R) (s.path T) w ((open_subset_closed s).trans
        (s.path_source T h)) (Icc_mem_nhds p.1 p.2)
    isCompact_Icc A.compact (isOpen_openTube _) A.support_subset
  have v : m.IsotopicIn (s.closedSector T R ∩ openRegion T R) := e.mono (by rintro x ⟨y, i, rfl⟩; rw [s.closedSector_eq_image T]; exact ⟨mem_image_of_mem _ (open_subset_closed s i), mem_openRegion s i⟩)
  let b : m.SupportedIn (tubeRegion T R h).freeRegion := v.within.mono inter_subset_right
  have z : (F.push m b).frame = FrameField.pull AmbientSpace m.f.symm F.frame :=
    funext fun x => Filling.push_frame ..

  have m' : SeparatingCut.bodies (F.push m b).slots = SeparatingCut.bodies F.slots := by
    rw [Filling.push_slots, push_bodies, (show _ = _ from EqOn.image_eq (f₁ := (m.f : S.X → S.X))
          (f₂ := id) (s := SeparatingCut.bodies F.slots) ?_)]
    simp
    exact fun x i => v.within.apply (fun p => Set.disjoint_left.mp k i p.1)
  refine ⟨A, rfl, m, v, ?_, hasBoundaryGerm F s A t r b ?_⟩
  · change Disjoint (SeparatingCut.bodies (F.push m b).slots) _; rw [m']; exact k.mono_right (TransverseCut.meridian_subset_sector (h := h) s r)
  intro y l
  let c := s.path T
  have j := s.path_source T h (show (t, y) ∈ _ from ⟨r, l⟩)
  rw [z]
  calc
    _ =ᶠ[𝓝 (t, y)] FrameField.pull (ℝ×SolidTorusModel) (m.f.symm ∘ c) F.frame := pull_comp _ (.of m.f.symm.contMDiff) (chartSM _ j)
    _ =ᶠ[𝓝 (t, y)] FrameField.pull (ℝ×SolidTorusModel) (c ∘ Straightening.TimeSpace.tag f) F.frame := pull_congr _ _ (q _ j)
    _ =ᶠ[𝓝 (t, y)] FrameField.pull (ℝ×SolidTorusModel) (Straightening.TimeSpace.tag f) (FrameField.pull (ℝ×SolidTorusModel) c F.frame) :=
      (through _ (chartSM c j) (Straightening.TimeSpace.smooth_tag (d y).smoothNear) (d y).tag_id).symm
    _ =ᶠ[𝓝 (t, y)] FrameField.pull (ℝ×SolidTorusModel) (Straightening.TimeSpace.tag f) (pulledBackSheet F s).frame :=
      FrameField.pull_eventuallyEq _ (d y).tendsto (pullback_frame F s (by exact ⟨r, l⟩)).symm
    _ =ᶠ[𝓝 (t, y)] Straightening.TimeSpace.prod A.link.frame := (d y).pull

lemma exists_cut_in_band (r : ℝ) (W : Band) (k : Disjoint (SeparatingCut.bodies F.slots)
      ((translateArc r W).closedSector T R)) :
    ∃ (x : CutAngle), x.val ∈ Icc W.lo W.hi ∧ ∃ (m : PositiveDiffeomorph S)
      (e : m.IsotopicIn (closedSector T (translateArc r W) R ∩ openRegion T R))
      (B : BoundaryLink R),
      ParallelNear h (Circle.exp (r+x))
        (F.push m (show m.SupportedIn (tubeRegion T R h).freeRegion from e.within.mono
              inter_subset_right)) B := by
  obtain ⟨t, y, g⟩ := exists_transverse_angle F _ k; obtain ⟨A, _, c, j, v⟩ := exists_product_boundary F _ k t y g
  have d : t-r ∈ Icc W.lo W.hi := by
    change r + W.lo < t ∧ t < r+ W.hi at y; refine ⟨?_, ?_⟩ <;> linarith [y.1, y.2]
  exact ⟨⟨t-r, W.levels d⟩, d, c, j, A, (show t = r+(t-r) by ring) ▸ v⟩

end TransverseCut

lemma admissible_cutSystem (T : FramedTube S.X) {R : ℝ} (h : R < 1) :
    (cutSystem T h).Admissible := by
  apply admissible_of_prepared
  rintro F ⟨l, r⟩ u
  obtain ⟨a, b⟩ := (vacates _ _).1 u
  obtain ⟨x, d, m, v, B, p⟩ := TransverseCut.exists_cut_in_band F _ l a
  have e : m.SupportedIn (tubeRegion T R h).freeRegion := v.within.mono inter_subset_right
  let G := F.push m e
  have k : Disjoint (SeparatingCut.bodies G.slots) (closedSector T (translateArc π r) R) :=
    disjoint_after_push b v.within ((disjoint_opposite_sectors h l r).symm.mono_right inter_subset_left) _
  obtain ⟨y, t, n, w, D, q⟩ := TransverseCut.exists_cut_in_band G _ r k
  let i : CutData R := ⟨x, y, B, D⟩
  have l₁ : ParallelNear h i.arc.endL G B := by
    change ParallelNear h (Circle.exp x.val) G _;
    rw [zero_add] at p; exact p
  have u := parallelNear_push l₁ w.within ( (disjoint_opposite_sectors h l r).mono
    (show meridian T R i.arc.endL ⊆ closedSector T (translateArc 0 l) R by
      change meridian T R (Circle.exp x.val) ⊆ _
      simpa only [zero_add] using meridian_subset_sector (T := T) h l 0 d) inter_subset_left)
    (show n.SupportedIn (tubeRegion T R h).freeRegion from w.within.mono inter_subset_right)
  have z :
      (m.trans n).IsotopicIn ((tubeRegion T R h).freeRegion ∩ (cutSystem T h).cutLocus (l, r)) := by
    apply PositiveDiffeomorph.IsotopicIn.trans (v.mono ?_) (w.mono ?_)
    exact fun a p => ⟨p.2, Or.inl p.1⟩
    exact fun a p => ⟨p.2, Or.inr p.1⟩
  refine ⟨⟨i, obstruct T h i (l, r) d t, m.trans n, z, ?_⟩⟩
  rw [Filling.push_trans m n e F (show n.SupportedIn (tubeRegion T R h).freeRegion from w.within.mono inter_subset_right)]; exact
    (splits_at_angles h i.arc.completes_complement _).mpr (show _ ∧ ParallelNear h i.arc.endR _ D from ⟨u, q⟩)

end

end OAI.Geometry.Skein.Sector.Meridian.Transport

/-! This is one geometric descent theorem, independent of the intended character. -/

namespace OAI.Geometry.Skein.Sector.Meridian.Transport

open scoped ContDiff _root_.Manifold _root_.Topology Function Real
open Function Set Filter Manifold.PartialDiffeomorph
noncomputable section

open Skein SeparatingCut Region Arc BoundaryLink Region.Filling
open scoped Arc
variable {S : Ambient} {T : FramedTube S.X} {R : ℝ} {h : R < 1}

abbrev SectorModule (T : FramedTube S.X) {R : ℝ} (h : R < 1) :=
  fun u E D => SkeinModule (sector T h u E D)

variable {M : Type*} [AddCommGroup M] [Module ℂ M]

/-- The balances needed for the open arc pairings themselves (not a claim about a sewn/globally
evaluated class). -/
structure CyclicEvaluation (T : FramedTube S.X) (h : R < 1) (M : Type*) [AddCommGroup M]
    [Module ℂ M] where
  pair (u : Arc) (E D : BoundaryLink R) : SectorModule T h u.complement D E →ₗ[ℂ] SectorModule T h u E D →ₗ[ℂ] M
  rotate (u : Arc) (E D) (a : Region.Filling _) (b : Region.Filling (sector T h u E D)) :
    pair u E D a.cls b.cls = koszulSign (weight Slot.h a.slots) (weight Slot.h b.slots) •
      pair u.complement D E (b.recast (u.sector_complement_complement h T).symm).cls a.cls
  slide (a b c : Arc) (u : Concatenates a b c) (v : Concatenates b c.complement a.complement) (E D F : BoundaryLink R)
    (x : Region.Filling (sector T h c.complement F E)) (y : Region.Filling (sector T h b D F)) (z : Region.Filling (sector T h a E D)) :
    pair a E D ((v.sectorGluing h).glueFilling x y).cls z.cls = pair c E F x.cls ((u.sectorGluing h).glueFilling y z).cls

namespace CyclicEvaluation
variable (t : CyclicEvaluation T h M) {F : Region.Filling (tubeRegion T R h)}
    {a b c d : Arc} {E D X Y : BoundaryLink R}

def read {a : Arc} (F : Region.Filling (tubeRegion T R h)) (k : ParallelNear h a.endL F E)
    (u : ParallelNear h a.endR F D) :=
  (a.completes_complement.gluing h (E := E) (D := D)).evaluateSplit F
    ((splits_at_angles h a.completes_complement F).mpr ⟨k, u⟩) (t.pair a E D)

lemma rotate_cut (p : ParallelNear h a.endL F E) (q : ParallelNear h a.endR F D) :
    t.read F p q = t.read (a := a.complement) F q (a.completes_complement.closes ▸ p) := by
  exact evaluateSplit_swap _ _ (a.sector_complement_complement h T).symm _ _ (t.rotate a E D) F _ _

lemma extend (u : Concatenates a b c) (v : Concatenates b c.complement a.complement)
    (p : ParallelNear h a.endL F E) (q : ParallelNear h a.endR F D)
      (r : ParallelNear h c.endR F X) :
    t.read F p q = t.read F (u.left_end_eq ▸ p) r := by
  let J := a.completes_complement.gluing h (E := E) (D := D) (T := T); let K := c.completes_complement.gluing h (E := E) (D := X) (T := T)
  have i : J.SplitsAlong F := (splits_at_angles h a.completes_complement F).2 ⟨p, q⟩
  have w : K.SplitsAlong F := (splits_at_angles h c.completes_complement F).2 ⟨u.left_end_eq ▸ p, r⟩
  refine evaluateSplit_assoc (v.sectorGluing h) (u.sectorGluing h) J K F i w ?_ ?_ _ _
    (t.slide a b c u v E D X)
  · exact v.splits_at_middle h J.cover'.1 i.left q (u.right_end_eq.symm ▸ r)
      (a.completes_complement.closes ▸ p)
  exact u.splits_at_middle h K.cover'.2 w.right (u.left_end_eq ▸ p) q r

private lemma extend_of (k : a.lo = c.lo) (e : a.hi < c.hi)
    (p : ParallelNear h a.endL F E) (q : ParallelNear h a.endR F D)
    (v : ParallelNear h c.endL F X) (w : ParallelNear h c.endR F Y) :
    t.read (a := a) F p q = t.read (a := c) F v w := by
  have g : c.hi - a.hi < 2*π := by linarith [a.pos,c.short]
  let b : Arc := ⟨a.hi, c.hi, e, g⟩
  let u : Concatenates a b c := ⟨rfl, k, rfl⟩
  cases (boundaryGerm_unique h p.germ ((show ParallelNear h a.endL F X from u.left_end_eq.symm ▸ v).germ))
  exact t.extend u ⟨rfl, rfl, (show c.lo+_ = a.lo+_ from congrArg (· + _) k.symm)⟩ p q w

private lemma ext_arc (k : a.lo = c.lo) (e : a.hi = c.hi) : a = c := by
  cases a; cases c; cases k; cases e; rfl

lemma base_change (k : a.lo = c.lo)
    (p : ParallelNear h a.endL F E) (q : ParallelNear h a.endR F D)
    (v : ParallelNear h c.endL F X) (w : ParallelNear h c.endR F Y) :
    t.read (a := a) F p q = t.read (a := c) F v w := by
  rcases lt_trichotomy a.hi c.hi with r|r|r
  · exact t.extend_of k r p q v w
  · cases ext_arc k r; cases boundaryGerm_unique h p.germ v.germ; cases boundaryGerm_unique h q.germ w.germ; rfl
  exact (t.extend_of k.symm r v w p q).symm

lemma cut_independent (i j : CutData R)
    (p : ParallelNear h i.arc.endL F i.firstLink) (q : ParallelNear h i.arc.endR F i.secondLink)
    (v : ParallelNear h j.arc.endL F j.firstLink) (w : ParallelNear h j.arc.endR F j.secondLink) :
    t.read F p q = t.read F v w := by
  let a := mainArc i.firstAngle j.secondAngle
  calc
    _ = t.read (a := a) F (E := i.firstLink) (D := j.secondLink) p w := t.base_change (a := i.arc) (c := a) rfl p q p w
    _ = t.read (a := a.complement) F (E := j.secondLink) (D := i.firstLink) w (a.completes_complement.closes ▸ (show ParallelNear h a.endL _ _ from p)) := t.rotate_cut (a := a) p w
    _ = t.read (a := j.arc.complement) F w (j.arc.completes_complement.closes ▸ v) := t.base_change (a := a.complement) (c := j.arc.complement) rfl _ _ _ _
    _ = _ := (t.rotate_cut v w).symm

def evaluationSystem : (cutSystem T h).CompatibleEvaluations M where
  evalPair i := t.pair i.arc i.firstLink i.secondLink
  independent := by
    intro x y F u v
    obtain ⟨a, b⟩ := (splits_at_angles h x.arc.completes_complement F).mp u
    obtain ⟨c, d⟩ := (splits_at_angles h y.arc.completes_complement F).mp v
    exact t.cut_independent x y a b c d

/-- Descent through the unlifted tube, on all resulting angles i. -/
def tubeMap : Filling.SkeinModule (tubeRegion T R h) →ₗ[ℂ] M :=
  t.evaluationSystem.inducedMap (admissible_cutSystem T h)

lemma tubeMap_sew (i : CutData R) (x y) :
    t.tubeMap ((cutSystem T h).gluing i |>.sewUnphased x y) =
      t.pair i.arc i.firstLink i.secondLink x y :=
  t.evaluationSystem.inducedMap_sew (admissible_cutSystem T h) i x y

end CyclicEvaluation

end

end OAI.Geometry.Skein.Sector.Meridian.Transport
