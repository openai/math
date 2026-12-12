import OAI.Geometry.DifferentialTopology.Surgery.WhitneyCharts

/-!
Use meridian tori and grope disk embeddings to separate sheets along disjoint framed Whitney bigons.
-/

namespace OAI.Geometry.DifferentialTopology.Surgery.Whitney

open Set Function Filter _root_.Topology TopologicalSpace Metric Module
open scoped ContDiff

noncomputable section

variable {M : Type}
 [TopologicalSpace M] [SmoothRetract M]

abbrev exterior(A B : Set M) := Aᶜ ∩ Bᶜ

abbrev exteriorImage(A B : Set M) (q : M→ComplexPlanePair) := q '' exterior A B

structure ExteriorChart(A B D : Set M) (q : M→ComplexPlanePair) : Prop where
 closed_left : IsClosed A
 closed_right : IsClosed B
 subset_left : D ⊆ A
 regular : InjectiveRegularOn q Aᶜ
 killsLoops : KillsLoops (exteriorImage A B q) (exteriorImage A B q)

variable {A B D : Set M} {q : M→ComplexPlanePair} {N : Type}
  {J : N→ComplexPlanePair→M}

namespace ExteriorChart
variable (h : ExteriorChart A B D q)
include h

lemma isOpen_exterior : IsOpen (exterior A B) :=
  h.closed_left.isOpen_compl.inter h.closed_right.isOpen_compl

lemma regular_exterior : InjectiveRegularOn q (exterior A B) := h.regular.mono inter_subset_left

lemma isOpen_image : IsOpen (exteriorImage A B q) := h.regular_exterior.image h.isOpen_exterior

lemma exists_partialHomeomorph [Nonempty M] : ∃ e : OpenPartialHomeomorph M ComplexPlanePair,
 e.source = exterior A B ∧ e.target = exteriorImage A B q ∧ ⇑e = q := by
 obtain ⟨e, s, rfl⟩ := h.regular_exterior.exists_partialHomeomorph h.isOpen_exterior
 exact ⟨e, s, by rw[exteriorImage, ←s, e.image_source_eq_target], rfl⟩

end ExteriorChart

structure FramedBigons (A B D : Set M) (q : M→ComplexPlanePair) (J : N→ComplexPlanePair→M) (r : ℝ)
    (U : Set ComplexPlanePair) :
    Prop where
 exterior : ExteriorChart A B D q
 pos : 0 < r
 contains : truncatedBigon r ⊆ U
 isOpen : IsOpen U
 bigons : BigonSystem A B D J U

 regular : ∀i, InjectiveRegularOn (J i) U
 untwisted : ∀i, Untwisted (q ∘ J i ∘ collarChart r)

def modelExterior(U:Set ComplexPlanePair):Set ComplexPlanePair:={x|x∈U∧¬UpperSheet x∧¬LowerSheet x}

variable {U : Set ComplexPlanePair} {r : ℝ}

lemma isOpen_modelExterior (v : IsOpen U) : IsOpen (modelExterior U) := by
 rw [show modelExterior U=U ∩ ({x|UpperSheet x}ᶜ ∩ {x|LowerSheet x}ᶜ) from rfl]
 exact v.inter (IsOpen.inter
   (isOpen_compl_iff.mpr <| IsClosed.inter
      (isClosed_eq (f := fun x : ComplexPlanePair => x.1.im) (g := fun _ => 1) (by fun_prop) continuous_const)
      (isClosed_eq (f:=fun x:ComplexPlanePair=>x.2.im) (g:=fun _=>0) (by fun_prop) continuous_const))
   (isOpen_compl_iff.mpr <| IsClosed.inter
      (isClosed_eq (f := fun x : ComplexPlanePair => x.1.im) (g := fun x => x.1.re^2) (by fun_prop) (by fun_prop))
      (isClosed_eq (f:=fun x:ComplexPlanePair=>x.2.re) (g:=fun _=>0) (by fun_prop) continuous_const)))

lemma truncatedBigon_modelExterior{z} (h : z ∈ truncatedBigon r) (w : z ∈ U) :
    z ∈ modelExterior U ↔ z ∈ Whitney.openCollar r := by
 rw[openCollar_side, and_iff_right h]
 exact ⟨fun v=>by_contra fun b=> (upper_or_lower_of_boundary <| (boundary_iff h).mpr b).elim v.2.1 v.2.2,
    fun v => ⟨w, interior_avoids_sheets v⟩⟩

namespace FramedBigons
variable (h : FramedBigons A B D q J r U) (i : N)
include h

lemma identifiesSheets {x} (e : x ∈ U) : IdentifiesSheets A B D (J i) x :=
 (h.bigons.adapted i).self_of_nhdsSet _ e

lemma mem_modelExterior_iff {x} (e : x ∈ U) :
    x ∈ modelExterior U ↔ J i x ∈ Whitney.exterior A B := by
  show (x ∈ U ∧ ¬UpperSheet x ∧ ¬LowerSheet x) ↔ J i x ∉ A ∧ J i x ∉ B
  rw [(h.identifiesSheets i e).1, (h.identifiesSheets i e).2.1, and_iff_right e]

lemma mem_exterior_iff {x} (e : x ∈ truncatedBigon r) :
    x ∈ Whitney.openCollar r ↔ J i x ∈ Whitney.exterior A B :=
  (truncatedBigon_modelExterior e (h.contains e)).symm.trans (h.mem_modelExterior_iff i
      (h.contains e))

lemma collar_subset_exterior : Whitney.openCollar r ⊆ modelExterior U :=
  fun _ j => (truncatedBigon_modelExterior j.1 (h.contains j.1)).mpr j

lemma mapsTo_exterior : MapsTo (J i) (modelExterior U) (Whitney.exterior A B) :=
  fun _ x => (h.mem_modelExterior_iff i x.1).mp x

lemma mapsTo_exteriorImage : MapsTo (q∘J i) (modelExterior U) (exteriorImage A B q) :=
   (mapsTo_image ..).comp (h.mapsTo_exterior i)

lemma regular_exterior : InjectiveRegularOn (q∘J i) (modelExterior U) :=
   ((h.regular i).mono (fun _ => And.left)).compWith h.exterior.regular_exterior
     (h.mapsTo_exterior i)

lemma apart_modelExterior : Pairwise (Disjoint on fun i => (q∘J i) '' modelExterior U) := by
  intro a b u
  apply disjoint_left.mpr
  rintro _ ⟨x, l, rfl⟩ ⟨y, r, t⟩

  exact disjoint_left.mp (h.bigons.disjoint u) ⟨x, l.1, rfl⟩
    ⟨y, r.1, h.exterior.regular_exterior.inj (h.mapsTo_exterior b r) (h.mapsTo_exterior a l) t⟩

lemma isOpen_compl_collar : IsOpen (exteriorImage A B q \ (q∘J i) '' Whitney.openCollar r) := by

 have j : Whitney.exterior A B \ J i '' truncatedBigon r = Whitney.exterior A B \ J i '' Whitney.openCollar r := by
   apply Subset.antisymm (sdiff_subset_sdiff Subset.rfl (image_mono sdiff_subset))
   rintro t ⟨m, u⟩
   exact ⟨m, fun ⟨x, w, e⟩ => u ⟨_, (h.mem_exterior_iff i w).mpr (e.symm ▸ m), e⟩⟩

 have o := h.exterior.isOpen_exterior.sdiff ((isCompact_truncatedBigon r).image_of_continuousOn
    ((h.regular i).cont.mono h.contains)).isClosed
 rw[j] at o
 have n : J i '' Whitney.openCollar r ⊆ Whitney.exterior A B := image_subset_iff.mpr
   ((h.mapsTo_exterior i).mono_left h.collar_subset_exterior)
 have := (h.exterior.regular_exterior.mono sdiff_subset).image o
 rw [h.exterior.regular_exterior.inj.image_sdiff, inter_eq_self_of_subset_right n,
     ←image_comp] at this
 exact this

lemma regular_on_collar(K : Set ComplexPlanePair) (e : K ⊆ Whitney.openCollar r) :
    InjectiveRegularOn (q∘J i) K :=
  (h.regular_exterior i).mono (e.trans h.collar_subset_exterior)

lemma rootCircle_in_collar : MapsTo (collarChart r) rootCircle (Whitney.openCollar r) := fun _ d =>
  (collarChart_openCollar h.pos).mpr ⟨(rootCircle_iff.mp d).1.ge, (rootCircle_iff.mp d).2⟩

def framedLoop : FramedLoop :=
    ⟨q∘J i ∘collarChart r, (injectiveRegularOn_collarChart h.pos rootCircle).compWith
        (h.regular_on_collar i _ Subset.rfl) h.rootCircle_in_collar, h.untwisted i⟩

lemma image_framedLoop : (h.framedLoop i).image = (q∘J i) '' (collarChart r '' rootCircle) :=
  image_comp (q ∘ J i) (collarChart r) _

lemma openCollar_root : (h.framedLoop i).image ⊆ (q∘J i) '' Whitney.openCollar r := by
 rw [h.image_framedLoop]
 exact image_mono (image_subset_iff.mpr h.rootCircle_in_collar)

lemma openCollar_eq :
   ((q∘J i) '' Whitney.openCollar r)\(h.framedLoop i).image =
     (q∘J i∘collarChart r) '' outsideCircle := by
 have t : _ ⊆ Whitney.openCollar r := image_subset_iff.mpr h.rootCircle_in_collar
 have m := (h.regular_on_collar i _ Subset.rfl).inj.image_sdiff (t := collarChart r '' rootCircle)
 rw [outer_openCollar h.pos, inter_eq_self_of_subset_right t] at m
 rw[h.image_framedLoop, ←m]
 exact (image_comp (q∘J i) _ _).symm

lemma collar_germ {z} (x : collarChart r z ∈ Whitney.openCollar r) :
   ∀ᶠy in 𝓝 z, (h.framedLoop i).chart y ∈ (q∘J i) '' Whitney.openCollar r ↔ 1 ≤ ‖y.1‖ ∧ y.2 =
     0 := by
 filter_upwards[((injectiveRegularOn_collarChart h.pos univ).smoothAt _ trivial).cont.eventually
      ((isOpen_modelExterior h.isOpen).eventually_mem <| h.collar_subset_exterior x)] with y m
 show (q∘J i) (collarChart r y) ∈ _ ↔ _
 rw[←collarChart_openCollar h.pos]
 exact ⟨fun ⟨u, t, e⟩ => ((h.regular_exterior i).inj (h.collar_subset_exterior t) m e) ▸ t,
     mem_image_of_mem _⟩

lemma injectiveRegularOn_outer :
    InjectiveRegularOn (q∘J i ∘collarChart r) outsideCircle :=
   (injectiveRegularOn_collarChart h.pos _).compWith (h.regular_on_collar i _ Subset.rfl) fun _ y =>
     (collarChart_openCollar h.pos).mpr ⟨y.1.le, y.2⟩

lemma outer_regularSheetAt{y} (e : y ∈ (h.framedLoop i).chart '' outsideCircle) :
    RegularSheetAt ((q∘J i) '' Whitney.openCollar r) y := by
 obtain ⟨z, t, rfl⟩ := e
 refine ⟨_, _, rfl, h.injectiveRegularOn_outer i |>.regularAt _ t, t.2, ?_⟩
 have u := h.collar_germ i ((collarChart_openCollar h.pos (x := z)).mpr ⟨t.1.le, t.2⟩)
 filter_upwards [u, continuousAt_fst.norm.eventually (lt_mem_nhds (show 1 < ‖z.1‖ from t.1))]
     with x v w using v.trans (and_iff_right w.le)

def exteriorCollar : ExteriorCollar (exteriorImage A B q) :=
 {root := h.framedLoop i
  collar := (q∘J i) '' Whitney.openCollar r
  contains := h.openCollar_root i
  subset := image_subset_iff.mpr ((h.mapsTo_exteriorImage i).mono_left h.collar_subset_exterior)
  isOpen_diff := h.isOpen_compl_collar i
  agrees := fun _ e => h.collar_germ i (h.rootCircle_in_collar e)
  regular := fun _ s => h.outer_regularSheetAt i ((h.openCollar_eq i).le s)
  preconnected := (h.openCollar_eq i).symm ▸ isPreconnected_outsideCircle.image _ (h.injectiveRegularOn_outer i).cont}

lemma disjoint_collars : Pairwise (Disjoint on fun i => (h.exteriorCollar i).collar) := fun _ _ t =>
   (h.apart_modelExterior t).mono (image_mono h.collar_subset_exterior)
     (image_mono h.collar_subset_exterior)

end FramedBigons

end

end OAI.Geometry.DifferentialTopology.Surgery.Whitney

namespace OAI.Geometry.DifferentialTopology.Surgery.Whitney

open Set Function Filter _root_.Topology TopologicalSpace Metric Module
open scoped ContDiff

noncomputable section

variable {M : Type}
 [TopologicalSpace M] [SmoothRetract M]

variable {N : Type}
 {A B D : Set M} {q : M→ComplexPlanePair}
 {J : N→ComplexPlanePair→M}
 {r : ℝ} {U : Set ComplexPlanePair}

namespace FramedBigons
variable (h : FramedBigons A B D q J r U) (i : N)

def cornerMap(q : M→ComplexPlanePair) (J : N→ComplexPlanePair→M) (i : N) : ChartMap :=
  q ∘ J i ∘ cornerChart true

include h
lemma corner_germ :
    ∀ᶠd in 𝓝[>] 0, MapsTo (cornerChart true) (puncturedBidisk d) (modelExterior U) ∧
       InjectiveRegularOn (cornerChart true) (puncturedBidisk d) ∧
     ∀x ∈ puncturedBidisk d, (cornerChart true x ∈ Whitney.openCollar r ↔ positiveRays x) ∧
       cornerChart true x ∉ collarChart r '' rootCircle := by

 obtain ⟨W, o, v, j⟩ :=
   (cornerChart_regularAt true).singleton.exists_open_extension isCompact_singleton

 have x : cornerChart true 0 ∈ U :=
   cornerChart_zero _ ▸ h.contains (boundary_truncatedBigon (vertex_mem _).1)
 filter_upwards [eventually_subset_nhds (o.mem_nhds (singleton_subset_iff.mp v)),
   eventually_on_bidisk ((cornerChart_regularAt true).smoothAt.cont.eventually <| h.isOpen.eventually_mem x),
   cornerChart_on_frontier true h.pos] with d z m k using
    ⟨fun _ a => ⟨m _ a, (k _ a).1, (k _ a).2.1⟩, j.mono z, fun _ a => (k _ a).2.2⟩

lemma mem_collarUnion_iff{x} (a : x ∈ modelExterior U) :
    ((q∘J i) x ∈ collarUnion h.exteriorCollar ↔ x ∈ Whitney.openCollar r) := by
 refine ⟨fun y => ?_, fun l => mem_iUnion.mpr ⟨i, x, l, rfl⟩⟩
 obtain ⟨j, z, m, e⟩ := mem_iUnion.mp y
 by_cases v : i = j
 · subst j
   exact ((h.regular_exterior i).inj (h.collar_subset_exterior m) a e) ▸ m
 exact (disjoint_left.mp (h.apart_modelExterior v) ⟨x, a, rfl⟩ ⟨z, h.collar_subset_exterior m,
       e⟩).elim

lemma boundary_mem_collar{x} (a : x ∈ Whitney.openCollar r) (b : x ∉ collarChart r '' rootCircle) :
    (q∘J i) x ∈ (h.exteriorCollar i).openCollar := by
 rw [show (h.exteriorCollar i).openCollar = (q∘J i∘collarChart r) ''
     outsideCircle from h.openCollar_eq i,
     show _∘_∘_ = _ from (comp_assoc q _ _).symm, image_comp]

 exact mem_image_of_mem _ <| (outer_openCollar h.pos).le ⟨a,b⟩

variable [Finite N][Nonempty M]

lemma cornerCharts : CornerCharts h.exteriorCollar (cornerMap q J) := by
 refine ⟨h.corner_germ.mono (fun _ ⟨m, s, v⟩ i =>
    ⟨s.compWith (h.regular_exterior i) m, fun _ a =>
      ⟨h.mapsTo_exteriorImage i (m a), (h.mem_collarUnion_iff i (m a)).trans (v _ a).1,
        fun u => h.boundary_mem_collar i ((v _ a).1.mpr u) (v _ a).2⟩⟩),
    h.corner_germ.mono (fun _ ⟨m, _, _⟩ _ _ n =>
      (h.apart_modelExterior n).mono
        (by dsimp only;rw[cornerMap,←comp_assoc,image_comp]; exact image_mono <|image_subset_iff.mpr m)
        (by dsimp only;rw[cornerMap,←comp_assoc,image_comp]; exact image_mono <|image_subset_iff.mpr m)),?_⟩

 obtain ⟨e, s, w, b⟩ := h.exterior.exists_partialHomeomorph
 intro K v k
 rw[←w] at v
 have c : IsClosed (e.symm '' K) :=
    (k.image_of_continuousOn <| e.continuousOn_symm.mono v).isClosed
 rw[eventually_all]
 intro i
 have j:cornerChart true 0∈Whitney.zeroSection boundary:= by rw[cornerChart_zero];exact (vertex_mem _).1
 have n : J i (cornerChart true 0) ∉ e.symm '' K := by
    rintro ⟨x, y, r⟩
    have g : J i (cornerChart true 0) ∈ Whitney.exterior A B := s ▸ r ▸ e.map_target (v y)
    exact ((h.mem_exterior_iff i (boundary_truncatedBigon j)).mpr g).2 j

 have : ContinuousAt (J i ∘ cornerChart true) 0 :=
    ((h.regular i).smoothAt _ (h.contains <| boundary_truncatedBigon j)).cont.comp (cornerChart_regularAt true).smoothAt.cont
 filter_upwards[h.corner_germ,eventually_on_bidisk <|this.eventually (c.isOpen_compl.eventually_mem n)]
   with d m a
 apply disjoint_left.mpr
 rintro _ ⟨x, y, rfl⟩ z
 exact a _ y ⟨_,
     z, by rw [cornerMap, ←b, comp_apply, e.left_inv (s.symm ▸ h.mapsTo_exterior i (m.1 y))]⟩

lemma hasMeridianTori : HasMeridianTori h.exteriorCollar :=
  h.cornerCharts.hasMeridianTori h.exterior.isOpen_image h.exterior.killsLoops h.disjoint_collars

end FramedBigons

end

end OAI.Geometry.DifferentialTopology.Surgery.Whitney

/-! Extension across the bigon. -/

namespace OAI.Geometry.DifferentialTopology.Surgery.Whitney

open Set Function Filter _root_.Topology TopologicalSpace Metric Module
open scoped ContDiff

noncomputable section

variable {M : Type}
 [TopologicalSpace M] [SmoothRetract M]

variable {N : Type}
 {A B D : Set M} {q : M→ComplexPlanePair}
 {J : N→ComplexPlanePair→M}
 {r : ℝ} {U : Set ComplexPlanePair}

namespace FramedBigons
variable (h : FramedBigons A B D q J r U)
include h

lemma extend_cap [Nonempty M]
    {i : N}{d : ComplexPlanePair≃ₜComplexPlanePair}
    (c : AgreesNearCircle d (h.framedLoop i).chart)
    (v : MapsTo (coreDisk d) (ball 0 1) (exteriorImage A B q)) :
    ∃H : ComplexPlanePair→M, H=ᶠ[𝓝ˢ (truncatedBigon r)] J i ∧ ∀z ∈ closedUnitDisk,
     LocalHomeoAt H (collarChart r (z, 0)) ∧ H (collarChart r (z, 0)) ∈ Whitney.exterior A B ∧
      q (H (collarChart r (z, 0))) = coreDisk d z := by
  obtain ⟨e, a, b, l⟩ := h.exterior.exists_partialHomeomorph
  let g : ComplexPlanePair→M := e.symm ∘ d ∘ collarCoords r
  have j :
      ∀x ∈ truncatedBigon r∩collarChart r '' Surgery.zeroSection closedUnitDisk, g=ᶠ[𝓝 x] J i := by
    rintro x ⟨u, y, ⟨n, w⟩, rfl⟩
    have f : y ∈ rootCircle := rootCircle_iff.mpr ⟨antisymm (mem_closedUnitDisk.mp n)
          ((collarChart_truncatedBigon h.pos).mp u).1, w⟩
    refine mem_of_superset ((smoothInverseAt_collarChart h.pos y).regularAt.image_mem_nhds
        (inter_mem (c.eventuallyEq_at f)
      <| ((smoothInverseAt_collarChart h.pos y).smoothAt.cont.eventually <|
          (isOpen_modelExterior h.isOpen).eventually_mem (h.collar_subset_exterior (h.rootCircle_in_collar f))))) ?_

    rintro _ ⟨z, ⟨u, t⟩, rfl⟩
    show e.symm (d (collarCoords r _)) = _
    change d z = q (J i (collarChart r z)) at u
    rw [collarCoords_collarChart h.pos, u, ←l, e.left_inv (a.symm ▸ h.mapsTo_exterior i t)]
  obtain ⟨H, L, R⟩ :=
    glue_germs (isCompact_truncatedBigon r)
      ((isCompact_zeroSection isCompact_closedUnitDisk).image_of_continuousOn
      (injectiveRegularOn_collarChart h.pos _).cont) (fun _ s => (j _ s).symm)
  refine ⟨_, L, fun z m => ?_⟩
  have u : d (z, 0) ∈ exteriorImage A B q := by
    rcases eq_or_lt_of_le (mem_closedUnitDisk.mp m) with t | t
    · have w : (z, 0) ∈ rootCircle := rootCircle_iff.mpr ⟨t, rfl⟩
      rw [c.eqOn w]; exact h.mapsTo_exteriorImage i (h.collar_subset_exterior (h.rootCircle_in_collar w))
    exact v (mem_ball_zero_iff.mpr t)
  have n := h.pos
  have r' : H=ᶠ[𝓝 (collarChart r (z, 0))] g :=
    R.filter_mono <| nhds_le_nhdsSet <| mem_image_of_mem _ ⟨m,rfl⟩

  have m : d (z, 0) ∈ e.target := b.symm ▸ u
  refine ⟨((smoothInverseAt_collarChart n (z, 0)).flip.regularAt.localHomeoAt.compWith
      (g := e.symm ∘ d) ?_).congr r', ?_⟩
  · rw[collarCoords_collarChart n]
    exact (localHomeoAt_of_homeomorph d _).compWith ⟨e.symm, m, EventuallyEq.rfl⟩
  rw [r'.eq_of_nhds]
  dsimp only [g, comp_apply]
  rw[collarCoords_collarChart n, ←l]
  exact ⟨a ▸ e.map_target m, e.right_inv m⟩

omit h in lemma mem_truncated_or_disk (p:0<r){x}(u:x∈Whitney.zeroSection bigon):
  x ∈ truncatedBigon r ∨ ∃z ∈ ball 0 1, collarChart r (z, 0) = x := by
 rw[←collarChart_bigon p] at u
 rcases u with h|⟨⟨z,w⟩,⟨i,m⟩,rfl⟩
 · exact .inl h
 obtain rfl : w = 0 := m
 rcases eq_or_lt_of_le (mem_closedUnitDisk.mp i) with e|e
 · exact .inl (collarChart_side p (rootCircle_iff.mpr ⟨e, rfl⟩))
 exact .inr ⟨z, mem_ball_zero_iff.mpr e, rfl⟩

variable [Finite N][Nonempty M]

lemma extend (b : GropeDiskEmbedding) :
    ∃H : N→ComplexPlanePair→M, BigonSystem A B D H (Whitney.zeroSection bigon) := by
 obtain ⟨d, a, L⟩ := h.hasMeridianTori.fill b
 choose H m w using fun i=>h.extend_cap (i:=i) (a i).1 <|
   ((a i).2.mono_right (show exteriorImage A B q\_ ⊆ exteriorImage A B q from sdiff_subset))
 have M(i){x}(s : x ∈ truncatedBigon r) : H i x = J i x := (m i).self_of_nhdsSet s
 have u(i)(x)(t : x ∈ Whitney.zeroSection bigon) :
    LocalHomeoAt (H i) x ∧ ∀ᶠy in 𝓝 x, IdentifiesSheets A B D (H i) y := by
   rcases mem_truncated_or_disk h.pos t with j|⟨z,b,rfl⟩

   · have v := (m i).filter_mono (nhds_le_nhdsSet j)
     refine ⟨((h.bigons.localHomeos i).localHomeoAt x (h.contains j)).congr v, ?_⟩
     filter_upwards[v, h.isOpen.eventually_mem (h.contains j)] with y b u
     unfold IdentifiesSheets;rw[b];exact h.identifiesSheets i u
   obtain ⟨d, y, -⟩ := w i z (ball_subset_closedBall b)
   refine ⟨d, ?_⟩
   filter_upwards[d.cont.eventually (h.exterior.isOpen_exterior.eventually_mem y),
       continuousAt_fst.eventually (isOpen_interior.eventually_mem <| collarChart_fst_mem (r:=r) (z,0))]
      with x u t
   exact ⟨iff_of_false u.1 (interior_avoids_sheets t).1, iff_of_false u.2
       (interior_avoids_sheets t).2,
      fun c => u.1 (h.exterior.subset_left c)⟩
 have k(i j : N){x}(t : x ∈ truncatedBigon r){z}(v : z ∈ ball 0 1) :
     H i x ≠ H j (collarChart r (z, 0)) := by
    rw[M i t]
    obtain ⟨e, l⟩ := (w j z (ball_subset_closedBall v)).2
    intro r'
    exact ((a j).2 v).2 <| mem_iUnion.mpr ⟨i,x,(h.mem_exterior_iff i t).mpr (r'.symm ▸ e),
        (congr_arg q r').trans l⟩

 have unique(i j : N){x y}(s : x ∈ Whitney.zeroSection bigon)(t : y ∈ Whitney.zeroSection bigon)(e :
       H i x = H j y) :
      i = j ∧ x = y := by
    rcases mem_truncated_or_disk h.pos s with l|⟨v,v1,rfl⟩ <;>
      rcases mem_truncated_or_disk h.pos t with g|⟨z,b,rfl⟩
    · rw[M i l, M j g] at e
      obtain rfl : i = j := by_contra fun n => disjoint_left.mp (h.bigons.disjoint n)
         ⟨_, h.contains l, e⟩ ⟨_, h.contains g, rfl⟩
      exact ⟨rfl, (h.bigons.localHomeos i).inj (h.contains l) (h.contains g) e⟩

    · exact (k i j l b e).elim
    · exact (k j i g v1 e.symm).elim
    have q := congr_arg q e
    rw [(w _ _ (ball_subset_closedBall v1)).2.2, (w _ _ (ball_subset_closedBall b)).2.2] at q
    obtain rfl : i = j := by_contra fun n => disjoint_left.mp (L n) ⟨_, v1, q⟩ ⟨_, b, rfl⟩
    exact ⟨rfl, congr_arg (collarChart r) ((d i).injective q)⟩
 refine ⟨H,
    fun i => ⟨fun x e => (u i x e).1, fun _ a _ b w => (unique i i a b w).2⟩,
    fun i => eventually_nhdsSet_iff_forall.mpr fun x s => (u i x s).2,
    ?_, h.bigons.covers_intersections.trans ?_⟩
 · refine fun _ _ n => disjoint_left.mpr ?_

   rintro _ ⟨x, u, rfl⟩ ⟨y, v, e⟩
   exact n (unique _ _ u v e.symm).1
 exact union_subset_union_right _ (iUnion_mono fun i => range_subset_iff.mpr fun x =>
     ⟨x,M i <| boundary_truncatedBigon (vertex_mem x).1⟩)

lemma separate_of_gropeDiskEmbedding [CompactSpace M] (b : GropeDiskEmbedding) :
    ∃k, SeparatesExcept A B D k :=
 let ⟨_, e⟩ := h.extend b;e.exists_separating_homeomorph

end FramedBigons

end

end OAI.Geometry.DifferentialTopology.Surgery.Whitney
