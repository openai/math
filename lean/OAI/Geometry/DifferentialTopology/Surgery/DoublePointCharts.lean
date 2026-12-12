import OAI.Geometry.DifferentialTopology.Surgery.DisjointFillings

/-!
Recenter a crossing chart along either sheet to choose disjoint filling neighborhoods near the
double points.
-/

/-! Two-sheet charts at ordinary double points. -/

namespace OAI.Geometry.DifferentialTopology.Surgery

open Set Function Filter _root_.Topology TopologicalSpace Metric Module
open scoped ContDiff

noncomputable section

namespace GropeFamily

variable {I : Type} {V : Set ComplexPlanePair} {G : GropeFamily I V} {d : G.TipIndex→ChartMap}

abbrev DoublePoint (G : GropeFamily I V) (d : G.TipIndex→ChartMap) := ↥(G.doublePoints d)

def translateBase (w : ℂ) : ComplexPlanePair→ComplexPlanePair := fun z => (w + z.1, z.2)

lemma regular_translateBase (w) (x) : RegularAt (translateBase w) x :=
  (show SmoothInverseAt (translateBase w) (translateBase (-w)) x from by
    refine ⟨⟨?_, ?_, Eventually.of_forall fun z => ?_⟩, Eventually.of_forall fun z => ?_⟩
    · unfold translateBase; fun_prop
    · unfold translateBase;fun_prop
    · simp [comp, translateBase]
    simp [comp, translateBase]).regularAt

structure DoublePointChart (G : GropeFamily I V) (d : G.TipIndex→ChartMap)
    (x : ComplexPlanePair) where
 left : G.TipIndex× ℂ
 right : G.TipIndex× ℂ
 left_mem : left ∈ indexedDisks univ
 right_mem : right ∈ indexedDisks univ
 left_ne_right : left ≠ right
 chart : ChartMap
 first_axis : ∀z, chart (z, 0) = coreDisk (d left.1) (left.2+z)
 second_axis : ∀z, chart (0, z) = coreDisk (d right.1) (right.2+z)
 center_eq : chart 0 = x
 domain : Set ComplexPlanePair
 isOpen : IsOpen domain
 zero_mem : (0 : ComplexPlanePair) ∈ domain
 regular : InjectiveRegularOn chart domain
 sheets_iff : ∀z ∈ domain, chart z ∈ V\G.support ∧ (chart z ∈ G.cappedSupport d ↔ z.1 = 0 ∨ z.2 = 0) ∧
      ∀r ∈ indexedDisks univ, diskMap d r = chart z→
        ((z.2 = 0 ∧ r = (left.1, left.2+z.1)) ∨ (z.1 = 0 ∧ r = (right.1, right.2+z.2)))

def OnFirstSheet (p j : G.TipIndex× ℂ) (z : ComplexPlanePair) : Prop :=
 z.2 = 0 ∧ j = (p.1, p.2+z.1)

def rev (z : ComplexPlanePair) : ComplexPlanePair := (z.2, z.1)

lemma on_firstSheet {χ : ChartMap}
   (a : RegularAt χ 0)
   {p : G.TipIndex× ℂ}{i : G.TipIndex}{x : ℂ}
   (n : (i, x) = p)
   (k : ∀w, χ (w, 0) = coreDisk (d p.1) (p.2+w)) :
   ∀ᶠzx in 𝓝 ((0 : ComplexPlanePair), x),
      coreDisk (d i) zx.2 = χ zx.1 → OnFirstSheet p (i, zx.2) zx.1 := by
 subst p
 obtain ⟨T, m, t⟩ := a.toImmersionAt.inj
 have g(w): χ (w-x,0)=coreDisk (d i) w:=by simpa using k (w-x)
 filter_upwards[continuousAt_fst.eventually m,
    (show Continuous (fun w : ComplexPlanePair× ℂ => (w.2-x, (0 : ℂ))) from by fun_prop).continuousAt.eventually
      (show T∈𝓝 (x-x,0) from by rw[sub_self];exact m)]
   with zx u v h
 have l : (zx.2-x, (0 : ℂ)) = zx.1 := t v u (Eq.trans (g _) h)
 exact ⟨l ▸ rfl, Prod.ext rfl (by rw[←l]; simp)⟩

lemma rev_regularAt (z) : RegularAt rev z :=
   (show SmoothInverseAt rev rev z from
    ⟨⟨by unfold rev; fun_prop, by unfold rev; fun_prop, Eventually.of_forall Prod.swap_swap⟩,
             Eventually.of_forall Prod.swap_swap⟩).regularAt

lemma GenericCaps.doublePointChart [Finite I] (h : G.GenericCaps d)
    (o : IsOpen V)(b : G.DoublePoint d) : Nonempty (DoublePointChart G d b.val) := by
 obtain ⟨p, t, q, u, n, e, g⟩ := b.property.1
 have j : b.val ∈ V\G.support := b.property.2
 have l := h.generic.ordinary t u n (e ▸ j) (e.trans g.symm)
 obtain ⟨φ, k, r, s⟩ := l.1.exists_common_chart (by simp)
 let χ := φ ∘ translateBase p.2 ∘ rev ∘ translateBase q.2 ∘ rev
 have a : RegularAt χ 0 := by
     exact ((((rev_regularAt _).compWith (regular_translateBase ..)).compWith
           (rev_regularAt _)).compWith (regular_translateBase ..)).compWith
       (show RegularAt φ (p.2+0, q.2+0) from by simpa)
 have rp(z):χ (z,0)=coreDisk (d p.1) (p.2+z):=by simp [χ,translateBase,rev,r]
 have rq(z):χ (0,z)=coreDisk (d q.1) (q.2+z):=by simp [χ,translateBase,rev,s]
 have E : χ 0 = b.val := by
   rw [←e]
   exact (rp 0).trans (by rw[add_zero];rfl)

 have c : ∀ᶠz in 𝓝 0, ∀(i : G.TipIndex)(x : ℂ), x ∈ closedUnitDisk→
     coreDisk (d i) x = χ z→ OnFirstSheet p (i, x) z ∨ OnFirstSheet q (i, x) (rev z) := by
    refine eventually_all.mpr fun i => (OAI.Topology.Compactness.eventually_forall_of_prod_nhds
        isCompact_closedUnitDisk) fun x hx => ?_
    by_cases w : coreDisk (d i) x = χ 0
    · rcases l.2 (i,x) ⟨trivial,hx⟩ (w.trans (E.trans e.symm)) with d|d
      · exact (on_firstSheet a d rp).mono fun _ b c => Or.inl (b c)
      have d1 := on_firstSheet ((rev_regularAt _).compWith a) d (χ := χ∘rev) rq
      have d2:ContinuousAt (fun z:ComplexPlanePair× ℂ=>(rev z.1,z.2)) (0,x):=by unfold rev;fun_prop
      exact (d2.eventually d1).mono fun _ b c => Or.inr (b c)
    filter_upwards[((h.generic.immersionAt (mem_univ i) hx).smoothAt.cont.comp (x := (0, x))
          (f := Prod.snd) continuousAt_snd).ne_iff_eventually_ne
         (a.smoothAt.cont.comp (x := (0, x)) (f := Prod.fst) continuousAt_fst) |>.mp w] using fun _ d x => (d x).elim
 obtain ⟨M, m, b1⟩ := a.toImmersionAt.inj
 obtain ⟨A, i, y, w⟩ := _root_.mem_nhds_iff.mp (inter_mem c (inter_mem m
     (inter_mem a.eventually
       (inter_mem (a.smoothAt.cont.eventually ((G.isOpen_diff o).eventually_mem (E.symm ▸ j)))
       (inter_mem
        ((continuous_const.add continuous_fst).tendsto (0 : ComplexPlanePair)
            (show closedUnitDisk∈𝓝 (p.2+0) from by rw[add_zero];exact closedUnitDisk_nhds (h.interior _ t (e ▸ j))))
        ((continuous_const.add continuous_snd).tendsto (0 : ComplexPlanePair)
            (show closedUnitDisk∈𝓝 (q.2+0) from by rw[add_zero];exact closedUnitDisk_nhds (h.interior _ u (g ▸ j)))))))))

 refine ⟨⟨p, q, t, u, n, χ, rp, rq, E, A, y, w, ⟨fun z j => (i j).2.2.1,
         b1.mono (fun _ j => (i j).2.1)⟩, ?_⟩⟩
 rintro ⟨u, v⟩ iz
 obtain ⟨c, _, _, b, ep, eq⟩ := i iz
 refine ⟨b, ⟨?_, ?_⟩, fun z m => c z.1 z.2 m.2⟩
 · rintro (h|⟨l,m,f⟩)
   · exact (b.2 h).elim
   exact ((c l.1 l.2 m.2 f).symm).imp And.left And.left
 · change u = 0 ∨ v = 0→_
   intro z; apply Or.inr
   rcases z with t|t
   · subst u; exact ⟨(q.1, q.2+v), ⟨trivial, eq⟩, (rq v).symm⟩
   subst v; exact ⟨(p.1, p.2+u), ⟨trivial, ep⟩, (rp u).symm⟩

namespace DoublePointChart
variable {x : ComplexPlanePair} (c : G.DoublePointChart d x)

lemma left_eq : diskMap d c.left = x := by
 refine Eq.trans ?_ c.center_eq; change coreDisk _ c.left.2 = c.chart (0, 0); rw[c.first_axis, add_zero]

include c
lemma center_mem : x ∈ G.cappedSupport d := Or.inr ⟨_, c.left_mem, c.left_eq⟩

def recenteredChart : ChartMap := d c.left.1 ∘ translateBase c.left.2

lemma thickeningAt (h : G.GenericCaps d) : ThickeningAt c.recenteredChart (coreDisk c.chart) 0 := by
 have u := h.generic.regular _ c.left_mem
 refine ⟨(regular_translateBase ..).compWith ?_, Eventually.of_forall
     fun z => (c.first_axis z).symm⟩
 simp [translateBase, u]

lemma avoids_support {z : ComplexPlanePair} (w : z ∈ c.domain) (n : z.1 ≠ 0) (r : 0 < z.2.re) :
 c.chart z ∉ G.cappedSupport d := mt (c.sheets_iff _ w).2.1.mp
   (not_or.mpr ⟨n, fun h => by simp [h] at r⟩)

lemma axis_mem {s : ℝ} (w : sndAxis s ∈ c.domain) : c.chart (sndAxis s) ∈ G.cappedSupport d :=
   (c.sheets_iff _ w).2.1.mpr (Or.inl rfl)

lemma mem_regularLocus {s : ℝ} (w : sndAxis s ∈ c.domain) (h : s ≠ 0) :
   c.chart (sndAxis s) ∈ regularSheetLocus (G.cappedSupport d) := by
 refine ⟨c.chart ∘ rev, (s, 0), rfl, (rev_regularAt _).compWith (c.regular.regularAt (sndAxis s) w),
     rfl, ?_⟩
 filter_upwards[(rev_regularAt _).smoothAt.cont.eventually (c.isOpen.eventually_mem w),
     continuousAt_fst.eventually (eventually_ne_nhds (Complex.ofReal_ne_zero.mpr h))]
    with z u n
 exact (c.sheets_iff _ u).2.1.trans (or_iff_left n)

lemma endpoint_ne {s : ℝ} (w : sndAxis s ∈ c.domain) (h : s ≠ 0) :
    c.chart (sndAxis s) ≠ x := fun t =>
   Complex.ofReal_ne_zero.mpr h (congr_arg Prod.snd (c.regular.inj w c.zero_mem
      (t.trans c.center_eq.symm)))

/-- Extension of the incident disk. -/
def segment(s : ℝ) : Set ComplexPlanePair := (fun z => c.chart (sndAxis (z*s))) '' timeInterval

omit c in
lemma continuous_sndAxis : Continuous sndAxis := by unfold sndAxis;fun_prop

structure ShortSegment (c : G.DoublePointChart d x) (s : ℝ) : Prop where
 pos : 0 < s
 mapsInto : ∀z ∈ timeInterval, sndAxis (z*s) ∈ c.domain
 killsNearbyLoops : KillsNearbyLoops V (c.segment s)

lemma exists_shortSegment {N : Set ComplexPlanePair} (n : N∈𝓝 x) (v : V∈𝓝 x) :
    ∃s, c.ShortSegment s ∧ c.segment s ⊆ N := by
 obtain ⟨U, y, p⟩ := exists_loop_trivial_nhds v
 have a : ∀ᶠs in 𝓝 (0 : ℝ), ∀z ∈ timeInterval,
   sndAxis (z*s) ∈ c.domain ∧ c.chart (sndAxis (z*s)) ∈ N∩U := by
  refine (OAI.Topology.Compactness.eventually_forall_of_prod_nhds isCompact_Icc) fun z _ => ?_
  have h : ∀ᶠw in 𝓝 (0 : ComplexPlanePair), w ∈ c.domain ∧ c.chart w ∈ N∩U := inter_mem
    (c.isOpen.mem_nhds c.zero_mem)
    ((c.regular.smoothAt _ c.zero_mem).cont <| by rw[c.center_eq];exact inter_mem n y)
  exact (show Continuous (fun u : ℝ×ℝ => sndAxis (u.2*u.1)) from continuous_sndAxis.comp
      (continuous_snd.mul continuous_fst)).tendsto (0,z) |>.eventually (by dsimp; rw[mul_zero,sndAxis_zero]; exact h)

 obtain ⟨s, f, g⟩ :=
   ((a.filter_mono (nhdsWithin_le_nhds (s := Ioi 0))).and self_mem_nhdsWithin).exists
 exact ⟨s, ⟨g, fun z h => (f z h).1, p.mono (image_subset_iff.mpr fun _ t => (f _ t).2.2)
   Subset.rfl⟩, image_subset_iff.mpr fun _ t => (f _ t).2.1⟩

variable {c} {s : ℝ} (q : (c : G.DoublePointChart d x).ShortSegment s)
include q
lemma ShortSegment.isCompact_segment : IsCompact (c.segment s) := by
 have r:Continuous (fun z=>sndAxis (z*s)):=by unfold sndAxis;fun_prop
 exact isCompact_Icc.image_of_continuousOn (c.regular.cont.comp r.continuousOn
   (show MapsTo _ timeInterval _ from fun _ i => q.mapsInto _ i))

lemma ShortSegment.subset_cappedSupport : c.segment s ⊆ G.cappedSupport d :=
   image_subset_iff.mpr fun _ k => c.axis_mem (q.mapsInto _ k)

lemma ShortSegment.disjoint_support : _root_.Disjoint (c.segment s) G.support :=
   disjoint_left.mpr (by rintro _ ⟨z, i, rfl⟩;exact (c.sheets_iff _ (q.mapsInto _ i)).1.2)

lemma ShortSegment.endpoint_mem_domain : sndAxis s ∈ c.domain := by
  simpa using q.mapsInto 1 one_mem_timeInterval

lemma ShortSegment.endpoint_regular : c.chart (sndAxis s) ∈ regularSheetLocus (G.cappedSupport d) :=
  c.mem_regularLocus q.endpoint_mem_domain q.pos.ne'

lemma ShortSegment.endpoint_ne_center : c.chart (sndAxis s) ≠ x :=
  c.endpoint_ne q.endpoint_mem_domain q.pos.ne'
omit q c
lemma endpoint_mem (c : G.DoublePointChart d x) (s) : c.chart (sndAxis s) ∈ c.segment s :=
  ⟨1, one_mem_timeInterval, by simp⟩

end DoublePointChart

end GropeFamily

end

end OAI.Geometry.DifferentialTopology.Surgery

namespace OAI.Geometry.DifferentialTopology.Surgery

open Set Function Filter _root_.Topology TopologicalSpace Metric Module
open scoped ContDiff

noncomputable section

lemma disjoint_open_supersets {X : Type}[TopologicalSpace X][T2Space X]
    {I : Type} [Finite I]
    {K : I→Set X}
    (c : ∀i, IsCompact (K i))
    (a : Pairwise (Disjoint on K)) :
    ∃O : I→Set X, (∀i, IsOpen (O i) ∧ K i ⊆ O i) ∧ Pairwise (Disjoint on O) := by
 have b : univ.PairwiseDisjoint (fun i => 𝓝ˢ (K i)) := fun _ _ _ _ n =>
    (SeparatedNhds.of_isCompact_isCompact (c _) (c _) (a n)).disjoint_nhdsSet
 obtain ⟨_, t, s⟩ := b.exists_mem_filter_basis finite_univ (fun _ => hasBasis_nhdsSet _)
 exact ⟨_, t, pairwise_univ.mp s⟩

variable {V W Y : Set ComplexPlanePair} {S : Set (Set ComplexPlanePair)}
variable {I : Type}

structure DisjointFillingRegions (V W : Set ComplexPlanePair) (S : Set (Set ComplexPlanePair))
    (L : I→Set ComplexPlanePair)
     (x : I→ComplexPlanePair) (Y : Set ComplexPlanePair)(K O : I→Set ComplexPlanePair) : Prop where
  mem : Y ∈ S
  fillings : ∀i, MeridianFilling V W (x i) (K i)
  contains : ∀i, L i ⊆ O i
  contains_fillings : ∀i, K i ⊆ O i
  isOpen : ∀i, IsOpen (O i)
  killsNearbyLoops : ∀i, KillsNearbyLoops V (O i)
  avoids : ∀i, Disjoint (O i) Y
  disjoint : Pairwise (Disjoint on O)

variable {L : I→Set ComplexPlanePair} {x : I→ComplexPlanePair}

lemma FinitelyFillable.exists_compatibleFilling [Finite I] (h : FillingRegions V W S)
    (p : FinitelyFillable V W S (regularSheetLocus W))
    (f : ∀i, x i ∈ regularSheetLocus W ∧ x i ∈ L i ∧ IsCompact (L i) ∧ KillsNearbyLoops V (L i) ∧
        L i ⊆ W)
    (a : Pairwise (Disjoint on L)) :
    ∃Y K O, DisjointFillingRegions V W S L x Y K O := by
 obtain ⟨Y, s, K, b⟩ := p _ (finite_range x) (range_subset_iff.mpr fun i => (f i).1)
 have t i := b.filling (x i) (mem_range_self _)
 let F i := L i ∪ K (x i)
 have r(i) : KillsNearbyLoops V (F i) := (t i).union (f i).2.2.2.2 (f i).2.2.1 (f i).2.2.2.1
 have d : Pairwise (fun i j => Disjoint (K (x i)) (L j)) := by
   refine fun i j n => disjoint_left.mpr fun _ g l => disjoint_left.mp (a n) (f i).2.1 ?_
   have w := mem_singleton_iff.mp ((t i).meets ⟨g, (f j).2.2.2.2 l⟩)
   exact w ▸ l
 have u := h.isOpen_compl _ s
 have l i : F i ⊆ V\Y := subset_sdiff.mpr ⟨(r i).subset, disjoint_union_left.mpr
    ⟨(h.disjoint _ s).mono_left (f i).2.2.2.2, b.avoids _ (mem_range_self _)⟩⟩
 obtain ⟨N, g, y⟩ := disjoint_open_supersets (K := F) (fun i => (f i).2.2.1.union (t i).compact)
     (fun {i j} n => disjoint_union_left.mpr
       ⟨disjoint_union_right.mpr ⟨a n, (d (Ne.symm n)).symm⟩,
        disjoint_union_right.mpr ⟨d n, b.disjoint (mem_range_self _) (mem_range_self _)
         (fun w => disjoint_left.mp (a n) (w ▸ (f i).2.1) (f j).2.1)⟩⟩)
 choose O c z k v q using fun i : I => (r i).exists_openNeighborhood ((g i).1.inter u) (subset_inter (g i).2 (l i))
 exact ⟨Y, _, O, s, t, fun _ => subset_union_left.trans (k _), fun _ => subset_union_right.trans
     (k _), z,
    (fun i => ⟨_, z i, Subset.rfl, v i, q i⟩), (fun i => disjoint_left.mpr fun _ h => (c _ h).2.2),
    fun {_ _} n => (y n).mono ((c _).trans inter_subset_left) ((c _).trans inter_subset_left)⟩

namespace GropeFamily

variable {G : GropeFamily I V} {d : G.TipIndex→ChartMap}

structure DisjointResolutions (G : GropeFamily I V) (d : G.TipIndex→ChartMap)
    (Y : Set ComplexPlanePair) where
  chart : ∀b : G.DoublePoint d, DoublePointChart G d b.val
  lengths : G.DoublePoint d→ℝ
  admissible : ∀b, (chart b).ShortSegment (lengths b)
  neighborhoods : G.DoublePoint d→Set ComplexPlanePair
  fillings : G.DoublePoint d→Set ComplexPlanePair
  meridian : ∀b, MeridianFilling V (G.cappedSupport d) ((chart b).chart (sndAxis (lengths b))) (fillings b)
  segment_subset : ∀b, (chart b).segment (lengths b) ⊆ neighborhoods b
  filling_subset : ∀b, fillings b ⊆ neighborhoods b
  isOpen : ∀b, IsOpen (neighborhoods b)
  killsNearbyLoops : ∀b, KillsNearbyLoops V (neighborhoods b)
  avoids : ∀b, _root_.Disjoint (neighborhoods b) Y
  disjoint : Pairwise (_root_.Disjoint on neighborhoods)
  collar_fillings : ∀i : I, ∃x ∈ (G i).collar.openCollar, ∃T, MeridianFilling V (G.cappedSupport d) x T ∧
            (∀b, _root_.Disjoint T (neighborhoods b)) ∧ _root_.Disjoint T Y

lemma GenericCaps.disjointResolutions [Finite I] (m : G.GenericCaps d)
    (h : FillingRegions V (G.cappedSupport d) S)
    (p : FinitelyFillable V (G.cappedSupport d) S (regularSheetLocus (G.cappedSupport d))) :
    ∃Y ∈ S, Nonempty (DisjointResolutions G d Y) := by
 have : Finite (G.DoublePoint d) := m.finite_doublePoints.to_subtype
 let C (b : G.DoublePoint d) := Classical.choice (m.doublePointChart h.isOpen b)
 obtain ⟨U, u, a⟩ :=
   disjoint_open_supersets (I := G.DoublePoint d) (K := fun b => {b.val})
     (fun _ => isCompact_singleton)
    (fun _ _ j => disjoint_singleton.mpr (mt Subtype.ext j))

 choose s z v using fun b => (C b).exists_shortSegment ((u b).1.mem_nhds ((u b).2 rfl))
    (h.isOpen.mem_nhds b.property.2.1)
 choose y w using fun i => ((G i).collar.outer 1).exists
 have e i : y i ∈ (G i).support := (G i).collar_subset (w i).1
 let x := Sum.elim y (fun b => (C b).chart (sndAxis (s b)))
 let L := Sum.elim (fun i => ({y i} : Set _)) (fun b => (C b).segment (s b))
 have f(j) :
     x j ∈ regularSheetLocus (G.cappedSupport d) ∧ x j ∈ L j ∧ IsCompact (L j) ∧
       KillsNearbyLoops V (L j) ∧ L j ⊆ G.cappedSupport d := by
    cases j with
    | inl i=>exact ⟨m.propagation.collars_regular i (w i),rfl,isCompact_singleton,
          killsNearbyLoops_singleton h.isOpen ((G i).support_subset (e i)), singleton_subset_iff.mpr (Or.inl (G.grope_subset _ (e i)))⟩
    | inr b=>exact ⟨(z b).endpoint_regular,(C b).endpoint_mem _,(z b).isCompact_segment,(z b).killsNearbyLoops,(z b).subset_cappedSupport⟩
 have g i : L (.inl i) ⊆ (G i).support := singleton_subset_iff.mpr (e _)
 have d : Pairwise (_root_.Disjoint on L) := by
   rintro (i|i) (j|j) n
   · exact (m.disjoint (mt (congr_arg Sum.inl) n)).mono (g _) (g _)
   · exact (z j).disjoint_support.symm.mono_left ((g i).trans (G.grope_subset i))
   · exact (z i).disjoint_support.mono_right ((g j).trans (G.grope_subset j))
   exact (a (mt (congr_arg Sum.inr) n)).mono (v _) (v _)
 obtain ⟨Y, K, O, r⟩ := p.exists_compatibleFilling h f d
 refine ⟨Y, r.mem, ⟨⟨C, s, z, O∘Sum.inr, K∘Sum.inr,
    fun i => r.fillings (.inr i), fun i => r.contains (.inr i), fun _ => r.contains_fillings _, fun _ => r.isOpen _,
    fun _ => r.killsNearbyLoops _, fun _ => r.avoids _, fun {_ _} n => r.disjoint (mt Sum.inr.inj n), ?_⟩⟩⟩
 intro i
 exact ⟨y i, w i, _, r.fillings (.inl i),
    fun j => (r.disjoint (show Sum.inl i ≠ Sum.inr j from nofun)).mono_left (r.contains_fillings _),
    (r.avoids _).mono_left (r.contains_fillings _)⟩

end GropeFamily

end

end OAI.Geometry.DifferentialTopology.Surgery
