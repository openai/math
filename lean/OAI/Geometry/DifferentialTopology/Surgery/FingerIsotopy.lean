import OAI.Geometry.DifferentialTopology.Surgery.FingerModel
import OAI.Geometry.DifferentialTopology.Surgery.FingerSystems

/-!
Combine disjoint finger displacements in an ambient isotopy and describe its transverse sheets in
the crossing charts.
-/

namespace OAI.Geometry.DifferentialTopology.Surgery

open Set Function Filter _root_.Topology TopologicalSpace Metric Module
open scoped ContDiff

noncomputable section

variable {X : Type}
 [TopologicalSpace X] [SmoothRetract X]

variable {I : Type}

def fingerAxes (o : I→FingerChart X):=⋃i, axisImage (o i).chart

def fingerWindows (o : I→FingerChart X):=⋃i, (o i).image

structure DisplacedSystem (o : I→FingerChart X) (p : I→FingerDisplacement X) (U Z : Set X) :
    Prop where
 isOpen : IsOpen Z
 model_eq : ∀i, ∀w ∈ (o i).domain, (o i).chart w ∉ Z ↔ w ∈ fixedPlane∪shiftedPlane (p i).height
 agrees_off : AgreeOff U Z (fingerWindows o)

structure FingerMoves (o : I→FingerChart X) (p : I→FingerDisplacement X) (U V R B P : Set X)
          (T : Set (Time→X)) : Prop
    extends FingerSystem U V R B P o where
 displacements : ∀i, CrossingDisplacement (o i) (p i)
 killsPaths : ∀Z, DisplacedSystem o p U Z→KillsPaths Z T

variable {o : I→FingerChart X} {p : I→FingerDisplacement X} {U V R B P Z D : Set X}
  {T : Set (Time→X)}

lemma DisplacedSystem.fingerCrossing (a : DisplacedSystem o p U Z) (i : I)
   (n : IsFingerChart (o i))(t : CrossingDisplacement (o i) (p i)) : FingerCrossing (o i)
     (p i).height Z :=
  ⟨n, t.toAdmissibleHeight, a.isOpen, a.model_eq i⟩

lemma IsFingerChart.axis_subset_image (z : I) (a : IsFingerChart (o z)) :
    axisImage (o z).chart ⊆ (o z).image :=
  image_mono a.axis_subset

lemma FingerSystem.windows_subset (z : FingerSystem U V R B P o) : fingerWindows o ⊆ V \ P :=
 iUnion_subset fun i => (z.adapted i).image_subset

lemma FingerSystem.axes_subset (z : FingerSystem U V R B P o) : fingerAxes o ⊆ fingerWindows o :=
 iUnion_mono fun i => IsFingerChart.axis_subset_image i (z.adapted i).toIsFingerChart

lemma FingerSystem.avoids_axes (z : FingerSystem U V R B P o) (i : I) {x : ℝ}
    (q : InNormalRadius (o i) x)(n : x ≠ 0)(t : Time) : parallelPath (o i) x t ∉ fingerAxes o := by
 intro j
 obtain ⟨j, h⟩ := mem_iUnion.mp j
 by_cases y : i = j
 · subst j; exact (z.adapted i).toIsFingerChart.side_avoids q n t h
 exact disjoint_left.mp (z.disjoint y)
   ((z.adapted i).toIsFingerChart.side_range q t) (IsFingerChart.axis_subset_image j (z.adapted j).toIsFingerChart h)

lemma FingerSystem.protected_avoids_axes (z : FingerSystem U V R B P o) {x : X}
    (i : x ∈ U∩P) : x ∈ U\fingerAxes o := ⟨i.1, fun h => (z.windows_subset (z.axes_subset h)).2 i.2⟩

variable {x : I→ℝ}

lemma DisplacedSystem.agrees_off_support (a : DisplacedSystem o p U Z)
    (m : FingerSystem U V R B P o)
    (t : ∀i, LocalizedDisplacement (o i) (p i) D (x i)) :
    AgreeOff U Z D := by
 refine agreeOff_mono ?_
 intro y i
 by_cases h : y ∈ fingerWindows o
 swap
 · exact a.agrees_off.mem_iff h
 obtain ⟨j, c⟩ := mem_iUnion.mp h
 obtain ⟨s, u, rfl⟩ := c
 refine not_iff_not.mp ?_
 rw[((m.adapted j).admissible s u).outside_iff, a.model_eq _ _ u]
 have v : s ∈ movingPlane ↔ s ∈ shiftedPlane (p j).height := by
   by_cases r : (p j).height s.2 = 1
   · simp[movingPlane, shiftedPlane, r]
   obtain ⟨n, k⟩ := (t j).support_subset _ u.2 r
   exact iff_of_false
      (fun e => i (show (o j).chart s ∈ D from (show s = (1, s.2) from Prod.ext e.1 rfl).symm ▸ n))
      (fun e => i (show (o j).chart s ∈ D from
           (show s = ((p j).height s.2, s.2) from Prod.ext e.1 rfl).symm ▸ k))
 simp only[mem_union, v]

variable [Finite I]

lemma FingerSystem.compact (m : FingerSystem U V R B P o) : IsCompact (fingerAxes o) :=
   isCompact_iUnion fun i => upperSplit_compact.image_of_continuousOn
       ((m.adapted i).regular.mono (m.adapted i).toIsFingerChart.axis_subset).cont

lemma FingerSystem.smoothDimLE (m : FingerSystem U V R B P o) : SmoothDimLE 1 (fingerAxes o) :=
   smoothDimLE_iUnion fun i => axisImage_smoothDimLE ((m.adapted i).regular.mono
       (m.adapted i).toIsFingerChart.axis_subset)

lemma FingerSystem.stable_tests (m : FingerSystem U V R B P o) (w : IsOpen U)
    (r : ∀i, InNormalRadius (o i) (x i))(n : ∀i, x i ≠ 0) :
    ∃D : I→Set X, ∃y : I→CommutatorTest X, ∀i, D i∈𝓝ˢ (fingerAxes o) ∧
       StableTest U (fingerAxes o) (D i) (parallelPath (o i) (x i)) (y i) := by
 choose D t y s using fun i => regularChord_stableTest
    (((m.adapted i).initialComplement w).regularChord (r i) one_ne_zero)
    m.compact.isClosed (m.avoids_axes i (r i) (n i))
 exact ⟨D, y, fun i => ⟨t i, s i⟩⟩

lemma FingerSystem.chordsSuffice_off_axes (m : FingerSystem U V R B P o)
    (v : FingerData U V R B P T)
    (l : ChordsKillPaths U o T)
    (r : ∀i, InNormalRadius (o i) (x i))
    (E : I→Set X)(y : I→CommutatorTest X)
    (b : ∀i, StableTest U (fingerAxes o) (E i) (parallelPath (o i) (x i)) (y i)) :
    ChordsSuffice (U\fingerAxes o) y T univ := by
 intro G _ H h k q i
 obtain ⟨J, n, j⟩ := extend_pathCharacter v.dim m.smoothDimLE (by decide) v.isOpen_domain
      (v.isOpen_domain.sdiff m.compact.isClosed) h
 rw [←j.eq_on_paths ((v.supported _ i).mono fun _ s => m.protected_avoids_axes s)]
 refine l _ n ?_ _ i
 intro a
 exact ((m.adapted a).axis_iff v.isOpen_domain (r a) n).1
   (((b a).applies rfl (((m.adapted a).initialComplement v.isOpen_domain).regularChord (r a) one_ne_zero).toAdmissibleChord J n).2
      (j.tests (b a).supported (k a trivial)))

abbrev NeighborhoodsOf (L : Set X) : Type := {D : Set X//D∈𝓝ˢ L}

instance (L : Set X) : Nonempty (NeighborhoodsOf L) := ⟨⟨_, univ_mem⟩⟩

instance (L : Set X) : IsCodirectedOrder (NeighborhoodsOf L) :=
   ⟨fun i j => ⟨⟨_, inter_mem i.prop j.prop⟩, inter_subset_left, inter_subset_right⟩⟩

def feasibleExteriors (o : I→FingerChart X) (x : I→ℝ) (U : Set X)
    (d : NeighborhoodsOf (fingerAxes o)) : Set (Set X) :=
    {Z|∃p, (∀i,LocalizedDisplacement (o i) (p i) d.val (x i)) ∧ DisplacedSystem o p U Z}

lemma FingerSystem.feasibleExteriors_killsPaths (m : FingerSystem U V R B P o)
    (v : FingerData U V R B P T)
    (l : ChordsKillPaths U o T)
    (r : ∀i, InNormalRadius (o i) (x i))(n : ∀i, x i ≠ 0) :
    ∀ᶠd : NeighborhoodsOf (fingerAxes o) in atBot, ∀Z ∈ feasibleExteriors o x U d,
      KillsPaths Z T := by
  obtain ⟨D, y, b⟩ := m.stable_tests v.isOpen_domain r n
  refine eventually_killsPaths v.finite (m.chordsSuffice_off_axes v l r D y (fun i => (b i).2)) ?_
    ?_
  · intro K k j
    have a : Kᶜ∈𝓝ˢ (fingerAxes o) := k.isClosed.isOpen_compl.mem_nhdsSet.mpr
         (fun _ i z => (j z).2 i)
    filter_upwards[eventually_le_atBot (⟨_, a⟩ : NeighborhoodsOf (fingerAxes o))] with d e Z i w z
    obtain ⟨p, t, s⟩ := i
    exact ((s.agrees_off_support m t).mem_iff (fun i => e i z)).1 (j z).1

  intro i
  filter_upwards[eventually_le_atBot (⟨_, (b i).1⟩ : NeighborhoodsOf (fingerAxes o))] with d e Z j
  obtain ⟨p, t, s⟩ := j
  intro G _ H h
  have a := (t i).toCrossingDisplacement
  have u := s.fingerCrossing i (m.adapted i).toIsFingerChart a
  exact ((b i).2.applies ((s.agrees_off_support m t).free e)
        ((by rw[←displacedPath_eq_parallel _ (t i).stationary];exact
           (u.regularChord (r i) (fun n => one_ne_zero ((t i).stationary.symm.trans n))).toAdmissibleChord)) H h).1
      (a.chordCommutes u (r i) (t i).stationary h)

theorem FingerData.exists_fingerIsotopy (m : FingerData U V R B P T) :
    ∃I : Type, Finite I ∧ ∃(o : I→FingerChart X) (p : I→FingerDisplacement X),
      FingerMoves o p U V R B P T := by
 obtain ⟨I, u, o, q, t⟩ := m.exists_fingerSystem
 let x := fun i => (o i).radius/2
 have r : ∀i, 0 < x i := fun i => half_pos (q.adapted i).pos
 obtain ⟨d, h⟩ := (q.feasibleExteriors_killsPaths m t
    (fun i => ⟨(r i).le, half_lt_self (q.adapted i).pos⟩)
    (fun i => (r i).ne')).exists
 choose p v using fun i => (q.adapted i).toIsFingerChart.exists_localized_displacement
    (nhdsSet_mono (show _ ⊆ fingerAxes o from subset_iUnion _ i) d.prop)
    (r i).ne'
 exact ⟨I, u, o, p, q, fun i => (v i).toCrossingDisplacement, fun Z y => h _ ⟨_, v, y⟩⟩

end

end OAI.Geometry.DifferentialTopology.Surgery

/-! Move the second family by a common ambient isotopy. -/

namespace OAI.Geometry.DifferentialTopology.Surgery

open Set Function Filter _root_.Topology TopologicalSpace Metric Module
open scoped ContDiff

noncomputable section

variable {X : Type}
 [TopologicalSpace X] [SmoothRetract X]

variable {I : Type}

lemma ambientIsotopic_arm {w : I→Set X} {d : I→X≃ₜX}
 (h : Pairwise fun i j => Disjoint (w i) (w j))
 (k : ∀i, AmbientIsotopic (d i) (w i))
 (S : Set I)(s : S.Finite) :
 ∃e : X≃ₜX, AmbientIsotopic e (⋃i ∈ S, w i) ∧ ∀i ∈ S, EqOn ⇑e ⇑(d i) (w i) := by
 induction S, s using Set.Finite.induction_on with
 | empty=>exact ⟨_,AmbientIsotopic.refl _,by simp⟩
 | @insert a S i _ ih=>
   obtain ⟨e, b, c⟩ := ih
   have v : Disjoint (w a) (⋃j ∈ S, w j) := by
       simp only[disjoint_iUnion_right]
       exact fun _ j => h (Ne.symm (ne_of_mem_of_not_mem j i))
   rw[biUnion_insert]
   refine ⟨_, ((k a).weaken subset_union_left).trans (b.weaken subset_union_right), ?_⟩
   rintro t (rfl|m) x q
   · exact b.fixed_off _ (fun y => disjoint_left.mp v ((k t).mapsTo q) y)
   · exact show e (d a x) = d t x from
      ((k a).fixed_off _ (fun y => disjoint_left.mp v y (mem_biUnion m q))).symm ▸ (c t m q)

lemma ambientIsotopic_arm_all [Finite I]
 {w : I→Set X}{d : I→X≃ₜX}
 (h : Pairwise fun i j => Disjoint (w i) (w j))
 (k : ∀i, AmbientIsotopic (d i) (w i)) :
 ∃e : X≃ₜX, AmbientIsotopic e (⋃i, w i) ∧ ∀i, EqOn ⇑e ⇑(d i) (w i) := by
 simpa using ambientIsotopic_arm h k univ finite_univ

variable {U A C R B V P : Set X} {o : I→FingerChart X} {p : I→FingerDisplacement X}
  {T : Set (Time→X)}

structure ComplementPair (A C U R B : Set X) : Prop where
 complement_eq : U = (A∪C)ᶜ
 disjoint_left : Disjoint R C
 disjoint_right : Disjoint B A
 closed_left : IsClosed A
 closed_right : IsClosed C

def HasModelSheets (A C : Set X) (o : FingerChart X) (Z : Set FingerModel) :=
 A∩o.image = chartImage o fixedPlane ∧ C∩o.image = chartImage o Z

omit [SmoothRetract X] [TopologicalSpace X] in lemma inter_eq_sheetImage {o:FingerChart X}{Z:Set FingerModel}
 (i : ∀q ∈ o.domain, o.chart q ∈ A ↔ q ∈ Z) :
 A∩o.image = chartImage o Z := by
 unfold chartImage FingerChart.image
 rw [←image_preimage_inter]
 congr 1
 ext v
 exact ⟨fun p => ⟨p.2, (i v p.2).1 p.1⟩, fun p => ⟨(i v p.1).2 p.2, p.1⟩⟩

lemma FingerChart.Adapted.shiftedSheet {o : FingerChart X}
 (n : ComplementPair A C U R B)
 (m : o.Adapted U V R B P) :
 HasModelSheets A C o movingPlane := by
 have l (q : FingerModel)(i : q ∈ o.domain) :
    (o.chart q ∈ A ↔ q ∈ fixedPlane) ∧ (o.chart q ∈ C ↔ q ∈ movingPlane) := by
    have s := m.admissible q i
    have t := s.outside_iff
    rw[n.complement_eq, mem_compl_iff, not_not] at t
    have L := fun r => disjoint_left.mp n.disjoint_left (s.fixed_mem r)
    have D := fun r => disjoint_left.mp n.disjoint_right (s.moving_mem r)
    rw[mem_union, mem_union] at t
    exact ⟨⟨fun a => (t.mp (.inl a)).resolve_right (fun r => D r a),
            fun r => (t.mpr (.inl r)).resolve_right (L r)⟩,
           ⟨fun b => (t.mp (.inr b)).resolve_left (fun r => L r b),
            fun r => (t.mpr (.inr r)).resolve_left (D r)⟩⟩
 exact ⟨inter_eq_sheetImage (fun _ i => (l _ i).1), inter_eq_sheetImage (fun _ i => (l _ i).2)⟩

lemma ambientIsotopic_preserves {e : X≃ₜX}
 (a : AmbientIsotopic e U) : e '' U = U :=
 Subset.antisymm (image_subset_iff.2 a.mapsTo)
     (fun _ i => ⟨_, a.symm.mapsTo i, e.apply_symm_apply _⟩)

lemma CrossingDisplacement.shifted_sheets {o : FingerChart X} {p : FingerDisplacement X} {e : X≃ₜX}
 (n : HasModelSheets A C o movingPlane) (t : CrossingDisplacement o p)
 (m : IsFingerChart o)(u : EqOn ⇑e ⇑p.homeo o.image) :
 HasModelSheets A (e '' C) o (shiftedPlane p.height) := by
 refine ⟨n.1, ?_⟩
 have h : e '' (C∩o.image) = _ := image_inter e.injective
 rw[u.image_eq, ambientIsotopic_preserves t.isotopic] at h
 rw[←h, (u.mono inter_subset_right).image_eq, n.2, t.move m]

lemma HasModelSheets.mem_union_iff {o : FingerChart X} {p : FingerDisplacement X}
 (z : HasModelSheets A C o (shiftedPlane p.height))
 (m : IsFingerChart o) (w : FingerModel)(i : w ∈ o.domain) :
 o.chart w ∉ (A∪C)ᶜ ↔ w ∈ fixedPlane∪shiftedPlane p.height := by
 rw[mem_compl_iff, not_not, mem_union, mem_union,
    ←m.mem_sheet_iff i, ←m.mem_sheet_iff (Z := shiftedPlane p.height) i, ←z.1, ←z.2,
    mem_inter_iff, mem_inter_iff]
 simp [show o.chart w ∈ o.image from mem_image_of_mem _ i]

lemma FingerMoves.exists_isotopy [Finite I]
 (h : FingerMoves o p U V R B P T)
 (a : ComplementPair A C U R B) :
 ∃e : X≃ₜX, AmbientIsotopic e (fingerWindows o) ∧
     (∀i, HasModelSheets A (e '' C) (o i) (shiftedPlane (p i).height)) ∧ DisplacedSystem o p U
       (A∪e '' C)ᶜ := by
 obtain ⟨e, s, t⟩ := ambientIsotopic_arm_all h.disjoint (fun i => (h.displacements i).isotopic)
 have y : ∀i, HasModelSheets A (e '' C) (o i) (shiftedPlane (p i).height) := fun i =>
   (h.displacements i).shifted_sheets ((h.adapted i).shiftedSheet a) (h.adapted i).toIsFingerChart (t i)
 refine ⟨e, s, y, ⟨(a.closed_left.union (e.isClosedMap C a.closed_right)).isOpen_compl,
       fun i => (y i).mem_union_iff (h.adapted i).toIsFingerChart, agreeOff_mono ?_⟩⟩
 intro x i
 rw [a.complement_eq, mem_compl_iff, mem_compl_iff, mem_union, mem_union,
       (show image ⇑e = preimage ⇑e.symm from Homeomorph.image_symm e.symm), mem_preimage,
      s.symm.fixed_off _ i]

lemma FingerMoves.transverse {Y Z : Type}
  [TopologicalSpace Y][SmoothRetract Y][TopologicalSpace Z][SmoothRetract Z]
  {e : X≃ₜX}{f : Y→X}{g : Z→X}{u : Y}{v : Z}
  (h : FingerMoves o p U V R B P T)
  (a : AmbientIsotopic e (fingerWindows o))
  (k : ∀i, HasModelSheets A (e '' C) (o i) (shiftedPlane (p i).height))
  (r : range f ⊆ A)(w : range g ⊆ C)
  (s : ImmersionAt f u)(t : ImmersionAt g v)
  (d : localDim u = 2)(n : localDim v = 2)
  (q : f u = g v→TransverseAt f g u v)
  (l : f u = e (g v)) : TransverseAt f (e ∘ g) u v := by
 by_cases y : f u ∈ fingerWindows o
 · obtain ⟨i, j⟩ := mem_iUnion.mp y
   have z := h.adapted i
   exact (h.displacements i).transverse z.toIsFingerChart s
     (t.compWith (a.regularAt _).toImmersionAt) l d n
     ((s.smoothAt.cont.eventually (z.isOpen_image.eventually_mem j)).mono fun _ j =>
       (k i).1 ▸ ⟨r (mem_range_self _), j⟩)
     ((((e.continuous.tendsto _).comp t.smoothAt.cont).eventually
        (z.isOpen_image.eventually_mem (l ▸ j))).mono fun _ b => (k i).2 ▸ ⟨mem_image_of_mem e (w (mem_range_self _)), b⟩)

 have z : g v ∉ fingerWindows o := fun i => y (l.symm ▸ a.mapsTo i)
 exact (q (l.trans (a.fixed_off _ z))).congr (.refl ..)
      (t.smoothAt.cont.eventually (a.germ.filter_mono (nhds_le_nhdsSet (show g v ∈ (fingerWindows o)ᶜ from z))))

end

end OAI.Geometry.DifferentialTopology.Surgery

namespace OAI.Geometry.DifferentialTopology.Surgery

open Set Function Filter _root_.Topology TopologicalSpace Metric Module
open scoped ContDiff

noncomputable section

variable {I : Type} {A : Set I} {d : I→ChartMap} {U V : Set ComplexPlanePair}

variable {J : Type} {o : J→FingerChart ComplexPlanePair} {p : J→FingerDisplacement ComplexPlanePair}

def secondHalfSpace : Set FingerModel := Prod.fst ⁻¹' Ioi (1/2 : ℝ)

def firstHalfSpace : Set FingerModel := Prod.fst ⁻¹' Iio (1/2 : ℝ)

def movingPanels (o : J→FingerChart ComplexPlanePair) := ⋃j, chartImage (o j) secondHalfSpace

lemma low_open : IsOpen firstHalfSpace := isOpen_Iio.preimage continuous_fst

lemma high_open : IsOpen secondHalfSpace := isOpen_Ioi.preimage continuous_fst

structure SeparatedCharts (o : J→FingerChart ComplexPlanePair) : Prop where
   adapted : ∀j, IsFingerChart (o j)
   disjoint : Pairwise fun i j => Disjoint (o i).image (o j).image

lemma SeparatedCharts.isOpen_region (h : SeparatedCharts o) : IsOpen (movingPanels o) := by
 refine isOpen_iUnion fun j => ?_
 have e := h.adapted j
 exact (e.regular.mono inter_subset_left).image (e.isOpen_domain.inter high_open)

lemma SeparatedCharts.mem_region_iff (h : SeparatedCharts o) (i : J) (q : FingerModel)
    (t : q ∈ (o i).domain) :
 (o i).chart q ∈ movingPanels o ↔ q ∈ secondHalfSpace := by
 constructor
 · intro v
   obtain ⟨j, w⟩ := mem_iUnion.mp v
   have b : i = j := not_not.mp fun m =>
     disjoint_left.mp (h.disjoint m) (mem_image_of_mem _ t) (chartImage_subset w)
   subst j
   exact ((h.adapted i).mem_sheet_iff t).mp w
 exact fun y => mem_iUnion.mpr ⟨i, q, ⟨t, y⟩, rfl⟩

lemma SeparatedCharts.eventually_notMem (h : SeparatedCharts o) {i : J} {x : ComplexPlanePair}
    (y : x ∈ chartImage (o i) fixedPlane) :
  ∀ᶠw in 𝓝 x, w ∉ movingPanels o := by
 have a : x ∈ chartImage (o i) firstHalfSpace := by
    obtain ⟨q, ⟨u, r⟩, rfl⟩ := y
    exact ⟨q, ⟨u, show q.1 < 1/2 by rw[r.1];norm_num⟩, rfl⟩
 filter_upwards [((h.adapted i).regular.mono inter_subset_left |>.image
    ((h.adapted i).isOpen_domain.inter low_open)).mem_nhds a]
 rintro _ ⟨q, ⟨v, s⟩, rfl⟩ k
 exact lt_asymm (show q.1 < 1/2 from s) ((h.mem_region_iff _ _ v).mp k)

variable {P : Set ComplexPlanePair} {T : Set (Time→ComplexPlanePair)}

abbrev PanelMoves (d : I→ChartMap) (A : Set I) (V P : Set ComplexPlanePair)
    (T : Set (Time→ComplexPlanePair))
    (o : J→FingerChart ComplexPlanePair)(p : J→FingerDisplacement ComplexPlanePair) :=
 FingerMoves o p (diskComplement d A V) V (regularComplement d A V P) (regularComplement d A V P) P
   T

lemma PanelMoves.separatedCharts (h : PanelMoves d A V P T o p) : SeparatedCharts o :=
  ⟨fun i => (h.adapted i).toIsFingerChart, h.disjoint⟩

lemma PanelMoves.shifted_image (h : PanelMoves d A V P T o p) (j : J) :
  HasModelSheets (diskUnion d A \ movingPanels o) (diskUnion d A ∩ movingPanels o)
    (o j) movingPlane := by

 have a (q : FingerModel)(i : q ∈ (o j).domain) :
   ((o j).chart q ∈ diskUnion d A \ movingPanels o ↔ q ∈ fixedPlane) ∧
   ((o j).chart q ∈ diskUnion d A∩movingPanels o ↔ q ∈ movingPlane) := by
   have f := (h.adapted j).admissible _ i
   rw [Set.mem_sdiff, mem_inter_iff, h.separatedCharts.mem_region_iff _ _ i,
       ←mem_diskComplement f.mem.1, f.outside_iff, mem_union]
   have t : q ∈ fixedPlane→ q ∉ secondHalfSpace := fun u =>
      show ¬_ < q.1 by rw[u.1]; norm_num
   have y : q ∈ movingPlane→q ∈ secondHalfSpace := fun u =>
      show 1/2<q.1 by rw[u.1];norm_num
   tauto
 exact ⟨inter_eq_sheetImage fun _ m => (a _ m).1, inter_eq_sheetImage fun _ m => (a _ m).2⟩

lemma PanelMoves.unitSphere (h : PanelMoves d A V P T o p) {x : ComplexPlanePair}
  (r : x ∈ diskUnion d A)(m : x ∈ fingerWindows o) : x ∈ regularComplement d A V P := by
 obtain ⟨j, q, i, rfl⟩ := mem_iUnion.mp m
 have f := (h.adapted j).admissible _ i
 exact Or.elim (f.outside_iff.mp (fun z => z.2 r)) f.fixed_mem f.moving_mem

variable {C D : Set ComplexPlanePair} {e : ComplexPlanePair ≃ₜ ComplexPlanePair}

def moveOn (C : Set ComplexPlanePair) (e : ComplexPlanePair≃ₜComplexPlanePair) :
    ComplexPlanePair→ComplexPlanePair := by
 classical exact fun x => if x ∈ C then e x else x

lemma moveOn_apply {x} (t : x ∈ C) : moveOn C e x = e x := ite_eq_left t

lemma moveOn_no {x} (t : x ∉ C) : moveOn C e x = x := ite_eq_right t

lemma moveOn_img :
 moveOn C e '' D = (D\C) ∪ e '' (D∩C) := by
 ext
 constructor
 · rintro ⟨x, k, rfl⟩
   by_cases i : x ∈ C
   · rw [moveOn_apply i]; exact Or.inr ⟨x, ⟨k, i⟩, rfl⟩
   rw [moveOn_no i]; exact Or.inl ⟨k, i⟩
 rintro (⟨i,j⟩|⟨x,⟨k,l⟩,rfl⟩)
 · exact ⟨_, i, moveOn_no j⟩
 exact ⟨x, k, moveOn_apply l⟩

def moveSheets (d : I→ChartMap) (C : Set ComplexPlanePair)
    (e : ComplexPlanePair≃ₜComplexPlanePair) :
    I→ChartMap :=
  fun i => moveOn C e ∘ d i

lemma diskUnion_moveSheets :
 diskUnion (moveSheets d C e) A = (diskUnion d A\C) ∪ e '' (diskUnion d A∩C) :=
 Eq.trans (image_image (moveOn C e) (diskMap d) _).symm moveOn_img

lemma moveSheets_relativeReplacement (b : GenericDisks d A V) (s : AmbientIsotopic e U) :
    RelativeReplacement d (moveSheets d C e) A U := by
 have a(z : I× ℂ) (i : z ∈ indexedDisks A)(v : diskMap d z ∉ U) :
    SameGermAt d (moveSheets d C e) z := by
      unfold SameGermAt
      filter_upwards [(b.regular _ i).smoothAt.cont.eventually
           (s.germ.filter_mono (nhds_le_nhdsSet
               (show diskMap d z ∈ Uᶜ from v)))] with w l
      change moveOn C e (d _ w) = _
      by_cases p : d z.1 w ∈ C
      · exact (moveOn_apply p).trans l
      exact moveOn_no p
 refine ⟨a, fun z i v => EventuallyEq.symm (a z i (fun l => v ?_))⟩
 change moveOn C e (diskMap d z) ∈ U
 by_cases h : diskMap d z ∈ C
 · rw[moveOn_apply h]; exact s.mapsTo l
 rwa[moveOn_no h]

abbrev displacePanels (d : I→ChartMap) (o : J→FingerChart ComplexPlanePair)
    (e : ComplexPlanePair≃ₜComplexPlanePair) :
    I→ChartMap :=
  moveSheets d (movingPanels o) e

structure MovedDisks (d : I→ChartMap) (A : Set I) (V P : Set ComplexPlanePair)
    (T : Set (Time→ComplexPlanePair))
  (o : J→FingerChart ComplexPlanePair)(p : J→FingerDisplacement ComplexPlanePair)(e :
      ComplexPlanePair≃ₜComplexPlanePair) : Prop where
   moves : PanelMoves d A V P T o p
   generic : GenericDisks d A V
   interior : InteriorIn d A V
   isotopic : AmbientIsotopic e (fingerWindows o)
   modelSheets : ∀j, HasModelSheets (diskUnion d A \ movingPanels o) (e '' (diskUnion d A∩movingPanels o)) (o j) (shiftedPlane (p j).height)

lemma MovedDisks.topples (s : MovedDisks d A V P T o p e) :
 RelativeReplacement d (displacePanels d o e) A (fingerWindows o) :=
   moveSheets_relativeReplacement s.generic s.isotopic

lemma MovedDisks.moves_interior (s : MovedDisks d A V P T o p e) :
 InteriorIn (displacePanels d o e) A V :=
 fun _ i y => s.interior _ i
   (((s.topples.mono le_rfl (s.moves.windows_subset.trans sdiff_subset)).mem_iff i).mp y)

variable {u w : I× ℂ}

lemma MovedDisks.locally_moving_iff (s : MovedDisks d A V P T o p e)
    (i : u ∈ indexedDisks A)(m : diskMap (displacePanels d o e) u ∈ fingerWindows o) :
    ∀ᶠz in 𝓝 (u.2, (0 : ℂ)), (d u.1 z ∈ movingPanels o ↔ diskMap d u ∈ movingPanels o) := by
 by_cases h : diskMap d u ∈ movingPanels o
 · exact (((s.generic.regular _ i).smoothAt.cont.eventually
     (s.moves.separatedCharts.isOpen_region.mem_nhds h))).mono fun _ t => iff_of_true t h
 obtain ⟨j, t⟩ := mem_iUnion.mp ((s.topples.mem_iff i).mp m)
 have l : diskMap d u ∈ chartImage (o j) fixedPlane :=
    (s.moves.shifted_image j).1 ▸ ⟨⟨mem_image_of_mem _ i, h⟩, t⟩
 exact ((s.generic.regular _ i).smoothAt.cont.eventually
    (s.moves.separatedCharts.eventually_notMem l)).mono fun _ y => iff_of_false y h

lemma MovedDisks.chart (s : MovedDisks d A V P T o p e)
   (i : u ∈ indexedDisks A) : RegularAt (displacePanels d o e u.1) (u.2, 0) := by
 have c := s.generic.regular _ i
 by_cases m : diskMap (displacePanels d o e) u ∈ fingerWindows o
 swap
 · exact c.congr (EventuallyEq.symm (s.topples.agrees_outside_target _ i m))
 by_cases h : diskMap d u ∈ movingPanels o
 · exact (c.compWith (s.isotopic.regularAt _)).congr ((s.locally_moving_iff i m).mono fun _
       x => moveOn_apply (x.mpr h))
 exact c.congr ((s.locally_moving_iff i m).mono fun _ x => moveOn_no (x.not.mpr h))

lemma MovedDisks.unique_on_sheet (s : MovedDisks d A V P T o p e)
    (i : u ∈ indexedDisks A)(j : w ∈ indexedDisks A)
    (m : diskMap (displacePanels d o e) u ∈ fingerWindows o)
    (h : diskMap (displacePanels d o e) u = diskMap (displacePanels d o e) w)
    (c : diskMap d u ∈ movingPanels o ↔ diskMap d w ∈ movingPanels o) :
    u = w := by
 refine eq_of_not_double (s.moves.unitSphere (mem_image_of_mem _ i)
     ((s.topples.mem_iff i).mp m)).1.2 i j rfl ?_
 change moveOn (movingPanels o) e (diskMap d u) = moveOn _ _ (diskMap d w) at h
 by_cases a : diskMap d u ∈ movingPanels o
 · rw[moveOn_apply a, moveOn_apply (c.mp a)] at h
   exact e.injective h.symm
 rwa [moveOn_no a, moveOn_no (c.not.mp a), eq_comm] at h

lemma MovedDisks.fixed_sheet (s : MovedDisks d A V P T o p e)
   (i : u ∈ indexedDisks A)
   {j}(h : diskMap (displacePanels d o e) u ∈ (o j).image) :
   ∀ᶠz in 𝓝 u.2,
    (diskMap d u ∈ movingPanels o→coreDisk (displacePanels d o e u.1) z ∈ chartImage (o j)
        (shiftedPlane (p j).height)) ∧
    (diskMap d u ∉ movingPanels o→coreDisk (displacePanels d o e u.1) z ∈
        chartImage (o j) fixedPlane) := by

 have b : diskMap (displacePanels d o e) u ∈ fingerWindows o := mem_iUnion.mpr ⟨j, h⟩
 filter_upwards [closedUnitDisk_nhds (s.moves_interior _ i (s.moves.windows_subset b).1),
    (immersionAt_firstAxis _).smoothAt.cont.eventually (s.locally_moving_iff i b),
    ((immersionAt_firstAxis _).compWith (s.chart i).toImmersionAt).smoothAt.cont.eventually
       ((s.moves.separatedCharts.adapted _).isOpen_image.mem_nhds h)] with z t a r
 have l : d u.1 (z, 0) ∈ diskUnion d A := ⟨(u.1, z), ⟨i.1, t⟩, rfl⟩
 change (_→ moveOn _ _ _ ∈ _) ∧ (_→ moveOn _ _ _ ∈ _)
 change moveOn (movingPanels o) e (d u.1 (z, 0)) ∈ (o j).image at r
 constructor
 · intro q
   rw[moveOn_apply (a.mpr q)] at r ⊢
   rw [←(s.modelSheets _).2]
   exact ⟨mem_image_of_mem _ ⟨l, a.mpr q⟩, r⟩
 intro q
 rw[moveOn_no (a.not.mpr q)] at r ⊢
 rw[←(s.modelSheets _).1]
 exact ⟨⟨l, a.not.mpr q⟩, r⟩

lemma MovedDisks.transverse (s : MovedDisks d A V P T o p e)
    (i : u ∈ indexedDisks A)(k : w ∈ indexedDisks A)
    (m : diskMap (displacePanels d o e) u ∈ fingerWindows o)
    (q : diskMap (displacePanels d o e) u = diskMap (displacePanels d o e) w)
    (n : diskMap d u ∉ movingPanels o)(b : diskMap d w ∈ movingPanels o) :
   TransverseAt (coreDisk (displacePanels d o e u.1)) (coreDisk (displacePanels d o e w.1)) u.2
     w.2 := by
 obtain ⟨j, h⟩ := mem_iUnion.mp m
 have t : diskMap (displacePanels d o e) w ∈ (o j).image := q ▸ h
 exact (s.moves.displacements j).transverse (s.moves.separatedCharts.adapted _)
    ((immersionAt_firstAxis _).compWith (s.chart i).toImmersionAt)
    ((immersionAt_firstAxis _).compWith (s.chart k).toImmersionAt)
    q (plane_localDim _) (plane_localDim _)
    ((s.fixed_sheet i h).mono fun _ a => a.2 n)
    ((s.fixed_sheet k t).mono fun _ a => a.1 b)

lemma MovedDisks.generic_near (s : MovedDisks d A V P T o p e) :
 GenericDisks (displacePanels d o e) A V := by
 refine ⟨fun _ i => s.chart i, ?_⟩
 intro u w i j g v q
 by_cases a : diskMap (displacePanels d o e) u ∈ fingerWindows o
 swap
 · exact s.topples.ordinaryDoublePoint i j a q fun z => s.generic.ordinary i j g (z.symm ▸ v)
 have c : diskMap d u ∉ movingPanels o ↔ diskMap d w ∈ movingPanels o := by
     have x := mt (s.unique_on_sheet i j a q) g
     tauto
 constructor
 · by_cases h : diskMap d u ∈ movingPanels o
   · exact (s.transverse j i (q ▸ a) q.symm (mt (c.mpr) (not_not.mpr h)) h).swap
   exact s.transverse i j a q h (c.mp h)
 intro z k t
 by_cases u' : diskMap d u ∈ movingPanels o ↔ diskMap d z ∈ movingPanels o
 · exact .inl (s.unique_on_sheet i k a t.symm u').symm
 exact Or.inr (s.unique_on_sheet k j (t ▸ a) (t.trans q) (by tauto))

lemma MovedDisks.displacedSystem (s : MovedDisks d A V P T o p e)
  [Finite I](v : IsOpen V) :
 DisplacedSystem o p (diskComplement d A V) (diskComplement (displacePanels d o e) A V) := by
 refine ⟨s.generic_near.isOpen_complement v, ?_, agreeOff_mono ?_⟩
 · intro j q i
   have g := s.moves.adapted j
   rw[mem_diskComplement (g.admissible q i).mem.1,
      show displacePanels d o e = moveSheets d (movingPanels o) e from rfl, diskUnion_moveSheets]
   simpa only [mem_compl_iff, not_not] using (s.modelSheets j).mem_union_iff g.toIsFingerChart q i
 intro w i
 exact ⟨fun z => ⟨z.1, mt (s.topples.mem_unmoved i) z.2⟩, fun z => ⟨z.1,
       mt (s.topples.symm.mem_unmoved i) z.2⟩⟩

lemma PanelMoves.exists_movedDisks [Finite J] (h : PanelMoves d A V P T o p)
  (b : GenericDisks d A V)(m : InteriorIn d A V) :
 ∃e, MovedDisks d A V P T o p e := by
 obtain ⟨e, t, q⟩ := ambientIsotopic_arm_all h.disjoint (fun i => (h.displacements i).isotopic)
 exact ⟨_, h, b, m, t, fun i => (h.displacements i).shifted_sheets (h.shifted_image i)
     (h.separatedCharts.adapted i) (q i)⟩

end

end OAI.Geometry.DifferentialTopology.Surgery
