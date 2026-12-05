module

public import OAI.DifferentialTopology.Handles.WhitneyDisk.Sheets
public import OAI.DifferentialTopology.FramedHandles
public import OAI.DifferentialTopology.Handles.WhitneyDisk.PushOff

/-! Combining framed boundary arcs into a loop around the bigon. -/

namespace OAI

@[expose] public section

open Set Function Filter Topology TopologicalSpace Metric Module
open scoped ContDiff
set_option autoImplicit false
noncomputable section
namespace DifferentialTopology.Handles.WhitneyDisk

variable {M : Type}
 [TopologicalSpace M] [SmoothRetract M]

/-- Extension of thickening germs at two ends. -/
lemma extend_thickening_along_segment {f : ℂ → M} {i : complexTwoSpace → M}
    (p :∀ z ∈ realSegment, ThickeningAt i f z)
   {j : Bool → complexTwoSpace → M} (h :∀ s, ThickeningAt (j s) f (signedEndpoint s))
   (b : Orientation M complexTwoSpace)
   (t : orientationSign standardOrientation b (j true) (signedEndpoint true, 0) = orientationSign standardOrientation b (j false) (signedEndpoint false, 0)) :
 ∃ k, (∀ z ∈ realSegment, ThickeningAt k f z) ∧
       ∀s,k=ᶠ[𝓝 (signedEndpoint s,0)] j s:=by
  obtain ⟨k, l, m, n⟩ := extend_frames_of_orientationSign_eq isCompact_realSegment isPreconnected_realSegment p isCompact_singleton isCompact_singleton
     (singleton_subset_iff.mpr (signedEndpoint_realSegment false)) (singleton_subset_iff.mpr (signedEndpoint_realSegment true))
     (mem_singleton _) (mem_singleton _)
     (by norm_num [signedEndpoint, endpointSign, Complex.ext_iff])
     (HomotopicOn.refl continuousOn_const (fun _ _ => mem_singleton _) |>.congrNear (fun _ _ => rfl)
       (by simp)) (HomotopicOn.refl continuousOn_const (fun _ _ => mem_singleton _) |>.congrNear (fun _ _ => rfl)
       (by simp))
     (by simpa using h false) (by simpa using h true)
     standardOrientation b t
  exact ⟨k, l, fun | false => m _ rfl| true => n _ rfl⟩

lemma extend_thickening_along_arc {f : ℂ → M} {i : complexTwoSpace → M}
    (p :∀ z ∈ realSegment, ThickeningAt i f z)
   {r q} (a :∀ x : complexTwoSpace, InverseGerms r q x) (v :∀ s, r (signedEndpoint s, 0) = cornerPoint s)
   {j : Bool → complexTwoSpace → M} (h :∀ s, ThickeningAt (j s ∘ r) f (signedEndpoint s))
   (b : Orientation M complexTwoSpace)
   (t : orientationSign standardOrientation b (j true) (cornerPoint true) = orientationSign standardOrientation b (j false) (cornerPoint false)) :
  ∃ k, (∀z∈realSegment,ThickeningAt (k ∘ r) f z) ∧ ∀s,k=ᶠ[𝓝 (cornerPoint s)] j s:=by
  have u (s) : LocalDiffeoAt (j s) (cornerPoint s) := by
    rw[←v]; exact (h _).localDiffeoAt.of_comp_localDiffeoAt (a ..).localDiffeoAt
  have w : orientationSign standardOrientation b (j true ∘ r) (signedEndpoint true, 0) = orientationSign standardOrientation b (j false ∘ r) (signedEndpoint false, 0) := by
     rw[orientationSign_join standardOrientation standardOrientation b (a _).localDiffeoAt (v true ▸ u true),
        orientationSign_join standardOrientation standardOrientation b (a _).localDiffeoAt (v false ▸ u false),
        v true, v false, t,
        orientationSign_constant_on standardOrientation standardOrientation isPreconnected_univ (fun _ _ => (a _).localDiffeoAt)
           (mem_univ (signedEndpoint true, 0)) (mem_univ (signedEndpoint false, 0))]
  obtain ⟨k, c, e⟩ := extend_thickening_along_segment p h b w
  refine ⟨k ∘ q, fun z w => (c z w).congrNear ?_, fun s =>?_⟩

  · exact (a _).leftInverseNear.mono fun _ h => congr_arg k h
  rw [←v s]
  have p : Tendsto q (𝓝 (r (signedEndpoint s, 0))) (𝓝 (signedEndpoint s, 0)) :=
     by simpa only [(a (signedEndpoint s, 0)).leftInverse_apply] using (a (signedEndpoint s, 0)).flip.smoothAt.continuousAt.tendsto
  exact (EventuallyEq.comp_tendsto (e s) p).trans
    ((a _).rightInverseNear.mono fun _ h => congr_arg (j s) h)

lemma inverseGerms_restoreParabola (x) : InverseGerms restoreParabola straightenParabola x := by
 simpa using (inverseGerms_straightenParabola (restoreParabola x)).flip

lemma thickening_of_germ {f : ℂ → M} {j k : complexTwoSpace → M} {p q}
   (a :∀ x : complexTwoSpace, InverseGerms p q x)
   (v :∀ z ∈ realSegment, ThickeningAt (j ∘ p) f z)
   (e:k =ᶠ[𝓝ˢ (segmentImage p)] j):
     ∀ z ∈ realSegment, ThickeningAt (k ∘ p) f z :=
   fun _ m => (v _ m).congrNear ((a _).smoothAt.continuousAt.eventually
      (e.filter_mono (nhds_le_nhdsSet <| mem_image_of_mem (fun x : ℂ => p (x, 0)) m)))

structure BoundaryFraming (f g : ℂ → M) (j : complexTwoSpace → M) : Prop where
 upperFrame :∀ z ∈ realSegment, ThickeningAt (j ∘ upperChart) f z
 lowerFrame :∀ z ∈ realSegment, ThickeningAt (j ∘ restoreParabola) g z

/-- Thickened ribbon.  The corner charts are supplied already parametrized
by the two transverse sheets we are following. -/
lemma exists_boundaryFraming {f g : ℂ → M} {i l : complexTwoSpace → M}
  (a :∀ z ∈ realSegment, ThickeningAt i f z)
  (d :∀ z ∈ realSegment, ThickeningAt l g z)
  {q : Bool → complexTwoSpace → M}
  (t :∀ s, LocalDiffeoAt (q s) (signedEndpoint s, signedEndpoint s) ∧
       (∀ z, q s (z, signedEndpoint s) = f z) ∧ ∀ z, q s (signedEndpoint s, z) = g z)
  (b : Orientation M complexTwoSpace)
  (r : orientationSign standardOrientation b (q false) (signedEndpoint false, signedEndpoint false) = -orientationSign standardOrientation b (q true) (signedEndpoint true, signedEndpoint true)) :
  ∃ j, BoundaryFraming f g j := by
 let n s := q s ∘ straightenCorner s
 have A s : LocalDiffeoAt (n s) (cornerPoint s) :=
     (straightenCorner_localDiffeoAt s).join <| by rw[straightenCorner_cornerPoint]; exact (t _).1
 have L s : ThickeningAt (n s ∘ upperChart) f (signedEndpoint s) :=
     ⟨(inverseGerms_upperChart _).localDiffeoAt.join <|by rw[upperChart_signedEndpoint]; exact A s,
       (straightenCorner_upperChart s).mono fun _ e => (congr_arg (q s) e).trans ((t s).2.1 _)⟩

 have R s : ThickeningAt (n s ∘ restoreParabola) g (signedEndpoint s) :=
     ⟨(inverseGerms_restoreParabola _).localDiffeoAt.join <|by rw[restoreParabola_signedEndpoint]; exact A s,
       (straightenCorner_restoreParabola s).mono fun _ e => (congr_arg (q s) e).trans ((t s).2.2 _)⟩
 have e (s) : orientationSign standardOrientation b (n s) (cornerPoint s) = orientationSign standardOrientation standardOrientation cornerCoordinates (cornerPoint s) * orientationSign standardOrientation b (q s) (signedEndpoint s, signedEndpoint s) := by
   unfold n
   rw [orientationSign_join standardOrientation standardOrientation b (straightenCorner_localDiffeoAt s) (straightenCorner_cornerPoint s ▸ (t s).1),
         straightenCorner_cornerPoint, orientationSign_straightenCorner]

 have h : orientationSign standardOrientation b (n true) (cornerPoint true) = orientationSign standardOrientation b (n false) (cornerPoint false) := by
   rw[e true, e false, orientationSign_cornerCoordinates, r, neg_mul_neg]

 obtain ⟨u, w, U⟩ := extend_thickening_along_arc a inverseGerms_upperChart upperChart_signedEndpoint L b h
 obtain ⟨v, z, V⟩ := extend_thickening_along_arc d inverseGerms_restoreParabola restoreParabola_signedEndpoint R b h
 obtain ⟨k, Ku, Kv⟩ := glue_germs (f := u) (g := v) (isCompact_segmentImage inverseGerms_upperChart) (isCompact_segmentImage inverseGerms_restoreParabola)
     fun x t => by
       obtain ⟨s, rfl⟩ := segmentImage_cornerPoint t.1 t.2
       exact (U _).trans (V s).symm
 exact ⟨_, thickening_of_germ inverseGerms_upperChart w Ku, thickening_of_germ inverseGerms_restoreParabola z Kv⟩

end DifferentialTopology.Handles.WhitneyDisk
end
end
end OAI

namespace OAI

@[expose] public section

open Set Function Filter Topology TopologicalSpace Metric Module
open scoped ContDiff
set_option autoImplicit false
noncomputable section
namespace DifferentialTopology.Handles.WhitneyDisk

variable {M : Type}
 [TopologicalSpace M] [SmoothRetract M]

def ParametrizesArc (f : ℂ → M) (A : Set M) : Prop :=
   ∀x,f x∈A ∧ ∀U∈𝓝 x,∀ᶠv in 𝓝 (f x),v∈A→v∈f '' U

variable {N : Type} {A B D : Set M} {f g : ℂ → M} {i j : complexTwoSpace → M}

lemma ParametrizesArc.eventually_mem_sheet_iff (a : ParametrizesArc f A) {x}
    (t : ThickeningAt i f x) :
   ∀ᶠv in 𝓝 (x,0),i v∈A ↔ v.2=0:=by

 obtain ⟨_, r⟩ := t.localDiffeoAt.inverseGerms
 have b := ((a x).2 _
     (t.near.and ((continuousAt_id.prodMk_nhds continuousAt_const).eventually r.leftInverseNear)))

 filter_upwards [r.leftInverseNear, t.localDiffeoAt.smoothAt.continuousAt.eventually
    (t.apply_zero.symm ▸ b), continuousAt_fst.eventually t.near] with z h c m
 constructor
 · intro e
   obtain ⟨y, ⟨u, v⟩, l⟩ := c e
   simp only [comp_apply, id_eq] at h v
   rw [←h,← l,←u.apply_zero, v]
 · intro e
   rw [show i z = f z.1 by rw[←m.apply_zero, e.symm]]; exact (a _).1

lemma BoundaryFraming.upperChart_eq (a : BoundaryFraming f g j) {x} (v : x ∈ realSegment) : j
    (upperChart (x, 0)) = f x := (a.upperFrame _ v).apply_zero
lemma BoundaryFraming.lowerChart_eq (a : BoundaryFraming f g j) {x} (v : x ∈ realSegment) : j
    (restoreParabola (x, 0)) = g x := (a.lowerFrame _ v).apply_zero
lemma BoundaryFraming.left_signedEndpoint (a : BoundaryFraming f g j) (s) : f
    (signedEndpoint s) = j (cornerPoint s) := by rw [←a.upperChart_eq (signedEndpoint_realSegment s), upperChart_signedEndpoint]
lemma BoundaryFraming.right_signedEndpoint (a : BoundaryFraming f g j) (s) : g
    (signedEndpoint s) = j (cornerPoint s) := by rw [←a.lowerChart_eq (signedEndpoint_realSegment s), restoreParabola_signedEndpoint]
lemma BoundaryFraming.upper_incidence (c : BoundaryFraming f g j) (a : ParametrizesArc f A) {z}
  (e:z∈segmentImage upperChart) :∀ᶠx in 𝓝 z,j x∈A↔OnUpperSheet x:=by
 obtain ⟨x, h, rfl⟩ := e
 have r := a.eventually_mem_sheet_iff (c.upperFrame _ h)
 have m : ContinuousAt upperCoordinates (upperChart (x, 0)) := (smoothAt_upperCoordinates _).continuousAt
 filter_upwards[m.eventually (by simpa using r)] with x s
 rw [← upperChart_upperCoordinates x, onUpperSheet_upperChart]; exact s
lemma BoundaryFraming.lower_incidence (c : BoundaryFraming f g j) (a : ParametrizesArc g A) {z}
  (e:z∈segmentImage restoreParabola) :∀ᶠx in 𝓝 z,j x∈A↔OnLowerSheet x:=by
 obtain ⟨x, h, rfl⟩ := e
 have r := a.eventually_mem_sheet_iff (c.lowerFrame _ h)
 have m : ContinuousAt straightenParabola (restoreParabola (x, 0)) := (smoothAt_straightenParabola _).continuousAt
 filter_upwards[m.eventually (by simpa using r)] with x s
 rw [← restoreParabola_straightenParabola x, onLowerSheet_restoreParabola]; exact s

lemma BoundaryFraming.localDiffeoAt_boundary (c : BoundaryFraming f g j) {x}
    (m : x ∈ inFirstPlane bigonBoundary) : LocalDiffeoAt j x := by
 rw [bigonBoundary_segmentImage] at m
 rcases m with (⟨_, a, rfl⟩|⟨_, d, rfl⟩)
 · exact (c.upperFrame _ a).localDiffeoAt.of_comp_localDiffeoAt (inverseGerms_upperChart _).localDiffeoAt
 exact (c.lowerFrame _ d).localDiffeoAt.of_comp_localDiffeoAt (inverseGerms_restoreParabola _).localDiffeoAt

structure IntersectionArc (A B D : Set M) (f : ℂ → M) : Prop where
  arcOnSheet : ParametrizesArc f A
  intersections :∀ x ∈ realSegment, f x ∈ B → ∃ s, x = signedEndpoint s
  avoids :∀ x ∈ realSegment, f x ∉ D
lemma onUpperSheet_closed : IsClosed {z|OnUpperSheet z} := by
 rw [show OnUpperSheet = (fun x => (upperCoordinates x).2 = 0) from funext (fun x => propext (by nth_rw 1[← upperChart_upperCoordinates x]; exact onUpperSheet_upperChart))]
 exact isClosed_eq ((continuous_iff_continuousAt.mpr fun x => (smoothAt_upperCoordinates x).continuousAt).snd)
    continuous_const
lemma onLowerSheet_closed : IsClosed {z|OnLowerSheet z} := by
 rw [show OnLowerSheet = (fun x => (straightenParabola x).2 = 0) from funext (fun x => propext onLowerSheet_iff)]
 exact isClosed_eq cont_straightenParabola.snd continuous_const

lemma BoundaryFraming.compatibleCharts_boundary (c : BoundaryFraming f g j) (u : IsClosed A)
    (v : IsClosed B) (w : IsClosed D)
  (a:IntersectionArc A B D f)(b:IntersectionArc B A D g):∀ᶠx in 𝓝ˢ (inFirstPlane bigonBoundary),CompatibleCharts A B D j x:=by

 rw[eventually_nhdsSet_iff_forall]
 intro x r
 have d : ContinuousAt j x := (c.localDiffeoAt_boundary r).smoothAt.continuousAt
 apply Eventually.and
 · by_cases h : OnUpperSheet x
   · exact c.upper_incidence a.arcOnSheet (by rw[←onUpperSheet_bigonBoundary]; exact ⟨r, h⟩)
   have m : j x ∉ A := by
     intro k
     rw[bigonBoundary_segmentImage, mem_union] at r
     rcases r with (i|⟨y, m, rfl⟩)
     · rw [←onUpperSheet_bigonBoundary] at i; exact h i.2
     obtain ⟨s, rfl⟩ := b.intersections _ m (c.lowerChart_eq m ▸ k)
     simp only [restoreParabola_signedEndpoint] at h
     exact h (corner_mem_both_sheets _).2.1
   filter_upwards [onUpperSheet_closed.isOpen_compl.eventually_mem h,
        d.eventually (u.isOpen_compl.eventually_mem m)] with z g k using iff_of_false k g
 apply Eventually.and
 · by_cases h : OnLowerSheet x
   · exact c.lower_incidence b.arcOnSheet (by rw[←onLowerSheet_bigonBoundary]; exact ⟨r, h⟩)
   have m : j x ∉ B := by
     intro k
     rw[bigonBoundary_segmentImage, mem_union] at r
     rcases r with (⟨y, m, rfl⟩|i)
     · obtain ⟨s, rfl⟩ := a.intersections _ m (c.upperChart_eq m ▸ k)
       simp only [upperChart_signedEndpoint] at h
       exact h (corner_mem_both_sheets _).2.2
     rw [←onLowerSheet_bigonBoundary] at i; exact h i.2
   filter_upwards [onLowerSheet_closed.isOpen_compl.eventually_mem h,
        d.eventually (v.isOpen_compl.eventually_mem m)] with z g k using iff_of_false k g

 refine d.eventually (w.isOpen_compl.eventually_mem ?_)
 rw [bigonBoundary_segmentImage] at r
 rcases r with (⟨_, h, rfl⟩|⟨_, h, rfl⟩)
 · exact (c.upperChart_eq h).symm ▸ a.avoids _ h
 exact (c.lowerChart_eq h).symm ▸ b.avoids _ h

variable {F G : N → ℂ → M} {J : N → complexTwoSpace → M}

structure DisjointArcs (A B D : Set M) (F : N → ℂ → M) : Prop where
 arcs :∀ n, IntersectionArc A B D (F n)
 disjoint :∀ {x}, x ∈ realSegment →∀ {y}, y ∈ realSegment →∀ {n m}, F n x = F m y → n = m ∧ x = y

lemma arc_intersection {x y : ℂ} (l : x ∈ realSegment) (r : y ∈ realSegment)
   {n m : N} (h : DisjointArcs A B D F) (t : DisjointArcs B A D G) (c :∀ n, BoundaryFraming (F n) (G n) (J n))
   (e : J n (upperChart (x, 0)) = J m (restoreParabola (y, 0))) :
    n = m ∧ upperChart (x, 0) = restoreParabola (y, 0) := by
  rw [(c n).upperChart_eq l, (c m).lowerChart_eq r] at e
  obtain ⟨s, rfl⟩ := (t.arcs m).intersections _ r (e ▸ ((h.arcs n).arcOnSheet x).1)
  obtain ⟨rfl, rfl⟩ := h.disjoint l (signedEndpoint_realSegment s) (e.trans <| (c m).right_signedEndpoint s|>.trans ((c m).left_signedEndpoint s).symm)
  simp [upperChart_signedEndpoint, restoreParabola_signedEndpoint]

lemma whitneyNeighborhood_of_arcs (c :∀ n, BoundaryFraming (F n) (G n) (J n)) (u : IsClosed A)
    (v : IsClosed B) (w : IsClosed D)
  (h : DisjointArcs A B D F) (t : DisjointArcs B A D G)
  (full : A ∩ B ⊆ D ∪ ⋃n, range (F n ∘ signedEndpoint)) :
  WhitneyNeighborhood A B D J := by
  have m (n n': N) (x y) (d : x ∈ inFirstPlane bigonBoundary) (f : y ∈ inFirstPlane bigonBoundary) (e : J n x = J n' y) : n = n' ∧ x = y := by
    rw [bigonBoundary_segmentImage] at d f
    rcases d with (⟨x, z, rfl⟩|⟨x, z, rfl⟩)<;> rcases f with (⟨y, q, rfl⟩|⟨y, q, rfl⟩)
    · obtain ⟨rfl, rfl⟩ := h.disjoint z q <| ((c n).upperChart_eq z).symm.trans (e.trans <| (c n').upperChart_eq q)
      simp
    · exact arc_intersection z q h t c e
    · exact (arc_intersection q z h t c e.symm).imp Eq.symm Eq.symm
    obtain ⟨rfl, rfl⟩ := t.disjoint z q <| ((c n).lowerChart_eq z).symm.trans (e.trans <| (c n').lowerChart_eq q)
    simp
  have a (n : N) : DiffeoOn (J n) (inFirstPlane bigonBoundary) :=
     ⟨fun _ e => (c _).localDiffeoAt_boundary e, fun _ i _ j b => (m _ _ _ _ i j b).2⟩

  refine ⟨⟨fun _ => (a _).homeoOn, fun _ => (c _).compatibleCharts_boundary u v w (h.arcs _) (t.arcs _),
      fun _ _ z => disjoint_left.mpr ?_,?_⟩, a⟩
  · rintro _ ⟨x, p, rfl⟩ ⟨y, j, e⟩
    exact z (m _ _ x y p j e.symm).1
  simpa only [show ∀ n, F n ∘ signedEndpoint = J n ∘ cornerPoint from
     fun n => funext (fun s => (c _).left_signedEndpoint s)] using full

end DifferentialTopology.Handles.WhitneyDisk

end

end

end OAI
