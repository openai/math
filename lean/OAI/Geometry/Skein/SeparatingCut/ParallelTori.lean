import OAI.Geometry.Skein.SeparatingCut.AmbientIsotopy
import OAI.Geometry.Skein.SeparatingCut.Grading
import OAI.Geometry.Skein.SeparatingCut.PhasedGluing

/-!
Oppositely framed parallel tori in a tube carry a phase supported in the tube. Inserting this pair
between vacuum fillings gives its closed class.
-/

/-! ## Vacuum sectors and fillings -/

namespace OAI.Geometry.Skein.SeparatingCut

open scoped ContDiff _root_.Topology _root_.Manifold Function
open Function Set Filter Manifold.PartialDiffeomorph
noncomputable section

variable {S : Ambient} {a b c : Boundary S}

/-- Empty link background. -/
def trivialPhase (a : Boundary S) (e : a.link = S.nilLink) : PhasedBoundary a :=
  ⟨1, by rw [e]; exact fun _ _ => Phases.PhaseAt.bare id continuousWithinAt_const⟩

lemma face_empty (a : Boundary S) (e : a.link = S.nilLink) : a.frame = 0 := by
  unfold Boundary.frame
  funext x
  ext y : 1
  rw [e]
  rfl

abbrev emptySheet (S : Ambient) := FramedSubmanifold.empty AmbientSpace S.X 2

private def emptyRelativeFilling (a b : Boundary S)
    (h : a.link = S.nilLink) (j : b.link = S.nilLink) (l : a.time < b.time) :
    RelativeFilling a b where
  slots := []
  sheet := emptySheet S
  valid := {
    lt := l
    apart := List.Pairwise.nil
    fits := by simp
    matchSlots := by simp
    floor := fun _ _ => by rw [face_empty _ h]; exact EventuallyEq.rfl
    ceiling := fun _ _ => by rw [face_empty _ j]; exact EventuallyEq.rfl
    bounded := show IsCompact (∅ ∩ _) from by rw [empty_inter]; exact isCompact_empty }

def vacuum (h : a.link = S.nilLink) (j : b.link = S.nilLink) (l : a.time < b.time) :
    PhasedFilling (trivialPhase a h) (trivialPhase b j) where
  rep := emptyRelativeFilling a b h j l
  u := 1
  phase _ _ := Phases.PhaseAt.bare id continuousWithinAt_const
  low _ _ := EventuallyEq.rfl
  high _ _ := EventuallyEq.rfl

variable (e : a.link = S.nilLink) (f : b.link = S.nilLink)
    (l : a.time < b.time) (q : c.link = S.nilLink) (r : b.time < c.time)

lemma vacuum_deg (Q : GradingRule S) :
    Q.deg (vacuum e f l).rep = 0 := by
  let F := (vacuum e f l).rep
  have g : F.exteriorSurface = ∅ := empty_inter ..
  unfold GradingRule.deg GradingRule.shift
  change Q.scale (0 : Bidegree) + (0, Q.surfaceInvariant F.exteriorSurface) = 0
  rw [g, Q.void.2, map_zero]
  rfl

lemma vacuum_join :
    (vacuum f q r).glue (vacuum e f l) = vacuum e q (l.trans r) := by
  refine PhasedFilling.ext (RelativeFilling.ext rfl (FramedSubmanifold.ext_frame _ _ ?_)) ?_
  · funext y
    change (if S.height y < b.time then _ else _) = _
    split <;> rfl
  · funext y
    rw [PhasedFilling.glue_u]
    unfold PhasedFilling.join
    split <;> rfl

lemma vacuum_slots : (vacuum e f l).rep.slots = [] := rfl

namespace Band
variable (J : Band)

def early (S : Ambient) : Cut S := ⟨J.lo, S.nilLink, J.left⟩

def late (S : Ambient) : Cut S := ⟨J.hi, S.nilLink, J.right⟩

def α (S : Ambient) : PhasedBoundary (J.early S).face := trivialPhase _ rfl

def β (S : Ambient) : PhasedBoundary (J.late S).face := trivialPhase _ rfl

def above (S : Ambient) : PhasedFilling (J.β S) (PhasedBoundary.high S) :=
  vacuum rfl rfl (J.late S).lt_hi

def below (S : Ambient) : PhasedFilling (PhasedBoundary.low S) (J.α S) :=
  vacuum rfl rfl (J.early S).lo_lt

/-- Empty cylinder. -/
def betweenVacuum (S : Ambient) : PhasedFilling (J.α S) (J.β S) := vacuum rfl rfl J.lt

def fromBottom (S : Ambient) : PhasedFilling (PhasedBoundary.low S) (J.β S) :=
  vacuum rfl rfl (J.late S).lo_lt

lemma glue_betweenVacuum (S : Ambient) :
    (J.betweenVacuum S).glue (J.below S) = J.fromBottom S :=
  vacuum_join ..

end Band

end

end OAI.Geometry.Skein.SeparatingCut

namespace OAI.Geometry.Skein.SeparatingCut

open scoped ContDiff _root_.Topology _root_.Manifold Function
open Function Set Filter Manifold.PartialDiffeomorph
noncomputable section

variable {S : Ambient}

abbrev parallelPoint := ParallelTori.coord 0

/-- Plus/minus normalization of the two frames. -/
def basisOn (s : Bool) : Euclidean 2 ≃L[ℝ] Euclidean 2 :=
  if s then ContinuousLinearEquiv.refl ℝ _ else Classical.choose (exists_negative_det _)

lemma basisOn_det : (basisOn false).toContinuousLinearMap.det < 0 :=
  Classical.choose_spec (exists_negative_det _)

lemma parallelPoint_sep : (parallelPoint true).val ≠ (parallelPoint false).val := by
  intro h
  exact (by decide : true ≠ false) (ParallelTori.coord_inj (Subtype.ext h)).2

lemma parallelPoint_norm (s : Bool) : ‖(parallelPoint s).val‖ = 1/2 := by
  cases s <;> simp [ParallelTori.coord, ParallelTori.axis]

structure ParallelTori (A : IndexedFilling S) (T : FramedTube S.X) : Prop where
  slots : (record A).slots = []
  range : (record A).sheet.support = ⋃ s, Set.range (T.sliceMap (parallelPoint s))
  frame (s : Bool) (z : Torus) (v : TubeModel) :
    (record A).sheet.frame (T.sliceMap (parallelPoint s) z)
      (T.chart.tangent (z, (parallelPoint s).val) v) = basisOn s v.2

lemma parallelPoint_ne {s t} : s ≠ t → parallelPoint s ≠ parallelPoint t :=
  fun e h => e (ParallelTori.coord_inj h).2

namespace ParallelTori

variable {A : IndexedFilling S} {T : FramedTube S.X} (b : SeparatingCut.ParallelTori A T) {x : S.X}

include b
lemma atPoint_mem (s z) : T.sliceMap (parallelPoint s) z ∈ (record A).sheet.support := by
  rw [b.range]
  exact mem_iUnion_of_mem s (mem_range_self _)

lemma exists_atPoint (a : x ∈ (record A).sheet.support) :
    ∃ s z, T.sliceMap (parallelPoint s) z = x :=
  Set.mem_iUnion.mp (b.range ▸ a)

end ParallelTori

end

end OAI.Geometry.Skein.SeparatingCut

/-! ## Lift supported in a slot tube -/

namespace OAI.Geometry.Skein.SeparatingCut

open scoped ContDiff _root_.Topology _root_.Manifold Function
open Function Set Filter Manifold.PartialDiffeomorph
noncomputable section

namespace ParallelTori
open OppositeFramings
open Phases
variable {S : Ambient}

lemma small (s : Bool) : ‖(parallelPoint s).val‖ < inRadius := by
  rw [parallelPoint_norm]
  norm_num [inRadius]

def τ := pairPhase (basisOn false) (parallelPoint true).val (parallelPoint false).val

def ray (s : Bool) (x : Euclidean 2) := basisOn s (x - (parallelPoint s).val)

lemma τ_ray (s : Bool) :
    ContinuousAt (τ / (unitDirection ∘ ray s)) (parallelPoint s).val := by
  cases s
  · exact continuous_neg (small _) (small _) _ parallelPoint_sep
  · exact continuous_pos basisOn_det (small _) (small _) parallelPoint_sep

lemma projection_sm :
    ContMDiff 𝓘(ℝ, TubeModel) (𝓡 2) ∞ (Prod.snd : TorusTube → Euclidean 2) := by
  have h : ContMDiff (𝓘(ℝ, TorusModel).prod (𝓡 2)) (𝓡 2)
     ∞ (Prod.snd : Torus × Euclidean 2 → Euclidean 2) := contMDiff_snd
  rwa [← modelWithCornersSelf_prod] at h

lemma projection_tangent (p : TorusTube) :
    mfderiv 𝓘(ℝ, TubeModel) (𝓡 2) (Prod.snd : TorusTube → Euclidean 2) p =
      ContinuousLinearMap.snd ℝ TorusModel (Euclidean 2) := by
  have h := mfderiv_snd (I := 𝓘(ℝ, TorusModel)) (I' := 𝓡 2) (x := p)
  rw [← modelWithCornersSelf_prod] at h
  exact h

variable (T : FramedTube S.X) {A : IndexedFilling S} {x : S.X}

def tubeCoordinate := Prod.snd ∘ T.chart.symm

def closedTube : Set S.X :=
  T.chart '' (univ ×ˢ Metric.closedBall (0 : Euclidean 2) outRadius)

lemma lies : (univ ×ˢ Metric.closedBall (0 : Euclidean 2) outRadius) ⊆
    (univ ×ˢ disk 2 : Set TorusTube) := by
  rintro p ⟨_, h⟩
  exact ⟨trivial, (Metric.mem_closedBall.mp h).trans_lt
    (by norm_num [outRadius])⟩

lemma closedTube_target : closedTube T ⊆ T.chart.target :=
  Set.image_subset_iff.mpr fun _ i => T.chart.mem_target (T.source_contains (lies i))

lemma closedTube_compact : IsCompact (closedTube T) :=
  (isCompact_univ.prod (isCompact_closedBall ..)).image_of_continuousOn
    (T.chart.continuousOn.mono (lies.trans T.source_contains))

lemma closedTube_pt (s : Bool) (z : Torus) : T.sliceMap (parallelPoint s) z ∈ closedTube T :=
  mem_image_of_mem _ (show (z, (parallelPoint s).val) ∈ univ ×ˢ Metric.closedBall 0 outRadius from
    ⟨trivial,mem_closedBall_zero_iff.mpr (by rw [parallelPoint_norm]; norm_num [outRadius])⟩)

def tubePhase : S.X → Circle := by
  classical exact fun y => if y ∈ T.chart.target then τ (tubeCoordinate T y) else 1

lemma tubePhase_off (a : x ∉ closedTube T) : tubePhase T x = 1 := by
  classical
  unfold tubePhase
  split
  · rename_i e
    refine pairPhase_eq _ ?_
    refine le_of_not_gt fun h => a ?_
    rw [← T.chart.apply_symm_apply e]
    exact mem_image_of_mem _ ⟨by trivial, mem_closedBall_zero_iff.mpr h.le⟩
  · rfl

lemma tubePhase_near (a : x ∈ T.chart.target) :
    τ ∘ tubeCoordinate T =ᶠ[𝓝 x] tubePhase T := by
  filter_upwards [T.chart.open_target.mem_nhds a] with y hy
  simp [tubePhase, hy]

lemma coordinate_atPoint (s : Bool) (z : Torus) :
    tubeCoordinate T (T.sliceMap (parallelPoint s) z) = (parallelPoint s).val := by
  simp only [FramedTube.sliceMap, tubeCoordinate, Function.comp_apply,
    T.chart.symm_apply_apply (T.mem_source ..)]

lemma coordinate_parallelPoint (a : x ∈ T.chart.target) (s : Bool)
    (e : tubeCoordinate T x = (parallelPoint s).val) :
    x = T.sliceMap (parallelPoint s) (T.chart.symm x).1 := by
  rw [FramedTube.sliceMap, ← e]
  exact (T.chart.apply_symm_apply a).symm

def normal (s : Bool) := ray s ∘ tubeCoordinate T

lemma ray_diff (s : Bool) (u : Euclidean 2) :
    HasFDerivAt (ray s) (basisOn s).toContinuousLinearMap u := by
  unfold ray
  simp only [map_sub]
  exact (basisOn s).hasFDerivAt.sub_const _

lemma sm_normal (s : Bool) (h : x ∈ T.chart.target) :
    ContMDiffAt (𝓡 4) (𝓡 2) ∞ (normal T s) x :=
  ((basisOn s).contDiff.comp (contDiff_id.sub contDiff_const)
    ).contMDiff.contMDiffAt.comp _
      (projection_sm.contMDiffAt.comp _ (T.chart.symm.contMDiffAt h))

lemma tangent (s : Bool) {p : TorusTube} (h : p ∈ T.chart.source)
    (v : TubeModel) :
    mfderiv (𝓡 4) (𝓡 2) (normal T s) (T.chart p)
      (T.chart.tangent p v) = basisOn s v.2 := by
  have g : T.chart p ∈ T.chart.target := T.chart.mem_target h
  have e :=
    mfderiv_comp _ ((sm_normal T s g).mdifferentiableAt (by simp)) (OAI.Geometry.Manifold.PartialDiffeomorph.mdifferentiableAt T.chart h)
  have f : (normal T s) ∘ T.chart =ᶠ[𝓝 p] ray s ∘ Prod.snd :=
    (T.chart.symm_comp_eventuallyEq_id h).mono fun _ a => congrArg (ray s ∘ Prod.snd) a
  rw [f.mfderiv_eq, mfderiv_comp p ((ray_diff ..).differentiableAt.mdifferentiableAt)
    (projection_sm.mdifferentiable (by simp) _), projection_tangent, mfderiv_eq_fderiv,
    (ray_diff ..).fderiv] at e
  exact DFunLike.congr_fun e.symm v

variable {T} (b : SeparatingCut.ParallelTori A T)
include b

lemma inside : (record A).sheet.support ⊆ closedTube T := by
  intro x h
  obtain ⟨s, z, rfl⟩ := b.exists_atPoint h
  exact closedTube_pt ..

omit b in
lemma no_other (s t : Bool) (z : Torus)
    (x : T.sliceMap (parallelPoint s) z ∈ (T.parallelTorus (parallelPoint t)).support) : s = t := by
  by_contra e
  refine Set.disjoint_left.mp (T.parallelTorus_disj (parallelPoint_ne e)) ?_ x
  rw [T.parallelTorus_support]; exact Set.mem_range_self _

lemma normal_ok (s : Bool) (z : Torus) :
    Normal (record A).sheet (T.sliceMap (parallelPoint s) z) (normal T s) where
  smooth := sm_normal T s (T.chart.mem_target (T.mem_source ..))
  tangent := by
    ext u : 1
    obtain ⟨v, rfl⟩ := (T.chart.tangentIso (T.mem_source (parallelPoint s) z)).surjective u
    exact (ParallelTori.tangent _ s (T.mem_source (parallelPoint s) z) v).trans (b.frame s z v).symm
  vanish := by
    apply mem_nhdsWithin_of_mem_nhds
    have h (t : Bool) : ∀ᶠ x in 𝓝 (T.sliceMap (parallelPoint s) z),
        x ∈ (T.parallelTorus (parallelPoint t)).support → s = t :=
      if a : s = t then Eventually.of_forall fun _ _ => a else
        ((T.parallelTorus_compact _).isClosed.isOpen_compl.eventually_mem
          (fun e => a (no_other s t z e : s = t))).mono fun _ w i => (w i).elim
    filter_upwards [h true, h false] with y p n m
    obtain ⟨t, q, rfl⟩ := b.exists_atPoint m
    have e : s = t := by
      cases t
      · apply n; rw [T.parallelTorus_support]; exact mem_range_self _
      · apply p; rw [T.parallelTorus_support]; exact mem_range_self _
    subst s
    simp only [normal, Function.comp_apply, coordinate_atPoint, ray, sub_self, map_zero]

theorem tubePhase_ok : PhaseOn (record A).sheet univ (tubePhase T) := by
  intro y a
  by_cases h : y ∈ (record A).sheet.support
  · obtain ⟨s, z, rfl⟩ := b.exists_atPoint h
    have g := closedTube_target T (closedTube_pt T s z)
    have c :
        ContinuousAt (τ / (unitDirection ∘ ray s)) (tubeCoordinate T
            (T.sliceMap (parallelPoint s) z)) := by
      rw [coordinate_atPoint]; exact τ_ray s
    have j := c.comp (f := tubeCoordinate T) (T.chart.symm.continuousAt g).snd
    change ContinuousAt (τ ∘ tubeCoordinate T / (unitDirection ∘ normal T s)) _ at j
    exact .carried h (b.normal_ok s z)
      (j.congr ((tubePhase_near T g).div EventuallyEq.rfl)).continuousWithinAt
  refine .bare h (ContinuousAt.continuousWithinAt ?_)
  by_cases g : y ∈ T.chart.target
  · have w (s : Bool) : tubeCoordinate T y ≠ (parallelPoint s).val :=
      fun f => h ((coordinate_parallelPoint _ g _ f).symm ▸ b.atPoint_mem s _)
    have c : ContinuousAt τ (tubeCoordinate T y) :=
      continuous_pairPhase basisOn_det (small _) (small _) (w _) (w _)
    exact (c.comp (f := tubeCoordinate T) (T.chart.symm.continuousAt g).snd).congr
      (tubePhase_near T g)
  refine continuousAt_const (y := (1 : Circle)) |>.congr ?_
  exact ((closedTube_compact _).isClosed.isOpen_compl.eventually_mem
    (mt (fun v => closedTube_target T v) g)).mono fun _ v => (tubePhase_off T v).symm

end ParallelTori

end

end OAI.Geometry.Skein.SeparatingCut

namespace OAI.Geometry.Skein.SeparatingCut

open scoped ContDiff _root_.Topology _root_.Manifold Function
open Function Set Filter Manifold.PartialDiffeomorph
noncomputable section

namespace ParallelTori

variable {S : Ambient}

def BetweenCuts (T : FramedTube S.X) (J : Band) : Prop :=
  closedTube T ⊆ S.gap J.lo J.hi

variable {A : IndexedFilling S} {T : FramedTube S.X} {J : Band}
          (b : SeparatingCut.ParallelTori A T) (w : BetweenCuts T J)

section
variable {x : S.X} (h : S.height x ∉ Ioo J.lo J.hi)
include w h
lemma eventually_outsideTube : ∀ᶠ y in 𝓝 x, y ∉ closedTube T :=
  (closedTube_compact T).isClosed.isOpen_compl.eventually_mem (mt (fun j => w j) h)

lemma tubePhase_eventually_one : tubePhase T =ᶠ[𝓝 x] 1 :=
  (eventually_outsideTube w h).mono fun _ => tubePhase_off _

include b in
lemma frame_eventually_zero : (record A).sheet.frame =ᶠ[𝓝 x] 0 :=
  (eventually_outsideTube w h).mono fun _ a => (record A).sheet.frame_zero_off_support _
    (mt (fun q => b.inside q) a)

end

def body : RelativeFilling (J.early S).face (J.late S).face where
  slots := []
  sheet := (record A).sheet
  valid := {
    lt := J.lt
    apart := List.Pairwise.nil
    fits := by simp
    matchSlots := by simp
    floor := fun x h => b.frame_eventually_zero w (fun t => t.1.ne h.symm)
    ceiling := fun x h => b.frame_eventually_zero w (fun t => t.2.ne h)
    bounded := by
      have a := (record A).valid.bounded
      unfold exteriorSupport exterior at a
      simp only [b.slots, Ambient.lo_time, Ambient.hi_time, S.slab_all, holes_nil,
        sdiff_empty, inter_univ] at a
      exact a.inter_right (exterior_closed ..) }

/-- Pair as an ordinary cylinder. -/
def action : PhasedFilling (J.α S) (J.β S) where
  rep := b.body w
  u := tubePhase T
  phase := b.tubePhase_ok.mono (subset_univ _)
  low _ h := tubePhase_eventually_one w (fun t => t.1.ne h.symm)
  high _ h := tubePhase_eventually_one w (fun t => t.2.ne h)

/-- Literal representative equality (Z-side placement). -/
lemma eq_glued_action : (record A) = (((J.above S).glue (b.action w)).glue (J.below S)).rep := by
  refine RelativeFilling.ext b.slots (FramedSubmanifold.ext_frame _ _ ?_)
  funext x
  change _ = if S.height x < J.lo then 0 else
      if S.height x < J.hi then _ else 0
  split
  · rename_i h
    exact (b.frame_eventually_zero w (fun t => t.1.not_gt h)).self_of_nhds
  split
  · rfl
  rename_i h
  exact (b.frame_eventually_zero w (fun t => h t.2)).self_of_nhds

variable (Q : GradingRule S)

include b in
lemma gradingInvariant_zero : Q.surfaceInvariant (record A).sheet.support = 0 := by
  let P := (T.parallelTorus (parallelPoint true)).support
  let N := (T.parallelTorus (parallelPoint false)).support
  have a := Q.torus (T.sliceDiffeomorph (parallelPoint true)).toHomeomorph
  have g := Q.torus (T.sliceDiffeomorph (parallelPoint false)).toHomeomorph
  have e : (record A).sheet.support = P ∪ N := by
    unfold P N
    rw [b.range, T.parallelTorus_support, T.parallelTorus_support]
    ext x
    exact ⟨fun h => by rcases mem_iUnion.mp h with ⟨_|_,hh⟩; exact Or.inr hh; exact Or.inl hh,
      fun z => z.elim (fun h => mem_iUnion.mpr ⟨true, h⟩) (fun h => mem_iUnion.mpr ⟨false, h⟩)⟩
  have j : LinkSet (P ∩ N) := by
    have h : P ∩ N = ∅ := (T.parallelTorus_disj (fun t => parallelPoint_sep
      (congrArg Subtype.val t))).inter_eq
    rw [h]; exact .void
  rw [e, (Q.union a.1 g.1 j).2, a.2, g.2, zero_add]

include b in
lemma deg : Q.deg (record A) = 0 := by
  have e : (record A).exteriorSurface = (record A).sheet.support := by
    simp [RelativeFilling.exteriorSurface, exteriorSupport, exterior, b.slots]
  unfold GradingRule.deg GradingRule.shift
  rw [e, b.gradingInvariant_zero Q, b.slots, List.map_nil, List.sum_nil, map_zero, zero_add]
  rfl

end ParallelTori

end

end OAI.Geometry.Skein.SeparatingCut

/-! ## Moving one pair with product framings -/

namespace OAI.Geometry.Skein.SeparatingCut

open scoped ContDiff _root_.Topology _root_.Manifold Function
open Function Set Filter Manifold.PartialDiffeomorph
noncomputable section

namespace ParallelTori

variable {S : Ambient}
    {T U : FramedTube S.X}
    {A B : IndexedFilling S}
    (b : SeparatingCut.ParallelTori A T) (q : SeparatingCut.ParallelTori B U)
    (m : PositiveDiffeomorph S)

include b q in
lemma matched (e : ∀ (z : Torus) (s),
   (m.chart ∘ T.chart) =ᶠ[𝓝 (z, (parallelPoint s).val)] U.chart) :
    (record A).sheet.pushforward m.chart = (record B).sheet := by
  have h (z : Torus) (s) : m.chart (T.sliceMap (parallelPoint s) z) =
      U.sliceMap (parallelPoint s) z := (e z s).self_of_nhds
  have f (z s) := tangent_congr (T.chart.trans m.chart) U.chart (e z s)
  have g : ((record A).sheet.pushforward m.chart).support =
      (record B).sheet.support := by
    change ((record A).sheet.pushforward m.f.toPartialDiffeomorph).support = _
    rw [FramedSubmanifold.pushforward_diff_support, b.range, image_iUnion, q.range]
    refine iUnion_congr fun s => ?_
    rw [← Set.range_comp]
    exact congrArg Set.range (funext fun z => h z s)
  apply FramedSubmanifold.ext g
  intro x a
  obtain ⟨s, z, rfl⟩ := q.exists_atPoint (g ▸ a)
  ext v : 1
  obtain ⟨w, rfl⟩ := (U.chart.tangentIso (U.mem_source (parallelPoint s) z)).surjective v
  rw [tangentIso_apply, q.frame, ← h, ← f z,
      T.chart.tangent_trans _ ⟨T.mem_source ..,by trivial⟩,ContinuousLinearMap.comp_apply]
  exact (FramedSubmanifold.pushforward_frame_apply (record A).sheet m.chart (by trivial :
    (T.sliceMap (parallelPoint s) z) ∈ m.chart.source) _).trans (b.frame _ _ w)

structure TubePath (T U : FramedTube S.X) where
  path : ℝ → FramedTube S.X
  eq₁ : path 0 = T
  eq₂ : path 1 = U
  sm (t : ℝ) (x) (_ : (x : TorusTube).2 ∈ disk 2) :
    ContMDiffAt (TimeProductModel TubeModel) (𝓡 4) ∞ (fun p => (path p.1).chart p.2) (t, x)

include b q in
theorem move_eq (u : TubePath T U) : LasagnaModule.mk A = LasagnaModule.mk B := by
  let c : ChartFamily S TubeModel TorusTube (univ ×ˢ disk 2) :=
    ⟨fun t => (u.path t).chart, fun t => (u.path t).source_contains,
      isOpen_univ.prod Metric.isOpen_ball, fun t x h => u.sm t x h.2⟩
  let k : Set (Euclidean 2) := Set.range (fun s => (parallelPoint s).val)
  obtain ⟨f, i, e⟩ := c.extendsChange (isCompact_univ.prod (show IsCompact k from
    Set.finite_range _ |>.isCompact)) (by
      rintro z ⟨y, a⟩
      obtain ⟨s, h⟩ := a
      exact ⟨y, h ▸ (parallelPoint s).prop⟩) 0 1
  apply (ordinaryEquiv S).injective
  rw [ordinaryEquiv_mk, ordinaryEquiv_mk, (record A).cls_move f i]
  refine congrArg RelativeFilling.cls (RelativeFilling.ext (by simp [b.slots, q.slots]) ?_)
  rw [RelativeFilling.push_sheet]
  apply matched b q
  intro z s
  have g : (f.chart ∘ (u.path 0).chart) =ᶠ[𝓝 (z, (parallelPoint s).val)] (u.path 1).chart :=
    e _ ⟨trivial, mem_range_self _⟩
  rwa [u.eq₁, u.eq₂] at g

end ParallelTori

end

end OAI.Geometry.Skein.SeparatingCut
