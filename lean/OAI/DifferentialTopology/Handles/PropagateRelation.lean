module

public import OAI.DifferentialTopology.Handles.CrossingRelations

namespace OAI

@[expose] public section

/-! Extend from the double point to an untouched chord. -/

open Set Function Filter Topology TopologicalSpace Metric Module
open scoped ContDiff
set_option autoImplicit false
noncomputable section
namespace DifferentialTopology.Handles

variable {X : Type}
 [TopologicalSpace X] [SmoothRetract X]

def movingChord (o : FingerChart X) (c : normalThreeSpace → ℝ) (x : ℝ) : timeParameter → X :=
 fun t => o.chart (t.val * c (longitudinalAxis x), longitudinalAxis x)

def originalChord (o : FingerChart X) : ℝ → timeParameter → X := movingChord o (fun _ => 1)

omit [SmoothRetract X] [TopologicalSpace X] in lemma movingChord_eq_of_height_one {c : normalThreeSpace → ℝ} {x : ℝ} (o : FingerChart X)
 (e : c (longitudinalAxis x) = 1) : movingChord o c x = originalChord o x := by
 ext
 simp [originalChord, movingChord, e]

def InPositiveRadius (o : FingerChart X) (x : ℝ) := 0 ≤ x ∧ x<o.radius

variable {o : FingerChart X} {c : normalThreeSpace → ℝ} {U V R B P : Set X}
 {x : ℝ}
 {G : Type}[Group G] {H : (timeParameter → X) → G}

omit [TopologicalSpace X] [SmoothRetract X] in lemma InPositiveRadius.axis_mem_ball (r : InPositiveRadius o x) : longitudinalAxis x ∈ ball (0 : normalThreeSpace) o.radius := by
 rw[mem_ball, longitudinalAxis, Prod.dist_eq, Prod.dist_eq]
 simpa [max_lt_iff, abs_of_nonneg r.1] using (show
    (x<o.radius ∧ 0<o.radius) ∧ 0<o.radius from ⟨⟨r.2, r.1.trans_lt r.2⟩, r.1.trans_lt r.2⟩)

omit [TopologicalSpace X] [SmoothRetract X] in lemma InPositiveRadius.mono {y : ℝ} (r : InPositiveRadius o x) (i : y ∈ Icc 0 x) :
  InPositiveRadius o y := ⟨i.1, i.2.trans_lt r.2⟩

lemma ExteriorModel.mem_fingerDomain (n : ExteriorModel o c U)
   (r : InPositiveRadius o x) (t : timeParameter) :
    (t.val*c (longitudinalAxis x), longitudinalAxis x) ∈ o.domain := by
   refine ⟨?_, r.axis_mem_ball⟩
   by_cases i : 0 ≤ c (longitudinalAxis x)
   · exact n.connectedInterval.ordConnected.out (n.containsUnitInterval zero_mem_timeInterval) (n.memInterval _)
        ⟨mul_nonneg t.prop.1 i, mul_le_of_le_one_left i t.prop.2⟩
   exact n.connectedInterval.ordConnected.out (n.memInterval _) (n.containsUnitInterval zero_mem_timeInterval)
     ⟨le_trans (one_mul (c _)).symm.le
       (mul_le_mul_of_nonpos_right t.prop.2 (le_of_not_ge i)),
       mul_nonpos_of_nonneg_of_nonpos t.prop.1 (le_of_not_ge i)⟩

lemma ExteriorModel.continuousOn_movingChord (n : ExteriorModel o c U)
 (r : InPositiveRadius o x) : ContinuousOn (uncurry (movingChord o c)) (Icc 0 x ×ˢ univ) := by
 have : Continuous c := continuous_iff_continuousAt.mpr fun x => (n.smoothAt x).continuousAt
 exact n.diffeoOn.cont.comp
     (show ContinuousOn
        (fun p : ℝ×timeParameter => (p.2.val*c (longitudinalAxis p.1), longitudinalAxis p.1))
        _ from by fun_prop)
     (fun _ j => n.mem_fingerDomain (r.mono j.1) _)

lemma ExteriorModel.regularChord (n : ExteriorModel o c U) (r : InPositiveRadius o x)
    (e : c (longitudinalAxis x) ≠ 0) :
 RegularChord U (movingChord o c x) := by
 have v : (0, longitudinalAxis x) ∈ o.domain := ⟨n.containsUnitInterval zero_mem_timeInterval, r.axis_mem_ball⟩
 have w : (c (longitudinalAxis x), longitudinalAxis x) ∈ o.domain := ⟨n.memInterval _, r.axis_mem_ball⟩
 have a : (0, longitudinalAxis x) ∈ fixedPanel := ⟨rfl, rfl⟩
 have b : (c (longitudinalAxis x), longitudinalAxis x) ∈ displacedPanel c := ⟨rfl, rfl⟩
 have y : movingChord o c x 0 = o.chart (0, longitudinalAxis x) := by simp[movingChord]
 have z : movingChord o c x 1 = o.chart (c (longitudinalAxis x), longitudinalAxis x) := by simp[movingChord]
 refine ⟨⟨(n.continuousOn_movingChord r).comp_continuous (f := fun t => (x, t)) (by fun_prop)
     (fun _ => ⟨⟨r.1, le_rfl⟩, trivial⟩),
     by rw[y]; exact (n.incidence _ v).mpr (.inl a),
     by rw[z]; exact (n.incidence _ w).mpr (.inr b),?_⟩,

     y.symm ▸ n.fixedCoordinates_wall v a (fun i => e i.1.symm),
     z.symm ▸ n.displacedCoordinates_wall w b (fun i => e i.1)⟩
 intro t j
 by_contra h
 rcases (n.incidence _ (n.mem_fingerDomain r t)).mp h with b|b
 · exact mul_ne_zero (show 0<t.val from j.1).ne' e b.1
 exact (show t.val<1 from j.2).ne (mul_right_cancel₀ e (b.1.trans (one_mul _).symm))

omit [SmoothRetract X] [TopologicalSpace X] in lemma AdmissibleHeight.exists_last_zero (m : AdmissibleHeight o c)
   (a : 0 ≤ x) (b : c (longitudinalAxis 0)<0) (d : 0<c (longitudinalAxis x)) :
 ∃ r ∈ Icc 0 x, r<x ∧ c (longitudinalAxis r) = 0 ∧∀ y ∈ Ioc r x, c (longitudinalAxis y) ≠ 0 := by
  let f := c ∘ longitudinalAxis
  have s : Continuous c := continuous_iff_continuousAt.mpr fun x => (m.smoothAt x).continuousAt
  have q : Continuous f := s.comp cont_longitudinalAxis
  obtain ⟨t, u, v⟩ := intermediate_value_Icc a q.continuousOn (show 0 ∈ Icc (f 0) (f x) from
      ⟨b.le, d.le⟩)
  obtain ⟨r, ⟨r₀, r₁⟩, y⟩ :=
    (isCompact_Icc.inter_right (isClosed_singleton.preimage q)).exists_isMaxOn
      ⟨t, u, show f t = 0 from v⟩ (f := id) continuousOn_id
  have p : r<x := lt_of_le_of_ne r₀.2 (by
     rintro rfl; exact d.ne' r₁)
  exact ⟨r, r₀, p, r₁, fun _ j e => not_le.mpr j.1 (y ⟨⟨r₀.1.trans j.1.le, j.2⟩, e⟩)⟩

lemma CreatesCrossing.chordRelation_of_crossing {p : FingerMove X} (t : CreatesCrossing o p)
    (n : ExteriorModel o p.height U)
  (i : InPositiveRadius o x) (e : p.height (longitudinalAxis x) = 1)
  (h : IsPathTransport U H) : HasChordRelation U H (originalChord o x) := by
  have u : 0<p.height (longitudinalAxis x) := e.symm ▸ zero_lt_one
  obtain ⟨r, r₀, k, a, d⟩ := t.exists_last_zero i.1 (by simpa using t.negativeAtZero) u
  have s : Ioc r x ⊆ Icc 0 x := Ioc_subset_Icc_self.trans (Icc_subset_Icc_left r₀.1)
  have T :∀ y ∈ Ioc r x, RegularChord U (movingChord o p.height y) :=
      fun _ j => n.regularChord (i.mono (s j)) (d _ j)
  let z : fingerCoordinates := (0, longitudinalAxis r)
  have m : z ∈ o.domain := ⟨n.containsUnitInterval zero_mem_timeInterval, (i.mono r₀).axis_mem_ball⟩
  obtain ⟨W, O, Z, w⟩ := n.transverse m ⟨rfl, rfl⟩ ⟨a.symm, rfl⟩ h
      (crossingCoordinates_localDiffeoAt _ (t.smoothAt _) (t.crossing _ a))
  have R : Tendsto (movingChord o p.height) (𝓝[Icc 0 x] r) (compactOpenNhds univ (movingChord o p.height r)) :=
    reach_compactOpenNhds (fun _ j => by rw[←nhdsWithin_prod_eq]; exact n.continuousOn_movingChord i _ ⟨r₀, j⟩)

  have : NeBot (𝓝[Ioc r x] r) := mem_closure_iff_nhdsWithin_neBot.mp (by
      rw[closure_Ioc k.ne]
      exact ⟨le_rfl, k.le⟩)
  obtain ⟨y, J, M⟩ := (eventually_mem_nhdsWithin.and
    ((R.mono_left (nhdsWithin_mono r s)).eventually
      (compactOpenNhds_open isCompact_univ Subset.rfl O (by intro _ _; simpa [movingChord, a])))).exists
  have E := w.hasChordRelation h O (fun _ => M trivial) (T _ J).toExteriorChord
  have Q := (hasChordRelation_iff_of_family h n.openExterior isPreconnected_Ioc
       ((n.continuousOn_movingChord i).mono (prod_mono s Subset.rfl)) T J ⟨k, le_rfl⟩).mp E
  rwa[movingChord_eq_of_height_one o e] at Q

lemma FingerChart.Admissible.exterior_before_move (m : o.Admissible U V R B P)
  (u : IsOpen U) : ExteriorModel o (fun _ => 1) U :=
 ⟨m.toRegularFingerChart, ⟨by fun_prop, fun _ => m.containsUnitInterval one_mem_timeInterval, fun _ => le_rfl⟩,
   u, fun _ i => (m.incidence _ i).panel_iff⟩

lemma FingerChart.Admissible.chordRelation_iff_axis (m : o.Admissible U V R B P) (u : IsOpen U)
  (r : InPositiveRadius o x) (h : IsPathTransport U H) :
   HasChordRelation U H (originalChord o x) ↔ HasChordRelation U H o.axis := by
 have n := m.exterior_before_move u
 have a : originalChord o 0 = o.axis := by
    ext; simp[originalChord, movingChord, FingerChart.axis, axisPath]
 rw [←a]
 exact hasChordRelation_iff_of_family h u isPreconnected_Icc (n.continuousOn_movingChord r) (fun _ i => n.regularChord (r.mono i) one_ne_zero)
    ⟨r.1, le_rfl⟩ ⟨le_rfl, r.1⟩

lemma RegularFingerChart.chord_mem_chart (m : RegularFingerChart o)
  (r : InPositiveRadius o x) (t : timeParameter) :
  originalChord o x t ∈ o.image :=
    ⟨(t.val*1, longitudinalAxis x), ⟨by simpa using m.containsUnitInterval t.prop, r.axis_mem_ball⟩, rfl⟩

lemma RegularFingerChart.chord_avoids_arc (m : RegularFingerChart o) (r : InPositiveRadius o x)
    (n : x ≠ 0) (t : timeParameter) :
    originalChord o x t ∉ arcImage o.chart := by
 rintro ⟨q, i, e⟩
 have y := m.diffeoOn.injOn (m.axis_subset_domain i)
       (x₂ := (t.val*1, longitudinalAxis x)) ⟨by simpa using m.containsUnitInterval t.prop, r.axis_mem_ball⟩ e
 exact n (longitudinalAxis_eq0.mp ((congr_arg Prod.snd y).symm.trans i.2))

end DifferentialTopology.Handles

end

end

end OAI
