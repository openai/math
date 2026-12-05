module

public import OAI.DifferentialTopology.Handles.Resizing
public import OAI.DifferentialTopology.Handles.Relabeling
public import OAI.DifferentialTopology.LocalIsotopies

namespace OAI

@[expose] public section

/-! Trace through a change of size. -/

open Set Function Filter Topology TopologicalSpace Metric Module
open scoped ContDiff
open GeometricTopology.SmoothEmbedding
set_option autoImplicit false
noncomputable section
namespace DifferentialTopology

lemma SmoothAt.descend_localDiffeoAt {X Y Z : Type}
 [TopologicalSpace X] [SmoothRetract X] [TopologicalSpace Y] [SmoothRetract Y] [TopologicalSpace Z] [SmoothRetract Z]

    {p : X → Y} {q : Y → Z} {x}
    (a : SmoothAt (q ∘ p) x) (b : LocalDiffeoAt p x) : SmoothAt q (p x) := by
  obtain ⟨g, h⟩ := b.inverseGerms
  refine (h.inverseSmoothAt.thenComp (h.leftInverse_apply.symm ▸ a : SmoothAt (q ∘ p) _)).congrOfEqOnNhd ?_
  exact h.rightInverseNear.mono fun z e => (congr_arg q e).symm

lemma LocalDiffeoAt.descend_localDiffeoAt {X Y Z : Type}
 [TopologicalSpace X] [SmoothRetract X] [TopologicalSpace Y] [SmoothRetract Y] [TopologicalSpace Z] [SmoothRetract Z]

    {p : X → Y} {q : Y → Z} {x}
    (a : LocalDiffeoAt (q ∘ p) x) (b : LocalDiffeoAt p x) : LocalDiffeoAt q (p x) := by
  obtain ⟨g, h⟩ := b.inverseGerms
  refine (h.flip.localDiffeoAt.join (h.leftInverse_apply.symm ▸ a : LocalDiffeoAt (q ∘ p) _)).congrNear ?_
  exact h.rightInverseNear.mono fun z e => (congr_arg q e).symm

namespace Handles

variable {X Y : Type}
 [TopologicalSpace X] [SmoothRetract X] [CompactSpace X]
 [TopologicalSpace Y] [SmoothRetract Y] [CompactSpace Y]
variable [Nonempty X]
variable {I : Type} [Finite I] {k h : I → ℕ}
  {f : AttachingMaps k h X} {g : AttachingMaps h k Y} {c : X → Y}

omit [CompactSpace X] [Nonempty X] in
lemma exists_local_rescaling (a : AdmissibleAttachingMaps f) :
    ∃ u : ℝ × X → X, LocalDeformation u 1 (range (attachingMap f)) ∅ ∧
      ∀ t i z, ‖z.2‖ ≤ 1 → u (t, f i z) = f i (rescaleNormal t z) := by
  obtain ⟨s, q, b⟩ := a.exists_extension
  have e (w : ℝ × X) : ∃ r : X, ∀ i z, ‖z.2‖ ≤ s → w.2 = f i z → r = f i (rescaleNormal w.1 z) := by
    by_cases p : ∃ i z, ‖z.2‖ ≤ s ∧ w.2 = f i z
    · obtain ⟨i, z, d, j⟩ := p
      refine ⟨f i (rescaleNormal w.1 z),?_⟩
      intro l y m n
      obtain rfl := b.disjointImages d m (j.symm.trans n)
      rw [(b.diffeoOn _).injOn d m (j.symm.trans n)]
    exact ⟨w.2, fun i z m d => (p ⟨_, _, m, d⟩).elim⟩
  choose u d using e
  refine ⟨u, ⟨?_,?_, by simp⟩, fun _ i _ m => d _ i _ (m.trans q.le) rfl⟩
  · rintro _ ⟨⟨i, z⟩, rfl⟩
    let y := attachingCoordinates z
    have w := a.localDiffeoAt i y z.2.le
    change SmoothAt u (1, f i y)
    refine SmoothAt.descend_localDiffeoAt (p := Prod.map id (f i)) (x := (1, y)) ?_ (((InverseGerms.identity 1).localDiffeoAt).prodMap w)
    refine ((smooth_rescaleNormal 1).thenComp (by simpa using w.smoothAt : SmoothAt (f i) (rescaleNormal 1 y))).congrOfEqOnNhd ?_
    have h : ContinuousAt (fun p : ℝ × _ => ‖p.2.2‖) (1, y) := by fun_prop
    filter_upwards [h.eventually (gt_mem_nhds (lt_of_le_of_lt z.2.le q))] with p hp using
      d _ i _ hp.le rfl
  rw [EventuallyEq, eventually_nhdsSet_iff_forall]
  rintro _ ⟨⟨i, z⟩, rfl⟩
  let y := attachingCoordinates z
  filter_upwards [(a.localDiffeoAt i y z.2.le).image_mem_nhds (U := {p | ‖p.2‖ < s})
    ((isOpen_lt (continuous_norm.comp continuous_snd) continuous_const).mem_nhds
      (lt_of_le_of_lt z.2.le q))]
  rintro _ ⟨r, h, rfl⟩
  exact (d _ i _ h.le rfl).trans (by simp)

/-- Small changes of scale preserve the trace after composition with a cylinder. -/
lemma FramedSurgery.resize_local (a : FramedSurgery f g c) :
    ∀ᶠ t in 𝓝 (1:ℝ), ∀ b : FramedSurgery (resized t f) (resized t g) c, b.trace.withCylinder = a.trace.withCylinder := by
  classical
  obtain ⟨u, d, h0⟩ := exists_local_rescaling a.sourceAdmissible
  obtain ⟨p, B, n, l, j,-⟩ := d.exists_compact_deformation (isCompact_range a.sourceAdmissible.continuousInjection.continuous)
    (univ_mem : univ ∈ _)
  have z (t : ℝ) i (v : attachingChartDomain (k i) (h i)) (w : ‖v.2‖ ≤ 1) :
      p (t, f i v) = resized t f i v :=
    ((j.filter_mono (nhds_le_nhdsSet (mem_attachingImage f i v w))).self_of_nhds t).trans (h0 t i v w)
  obtain ⟨r, a', iv, iv'⟩ := a.swap
  let q (s : ℝ × Y) :=
    if s.2 ∈ openExterior g then c (p (s.1, r s.2)) else s.2
  have qe (y) : q (1, y) = y := by
    simp [q, l.initial]
    exact fun t => iv' t
  have qw (t) (m : 0 < t) i (v : attachingChartDomain (h i) (k i)) (w : ‖v.2‖ ≤ 1)
      (e : t*‖v.2‖ ≤ 1 ∨ FramedSurgery (resized t f) (resized t g) c) :
      q (t, g i v) = resized t g i v := by
    by_cases g0 : g i v ∈ openExterior g
    · simp only [q, g0, ite_true]
      have d := (a.targetAdmissible.mem_openExterior_iff w).mp g0
      obtain ⟨y, i0⟩ := exists_radialCoordinates d
      have r := And.intro (norm_pos_iff.mpr d) w
      rw [i0, a'.switchesRadialCoordinates _ _ _ r, z _ _ _ (radialCoordinates_mem _ _ r)]
      rcases e with e|e
      · rw [resized_radialCoordinates, resized_radialCoordinates, a.switchesRadialCoordinates]
        exact ⟨mul_pos m r.1, e⟩
      rw [e.switchesRadialCoordinates _ _ _ r]
    have d := not_not.mp (mt (a.targetAdmissible.mem_openExterior_iff w).mpr g0)
    simp [q, g0, resized, rescaleNormal, d, show (v.1, (0 : euclidean (k i))) = v from Prod.ext rfl d.symm]
  have l' : CompactDeformation q 1 univ := by
    refine ⟨?_, qe, by simp, isCompact_univ⟩
    intro y
    by_cases t : y ∈ openExterior g
    · apply SmoothAt.congrOfEqOnNhd (f := fun z => c (p (z.1, r z.2)))
      · exact (((SmoothAt.id (1 : ℝ)).split (a'.diffeoOn.smoothAt y t)).thenComp
          (l.smoothAt _)).thenComp (by simp [l.initial]; exact a.diffeoOn.smoothAt _ (a'.maps t))
      filter_upwards [continuousAt_snd.eventually (a.targetAdmissible.isOpen_openExterior.mem_nhds t)]
        with z w using ite_eq_left w
    obtain ⟨i, v, rfl⟩ := mem_iUnion.mp (not_not.mp t)
    have m := a.targetAdmissible.localDiffeoAt i (v, 0) (by simp)
    refine SmoothAt.descend_localDiffeoAt (p := Prod.map id (g i)) (x := (1, v, (0 : euclidean _))) ?_
      ((InverseGerms.identity _).localDiffeoAt.prodMap m)
    refine ((smooth_rescaleNormal 1).thenComp (by simpa using m.smoothAt : SmoothAt (g i) (rescaleNormal 1 (v, 0)))).congrOfEqOnNhd ?_
    have N : ∀ᶠ z : ℝ × attachingChartDomain (h i) (k i) in 𝓝 (1,v,0),
        0 < z.1 ∧ ‖z.2.2‖ < 1 ∧ z.1 * ‖z.2.2‖ < 1 := by
      apply IsOpen.eventually_mem
      · exact (isOpen_lt continuous_const continuous_fst).and
           ((isOpen_lt (by fun_prop) continuous_const).and (isOpen_lt (by fun_prop) continuous_const))
      change 0 < (1 : ℝ) ∧ ‖(0 : euclidean _)‖ < 1 ∧ 1 * ‖(0 : euclidean _)‖ < 1
      simp
    exact N.mono fun z w => qw _ w.1 _ _ w.2.1.le (.inl w.2.2.le)
  filter_upwards [l.ambientIsotopy (subset_univ _), l'.ambientIsotopy (subset_univ _), eventually_gt_nhds zero_lt_one]
    with t e e' m b
  obtain ⟨F, d, d'⟩ := e
  obtain ⟨G, w, w'⟩ := e'
  have o (r) : F (attachingMap f r) = attachingMap (resized t f) r :=
    (d' _).trans (z _ _ _ (attachingCoordinates_closedAttachingDomain r.2))
  have j := a.relabel b F G (.refl _) (.refl _) (.refl _) o
       (fun r => (w' _).trans (qw _ m _ _ (attachingCoordinates_closedAttachingDomain r.2) (.inr b)))
       (fun _ => rfl) (fun _ => rfl)
       (Handles.mem_closedExterior_iff a.sourceAdmissible b.sourceAdmissible F (.refl _) o (fun _ => Iff.rfl)) (by
         intro r' h
         simp [d', w', q, a.maps (closedExterior_subset_openExterior f h), iv (closedExterior_subset_openExterior f h)])
  rw [j, a.commutesWithCylinder.w_ambientIsotopy d.symm w]

lemma FramedSurgery.resize_withCylinder (a : FramedSurgery f g c) {s} (m : s ∈ Ioc (0 : ℝ) 1) :
    (a.resize m).trace.withCylinder = a.trace.withCylinder := by
  let P (s t : ℝ) := ∀ (b : FramedSurgery (resized s f) (resized s g) c)
      (d : FramedSurgery (resized t f) (resized t g) c), b.trace.withCylinder = d.trace.withCylinder
  have e (s) (w : s ∈ Ioc (0 : ℝ) 1) :
      ∀ᶠ t in 𝓝[Ioc (0:ℝ) 1] s, P s t ∧ P t s := by
    refine Eventually.filter_mono nhdsWithin_le_nhds ?_
    have v : Tendsto (fun y => y/s) (𝓝 s) (𝓝 1) := by
      conv_rhs => rw [← div_self w.1.ne']
      apply ContinuousAt.tendsto; fun_prop
    filter_upwards [v.eventually (a.resize w).resize_local] with r h

    simp only [resized_mul, mul_div_cancel₀ _ w.1.ne'] at h
    exact ⟨fun b d => (h d).symm, fun b d => h b⟩
  have i := isPreconnected_Ioc.induction₂' P e
    (fun _ _ _ _ q _ r t y z => (r y (a.resize q)).trans (t (a.resize q) z))
    m (right_mem_Ioc.mpr zero_lt_one)
  unfold P at i
  simp only [resized_one] at i
  exact i (a.resize m) a

end Handles
end DifferentialTopology

end

end

end OAI
