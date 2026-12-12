import OAI.Geometry.DifferentialTopology.Surgery.DisjointAttachments

/-!
Rescaling the normal disk of an attaching map preserves the framed surgery trace.
-/

namespace OAI.Geometry.DifferentialTopology.Surgery

open Set Function Filter _root_.Topology TopologicalSpace Metric Module
open scoped ContDiff
open Manifold.LocalDiffeomorphism

noncomputable section

variable {I : Type} {n m : ℕ} {k h : I → ℕ} {s t : ℝ}

def scaleNormal (s : ℝ) (z : AttachingModel n m) : AttachingModel n m := (z.1, s • z.2)

lemma scaleNormal_mul (t s) (z : AttachingModel n m) :
    scaleNormal (t*s) z = scaleNormal t (scaleNormal s z) := by simp [scaleNormal, mul_smul]

@[simp] lemma scaleNormal_one (z : AttachingModel n m) : scaleNormal 1 z = z := by
  simp [scaleNormal]

lemma scaleNormal_inv {s} (d : s ≠ 0) (z : AttachingModel n m) :
    scaleNormal s⁻¹ (scaleNormal s z) = z := by simp [← scaleNormal_mul,d]

lemma scaleNormal_rev {s} (d : s ≠ 0) (z : AttachingModel n m) :
    scaleNormal s (scaleNormal s⁻¹ z) = z := by simp [← scaleNormal_mul,d]

@[simp] lemma scaleNormal_radialArc (s : ℝ) (x : Sphere n) (y : Sphere m) (t : ℝ) :
    scaleNormal s (radialArc x y t) = radialArc x y (s*t) := by simp [scaleNormal, radialArc, mul_smul]

lemma norm_snd_scaleNormal (p : 0 ≤ s) (z : AttachingModel n m) :
    ‖(scaleNormal s z).2‖ = s * ‖z.2‖ := by simp [scaleNormal,norm_smul,abs_of_nonneg p]

lemma smooth_scaleNormal (s : ℝ) {z : AttachingModel n m} :
    SmoothAt (fun p : ℝ × AttachingModel n m => scaleNormal p.1 p.2) (s,z) := by unfold scaleNormal; fun_prop

lemma scaleNormal_isDiffeomorphism (n m : ℕ) (d : s ≠ 0) :
    IsDiffeomorphism (scaleNormal (n := n) (m := m) s) := by
  refine ⟨fun x => SmoothInverseAt.regularAt (g := scaleNormal s⁻¹) ⟨⟨?_, ?_, ?_⟩, ?_⟩,
     ⟨LeftInverse.injective (scaleNormal_inv d), RightInverse.surjective (scaleNormal_rev d)⟩⟩
  · exact (smooth_scaleNormal s).right
  · exact (smooth_scaleNormal s⁻¹).right
  all_goals apply Eventually.of_forall
  · exact scaleNormal_inv d
  exact scaleNormal_rev d

lemma norm_snd_scaleNormal_le (r : 0 < s) {z : AttachingModel n m}
    (w : ‖z.2‖ ≤ s) : ‖(scaleNormal s⁻¹ z).2‖ ≤ 1 := by
  rw [norm_snd_scaleNormal (inv_pos.mpr r).le]
  exact (mul_le_mul_of_nonneg_left w (inv_pos.mpr r).le).trans_eq (inv_mul_cancel₀ r.ne')

variable {X Y : Type}

def resized (s : ℝ) (f : AttachingMaps k h X) : AttachingMaps k h X :=
  fun i => f i ∘ scaleNormal s

lemma resized_mul (s t) (f : AttachingMaps k h X) :
    resized s (resized t f) = resized (t*s) f := by
  funext i x; rw [resized, resized, resized, comp_apply, comp_apply, comp_apply, scaleNormal_mul]

@[simp] lemma resized_one (f : AttachingMaps k h X) : resized 1 f = f := by
  funext i x; simp [resized]

@[simp] lemma resized_radialArc (s t) (f : AttachingMaps k h X) (i) (x y) :
    resized s f i (radialArc x y t) = f i (radialArc x y (s*t)) := by simp [resized]

@[simp] lemma resized_coreMap (s) (f : AttachingMaps k h X) :
    coreMap (resized s f) = coreMap f := by
  funext i z; simp [coreMap, scaleNormal, resized]

@[simp] lemma resized_cores (s) (f : AttachingMaps k h X) : cores (resized s f) = cores f := by
  simp only [cores, resized_coreMap]

@[simp] lemma resized_coreExterior (s) (f : AttachingMaps k h X) :
    coreExterior (resized s f) = coreExterior f := by
  simp [coreExterior]

variable [TopologicalSpace X] [SmoothRetract X] [TopologicalSpace Y] [SmoothRetract Y] {R : ℝ}
 {f : AttachingMaps k h X} {g : AttachingMaps h k Y} {c : X → Y}

/-- Attaching maps regular up to the given radius. -/
structure ThickAttachment (f : AttachingMaps k h X) (R : ℝ) : Prop where
  regular : ∀ i, InjectiveRegularOn (f i) {z | ‖z.2‖ ≤ R}
  disjoint : ∀ {i j : I}
    {z : AttachingModel (k i) (h i)} {w : AttachingModel (k j) (h j)}, ‖z.2‖ ≤ R → ‖w.2‖ ≤ R →
       f i z = f j w → i = j

lemma FramedAttachment.thick_at_one (a : FramedAttachment f) : ThickAttachment f 1 :=
  ⟨a.attachingRegion_injectiveRegularOn, a.index_eq⟩

lemma ThickAttachment.framedAttachment (a : ThickAttachment f 1) : FramedAttachment f := by
  refine ⟨fun i => (a.regular i).regularAt, ?_⟩
  rintro ⟨i, z⟩ ⟨j, w⟩ e
  change f i (toAttachingModel z) = f j (toAttachingModel w) at e
  obtain rfl :=
    a.disjoint (toAttachingModel_attachingRegion z) (toAttachingModel_attachingRegion w) e
  obtain rfl :=
    (continuousInjection_toAttachingModel _ _).inj ((a.regular _).inj
        (toAttachingModel_attachingRegion z) (toAttachingModel_attachingRegion w) e)
  rfl

lemma ThickAttachment.resize (a : ThickAttachment f R) (d : s ∈ Ioc (0 : ℝ) R) :
    FramedAttachment (resized s f) := by
  have t : ∀ i : I, MapsTo (scaleNormal s) (attachingRegion (k i) (h i)) {z | ‖z.2‖ ≤ R} := by
    intro i z w
    rw [mem_ofPred, norm_snd_scaleNormal d.1.le]
    exact (mul_le_of_le_one_right d.1.le w).trans d.2
  exact ThickAttachment.framedAttachment
    ⟨fun i => ((scaleNormal_isDiffeomorphism _ _ d.1.ne').injectiveRegularOn _).compWith
      (a.regular _) (t i),
     fun u v => a.disjoint (t _ u) (t _ v)⟩

lemma resize_patchImage (a : FramedAttachment (resized s f)) (p : 0 < s) : ThickAttachment f s := by
  rw [show f = resized s⁻¹ (resized s f) by rw [resized_mul, mul_inv_cancel₀ p.ne', resized_one]]
  exact ⟨fun i => ((scaleNormal_isDiffeomorphism _ _ (inv_ne_zero p.ne')).injectiveRegularOn
        _).compWith (a.attachingRegion_injectiveRegularOn i)
    (fun _ m => norm_snd_scaleNormal_le p m), fun u v => a.index_eq (norm_snd_scaleNormal_le p u) (norm_snd_scaleNormal_le p v)⟩

lemma FramedAttachment.resize (a : FramedAttachment f) (r : s ∈ Ioc (0 : ℝ) 1) :
    FramedAttachment (resized s f) := a.thick_at_one.resize r

lemma FramedAttachment.eventually_attachment [Finite I] (a : FramedAttachment f) :
    ∀ᶠ s in 𝓝 (1 : ℝ), FramedAttachment (resized s f) := by
  have ex :
      ∀ᶠ s in 𝓝 (1 : ℝ), ∀ i, InjectiveRegularOn (resized s f i) (attachingRegion (k i) (h i)) := by
    rw [eventually_all]
    intro i
    obtain ⟨U, o, d, w⟩ :=
      (a.attachingRegion_injectiveRegularOn i).exists_open_extension (compact_attachingRegion _ _)
    have : ∀ᶠ s in 𝓝 (1 : ℝ), ∀ z ∈ attachingRegion (k i) (h i), scaleNormal s z ∈ U := by
      apply (OAI.Topology.Compactness.eventually_forall_of_prod_nhds (compact_attachingRegion _ _))
      intro x m
      exact (smooth_scaleNormal 1).cont.eventually (o.mem_nhds (by simpa using d m))
    filter_upwards [this, eventually_ne_nhds one_ne_zero] with s hs ss using
      ((scaleNormal_isDiffeomorphism _ _ ss).injectiveRegularOn _).compWith w (hs · ·)
  have dx : ∀ᶠ s in 𝓝 (1 : ℝ), ∀ i j,
      ∀ z ∈ attachingRegion (k i) (h i) ×ˢ attachingRegion (k j) (h j),
        resized s f i z.1 = resized s f j z.2 → i = j := by
    simp only [eventually_all (ι := I)]
    intro i j
    apply (OAI.Topology.Compactness.eventually_forall_of_prod_nhds
        ((compact_attachingRegion _ _).prod (compact_attachingRegion _ _)))
    rintro ⟨z, w⟩ ⟨sz, sw⟩
    by_cases d : i = j
    · exact Eventually.of_forall (fun _ _ => d)
    suffices e : ∀ᶠ p : ℝ × AttachingModel (k i) (h i) × AttachingModel (k j) (h j) in
        𝓝 (1, z, w), resized p.1 f i p.2.1 ≠ resized p.1 f j p.2.2 from
      e.mono (fun _ b r => (b r).elim)
    by_contra p
    apply d
    apply a.index_eq sz sw
    push Not at p
    refine tendsto_nhds_unique_of_frequently_eq ?_ ?_ p
    · apply ((a.attachingRegion_injectiveRegularOn i).smoothAt _ sz).cont.tendsto.comp
      conv_rhs => rw [← scaleNormal_one (z, w).1]
      apply ContinuousAt.tendsto
      unfold scaleNormal; fun_prop
    · apply ((a.attachingRegion_injectiveRegularOn j).smoothAt _ sw).cont.tendsto.comp
      conv_rhs => rw [← scaleNormal_one (z, w).2]
      apply ContinuousAt.tendsto
      unfold scaleNormal; fun_prop
  filter_upwards [ex, dx] with s w t using
    ThickAttachment.framedAttachment ⟨w, fun {i j z y} u v => t i j (z, y) ⟨u, v⟩⟩

lemma FramedAttachment.exists_thickening [Finite I] (a : FramedAttachment f) :
    ∃ s > 1, ThickAttachment f s := by
  obtain ⟨s, e, d⟩ := ((eventually_mem_nhdsWithin (a := (1 : ℝ)) (s := Ioi 1)).and
    (a.eventually_attachment.filter_mono nhdsWithin_le_nhds)).exists
  exact ⟨s, e, resize_patchImage d (lt_trans zero_lt_one e)⟩

lemma FramedSurgery.resize (a : FramedSurgery f g c) (p : s ∈ Ioc (0 : ℝ) 1) :
    FramedSurgery (resized s f) (resized s g) c :=
  ⟨a.source.resize p,a.target.resize p, by simpa using a.regular, by simpa using a.exterior_image,by
    intro i x y r t
    rw [resized_radialArc, resized_radialArc]
    exact a.swaps_radii i x y
      ⟨mul_pos p.1 t.1, (mul_le_of_le_one_right p.1.le t.2).trans p.2⟩⟩

end

end OAI.Geometry.DifferentialTopology.Surgery

namespace OAI.Geometry.DifferentialTopology.Surgery

open Set Function Filter _root_.Topology TopologicalSpace Metric Module
open scoped ContDiff
open Manifold.LocalDiffeomorphism

noncomputable section

variable {n m : ℕ}

variable [Nonempty (Sphere m)] {u : AttachingModel n m}

abbrev swapRadial (u : AttachingModel n m) : AttachingModel m n :=
  radialArc (direction u.2) u.1 ‖u.2‖

lemma swapRadial_radialArc (x : Sphere n) (y : Sphere m) {r} (p : 0 < r) :
    swapRadial (radialArc x y r) = radialArc y x r :=
  Prod.ext (direction_ofPolar (q := (y, r)) p) (by
    change ‖(radialArc x y r).2‖ • _ = _
    rw [radial_normal_norm x y p.le])

@[simp] lemma norm_swapRadial_snd (u : AttachingModel n m) : ‖(swapRadial u).2‖ = ‖u.2‖ :=
  radial_normal_norm _ _ (norm_nonneg _)

lemma swapRadial_snd_ne_zero (p : u.2 ≠ 0) : (swapRadial u).2 ≠ 0 :=
  norm_pos_iff.mp ((norm_swapRadial_snd u).symm ▸ norm_pos_iff.mpr p)

@[fun_prop] lemma smoothAt_swapRadial (p : u.2 ≠ 0) : SmoothAt swapRadial u :=
  ((SmoothAt.snd _).compWith (SmoothAt.direction_smoothAt p)).mk
    (((SmoothAt.snd _).compWith (SmoothAt.norm' p)).smul ((SmoothAt.fst _).compWith
          (SmoothAt.sphere_val _)))

lemma swapRadial_involutive [Nonempty (Sphere n)] (p : u.2 ≠ 0) :
    swapRadial (swapRadial u) = u := by
  obtain ⟨y, r⟩ := FramedSurgery.exists_radial_coords p
  have w := norm_pos_iff.mpr p
  rw [r, swapRadial_radialArc _ _ w, swapRadial_radialArc _ _ w]

lemma smoothInverseAt_swapRadial [Nonempty (Sphere n)] (p : u.2 ≠ 0) :
    SmoothInverseAt swapRadial swapRadial u :=
  ⟨⟨smoothAt_swapRadial p, smoothAt_swapRadial (swapRadial_snd_ne_zero p),
        (ContinuousAt.eventually_ne
    continuousAt_snd p).mono fun _ h => swapRadial_involutive h⟩, (ContinuousAt.eventually_ne
    continuousAt_snd (swapRadial_snd_ne_zero p)).mono fun _ h => swapRadial_involutive h⟩

lemma regularAt_swapRadial (p : u.2 ≠ 0) : DifferentialTopology.RegularAt swapRadial u := by
  have : Nonempty (Sphere n) := ⟨u.1⟩
  exact (smoothInverseAt_swapRadial p).regularAt

lemma unitDir_direction {x : Euclidean m} (p : x ≠ 0) :
    unitDir p = direction x := by simp [unitDir,direction,p]

omit [Nonempty (Sphere m)] in
lemma sphere_ne (q : 0 < n) : Nonempty (Sphere n) := by
  have : Nontrivial (Euclidean n) :=
    finrank_pos_iff.mp (show 0 < finrank ℝ (Euclidean n) by simpa using q)
  exact ⟨unitDir (Classical.choose_spec (exists_ne (0 : Euclidean n)))⟩

omit [Nonempty (Sphere m)] in
lemma localDim_attachingModel (u : AttachingModel n m) : localDim u + 1 = n + m := by
  have w := localDim_unitSphere u.1
  simp [localDim_split, localDim_low] at *
  omega

variable {I X : Type} [TopologicalSpace X] [SmoothRetract X] {k h : I → ℕ} {f : AttachingMaps k h X}

lemma FramedAttachment.exterior_nonempty [Nonempty X] (p : FramedAttachment f) (n : ∀ i, 0 < h i) :
    (coreExterior f).Nonempty := by
  obtain ⟨x⟩ := ‹Nonempty X›
  by_cases d : x ∈ cores f
  · obtain ⟨i, y, rfl⟩ := mem_iUnion.mp d
    obtain ⟨u⟩ := sphere_ne (n i)
    exact ⟨_, p.radialArc_mem i y u (right_mem_Ioc.mpr zero_lt_one)⟩
  exact ⟨x, d⟩

lemma ThickAttachment.mem_coreExterior {R : ℝ} (p : ThickAttachment f R) (s : 0 ≤ R)
    (i : I) {w : AttachingModel (k i) (h i)} (r : ‖w.2‖ ≤ R) (d : w.2 ≠ 0) :
    f i w ∈ Surgery.coreExterior f := by
  intro h'
  obtain ⟨j, y, e⟩ := mem_iUnion.mp h'
  have n : ‖(y,(0:Euclidean (h j))).2‖ ≤ R := by simpa using s
  obtain rfl := p.disjoint n r e
  exact d (congr_arg Prod.snd ((p.regular j).inj n r e).symm)

end

end OAI.Geometry.DifferentialTopology.Surgery

namespace OAI.Geometry.DifferentialTopology

open Set Function Filter _root_.Topology TopologicalSpace Metric Module
open scoped ContDiff
open Manifold.LocalDiffeomorphism

noncomputable section

lemma SmoothAt.of_comp {X Y Z : Type}
 [TopologicalSpace X] [SmoothRetract X] [TopologicalSpace Y] [SmoothRetract Y] [TopologicalSpace Z]
   [SmoothRetract Z]

    {p : X → Y} {q : Y → Z} {x}
    (a : SmoothAt (q ∘ p) x) (b : DifferentialTopology.RegularAt p x) : SmoothAt q (p x) := by
  obtain ⟨g, h⟩ := b.smoothInverseAt
  refine (h.smooth_inverse.compWith (h.left_apply.symm ▸ a : SmoothAt (q ∘ p) _)).congr ?_
  exact h.right.mono fun z e => (congr_arg q e).symm

lemma RegularAt.of_comp {X Y Z : Type}
 [TopologicalSpace X] [SmoothRetract X] [TopologicalSpace Y] [SmoothRetract Y] [TopologicalSpace Z]
   [SmoothRetract Z]

    {p : X → Y} {q : Y → Z} {x}
    (a : DifferentialTopology.RegularAt (q ∘ p) x) (b : DifferentialTopology.RegularAt p x) : DifferentialTopology.RegularAt q (p x) := by
  obtain ⟨g, h⟩ := b.smoothInverseAt
  refine (h.flip.regularAt.compWith (h.left_apply.symm ▸ a : RegularAt (q ∘ p) _)).congr ?_
  exact h.right.mono fun z e => (congr_arg q e).symm

namespace Surgery

variable {X Y : Type}
 [TopologicalSpace X] [SmoothRetract X] [CompactSpace X]
 [TopologicalSpace Y] [SmoothRetract Y] [CompactSpace Y]
variable [Nonempty X]
variable {I : Type} [Finite I] {k h : I → ℕ}
  {f : AttachingMaps k h X} {g : AttachingMaps h k Y} {c : X → Y}

omit [CompactSpace X] [Nonempty X] in
private lemma contract_normal_disks (a : FramedAttachment f) :
    ∃ u : ℝ × X → X, RelativeMotionAt u 1 (range (attachingMap f)) ∅ ∧
      ∀ t i z, ‖z.2‖ ≤ 1 → u (t, f i z) = f i (scaleNormal t z) := by
  obtain ⟨s, q, b⟩ := a.exists_thickening
  have e (w : ℝ × X) : ∃ r : X, ∀ i z, ‖z.2‖ ≤ s → w.2 = f i z → r = f i (scaleNormal w.1 z) := by
    by_cases p : ∃ i z, ‖z.2‖ ≤ s ∧ w.2 = f i z
    · obtain ⟨i, z, d, j⟩ := p
      refine ⟨f i (scaleNormal w.1 z), ?_⟩
      intro l y m n
      obtain rfl := b.disjoint d m (j.symm.trans n)
      rw [(b.regular _).inj d m (j.symm.trans n)]
    exact ⟨w.2, fun i z m d => (p ⟨_, _, m, d⟩).elim⟩
  choose u d using e
  refine ⟨u, ⟨?_, ?_, by simp⟩, fun _ i _ m => d _ i _ (m.trans q.le) rfl⟩
  · rintro _ ⟨⟨i, z⟩, rfl⟩
    let y := toAttachingModel z
    have w := a.regularAt i y z.2.le
    change SmoothAt u (1, f i y)
    refine SmoothAt.of_comp (p := Prod.map id (f i)) (x := (1, y)) ?_
      (((SmoothInverseAt.id 1).regularAt).prodMap w)
    refine ((smooth_scaleNormal 1).compWith
        (by simpa using w.smoothAt : SmoothAt (f i) (scaleNormal 1 y))).congr ?_
    have h : ContinuousAt (fun p : ℝ × _ => ‖p.2.2‖) (1,y) := by fun_prop
    filter_upwards [h.eventually (gt_mem_nhds (lt_of_le_of_lt z.2.le q))] with p hp using
      d _ i _ hp.le rfl
  rw [EventuallyEq, eventually_nhdsSet_iff_forall]
  rintro _ ⟨⟨i, z⟩, rfl⟩
  let y := toAttachingModel z
  filter_upwards [(a.regularAt i y z.2.le).image_mem_nhds (U:={p | ‖p.2‖ < s})
    ((isOpen_lt (continuous_norm.comp continuous_snd) continuous_const).mem_nhds
      (lt_of_le_of_lt z.2.le q))]
  rintro _ ⟨r, h, rfl⟩
  exact (d _ i _ h.le rfl).trans (by simp)

/-- Small changes of the normal radius preserve the trace after adjoining a cylinder. -/
lemma FramedSurgery.eventually_resize (a : FramedSurgery f g c) :
    ∀ᶠ t in 𝓝 (1 : ℝ), ∀ b : FramedSurgery (resized t f) (resized t g) c, b.trace.withCylinder =
      a.trace.withCylinder := by
  classical
  obtain ⟨u, d, h0⟩ := contract_normal_disks a.source
  obtain ⟨p, B, n, l, j, -⟩ := d.motionAt (isCompact_range a.source.continuousInjection.continuous)
    (univ_mem : univ ∈ _)
  have z (t : ℝ) i (v : AttachingModel (k i) (h i)) (w : ‖v.2‖ ≤ 1) :
      p (t, f i v) = resized t f i v :=
    ((j.filter_mono (nhds_le_nhdsSet (mem_attachingImage f i v w))).self_of_nhds t).trans (h0 t i v w)
  obtain ⟨r, a', iv, iv'⟩ := a.swap
  let q (s : ℝ × Y) :=
    if s.2 ∈ coreExterior g then c (p (s.1, r s.2)) else s.2
  have qe (y) : q (1, y) = y := by
    simp [q, l.eq]
    exact fun t => iv' t
  have qw (t) (m : 0 < t) i (v : AttachingModel (h i) (k i)) (w : ‖v.2‖ ≤ 1)
      (e : t*‖v.2‖ ≤ 1 ∨ FramedSurgery (resized t f) (resized t g) c) :
      q (t, g i v) = resized t g i v := by
    by_cases g0 : g i v ∈ coreExterior g
    · simp only [q, g0, ite_true]
      have d := (a.target.mem_coreExterior_iff w).mp g0
      obtain ⟨y, i0⟩ := exists_radial_coords d
      have r := And.intro (norm_pos_iff.mpr d) w
      rw [i0, a'.swaps_radii _ _ _ r, z _ _ _ (radial_mem_attachingRegion _ _ r)]
      rcases e with e|e
      · rw [resized_radialArc, resized_radialArc, a.swaps_radii]
        exact ⟨mul_pos m r.1, e⟩
      rw [e.swaps_radii _ _ _ r]
    have d := not_not.mp (mt (a.target.mem_coreExterior_iff w).mpr g0)
    simp [q, g0, resized, scaleNormal, d, show (v.1, (0 : Euclidean (k i))) =
        v from Prod.ext rfl d.symm]
  have l' : MotionAt q 1 univ := by
    refine ⟨?_, qe, by simp, isCompact_univ⟩
    intro y
    by_cases t : y ∈ coreExterior g
    · apply SmoothAt.congr (f := fun z => c (p (z.1, r z.2)))
      · exact (((SmoothAt.id (1 : ℝ)).split (a'.regular.smoothAt y t)).compWith
          (l.smoothAt _)).compWith (by simp [l.eq]; exact a.regular.smoothAt _ (a'.maps t))
      filter_upwards [continuousAt_snd.eventually (a.target.isOpen_coreExterior.mem_nhds t)]
        with z w using ite_eq_left w
    obtain ⟨i, v, rfl⟩ := mem_iUnion.mp (not_not.mp t)
    have m := a.target.regularAt i (v, 0) (by simp)
    refine SmoothAt.of_comp (p := Prod.map id (g i)) (x := (1, v, (0 : Euclidean _))) ?_
      ((SmoothInverseAt.id _).regularAt.prodMap m)
    refine ((smooth_scaleNormal 1).compWith
        (by simpa using m.smoothAt : SmoothAt (g i) (scaleNormal 1 (v, 0)))).congr ?_
    have N : ∀ᶠ z : ℝ × AttachingModel (h i) (k i) in 𝓝 (1, v, 0),
        0 < z.1 ∧ ‖z.2.2‖ < 1 ∧ z.1 * ‖z.2.2‖ < 1 := by
      apply IsOpen.eventually_mem
      · exact (isOpen_lt continuous_const continuous_fst).and
           ((isOpen_lt (by fun_prop) continuous_const).and (isOpen_lt (by fun_prop) continuous_const))
      change 0 < (1 : ℝ) ∧ ‖(0 : Euclidean _)‖ < 1 ∧ 1 * ‖(0 : Euclidean _)‖ < 1
      simp
    exact N.mono fun z w => qw _ w.1 _ _ w.2.1.le (.inl w.2.2.le)
  filter_upwards [l.ambientIsotopic (subset_univ _), l'.ambientIsotopic (subset_univ _),
      eventually_gt_nhds zero_lt_one]
    with t e e' m b
  obtain ⟨F, d, d'⟩ := e
  obtain ⟨G, w, w'⟩ := e'
  have o (r) : F (attachingMap f r) = attachingMap (resized t f) r :=
    (d' _).trans (z _ _ _ (toAttachingModel_attachingRegion r.2))
  have j := a.trace_conjugate b F G (.refl _) (.refl _) (.refl _) o
       (fun r => (w' _).trans (qw _ m _ _ (toAttachingModel_attachingRegion r.2) (.inr b)))
       (fun _ => rfl) (fun _ => rfl)
       (eq_closedExterior_iff a.source b.source F (.refl _) o (fun _ => Iff.rfl)) (by
         intro r' h
         simp [d', w', q, a.maps (closedExterior_subset_coreExterior f h), iv (closedExterior_subset_coreExterior f h)])
  rw [j, a.cylinderCommutes.w_ambientIsotopic d.symm w]

lemma FramedSurgery.trace_resized (a : FramedSurgery f g c) {s} (m : s ∈ Ioc (0 : ℝ) 1) :
    (a.resize m).trace.withCylinder = a.trace.withCylinder := by
  let P (s t : ℝ) := ∀ (b : FramedSurgery (resized s f) (resized s g) c)
      (d : FramedSurgery (resized t f) (resized t g) c), b.trace.withCylinder = d.trace.withCylinder
  have e (s) (w : s ∈ Ioc (0 : ℝ) 1) :
      ∀ᶠ t in 𝓝[Ioc (0 : ℝ) 1] s, P s t ∧ P t s := by
    refine Eventually.filter_mono nhdsWithin_le_nhds ?_
    have v : Tendsto (fun y => y/s) (𝓝 s) (𝓝 1) := by
      conv_rhs => rw [← div_self w.1.ne']
      apply ContinuousAt.tendsto; fun_prop
    filter_upwards [v.eventually (a.resize w).eventually_resize] with r h

    simp only [resized_mul, mul_div_cancel₀ _ w.1.ne'] at h
    exact ⟨fun b d => (h d).symm, fun b d => h b⟩
  have i := isPreconnected_Ioc.induction₂' P e
    (fun _ _ _ _ q _ r t y z => (r y (a.resize q)).trans (t (a.resize q) z))
    m (right_mem_Ioc.mpr zero_lt_one)
  unfold P at i
  simp only [resized_one] at i
  exact i (a.resize m) a

end Surgery

end

end OAI.Geometry.DifferentialTopology
