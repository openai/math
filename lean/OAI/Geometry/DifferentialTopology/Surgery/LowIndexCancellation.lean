import OAI.Geometry.DifferentialTopology.Surgery.HandleCancellation
import OAI.Geometry.DifferentialTopology.Surgery.SphereExtensions

/-!
Extension across a trace and connectivity of its ends give cancellation criteria for handles of low
index.
-/

namespace OAI.Geometry.DifferentialTopology.Surgery

open Set Function Filter _root_.Topology TopologicalSpace Metric Module
open scoped ContDiff
open Manifold.LocalDiffeomorphism

noncomputable section

variable {X Y Z : Type}
 [TopologicalSpace X] [SmoothRetract X] [CompactSpace X]
 [TopologicalSpace Y] [SmoothRetract Y] [CompactSpace Y]
 [TopologicalSpace Z] [SmoothRetract Z] [CompactSpace Z]

def ExtendsAcross (a : X → Bool) (b : Y → Bool) (t : CospanClass X Y) :=
  ∃ W : CompactHausdorff, ∃ i : X → W, ∃ j : Y → W, ∃ h u v,
    ContinuousInjection.classOf (i := i) (j := j) u v = t ∧
    Continuous h ∧ h ∘ i = a ∧ h ∘ j = b

variable {p : X → Bool} {q : Y → Bool} {r : Z → Bool}
    {s : CospanClass X Y} {t : CospanClass Y Z}

variable {W : Type} [TopologicalSpace W] [CompactSpace W] [T2Space W]

omit [SmoothRetract X] [CompactSpace X] [SmoothRetract Y] [CompactSpace Y] in
lemma ExtendsAcross.classOf {i : X → W} {j : Y → W}
    {h} (m : Continuous h)
    (u : ContinuousInjection i) (v : ContinuousInjection j)
    (a : h ∘ i = p) (b : h ∘ j = q) :
    ExtendsAcross p q (u.classOf v) :=
  ⟨toCompactHausdorff W, i, j, h, u, v, rfl, m, a, b⟩

omit [SmoothRetract X] [CompactSpace X] [SmoothRetract Y] [CompactSpace Y] in
lemma ExtendsAcross.rev (a : ExtendsAcross p q s) : ExtendsAcross q p s.reverse := by
  obtain ⟨_, _, _, _, _, _, rfl, h, rfl, rfl⟩ := a
  exact classOf h _ _ rfl rfl

omit [SmoothRetract X] [CompactSpace X] [SmoothRetract Y] [CompactSpace Y] in
lemma ExtendsAcross.cont (a : ExtendsAcross p q s) : Continuous q := by
  obtain ⟨_, _, _, _, _, c, _, d, _, rfl⟩ := a
  exact d.comp c.continuous

omit [SmoothRetract Y] in
omit [SmoothRetract X] [CompactSpace X] [SmoothRetract Z] [CompactSpace Z] in
lemma ExtendsAcross.extends_with_constant (a : ExtendsAcross p q s) (b : ExtendsAcross q r t) :
    ExtendsAcross p r (s •• t) ∧ (ExtendsSpheresInTrace 1 (s •• t) → ∀ x y, q x = q y) := by
  obtain ⟨_, i, j, _, _, v, rfl, c, rfl, rfl⟩ := a
  obtain ⟨_, m, u, _, d, _, rfl, e, j', rfl⟩ := b
  obtain ⟨W, h, _, l⟩ := exists_compact_pushout v d
  rw [comp_classOf l]
  obtain ⟨z, n, k, y⟩ := l.paste c e (congr_fun j'.symm)
  refine ⟨ExtendsAcross.classOf n _ _ (funext fun x => k _) (funext fun x => y _), ?_⟩
  intro b x t
  have : Nonempty W := ⟨h (j x)⟩
  rw [comp_apply, comp_apply, ← k, ← k]
  exact (b.extends_apex.isPathConnected.isConnected.isPreconnected.image _
      n.continuousOn).subsingleton
    (mem_image_of_mem _ trivial) (mem_image_of_mem _ trivial)

omit [SmoothRetract Y] in
omit [SmoothRetract X] [CompactSpace X] [SmoothRetract Z] [CompactSpace Z] in
lemma ExtendsAcross.mul (a : ExtendsAcross p q s) (b : ExtendsAcross q r t) :
    ExtendsAcross p r (s •• t) :=
  (a.extends_with_constant b).1

lemma cyl_pairSignOfIndex (h : Continuous p) :
    ExtendsAcross p p (cyl X) :=
  ExtendsAcross.classOf (h.comp continuous_fst) _ _ rfl rfl

omit [SmoothRetract Y] [CompactSpace Y] in
lemma ExtendsAcross.withCylinder (a : ExtendsAcross p q s) : ExtendsAcross p q s.withCylinder :=
  (cyl_pairSignOfIndex a.rev.cont).mul a

def ExtendsFromLeft (p : X → Bool) (s : CospanClass X Y) := ∃ q, ExtendsAcross p q s

def AllExtendFromLeft (s : CospanClass X Y) := ∀ p, Continuous p → ExtendsFromLeft p s

omit [SmoothRetract Y] in
omit [SmoothRetract X] [CompactSpace X] [SmoothRetract Z] [CompactSpace Z] in
lemma ExtendsFromLeft.mul
    (a : ExtendsFromLeft p s) (b : AllExtendFromLeft t) : ExtendsFromLeft p (s •• t) := by
  obtain ⟨_, c⟩ := a
  obtain ⟨_, d⟩ := b _ c.cont
  exact ⟨_, c.mul d⟩

omit [SmoothRetract Y] in
omit [SmoothRetract X] [CompactSpace X] [SmoothRetract Z] [CompactSpace Z] in
lemma AllExtendFromLeft.mul
    (a : AllExtendFromLeft s) (b : AllExtendFromLeft t) : AllExtendFromLeft (s •• t) :=
      fun _ v => (a _ v).mul b

omit [SmoothRetract X] [CompactSpace X] [SmoothRetract Y] [SmoothRetract Z] [CompactSpace Z] in
lemma ExtendsSpheresInTrace.mono (v : ExtendsSpheresInTrace 1 (s •• t))
    (a : ExtendsFromLeft q s.reverse) (b : ExtendsFromLeft q t) :
    ∀ x y, q x = q y := by
  obtain ⟨_, d⟩ := a
  obtain ⟨_, e⟩ := b
  exact ((CospanClass.reverse_reverse s ▸ d.rev : ExtendsAcross _ _ s).extends_with_constant e).2 v

variable {I : Type} [Finite I] {k h : I → ℕ}
  {f : AttachingMaps k h X} {g : AttachingMaps h k Y} {c : X → Y}

-- Values on the attaching region are determined on the core.
omit [CompactSpace X] [Finite I] in
lemma attachingMap_pairSignOfIndex (a : Continuous p) (w : FramedAttachment f)
    (z : AttachingFaces k h) :
    p (attachingMap f z) = p (coreMap f z.1 z.2.1) := by
  let t : Ball (h z.1) → Bool := fun v => p (attachingMap f ⟨z.1, z.2.1, v⟩)
  have c : Continuous t :=
    (a.comp w.continuousInjection.continuous).comp ((continuousInjection_sigma _ _).continuous.comp
        (by fun_prop))
  let : PreconnectedSpace (Ball (h z.1)) :=
    isPreconnected_iff_preconnectedSpace.mp (convex_closedBall _ _).isPreconnected
  exact (isPreconnected_univ.image _ c.continuousOn).subsingleton
    ⟨z.2.2, trivial, rfl⟩ ⟨0, trivial, rfl⟩

omit [CompactSpace Y] in
lemma FramedSurgery.extends_map (j : FramedSurgery f g c) (a : Continuous p)
    {t : I → Bool} (d : ∀ i x, p (coreMap f i x) = t i) :
    ExtendsFromLeft p j.trace.withCylinder := by
  obtain ⟨_, l, r, _, u, v, _, w⟩ := j.gluing_trace
  obtain ⟨m, b, m₁, _⟩ := u.paste a
    (show Continuous (fun z : Handles k h => t z.1) from
      continuous_sigma_iff.mpr (fun i => @continuous_const _ _ _ _ (t i)))
    (fun z => (attachingMap_pairSignOfIndex a j.source z).trans (d _ _))
  rw [← w]
  exact ⟨m ∘ r, (ExtendsAcross.classOf b u.left_inj v.left_inj (funext m₁) rfl).withCylinder⟩

omit [CompactSpace Y] in
lemma IndexTrace.extend {n} (a : IndexTrace n s) (v : 2 ≤ n) : AllExtendFromLeft s := by
  obtain ⟨I, _, f, _, _, j, rfl⟩ := a
  intro p b
  have : ConnectedSpace (Sphere n) := connected_unitSphere (by simpa)
  let y := Classical.choice (inferInstance : Nonempty (Sphere n))
  refine j.extends_map b (t := fun i => p (coreMap f i y)) fun i x => ?_
  have t := b.comp (continuousOn_univ.mp (j.source.core_injectiveImmersionOn i).cont)
  exact (isPreconnected_univ.image _ t.continuousOn).subsingleton
    ⟨x, trivial, rfl⟩ ⟨y, trivial, rfl⟩

end

end OAI.Geometry.DifferentialTopology.Surgery

/-! Removing zero-handles via geometric cancellation with one-handles. -/

namespace OAI.Geometry.DifferentialTopology.Surgery

open Set Function Filter _root_.Topology TopologicalSpace Metric Module
open scoped ContDiff
open Manifold.LocalDiffeomorphism

noncomputable section

variable {M X Y Z W : Type}
 [TopologicalSpace M] [SmoothRetract M] [CompactSpace M]
 [TopologicalSpace X] [SmoothRetract X] [CompactSpace X]
 [TopologicalSpace Y] [SmoothRetract Y] [CompactSpace Y]
 [TopologicalSpace Z] [SmoothRetract Z] [CompactSpace Z]
 [TopologicalSpace W] [SmoothRetract W] [CompactSpace W]

variable [Nonempty M] [Nonempty X] [Nonempty Y]
variable {f : EquidimensionalMaps Unit 5 0 M} {g : EquidimensionalMaps Unit 0 5 X}
    {c : M → X}

variable (a : FramedSurgery f g c)

include a

omit [CompactSpace M] [CompactSpace X] [Nonempty M] [Nonempty X] in
lemma FramedSurgery.regular_core :
    InjectiveRegularOn (coreMap f ()) univ :=
  (a.source.core_injectiveImmersionOn ()).regular_of_dim fun z _ => by
    simpa [euclidean_rank, constantIndex] using (a.source.thickeningAt () z).dim_eq

omit [CompactSpace M] [CompactSpace X] [Nonempty M] in
lemma FramedSurgery.exists_core_indicator :
    ∃ u : M → Bool,
      Continuous u ∧
      (∃ x y, u x ≠ u y) ∧
      (∀ z, u z = true ↔ z ∈ range (coreMap f ())) := by
  let S := range (coreMap f ())
  classical
  have i : IsClopen S :=
    And.symm ⟨by simpa [S] using a.regular_core.image isOpen_univ,
      isCompact_range (continuousOn_univ.mp a.regular_core.cont) |>.isClosed⟩
  refine ⟨(fun z => if z ∈ S then true else false),
    continuous_if (p := (·∈S))
      (by simp [i.frontier_eq]) continuousOn_const continuousOn_const,?_,by simp [S]⟩
  have y := a.target.exterior_nonempty (fun _ => show 0 < (5 : ℕ) from by decide)
  obtain ⟨r, l⟩ := Set.Nonempty.mono a.bij.surjOn y
  obtain ⟨t, t', _⟩ := l
  refine ⟨coreMap f () (pole 4), t, ?_⟩
  have u : t∉S := by rintro ⟨v,rfl⟩; exact t' (coreMap_mem ..)
  simp only [ite_eq_left (show coreMap f () (pole 4) ∈ S from mem_range_self _), ite_eq_right u]
  decide

variable {I : Type} [Finite I] {e : EquidimensionalMaps I 1 4 M}
    {l : EquidimensionalMaps I 4 1 Y} {v : M → Y}
variable {s : CospanClass Z M} {t : CospanClass Y W}

omit [SmoothRetract Z] [CompactSpace Z] [SmoothRetract W] [CompactSpace W] [Nonempty Y] in
omit [CompactSpace X] [Nonempty M] in
lemma FramedSurgery.singleCrossings_of_unique (b : FramedSurgery e l v)
    (h : ExtendsSpheresInTrace 1 (s •• b.trace.withCylinder •• t))
    (i : AllExtendFromLeft s.reverse)
    (j : AllExtendFromLeft t) :
    ∃ (r : I) (x : Sphere 5) (y : Sphere 1),
      SingleCrossings f (repeatIndex e r) (.refl M) (fun _ => x) (fun _ => y) := by
  obtain ⟨p, c, ⟨x, y, n⟩, h'⟩ := a.exists_core_indicator
  have k : ∃ (r : I) (t : Sphere 1),
      p (coreMap e r t) ≠ p (coreMap e r northPoint) := by
    by_contra! m
    exact n (h.mono (i p c) ((b.extends_map c m).mul j) _ _)
  obtain ⟨r, d, m⟩ := k
  obtain rfl|rfl := zeroSphere_cases d
  · exact (m rfl).elim
  have w : Injective (p ∘ coreMap e r) := by
    intro x y v; rcases zeroSphere_cases x with rfl|rfl <;> rcases zeroSphere_cases y with rfl|rfl
    exacts [rfl, (m v.symm).elim, (m v).elim, rfl]
  obtain ⟨z, z'⟩ : ∃ z, p (coreMap e r z) = true := by
    cases d : p (coreMap e r northPoint)
    · exact ⟨southPoint, Bool.eq_true_of_not_eq_false (d ▸ m)⟩
    · exact ⟨_, d⟩
  obtain ⟨t, v⟩ := (h' _).mp z'
  refine ⟨r, t, z, (show SingleCrossings (p := 0) (q := 4) .. from
    ⟨fun _ => ?_, fun _ => EventuallyEq.rfl, fun i j y x h => ?_⟩)⟩
  · refine ⟨v, a.source.core_smoothAt () _, b.source.core_smoothAt r _, fun y l => ?_⟩
    obtain ⟨u, h⟩ := (a.regular_core.regularAt t trivial).surjectiveDeriv y l
    exact ⟨u, 0, h.symm ▸ sub_eq_self.mpr (map_zero _)⟩
  · have p : x = z := w ((h' _).mpr ⟨y, h⟩ |>.trans z'.symm)
    subst x
    exact ⟨Subsingleton.elim _ _, a.regular_core.inj trivial trivial (h.trans v.symm), rfl⟩

omit a
variable {u : CospanClass X M} {k : ℕ}

omit [SmoothRetract M] [Nonempty M] [Nonempty X] [Nonempty Y] in
lemma CompositeIsCylinder.extend_trace {s : CospanClass M Z} {t : CospanClass Z Y}
    (h : CompositeIsCylinder u s)
    (r : IndexTrace k t) :
    IndexTrace k (u •• s •• t) := by
  obtain ⟨e, p, q⟩ := h
  rw [← cospanClass_assoc, q, CospanClass.withCylinder, cyl_graphClass, cospanClass_assoc,
    show cyl Z •• t = t from r.idem]
  exact r.left p

include a
omit [SmoothRetract Z] [CompactSpace Z] [SmoothRetract W] [CompactSpace W] [Nonempty Y] in
lemma FramedSurgery.index_one_of_extension
    {r : CospanClass Z X} {p : CospanClass M Y}
    (b : IndexTrace 1 p)
    (h : ExtendsSpheresInTrace 1 ((r •• a.trace.withCylinder.reverse) •• p •• t))
    (i : AllExtendFromLeft r.reverse)
    (j : AllExtendFromLeft t) :
    IndexTrace 1 (a.trace.withCylinder.reverse •• p) := by
  obtain ⟨_, _, _, _, _, w, rfl⟩ := b
  obtain ⟨y, x, z, k⟩ := a.singleCrossings_of_unique w h
    (by
      simp only [rev_mul, CospanClass.reverse_reverse]
      exact ((show IndexTrace 5 a.trace.withCylinder from IndexTrace.mk a.surgeryTrace).extend (by decide)).mul i) j
  obtain ⟨_, _, _, v, q, m, l⟩ := w.split_single y (by decide)
  rw [l]
  exact (k.cancels (by decide) a v).extend_trace (IndexTrace.mk m)

omit a
omit [Nonempty X] [Nonempty Y] in
lemma IndexedTrace.none {u : CospanClass X Y} [IsEmpty I] (r : IndexedTrace I k u) :
    ∃ e : X ≃ₜ Y, IsDiffeomorphism ⇑e ∧ u = (graphClass e).withCylinder := by
  obtain ⟨_, _, _, m, rfl⟩ := r
  obtain ⟨e, rfl, p, i⟩ := m.diffeo_of_empty
  exact ⟨_, p, congr_arg CospanClass.withCylinder i⟩

omit [Nonempty Y] in
omit [Nonempty M] [Nonempty X] in
lemma IndexedTrace.feed
    {u : CospanClass X M} {v : CospanClass M Y} {r : ℕ} [IsEmpty I]
    (a : IndexedTrace I k u) (b : IndexTrace r v) :
    IndexTrace r (u •• v) := by
  obtain ⟨_, p, rfl⟩ := a.none
  rw [CospanClass.withCylinder, cyl_graphClass, cospanClass_assoc, show cyl _ •• v = v from b.idem]
  exact b.left p

omit [SmoothRetract W] [CompactSpace W] [Nonempty Y] in
lemma IndexedTrace.cancel_zero {I : Type} [Finite I] {M : Type}
    [TopologicalSpace M] [SmoothRetract M] [CompactSpace M] [Nonempty M]
    {u : CospanClass X M} {v : CospanClass M Y}
    (a : IndexedTrace I 0 u)
    (b : IndexTrace 1 v)
    (r : AllExtendFromLeft t)
    (h : ExtendsSpheresInTrace 1 (u •• v •• t)) :
    IndexTrace 1 (u •• v) := by
  cases isEmpty_or_nonempty I
  · exact a.feed b
  obtain ⟨_, _, _, z, rfl⟩ := a
  let i : I := Classical.choice (by assumption)
  obtain ⟨A, f, g, c, d, w, m, w'⟩ := z.compose_reversed i (by decide)
  rw [w'] at h
  rw [w', cospanClass_assoc]
  have m' : IndexedTrace _ _ _ := m
  exact IndexedTrace.cancel_zero m' (d.index_one_of_extension b h
    (((IndexTrace.mk m').rev (by decide)).extend (by decide)) r)
    r (by simpa only [cospanClass_assoc] using h)
termination_by Nat.card I
decreasing_by exact card_otherIndices i

omit [SmoothRetract W] [CompactSpace W] [Nonempty Y] in
lemma cancel_index_zero
    {u : CospanClass X M} {v : CospanClass M Y}
    (a : IndexTrace 0 u) (b : IndexTrace 1 v) (r : AllExtendFromLeft t)
    (h : ExtendsSpheresInTrace 1 (u •• v •• t)) :
    IndexTrace 1 (u •• v) :=
  let ⟨_, _, m⟩ := a
  m.cancel_zero b r h

end

end OAI.Geometry.DifferentialTopology.Surgery

namespace OAI.Geometry.DifferentialTopology

open Set Function Filter _root_.Topology TopologicalSpace Metric Module
open scoped ContDiff
open Manifold.LocalDiffeomorphism

noncomputable section

variable {X Y : Type}
 [TopologicalSpace X] [SmoothRetract X] [CompactSpace X]
 [TopologicalSpace Y] [SmoothRetract Y] [CompactSpace Y]

lemma Surgery.hasDimension_sphere (n) : HasDimension (Sphere n) (n-1) := by
  simpa using hasDimension_unitSphere (Euclidean n)

variable {k h n : ℕ} {I : Type} [Finite I]
  {f : Surgery.EquidimensionalMaps I k h X} {g : Surgery.EquidimensionalMaps I h k Y} {c : X → Y}

omit [CompactSpace X] in
lemma Surgery.FramedAttachment.smoothDimLE (a : FramedAttachment f) :
    SmoothDimLE (k-1) (cores f) := by
  refine ⟨range (fun i => testMap (coreMap f i)), countable_range _, ?_⟩
  intro x w
  obtain ⟨i, u, rfl⟩ := mem_iUnion.mp w
  exact ⟨_, ⟨i, rfl⟩, u, a.core_smoothAt i u, (hasDimension_sphere _ u).le, rfl⟩

omit [CompactSpace X] in
lemma SmoothDimLE.dense_compl
    {R : Set X} {i} (a : SmoothDimLE i R)
    (e : HasDimension X n) (w : i < n) :
    Dense Rᶜ := by
  intro x
  apply _root_.mem_closure_iff.mpr
  intro U c b
  exact a.point e w c ⟨x, b⟩

omit [CompactSpace Y] in
omit [CompactSpace X] in
lemma Surgery.FramedSurgery.pathConnected_target_exterior (a : FramedSurgery f g c)
    (e : HasDimension X n)
    (v : IsConnected (univ : Set X))
    (small : 1+(k-1) < n) :
    IsPathConnected (coreExterior g) := by
  rw [← a.exterior_image]
  apply IsPathConnected.image' _ a.regular.cont
  simpa [coreExterior, Set.sdiff_eq] using a.source.smoothDimLE.isPathConnected_diff e small
    isOpen_univ v

omit [CompactSpace Y] in
omit [CompactSpace X] in
lemma Surgery.FramedSurgery.connected
    (a : FramedSurgery f g c)
    (e : HasDimension X n)
    (d : HasDimension Y n) (v : IsConnected (univ : Set X))
    (small : 1+(k-1) < n) (small' : h-1 < n) :
    IsConnected (univ : Set Y) := by
  have b := a.target.smoothDimLE.dense_compl d small'
  rw [← b.closure_eq]
  exact (a.pathConnected_target_exterior e v small).isConnected.closure

omit [CompactSpace Y] in
lemma Surgery.IndexTrace.connected_target {u : CospanClass X Y}
    (b : IndexTrace k u)
    (e : HasDimension X 4)
    (v : IsConnected (univ : Set X))
    (t : k ∈ Icc 1 3) :
    IsConnected (univ : Set Y) := by
  rcases t with ⟨(p : 1 ≤ k), (q : k ≤ 3)⟩
  have d := b.preserves_dimension (by omega) e
  obtain ⟨_, _, _, _, _, a, _⟩ := b
  exact a.connected e d v (by omega) (by unfold dualIndex;omega)

end

end OAI.Geometry.DifferentialTopology

namespace OAI.Geometry.DifferentialTopology.Surgery

open Set Function Filter _root_.Topology TopologicalSpace Metric Module
open scoped ContDiff
open Manifold.LocalDiffeomorphism

noncomputable section

variable {X Y : Type}
 [TopologicalSpace X] [SmoothRetract X] [TopologicalSpace Y] [SmoothRetract Y]

variable {U : Set X} {n : ℕ}

omit [SmoothRetract X] in
/-- Homotopies staying in a region yield homotopies into the corresponding subtype. -/
lemma homotopic_subtype {Z : Type} [TopologicalSpace Z] {f g : Z → U}
    (d : HomotopicOn (Subtype.val ∘ f) (Subtype.val ∘ g) univ U) :
    HomotopicOn f g univ univ := by
 obtain ⟨a, b⟩ := d
 let k (z : Time × Z) := (z.1.val, z.2)
 apply homotopicOn_of_homotopy (Continuous.subtype_mk
    (b.cont.comp_continuous (show Continuous k from by unfold k;fun_prop)
       (fun z => ⟨z.1.prop, trivial⟩)) (fun z => b.maps ⟨z.1.prop, trivial⟩))
 · intro x; exact Subtype.ext (b.left trivial)
 exact fun x => Subtype.ext (b.right trivial)

lemma ExtendsToBall.avoids_lowDim {r d : ℕ}
    (k : SmoothDimLE r U)
    (b : IsClosed U)
    (h : HasDimension X d) (t : n+r < d)
    {f : Sphere n → ↥Uᶜ}
    (w : ExtendsToBall (Subtype.val ∘ f)) :
    ExtendsToBall f := by
 obtain ⟨g, c, e⟩ := w
 let a := Function.extend Subtype.val g (fun _ => g 0)
 have i (x : Ball n) : a x.val = g x := Subtype.val_injective.extend_apply ..
 let S : Set (Euclidean n) := closedBall 0 1
 have v : ContinuousOn a S :=
     continuousOn_iff_continuous_domRestrict.mpr ((funext i : S.domRestrict a = g).symm ▸ c)
 have j : MapsTo (Subtype.val : Sphere n → _) univ S := fun x _ => (boundaryInclusion x).prop
 have m := v.comp continuous_subtype_val.continuousOn j
 have y : a ∘ (Subtype.val : Sphere n → _) = Subtype.val ∘ f :=
    (funext fun x => i (boundaryInclusion x)).trans e
 have rel := (tendsto_precomp (f := a) _ continuous_subtype_val.continuousOn j).eventually
    (compactOpenNhds_rel isCompact_univ m b.isOpen_compl (by rw [y];exact fun x _ => (f x).prop))
 obtain ⟨l, u, q⟩ := ((smooth_approx_avoiding (isCompact_closedBall ..) v k
    (hasDimension_euclidean n) h t).and_eventually rel).exists

 have z : ContinuousOn l S := fun x i => (u.1 x i).cont.continuousWithinAt
 have eq := q (z.comp continuous_subtype_val.continuousOn j) ∅ (fun _ x => x.2.elim)
 rw [y] at eq
 let l' (x : Ball n) : ↥Uᶜ := ⟨l x.val, u.2 x.prop⟩
 exact (show ExtendsToBall (l' ∘ boundaryInclusion) from
   ⟨_, (continuousOn_iff_continuous_domRestrict.mp z).subtype_mk _, rfl⟩).congr_homotopic (homotopic_subtype (g := l' ∘ boundaryInclusion) eq)

lemma ExtendsSpheres.avoids_lowDim {r d : ℕ}
    (k : SmoothDimLE r U)
    (b : IsClosed U)
    (h : HasDimension X d) (t : n+r < d)
    (q : ExtendsSpheres X n) :
    ExtendsSpheres ↥Uᶜ n := fun _ u => (q _ (continuous_subtype_val.comp u)).avoids_lowDim k b h t

lemma FramedSurgery.extendsSpheres_exterior [CompactSpace Y] [Nonempty X]
    {I : Type} [Finite I] {p : EquidimensionalMaps I 3 2 X} {f : EquidimensionalMaps I 2 3 Y}
      {u : X → Y}
    (a : FramedSurgery p f u) (h : HasDimension Y 4)
    (d : ExtendsSpheres Y 2) :
    ExtendsSpheres ↥(coreExterior p) 2 := by
 obtain ⟨_, b, r, _⟩ := a.swap
 have z : ExtendsSpheres ↥(coreExterior f) 2 :=
   d.avoids_lowDim a.target.smoothDimLE a.target.isCompact_cores.isClosed h (by decide)
 exact z.retract
    ((continuousOn_iff_continuous_domRestrict.mp a.regular.cont).subtype_mk fun z => a.maps z.prop)
    ((continuousOn_iff_continuous_domRestrict.mp b.regular.cont).subtype_mk fun z => b.maps z.prop)
    (fun x => Subtype.ext (r x.prop))

end

end OAI.Geometry.DifferentialTopology.Surgery
