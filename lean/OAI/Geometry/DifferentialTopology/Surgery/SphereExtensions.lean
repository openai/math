import OAI.Geometry.DifferentialTopology.Circle
import OAI.Geometry.DifferentialTopology.Surgery.PathTransport
import OAI.Geometry.DifferentialTopology.Surgery.StandardCaps

/-!
Express the extension of sphere maps across balls, both in a space and relative to one end of a
trace. These properties pass through pushouts and cylinders.
-/

/-! A disk extension criterion. -/

namespace OAI.Geometry.DifferentialTopology.Surgery

open Set Function Filter _root_.Topology TopologicalSpace Metric Module
open scoped ContDiff
open Manifold.LocalDiffeomorphism

noncomputable section

variable {n : ℕ} {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

def ExtendsToBall (f : Sphere n → X) :=
  ∃ g : Ball n → X, Continuous g ∧ g ∘ boundaryInclusion = f

def ExtendsSpheres (X : Type) [TopologicalSpace X] (n : ℕ) :=
  ∀ f : Sphere n → X, Continuous f → ExtendsToBall f

variable {f g : Sphere n → X}

def ExtendsThroughDimTwo (X : Type) [TopologicalSpace X] :=
  ExtendsSpheres X 1 ∧ ExtendsSpheres X 2 ∧ ExtendsSpheres X 3

lemma ExtendsToBall.comp (w : ExtendsToBall f) {t : X → Y} (c : Continuous t) :
    ExtendsToBall (t ∘ f) := by
  obtain ⟨v, d, rfl⟩ := w
  exact ⟨_, c.comp d, rfl⟩

lemma ExtendsToBall.const (x : X) :
    ExtendsToBall (fun _ : Sphere n => x) :=
  ⟨_, continuous_const, rfl⟩

lemma ExtendsToBall.congr_homotopic
    (e : HomotopicOn f g univ univ)
    (w : ExtendsToBall g) : ExtendsToBall f := by
  obtain ⟨b, v⟩ := e
  obtain ⟨h, i, rfl⟩ := w
  obtain ⟨l, j, k, _⟩ := (diskCollar_pushoutDiagram (Euclidean n)).paste
    (v.cont.comp_continuous (f := (fun p : Sphere n × Time => (p.2.val, p.1)))
      (by fun_prop) (fun x => ⟨x.2.prop,trivial⟩))
    i (fun _ => v.right trivial)
  exact ⟨l, j, funext fun x => by rw [comp_apply, ← diskCollar_top, k];exact v.left trivial⟩

lemma homotopicOn_of_homotopy {f g : X → Y} {a : Time × X → Y}
    (c : Continuous a)
    (t : ∀x, a (0, x) = f x)
    (u : ∀x, a (1, x) = g x) :
    HomotopicOn f g univ univ :=
  let v z := a (Set.projIcc 0 1 zero_le_one z.1, z.2)
  ⟨v, (show Continuous v from c.comp (by fun_prop)).continuousOn,
    mapsTo_univ _ _,fun x _ => by simp [v]; exact t x,
    fun x _ => by simp [v];exact u x, by simp⟩

lemma ExtendsToBall.nullhomotopic (w : ExtendsToBall f) :
    ∃ x, HomotopicOn f (fun _ => x) univ univ := by
  obtain ⟨a, c, rfl⟩ := w
  let t : Time × Sphere n → Ball n := fun p =>
    ⟨(1-p.1.val) • p.2.val, mem_closedBall_zero_iff.mpr <|
      le_trans (norm_ofPolar (q := (_, 1-p.1.val)) (sub_nonneg.mpr p.1.prop.2)).le
        (sub_le_self _ p.1.prop.1)⟩
  refine ⟨a 0, homotopicOn_of_homotopy (c.comp (show Continuous t from by unfold t; fun_prop))
    (fun x => congr_arg a (Subtype.ext (by simp [t, boundaryInclusion]))) (fun x => ?_)⟩
  exact congr_arg a (Subtype.ext (by simp [t]))

abbrev northPoint : Sphere 1 := (sphereSplit 0).pole

abbrev southPoint : Sphere 1 := (sphereSplit 0).negateRight.pole

lemma zeroSphere_cases (x : Sphere 1) : x = northPoint ∨ x = southPoint := by
  by_cases v : x = southPoint
  · exact .inr v
  exact .inl <| Eq.trans ((sphereSplit 0).invStereo_stereo v).symm
    (by rw [show (sphereSplit 0).stereo x = 0 from Subsingleton.elim _ _, OrthogonalSplit.zero_invStereo])

lemma northPoint_ne_southPoint : northPoint ≠ southPoint := by
  simpa [northPoint, southPoint] using (sphereSplit 0).invStereo_ne (0 : Euclidean 0)

instance : Finite (Sphere 1) :=
  .of_surjective (fun b : Bool => if b then northPoint else southPoint) (fun x => by
    rcases zeroSphere_cases x with rfl|rfl
    · exact ⟨true, rfl⟩
    · exact ⟨false, rfl⟩)

lemma HomotopicOn_step {f g : X → Y} (e : HomotopicOn f g univ univ) (x : X) :
    Joined (f x) (g x) := by
  obtain ⟨a, b⟩ := e
  exact ⟨⟨⟨_, b.cont.comp_continuous (f := fun t : Time => (t.val, x))
    (by fun_prop) (fun t => ⟨t.prop,trivial⟩)⟩,b.left trivial,b.right trivial⟩⟩

lemma ExtendsSpheres.joined (w : ExtendsSpheres X 1) (x y : X) : Joined x y := by
  classical
  let f := fun v => if v = northPoint then x else y
  obtain ⟨z, c⟩ := (w f continuous_of_discreteTopology).nullhomotopic
  simpa [f, Ne.symm northPoint_ne_southPoint] using (HomotopicOn_step c northPoint).trans
    (HomotopicOn_step c southPoint).symm

lemma ExtendsSpheres.isPathConnected [Nonempty X] (w : ExtendsSpheres X 1) :
    IsPathConnected (univ : Set X) :=
  ⟨Classical.choice ‹Nonempty X›, trivial, fun y _ => joinedIn_univ.mpr (w.joined _ y)⟩

lemma ExtendsSpheres.homotopy_retract {Z : Type} [TopologicalSpace Z] {i : X → Z} {j : Z → X}
    (w : ExtendsSpheres Z n) (v : Continuous i) (c : Continuous j)
    (q : HomotopicOn id (j ∘ i) univ univ) : ExtendsSpheres X n := fun f u =>
  ExtendsToBall.congr_homotopic (q.precomp u.continuousOn (mapsTo_univ f _))
    ((w _ (v.comp u)).comp c)

lemma ExtendsSpheres.retract {Z : Type} [TopologicalSpace Z] {i : X → Z} {j : Z → X}
    (w : ExtendsSpheres Z n) (v : Continuous i) (c : Continuous j)
    (q : LeftInverse j i) : ExtendsSpheres X n :=
  w.homotopy_retract v c (by rw [q.comp_eq_id]; exact HomotopicOn.refl continuousOn_id (mapsTo_univ _ _))

lemma ExtendsSpheres.homeomorph (w : ExtendsSpheres X n) (e : X ≃ₜ Y) : ExtendsSpheres Y n :=
  w.retract e.symm.continuous e.continuous e.apply_symm_apply

lemma ExtendsSpheres.homotopicOn
    (b : ExtendsSpheres X n) (v : ExtendsSpheres X 1)
    (k : Continuous f) (l : Continuous g) :
    HomotopicOn f g univ univ := by
  obtain ⟨x, c⟩ := (b _ k).nullhomotopic
  obtain ⟨y, d⟩ := (b _ l).nullhomotopic
  obtain ⟨p⟩ := v.joined x y
  exact c.trans ((homotopicOn_of_homotopy (p.continuous.comp continuous_fst)
    (fun _ => p.source) (fun _ => p.target)).trans d.swap)

end

end OAI.Geometry.DifferentialTopology.Surgery

namespace OAI.Geometry.DifferentialTopology.Surgery

open Set Function Filter _root_.Topology TopologicalSpace Metric Module
open scoped ContDiff
open Manifold.LocalDiffeomorphism

noncomputable section

variable {X Y Z L W : Type}
 [TopologicalSpace X] [CompactSpace X] [T2Space X]
 [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
 [TopologicalSpace Z] [CompactSpace Z] [T2Space Z]
 [TopologicalSpace L] [CompactSpace L] [T2Space L]
 [TopologicalSpace W] [CompactSpace W] [T2Space W]

def HasRelativeExtension (n : ℕ) (k : X → Y) :=
  ∀ {A : Type} [TopologicalSpace A] [CompactSpace A] [T2Space A]
    {j : A → Euclidean n}, ContinuousInjection j → ∀ {f : A → Y}, Continuous f →
    ∃ g : A → X, Continuous g ∧ ∀ z x, f z = k x → g z = x

variable {n : ℕ} {k : X → Y} {l : Y → Z}

omit [CompactSpace X] [T2Space X] [CompactSpace Y] [T2Space Y] [CompactSpace Z] [T2Space Z] in
lemma HasRelativeExtension.comp (a : HasRelativeExtension n k) (b : HasRelativeExtension n l) :
    HasRelativeExtension n (l ∘ k) := by
  intro A _ _ _ _ w _ c
  obtain ⟨_, d, p⟩ := b w c
  obtain ⟨_, t, h⟩ := a w d
  exact ⟨_, t, fun z x v => h z x (p z _ v)⟩

omit [CompactSpace X] [T2Space X] [CompactSpace Y] [T2Space Y] in
lemma HasRelativeExtension.of_leftInverse {u : Y → X} (a : Continuous u) (b : LeftInverse u k) :
    HasRelativeExtension n k := by
  intro A _ _ _ _ _ _ c
  exact ⟨_, a.comp c, fun _ _ h => (congr_arg u h).trans (b _)⟩

omit [CompactSpace X] [T2Space X] [CompactSpace Y] [T2Space Y] in
lemma HasRelativeExtension.homeomorph (n : ℕ) (e : X ≃ₜ Y) : HasRelativeExtension n ⇑e :=
  HasRelativeExtension.of_leftInverse e.symm.continuous e.left_inv

omit [CompactSpace X] [T2Space X] [CompactSpace Y] [T2Space Y] in
lemma HasRelativeExtension.extendsSpheres (a : HasRelativeExtension n k) (c : Continuous k)
    (w : ExtendsSpheres Y n) :
    ExtendsSpheres X n := by
  intro f d
  obtain ⟨g, t, j⟩ := w _ (c.comp d)
  obtain ⟨_, r, z⟩ := a (ContinuousInjection.subtype _) t
  exact ⟨_, r, funext fun x => z _ _ (congr_fun j x)⟩

omit [T2Space X] [CompactSpace Y] [CompactSpace Z] [T2Space Z] in
lemma ContinuousInjection.lifts {f : Z → Y} (c : ContinuousInjection k)
    (t : Continuous f)
    (m : range f ⊆ range k) :
    ∃ g, Continuous g ∧ k ∘ g = f := by
  choose g d using fun x => m (mem_range_self x)
  exact ⟨g, c.isClosedEmbedding.isInducing.continuous_iff.mpr ((funext d : k ∘ g = f).symm ▸ t),
      funext d⟩

omit [CompactSpace Y] [T2Space Y] in
lemma glue_continuous {S T : Set X}
    (c : IsClosed S) (d : IsClosed T)
    (v : ∀x, x ∈ S ∨ x ∈ T)
    {f : S → Y} {g : T → Y}
    (a : Continuous f) (b : Continuous g)
    (h : ∀(x : S) (y : T), x.val = y.val → f x = g y) :
    ∃ l : X → Y, Continuous l ∧ (∀x : S, l x.val = f x) ∧ ∀x : T, l x.val = g x := by
  have : CompactSpace ↥S := isCompact_iff_compactSpace.mp c.isCompact
  have : CompactSpace ↥T := isCompact_iff_compactSpace.mp d.isCompact
  have D : CoversByImages (Subtype.val : S → X) (Subtype.val : T → X) :=
    fun w => (v w).imp (fun i => ⟨⟨_, i⟩, rfl⟩) (fun j => ⟨⟨_, j⟩, rfl⟩)
  obtain ⟨l, n, m⟩ :=
    factor_continuous (continuous_subtype_val.sumElim continuous_subtype_val) D.surj
    (a.sumElim b)
    (by
      rintro (x|x) (y|y) e
      · exact congr_arg f (Subtype.ext e)
      · exact h x y e
      · exact (h y x e.symm).symm
      · exact congr_arg g (Subtype.ext e))
  exact ⟨l, n, fun x => m (.inl x), fun x => m (.inr x)⟩

omit [CompactSpace L] [T2Space L] in
omit [T2Space Y] [T2Space Z] [CompactSpace W] in
lemma PushoutDiagram.relativeExtension {a : L → Y} {b : L → Z}
    {i : Y → W} {j : Z → W}
    (p : PushoutDiagram a b i j)
    (e : HasRelativeExtension n b) :
    HasRelativeExtension n i := by
  intro A _ _ _ _ d f h
  let S := f ⁻¹' range i
  let T := f ⁻¹' range j
  have c : IsClosed S := p.left_inj.isClosedEmbedding.isClosed_range.preimage h
  have y : IsClosed T := p.right_inj.isClosedEmbedding.isClosed_range.preimage h
  have : CompactSpace S := isCompact_iff_compactSpace.mp c.isCompact
  have : CompactSpace T := isCompact_iff_compactSpace.mp y.isCompact
  obtain ⟨u, m, h₁⟩ := p.left_inj.lifts (h.comp (ContinuousInjection.subtype S).continuous)
    (range_subset_iff.mpr fun x => x.prop)
  obtain ⟨v, q, h₂⟩ := p.right_inj.lifts (h.comp (ContinuousInjection.subtype T).continuous)
    (range_subset_iff.mpr fun x => x.prop)
  obtain ⟨t, o, v'⟩ := e ((ContinuousInjection.subtype T).join d) q
  obtain ⟨g, l, w, _⟩ :=
    glue_continuous c y (fun z => p.cover (f z)) m (p.overlap_left_inj.continuous.comp o)
    (fun x y h => by
      obtain ⟨z,z₁,z₂⟩ := (p.intersection (u x) (v y)).mp <|
        (congr_fun h₁ x).trans ((congr_arg f h).trans (congr_fun h₂ y).symm)
      exact z₁.symm.trans (congr_arg a (v' _ _ z₂.symm).symm))
  refine ⟨g, l, fun z x a => ?_⟩
  let t : S := ⟨z, x, a.symm⟩
  exact (w t).trans (p.left_inj.inj ((congr_fun h₁ t).trans a))

lemma hasDimension_euclidean (n : ℕ) : HasDimension (Euclidean n) n :=
  fun x => (localDim_low x).trans (euclidean_rank n)

variable {m : ℕ}

omit [T2Space X] in
lemma ContinuousInjection.avoids_zero
    (q : n < m)
    {j : X → Euclidean n} (c : ContinuousInjection j)
    {g : X → Euclidean m} (d : Continuous g) :
    ∃ f, Continuous f ∧ (∀x, f x ≠ (0 : Euclidean m)) ∧ ∀x, ‖g x‖ = 1 → f x = g x := by
  have : TietzeExtension.{0} (Euclidean m) :=
    TietzeExtension.of_homeo (EuclideanSpace.equiv _ _).toHomeomorph
  obtain ⟨t, h⟩ := ContinuousMap.exists_extension c.isClosedEmbedding (⟨_, d⟩ : C(X, Euclidean m))
  have e : ∀ᶠ a in compactOpenNhds (range j) ⇑t, ∀ x ∈ range j, ‖a x-t x‖ < 1/4 :=
    compactOpenNhds_uniform (u := fun z => ‖z.2-t z.1‖ < 1/4) (isCompact_range c.continuous) t.continuous.continuousOn
      (fun x _ => (isOpen_lt (continuous_snd.sub (t.continuous.comp continuous_fst)).norm
        continuous_const).mem_nhds (by simp))
  obtain ⟨a, ⟨r, i⟩, t'⟩ :=
    ((smooth_approx_avoiding (isCompact_range c.continuous) t.continuous.continuousOn
    (OAI.Geometry.DifferentialTopology.smoothDimLE_of_countable (countable_singleton (0 : Euclidean m)) (n := 0)) (hasDimension_euclidean _) (hasDimension_euclidean _) q).and_eventually e).exists
  let b := fun x => min 1 (max 0 (2-‖g x‖ * 2))
  have b₀ x : 0 ≤ b x := le_min zero_le_one (le_max_left _ _)
  have u : Continuous (a ∘ j) :=
    continuous_iff_continuousAt.mpr fun x =>
      (r _ ⟨x, rfl⟩).cont.comp c.continuous.continuousAt
  refine ⟨fun x => g x+b x • ((a ∘ j) x - g x),
    d.add ((show Continuous b from by unfold b;fun_prop).smul (u.sub d)), ?_, by
      intro x q;simp [b, q]⟩
  intro x
  dsimp only [comp_apply]
  by_cases k : ‖g x‖ ≤ 1/2
  · have t : b x = 1 := min_eq_left (le_trans (by linarith) (le_max_right 0 _))
    rw [t, one_smul, add_sub_cancel]
    exact i (mem_range_self x)
  push Not at k
  have v := t' _ (mem_range_self x)
  rw [show t (j x) = g x from DFunLike.congr_fun h x] at v
  have u : b x * ‖a (j x)-g x‖ < 1/4 :=
    lt_of_le_of_lt (show _ ≤ 1 * ‖_‖ from
      mul_le_mul_of_nonneg_right (min_le_left _ _) (norm_nonneg _)) (by simpa using v)
  intro t
  rw [eq_neg_of_add_eq_zero_left t, norm_neg, norm_smul, Real.norm_of_nonneg (b₀ x)] at k
  linarith

lemma HasRelativeExtension.boundaryInclusion (v : n < m) :
    HasRelativeExtension n (boundaryInclusion : Sphere m → _) := by
  intro A _ _ _ j c f d
  obtain ⟨u, i, h, p⟩ := c.avoids_zero v (continuous_subtype_val.comp d)
  have : Nonempty (Sphere m) := sphere_ne (by omega)
  refine ⟨direction ∘ u, continuous_iff_continuousAt.mpr (fun x =>
    (SmoothAt.direction_smoothAt (h x)).cont.comp i.continuousAt), fun z x w => ?_⟩
  rw [comp_apply, p _ (by rw [comp_apply, w]; exact x.unit), comp_apply, w]
  exact direction_at x

omit [CompactSpace Z] [T2Space Z] [CompactSpace W] [T2Space W] in
lemma HasRelativeExtension.prod {k : W → Z} (a : HasRelativeExtension n k)
    (X : Type) [TopologicalSpace X] [CompactSpace X] [T2Space X] :
    HasRelativeExtension n (Prod.map k (id : X → _)) := by
  intro Y _ _ _ _ c f q
  obtain ⟨u, d, h⟩ := a c q.fst
  exact ⟨_, d.prodMk q.snd, fun _ _ e =>
    Prod.ext (h _ _ (congr_arg Prod.fst e)) (congr_arg (@Prod.snd Z X) e)⟩

end

end OAI.Geometry.DifferentialTopology.Surgery

namespace OAI.Geometry.DifferentialTopology.Surgery

open Set Function Filter _root_.Topology TopologicalSpace Metric Module
open scoped ContDiff
open Manifold.LocalDiffeomorphism

noncomputable section

variable {X Y Z W L : Type}
 [TopologicalSpace X] [CompactSpace X] [T2Space X]
 [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
 [TopologicalSpace Z] [CompactSpace Z] [T2Space Z]
 [TopologicalSpace W] [CompactSpace W] [T2Space W]
 [TopologicalSpace L] [CompactSpace L] [T2Space L]

def ExtendsSpheresInTrace (n : ℕ) (u : CospanClass X Y) : Prop :=
  ∃ (B : CompactHausdorff) (i : X → B) (j : Y → B) (a : ContinuousInjection i)
    (b : ContinuousInjection j),
    u = a.classOf b ∧ ExtendsSpheres B n

variable {i : X → W} {j : Y → W} {n : ℕ}
variable {u : CospanClass X Y} {v : CospanClass Y Z}

omit [CompactSpace X] [T2Space X] [CompactSpace Y] [T2Space Y] in
lemma ExtendsSpheresInTrace.mk (a : ContinuousInjection i) (b : ContinuousInjection j)
    (h : ExtendsSpheres W n) :
    ExtendsSpheresInTrace n (a.classOf b) := ⟨toCompactHausdorff W, i, j, a, b, rfl, h⟩

omit [CompactSpace X] [T2Space X] [CompactSpace Y] [T2Space Y] in
lemma ExtendsSpheresInTrace.extends_apex {a : ContinuousInjection i} {b : ContinuousInjection j}
    (c : ExtendsSpheresInTrace n (a.classOf b)) :
    ExtendsSpheres W n := by
  obtain ⟨R, _, _, _, _, t, h⟩ := c
  obtain ⟨e, _, _⟩ := classOf_eq_iff.mp t.symm
  exact h.homeomorph e

omit [CompactSpace X] [T2Space X] [CompactSpace Y] [T2Space Y] in
lemma ExtendsSpheresInTrace.rev (c : ExtendsSpheresInTrace n u) :
    ExtendsSpheresInTrace n u.reverse := by
  obtain ⟨R, _, _, a, b, rfl, h⟩ := c
  exact ExtendsSpheresInTrace.mk b a h

def RelativeExtensionInTrace (n : ℕ) (u : CospanClass X Y) :=
  ∃ (B : CompactHausdorff) (i : X → B) (j : Y → B) (a : ContinuousInjection i)
    (b : ContinuousInjection j),
    u = a.classOf b ∧ HasRelativeExtension n i

omit [CompactSpace X] [T2Space X] [CompactSpace Y] [T2Space Y] in
lemma RelativeExtensionInTrace.mk (a : ContinuousInjection i) (b : ContinuousInjection j)
    (h : HasRelativeExtension n i) :
    RelativeExtensionInTrace n (a.classOf b) :=
  ⟨toCompactHausdorff W, i, j, a, b, rfl, h⟩

omit [T2Space Y] in
omit [CompactSpace X] [T2Space X] [CompactSpace Z] [T2Space Z] in
lemma RelativeExtensionInTrace.mul (f : RelativeExtensionInTrace n u)
    (g : RelativeExtensionInTrace n v) :
    RelativeExtensionInTrace n (u •• v) := by
  obtain ⟨_, _, _, a, b, rfl, p⟩ := f
  obtain ⟨_, _, _, c, d, rfl, q⟩ := g
  obtain ⟨_, _, _, e⟩ := exists_compact_pushout b c
  rw [comp_classOf e]
  exact RelativeExtensionInTrace.mk _ _ (p.comp (e.relativeExtension q))

omit [CompactSpace X] [T2Space X] [T2Space Y] [CompactSpace Z] [T2Space Z] in
lemma RelativeExtensionInTrace.extends_left (f : RelativeExtensionInTrace n v)
    (h : ExtendsSpheresInTrace n (u •• v)) :
    ExtendsSpheresInTrace n u := by
  obtain ⟨_, _, _, a, b, rfl⟩ := exists_representative u
  obtain ⟨_, _, _, c, d, rfl, q⟩ := f
  obtain ⟨_, _, _, e⟩ := exists_compact_pushout b c
  rw [comp_classOf e] at h
  exact ExtendsSpheresInTrace.mk _ _ (HasRelativeExtension.extendsSpheres
      (e.relativeExtension q) e.left_inj.continuous h.extends_apex)

omit [CompactSpace X] [T2Space X] [CompactSpace Y] [T2Space Y] in
lemma RelativeExtensionInTrace.extendsSpheres (f : RelativeExtensionInTrace n u)
    (h : ExtendsSpheresInTrace n u) :
    ExtendsSpheres X n := by
  obtain ⟨_, _, _, a, b, rfl, p⟩ := f
  exact p.extendsSpheres a.continuous h.extends_apex

omit [CompactSpace X] [T2Space X] [T2Space Y] [CompactSpace Z] [T2Space Z] in
lemma ExtendsSpheresInTrace.extends_middle (h : ExtendsSpheresInTrace n (u •• v))
    (a : RelativeExtensionInTrace n u.reverse) (b : RelativeExtensionInTrace n v) :
    ExtendsSpheres Y n :=
  a.extendsSpheres (b.extends_left h).rev

lemma relativeExtension_cylinder (n : ℕ) (X : Type) [TopologicalSpace X] [CompactSpace X]
    [T2Space X] :
    RelativeExtensionInTrace n (cyl X) :=
  RelativeExtensionInTrace.mk _ _ (HasRelativeExtension.of_leftInverse continuous_fst fun _ => rfl)

def prodSigmaAssoc (Z : Type) (L : Type) (I : Type) [TopologicalSpace Z] [TopologicalSpace L] :
    Z × ((_ : I) × L) ≃ₜ ((_ : I) × (Z × L)) :=
  (Homeomorph.prodComm ..).trans
    (Homeomorph.sigmaProdDistrib.trans (sigmaHomeomorph fun _ => .prodComm ..))

lemma HasRelativeExtension.attachingInclusion {k d : ℕ} {I : Type} [Finite I]
    (p : n < k) :
    HasRelativeExtension n (attachingInclusion (constantIndex I k) (constantIndex I d)) :=
  HasRelativeExtension.comp (HasRelativeExtension.homeomorph n (prodSigmaAssoc (Sphere k)
        (Ball d) I).symm)
    (HasRelativeExtension.comp (HasRelativeExtension.prod (HasRelativeExtension.boundaryInclusion p)
          ((_ : I) × Ball d)) (HasRelativeExtension.homeomorph n (prodSigmaAssoc (Ball k)
            (Ball d) I)))

variable {P Q : Type}
 [TopologicalSpace P] [SmoothRetract P] [CompactSpace P]
 [TopologicalSpace Q] [SmoothRetract Q] [CompactSpace Q]

omit [CompactSpace Q] in
lemma IndexTrace.relativeExtension {k : ℕ} {v : CospanClass P Q} (b : IndexTrace k v)
    (p : n < k) :
    RelativeExtensionInTrace n v := by
  obtain ⟨I, _, _, _, _, a, rfl⟩ := b
  apply (relativeExtension_cylinder ..).mul
  obtain ⟨_, _, _, _, d, _, _, h⟩ := a.gluing_trace
  rw [← h]
  exact RelativeExtensionInTrace.mk _ _ (d.relativeExtension
      (HasRelativeExtension.attachingInclusion p))

omit [CompactSpace X] [T2Space X] in
lemma relativeExtension_graphClass (n : ℕ) (e : X ≃ₜ Y) :
    RelativeExtensionInTrace n (graphClass e) :=
  RelativeExtensionInTrace.mk _ _ (HasRelativeExtension.homeomorph n e)

end

end OAI.Geometry.DifferentialTopology.Surgery

/-! Based and free loops. -/

namespace OAI.Geometry.DifferentialTopology.Surgery

open Set Function Filter _root_.Topology TopologicalSpace Metric Module

noncomputable section

variable {X Y : Type}
 [TopologicalSpace X]
 [TopologicalSpace Y]

def realCircleIsometry : ℂ ≃ₗᵢ[ℝ] Euclidean 2 :=
  (orthogonalSplitOfFinrank (by simp) : OrthogonalSplit ℂ (Euclidean 1) ℝ).change (sphereSplit 1)

def realCircleParam (t : Time) := sphereIsometry realCircleIsometry (circleParam t)

@[fun_prop] lemma realCircleParam_cont : Continuous realCircleParam :=
  (continuous_iff_continuousAt.mpr fun x => (smoothAt_sphereIsometry realCircleIsometry
        x).cont).comp
    ((continuous_iff_continuousAt.mpr fun x => (smoothAt_circleParam x).cont).comp
        continuous_subtype_val)

lemma realCircleParam_surj : Surjective realCircleParam := by
 intro x
 obtain ⟨t, l, d⟩ := circleParam_Ico 0 (sphereIsometry realCircleIsometry.symm x)
 exact ⟨⟨t, l.1, by simpa using l.2.le⟩,
   Eq.trans (congr_arg (sphereIsometry realCircleIsometry) d) (symm_sphereIsometry _ _)⟩

omit [TopologicalSpace X] in
lemma circleParam_fibers {p : Time → X} (e : p 0 = p 1) {x y} (d : realCircleParam x =
      realCircleParam y) :
   p x = p y := by
 have w : circleParam x.val = circleParam y.val :=
   (sphereIsometry_symm realCircleIsometry _).symm.trans ((congr_arg (sphereIsometry realCircleIsometry.symm) d).trans (sphereIsometry_symm ..))
 rcases circleParam_iff.mp w with ⟨i, j⟩
 have l : -1 ≤ i := by
   exact_mod_cast (show (-1 : ℝ) ≤ (i : ℝ) from by linarith [x.prop.1, y.prop.2])
 have h : i ≤ 1 := by
   exact_mod_cast (show (i : ℝ) ≤ 1 from by linarith [x.prop.2, y.prop.1])
 interval_cases i <;> norm_num at j
 · rwa [show x = 0 from Subtype.ext (by show x.val = 0;linarith [x.prop.1, y.prop.2]),
    show y=1 from Subtype.ext (by show y.val = 1;linarith [x.prop.1,y.prop.2])]
 · exact congr_arg p (Subtype.ext (by linarith))
 rw [show y = 0 from Subtype.ext (by show y.val = 0;linarith [x.prop.2, y.prop.1]),
    show x=1 from Subtype.ext (by show x.val = 1;linarith [x.prop.2,y.prop.1]),e]

lemma realCircleParam_isEndpoint : realCircleParam 1 = realCircleParam 0 := by
  simp [realCircleParam]

lemma factor_loop_through_circle {p : Time → X}
   (c : Continuous p) (e : p 1 = p 0) :
   ∃ k : Sphere 2 → X, Continuous k ∧ p = k ∘ realCircleParam := by
 choose g v using realCircleParam_surj
 have t : p ∘ g ∘ realCircleParam = p := funext fun x => circleParam_fibers e.symm (v _)
 exact ⟨_, ((realCircleParam_cont.isClosedMap.isQuotientMap realCircleParam_cont
         realCircleParam_surj).continuous_iff
       (g:=p ∘ g)).mpr (by rwa [comp_assoc,t]),t.symm⟩

lemma TrivialTransport.diskFilling {f : Sphere 2 → X} (h : TrivialTransport univ
      (f ∘ realCircleParam))
    (c : Continuous f) : ExtendsToBall f := by
 let p := f ∘ realCircleParam
 obtain ⟨u, v⟩ := SameTransport.pathSquare (p := p)
    (q := fun _ => p 0) (U := univ) (fun H a => (h H a).trans (a.const _ trivial).symm)
    ⟨c.comp realCircleParam_cont, by simp⟩ (.const trivial) rfl (congr_arg f realCircleParam_isEndpoint)
 choose g w using realCircleParam_surj
 let P := u ∘ Prod.map (id (α := Time)) g
 have j : Continuous P := by
   let F := Prod.map (id (α := Time)) realCircleParam
   have t : Continuous F := continuous_id.prodMap realCircleParam_cont
   apply (t.isClosedMap.isQuotientMap t ?_).continuous_iff.mpr
   convert! v.continuous
   ext ⟨r, t⟩
   refine circleParam_fibers (p := fun t => u (r, t))
      ((v.start r).trans ((congr_arg f realCircleParam_isEndpoint).symm.trans (v.finish r).symm)) (w _)
   exact Function.surjective_id.prodMap realCircleParam_surj
 exact ExtendsToBall.congr_homotopic (homotopicOn_of_homotopy j (fun x => (v.left _).trans
       (congr_arg f (w x)))
    (fun x => v.right _)) (ExtendsToBall.const (p 0))

lemma ExtendsToBall.trivialTransport {f : Sphere 2 → X} (c : ExtendsToBall f) :
  TrivialTransport univ (f ∘ realCircleParam) := by
 obtain ⟨x, u, a⟩ := c.nullhomotopic
 intro G _ H h
 have m := h.square (p := fun z => u (z.1.val, realCircleParam z.2))
   ⟨a.cont.comp_continuous (f := fun z : Time × Time => (z.1.val, realCircleParam z.2)) (by fun_prop)
    (fun z => ⟨z.1.prop,trivial⟩),by simp⟩
 simp only [(show (0 : Time).val = 0 from rfl), (show (1 : Time).val = 1 from rfl),
    a.left (mem_univ _), a.right (mem_univ _), h.const x trivial, realCircleParam_isEndpoint, mul_one] at m
 exact mul_right_cancel (m.symm.trans (one_mul _).symm)

lemma ExtendsSpheres.trivialTransport (v : ExtendsSpheres X 2) {p : Time → X} (c : Continuous p)
    (e : p 0 = p 1) :
  TrivialTransport univ p := by
 obtain ⟨k, d, rfl⟩ := factor_loop_through_circle c e.symm
 exact (v k d).trivialTransport

def TrivialOnLoops (H : (Time → X) → Y) [One Y] (K : Set X) :=
    ∀ {p}, ContinuousInto p K → p 0 = p 1 → H p = 1

def KillsLoops (V K : Set X) :=
    ∀ {G : Type} [Group G], ∀ H : (Time → X) → G, PathCharacter V H → TrivialOnLoops H K

lemma KillsLoops.mono {V K W L : Set X} (a : KillsLoops V K)
   (d : V ⊆ W) (m : L ⊆ K) : KillsLoops W L :=
  fun _ h _ b => a _ (h.mono d) (b.mono m)

lemma KillsLoops.fill (a : KillsLoops (univ : Set X) univ) : ExtendsSpheres X 2 :=
   fun f c => TrivialTransport.diskFilling
      (fun H h => a H h ⟨c.comp realCircleParam_cont, by simp⟩
          (congr_arg f realCircleParam_isEndpoint.symm)) c

end

end OAI.Geometry.DifferentialTopology.Surgery
