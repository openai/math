import OAI.Geometry.DifferentialTopology.Surgery.LowIndexCancellation

/-!
Insert cancelling framed handle pairs along prescribed loops. A unique transverse hit gives the
required crossing.
-/

/-! Closing a disk up in an exterior. -/

namespace OAI.Geometry.DifferentialTopology.Surgery

open Set Function Filter _root_.Topology TopologicalSpace Metric Module
open scoped ContDiff
open Manifold.LocalDiffeomorphism

noncomputable section

variable {X : Type} [TopologicalSpace X] {U : Set X}

lemma close_hemisphere {n : ℕ} {v : Euclidean n → X}
    (w : ExtendsSpheres U n)
    (h : ContinuousOn v (closedBall 0 1))
    (d : ∀ z : Sphere n, v z.val ∈ U) :
    ∃ f : Sphere (n+1) → X, Continuous f ∧
      (∀ z, f (cap (sphereSplit n) 1 z) = v z.val) ∧
      MapsTo f (openCap (sphereSplit n) 1)ᶜ U := by
  have c := h.comp_continuous (ContinuousInjection.subtype _).continuous (fun z : Ball n => z.prop)
  let k : Sphere n → U := fun x => ⟨_, d x⟩
  obtain ⟨a, i, j⟩ :=
    w k ((c.comp (continuousInjection_boundaryInclusion _).continuous).subtype_mk d)
  obtain ⟨f, m, p, q⟩ := (cap_pushoutDiagram (sphereSplit n) zero_lt_one).paste c
    (continuous_subtype_val.comp i)
    (fun t => congr_arg Subtype.val (congr_fun j t).symm)
  refine ⟨f, m, p, fun x w => ?_⟩
  obtain ⟨y, rfl⟩ := (cap_comp (sphereSplit n) zero_lt_one).symm ▸ w
  rw [q]
  exact Subtype.prop _

lemma extendsSpheres_of_pathConnected (d : IsPathConnected U) : ExtendsSpheres U 1 := by
  intro f c
  obtain ⟨x, q⟩ := d.nonempty
  let y : U := ⟨x, q⟩
  have h := isPathConnected_iff_pathConnectedSpace.mp d
  let a := fun i => (PathConnectedSpace.somePath (f i) y)
  exact ExtendsToBall.congr_homotopic (homotopicOn_of_homotopy (a := fun z => a z.2 z.1)
    (((show Continuous (fun i => (a i).toContinuousMap) from continuous_of_discreteTopology).comp continuous_snd).eval continuous_fst)
    (fun i => (a i).source) (fun i => (a i).target)) (ExtendsToBall.const y)

variable [SmoothRetract X]

lemma path_injectiveImmersionOn {v : Euclidean 1 → X}
    (w : IsPathConnected U) (o : IsOpen U)
    (x : HasDimension X 4)
    (h : InjectiveImmersionOn v (closedBall 0 1))
    (d : ∀ z : Sphere 1, v z.val ∈ U) :
    ∃ f : Sphere 2 → X, InjectiveImmersionOn f univ ∧
      (∀ z, f (cap (sphereSplit 1) 1 z) = v z.val) ∧
      MapsTo f (openCap (sphereSplit 1) 1)ᶜ U := by
  obtain ⟨f, c, m, t⟩ := close_hemisphere (extendsSpheres_of_pathConnected w) h.cont d
  let p := sphereSplit 1
  let b := cap p 1
  have k := isCompact_range (cap_continuousInjection p zero_lt_one).continuous
  let g := v ∘ p.stereo
  have d (z) : p.stereo (b z) = z.val := by simp [b,cap]
  have q₁ : InjectiveImmersionOn g (range b) :=
    (show InjectiveRegularOn p.stereo (range b) from
      ⟨by rintro _ ⟨z,rfl⟩;exact p.regularAt_stereo (p.invStereo_ne _),
        by rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩ a; rw [d,d] at a;rw [Subtype.ext a]⟩).toInjectiveImmersionOn.compWith
      h (by rintro _ ⟨x, rfl⟩;rw [d];exact x.prop)
  obtain ⟨u, ⟨j, z, _⟩, y⟩ := ((injectiveImmersionOn_position isCompact_univ k c.continuousOn q₁
    (by
      rintro _ ⟨⟨x, rfl⟩, _⟩
      exact (congr_arg v (d x)).trans (m x).symm)
    (OAI.Geometry.DifferentialTopology.smoothDimLE_of_countable (countable_empty (α := X)) (n := 0)) (hasDimension_sphere 2) x
    (by decide) (by decide)).and_eventually
    (compactOpenNhds_open (openCap_open p 1).isClosed_compl.isCompact (subset_univ _) o t)).exists
  exact ⟨u, j, fun x => (z.eqOn (mem_range_self _)).trans (congr_arg v (d x)), y⟩

end

end OAI.Geometry.DifferentialTopology.Surgery

/-! A loop crossing a 1-handle belt geometrically once. -/

namespace OAI.Geometry.DifferentialTopology.Surgery

open Set Function Filter _root_.Topology TopologicalSpace Metric Module
open scoped ContDiff
open Manifold.LocalDiffeomorphism

noncomputable section

variable {X Y : Type}
 [TopologicalSpace X] [SmoothRetract X] [CompactSpace X]
 [TopologicalSpace Y] [SmoothRetract Y] [CompactSpace Y]

variable {I : Type} [Finite I] {k h : I → ℕ}
  {f : AttachingMaps k h X} {g : AttachingMaps h k Y} {c : X → Y}

omit [CompactSpace X] [Finite I] in
lemma FramedAttachment.injective_normal (a : FramedAttachment f)
    (i : I) (x : Sphere (k i)) :
    InjectiveImmersionOn (fun y => f i (x, y)) (closedBall 0 1) := by
  let m : Euclidean (h i) → AttachingModel (k i) (h i) := fun y => (x, y)
  have d (t) : SmoothLeftInverseAt m Prod.snd t :=
    ⟨by dsimp [m];fun_prop, by fun_prop, EventuallyEq.rfl⟩
  exact (show InjectiveImmersionOn m (closedBall 0 1) from
    ⟨fun t _ => (d t).immersionAt, (show LeftInverse Prod.snd m from fun _ => rfl).injective.injOn⟩).compWith
    (a.attachingRegion_injectiveRegularOn i).toInjectiveImmersionOn (fun t q => mem_closedBall_zero_iff.mp q)

variable {e : EquidimensionalMaps Unit 4 1 X}

def UniqueTransverseHit (e : EquidimensionalMaps Unit 4 1 X) (r : Sphere 2 → X) :=
  ∃ x y, TransverseAt (coreMap e ()) r x y ∧
    ∀ p q, coreMap e () p = r q → p = x ∧ q = y

omit [CompactSpace X] in
lemma FramedAttachment.exists_transverse_loop
    (b : FramedAttachment e)
    (h : IsPathConnected (coreExterior e))
    (t : HasDimension X 4) :
    ∃ r, InjectiveImmersionOn r univ ∧ UniqueTransverseHit e r := by
  let v : Sphere 4 := pole 3
  obtain ⟨r, n, d, m⟩ :=
    path_injectiveImmersionOn h b.isOpen_coreExterior t (b.injective_normal () v)
    (fun x => (b.mem_coreExterior_iff (i := ()) (z := (v, x.val)) x.unit.le).mpr x.coe_ne_zero)
  let a := sphereSplit 1
  let z : Sphere 2 := a.pole
  have eq : a.stereo z = 0 := by dsimp [z]; rw [← a.zero_invStereo,a.stereo_invStereo]
  have k : TransverseAt (coreMap e ()) r v z := by
    refine transverseAt_axes (((SmoothInverseAt.id v).regularAt.prodMap
          (a.regularAt_stereo (x := z) (by
      rw [show z=a.invStereo 0 by simp [z]]; exact a.invStereo_ne _))).compWith (b.regularAt () _
        (by simp [Prod.map,eq]))) (Eventually.of_forall fun v => by simp [coreMap,Prod.map,eq])
        ?_
    filter_upwards [(openCap_open a 1).mem_nhds (show z ∈ openCap a 1 from
      ⟨0, mem_ball_self zero_lt_one, a.zero_invStereo⟩)] with y l
    obtain ⟨x, h, rfl⟩ := l
    simp only [comp_apply, Prod.map, OrthogonalSplit.stereo_invStereo, id_eq]
    exact (show a.invStereo x = cap (sphereSplit 1) 1 (⟨x, ball_subset_closedBall h⟩ : Ball 1)
      from congr_arg a.invStereo (one_smul _ _).symm).symm ▸ d _
  refine ⟨r, n, v, z, k, ?_⟩
  intro p q y
  obtain ⟨x, s, rfl⟩ : q ∈ openCap (sphereSplit 1) 1 := by
    by_contra u
    exact m u (y ▸ coreMap_mem _ _ _)
  have w : r ((sphereSplit 1).invStereo x) = e () (v, x) := by
    simpa only [cap, one_smul] using d ⟨x, ball_subset_closedBall s⟩
  obtain ⟨rfl, j⟩ := Prod.mk.inj (b.coords_eq (z := (p, 0)) (w := (v, x))
    (by simp) (mem_ball_zero_iff.mp s).le (show _ from y.trans w))
  exact ⟨rfl, j ▸ a.zero_invStereo⟩

omit [CompactSpace X] in
lemma UniqueTransverseHit.singleCrossings {f : EquidimensionalMaps Unit 2 3 X}
    (h : UniqueTransverseHit e (coreMap f ())) :
    ∃ l r, SingleCrossings (p := 1) (q := 3) e f (.refl X) l r := by
  obtain ⟨x, y, c, d⟩ := h
  exact ⟨fun _ => x, fun _ => y, fun _ => c, fun _ => EventuallyEq.rfl,
    fun _ _ _ _ h => ⟨rfl, d _ _ h⟩⟩

end

end OAI.Geometry.DifferentialTopology.Surgery

namespace OAI.Geometry.DifferentialTopology.Surgery

open Set Function Filter _root_.Topology TopologicalSpace Metric Module
open scoped ContDiff
open Manifold.LocalDiffeomorphism

noncomputable section

variable {M X : Type}
 [TopologicalSpace M] [SmoothRetract M] [CompactSpace M]
 [TopologicalSpace X] [SmoothRetract X]

/-- Rescale a chart to fit a prescribed compact set. -/
lemma exists_regular_chart
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {K : Set E}
    (k : IsCompact K)
    (x : X) (d : localDim x = finrank ℝ E) :
    ∃ f : E → X, InjectiveRegularOn f K := by
  obtain ⟨u, v, q⟩ := has_chart x E d
  obtain ⟨U, o, n, c⟩ := InjectiveRegularOn.exists_open_extension
    (show InjectiveRegularOn v {u x} from
      ⟨fun z p => (mem_singleton_iff.mp p).symm ▸ q.flip.regularAt, (injOn_singleton _ _)⟩)
    isCompact_singleton
  have l : ∀ᶠ r in 𝓝 (0 : ℝ), ∀ y ∈ K, u x+r • y ∈ U :=
    (OAI.Topology.Compactness.eventually_forall_of_prod_nhds k) fun y _ => (continuousAt_const.add
      (continuousAt_fst.smul continuousAt_snd)).eventually
      (o.mem_nhds (by simp; exact n rfl))
  obtain ⟨r, a, y⟩ := exists_pos_of_eventually l
  let f : E → E := fun z => u x+r • z
  let g : E → E := fun z => r⁻¹ • (z - u x)
  have w : LeftInverse g f := fun z => by simp [g,f,inv_smul_smul₀ (ne_of_gt a.1)]
  refine ⟨_, (show InjectiveRegularOn f K from ⟨fun z _ => ?_, w.injective.injOn⟩).compWith c y⟩
  have : SmoothLeftInverseAt f g z := ⟨by dsimp [f];fun_prop, by dsimp [g];fun_prop, Eventually.of_forall w⟩
  exact this.immersionAt.regular_of_dim (by rw [localDim_low, localDim_low])

lemma exists_sphere_chart {n}
    {K : Set (Sphere (n+1))}
    (k : IsCompact K) (ne : Kᶜ.Nonempty)
    (x : X) (d : localDim x = n) :
    ∃ f : Sphere (n+1) → X, ∃ U, IsOpen U ∧ K ⊆ U ∧ InjectiveRegularOn f U := by
  obtain ⟨u, m⟩ := ne
  obtain ⟨W, h⟩ := (sphereSplit n).exists_of_pole u
  let p := W.negateRight
  have q {z} (e : z∈K) : z ≠ p.negateRight.pole := by rw [W.negateRight_negateRight,h]; intro r;exact m (r ▸ e)
  have c : InjectiveRegularOn p.stereo K := ⟨fun _ e => p.regularAt_stereo (q e),
    (show LeftInvOn p.invStereo p.stereo K from fun _ e => p.invStereo_stereo (q e)).injOn⟩
  obtain ⟨v, r⟩ := exists_regular_chart (k.image_of_continuousOn c.cont) x (by simpa)
  exact ⟨_, (c.compWith r (mapsTo_image _ _)).exists_open_extension k⟩

variable {I : Type} [Finite I] {k h : I → ℕ}
variable {S : Type} [TopologicalSpace S] [SmoothRetract S] [CompactSpace S]
variable {f : AttachingMaps k h M} {g : AttachingMaps h k S} {u : M → S}

omit [Finite I] [CompactSpace M] in
lemma FramedAttachment.transport_by_embedding {e : M → X} {U : Set M}
    (a : FramedAttachment f) (b : InjectiveRegularOn e U) (v : range (attachingMap f) ⊆ U) :
    FramedAttachment (fun i => e ∘ f i) ∧ IdentifiesAttachments f (fun i => e ∘ f i) U e :=
  ⟨⟨fun i z x => (a.regularAt i z x).compWith (b.regularAt _ (v (mem_attachingImage f _ _ x))),
    fun x y z => a.inj (b.inj (v ⟨x, rfl⟩) (v ⟨y, rfl⟩) z)
  ⟩, ⟨v, b, fun _ => rfl⟩⟩

variable [CompactSpace X]

omit [CompactSpace M] [Finite I] in
lemma FramedSurgery.proper_transportedRegion {D}
    (a : FramedSurgery f g u)
    (v : range (attachingMap f) ⊆ D)
    (c : IsClosed D)
    (ne : Dᶜ.Nonempty) :
    IsCompact (transportedRegion g f u D) ∧ (transportedRegion g f u D)ᶜ.Nonempty := by
  rw [a.transportedRegion_eq ((cores_subset_attachingImage _).trans v), compl_compl]
  have z :=
    a.regular.mono (show Dᶜ ⊆ coreExterior f from fun _ x y => x
        (v (cores_subset_attachingImage _ y)))
  exact ⟨(z.image c.isOpen_compl).isClosed_compl.isCompact, ne.image u⟩

omit [CompactSpace M] in
lemma exists_compatible_surgery [Nonempty M] [Nonempty S] [Nonempty X]
    (a : FramedSurgery f g u)
    {D : Set M} {U : Set S} {j : S → X}
    (v : range (attachingMap f) ⊆ D)
    (w : transportedRegion g f u D ⊆ U) (o : IsOpen U) (q : InjectiveRegularOn j U)
    (n : ∀i, 0 < k i) :
    ∃ Z : CompactManifold, ∃ E l f' g', ∃ c : Z → X,
      IsOpen E ∧ D ⊆ E ∧ IdentifiesAttachments f f' E l ∧ FramedSurgery f' g' c := by
  have ⟨b, t⟩ := a.target.transport_by_embedding q ((a.transportedRegion_contains v).trans w)
  obtain ⟨Z, f', d, c⟩ := b.exists_manifold_surgery n
  obtain ⟨r, h, p, _⟩ := a.swap
  obtain ⟨l, i, -, -⟩ := t.identifies_transportedRegion h c
  obtain ⟨e, F, m, k⟩ := c.swap
  refine ⟨Z, _, _, _, _, e, h.closedOverlapAnnulus_open t.subset o, ?_, i, F⟩
  intro x m
  by_cases d : x ∈ coreExterior f
  · exact .inl ⟨u x, ⟨w (.inl ⟨_, ⟨m, d⟩, rfl⟩), a.maps d⟩, p d⟩
  · exact .inr (not_not.mp d)

abbrev CancellingTracePair (X : Type) [TopologicalSpace X] [SmoothRetract X] [CompactSpace X]
    (I : Type) [Finite I] (p q : ℕ) :=
  ∃ Z : CompactManifold, ∃ A : CospanClass X Z, ∃ B : CospanClass Z X,
    SurgeryTrace (constantIndex I p) (constantIndex I (q+1)) A ∧ SurgeryTrace
      (constantIndex I (p+1)) (constantIndex I q) B ∧
    A •• B = cyl X

lemma exists_cancellingTracePair {J : Type} [Unique J] {p q : ℕ} (n : 0 < q)
    (x : X) (d : localDim x = p+q) : CancellingTracePair X J p q := by
  let t : 1 ∈ Ioc (0 : ℝ) 1 := right_mem_Ioc.mpr zero_lt_one
  let F := (lowerGraph_model (I := J) (upperSplit p q)).resize t
  let G := (upperGraph_model (I := J) (lowerSplit p q)).resize t
  let D :=
    range (attachingMap (resized 1 (lowerAttachmentMap J p q))) ∪
      range (attachingMap (resized 1 (upperAttachmentMap J p q)))
  have w : IsClosed D :=
    F.source.continuousInjection.isClosedEmbedding.isClosed_range.union
      G.source.continuousInjection.isClosedEmbedding.isClosed_range
  have v : Dᶜ.Nonempty := by
    refine ⟨((sphereSplit q).negateRight.pole, (sphereSplit p).negateRight.pole), ?_⟩
    rintro (⟨z,h⟩|⟨z,h⟩)
    · exact (sphereSplit p).invStereo_ne _ (congr_arg Prod.snd h)
    · exact (sphereSplit q).invStereo_ne _ (congr_arg Prod.fst h)
  obtain ⟨c, r⟩ := F.proper_transportedRegion subset_union_left w v
  obtain ⟨j, U, o, k, y⟩ := exists_sphere_chart c r x d
  have : Nonempty X := ⟨x⟩
  have : Nonempty (Sphere (p+q+1)) := ⟨pole _⟩
  have : Nonempty (SphereProduct p q) := ⟨v.some⟩
  obtain ⟨Z, E, l, f', g', _, i, y, e, f⟩ :=
    exists_compatible_surgery F subset_union_left k o y (fun _ => Nat.zero_lt_succ _)
  obtain ⟨a, h⟩ := G.source.transport_by_embedding e.regular (subset_union_right.trans y)
  obtain ⟨_, _, _, b⟩ := a.exists_manifold_surgery (fun _ => n)
  obtain ⟨u, k, t⟩ := cancels_model e h i f b (by omega) t
  refine ⟨Z, _, _, f.surgeryTrace.rev, b.surgeryTrace.right k.symm, ?_⟩
  rw [← cospanClass_assoc, t, CospanClass.withCylinder, cospanClass_assoc, graphClass_pair,
      comp_identityClass]

end

end OAI.Geometry.DifferentialTopology.Surgery

/-! Insert a cancelling pair with a prescribed attaching circle for its two-handle. -/

namespace OAI.Geometry.DifferentialTopology.Surgery

open Set Function Filter _root_.Topology TopologicalSpace Metric Module
open scoped ContDiff
open Manifold.LocalDiffeomorphism

noncomputable section

variable {M X Y Z : Type}
 [TopologicalSpace M] [SmoothRetract M] [CompactSpace M]
 [TopologicalSpace X] [SmoothRetract X] [CompactSpace X]
 [TopologicalSpace Y] [SmoothRetract Y] [CompactSpace Y]
 [TopologicalSpace Z] [SmoothRetract Z] [CompactSpace Z]

variable {I : Type} [Finite I] {k h : I → ℕ}
  {f : AttachingMaps k h X} {g : AttachingMaps h k Y} {c : X → Y}

variable {J : Type} [Finite J] {s t : J → ℕ}
  {z : AttachingMaps s t X} {w : AttachingMaps t s Y}

def swapV (k : I → ℕ) (s : J → ℕ) :
    ∀ i, Euclidean ((s ✣ k) i) ≃ₗᵢ[ℝ] Euclidean ((k ✣ s) (Equiv.sumComm J I i))
  | .inl _ => .refl ..
  | .inr _ => .refl ..

lemma swap_sumAttachments
    (a : FramedSurgery (sumAttachments f z) (sumAttachments g w) c) :
    ∃ b : FramedSurgery (sumAttachments z f) (sumAttachments w g) c, b.trace = a.trace := by
  rw [show sumAttachments z f = reindexFrames (Equiv.sumComm ..) (swapV k s) (swapV h t)
      (sumAttachments f z)
      from funext (Sum.rec (fun _ => rfl) (fun _ => rfl)),
    show sumAttachments w g = reindexFrames (Equiv.sumComm ..) (swapV h t) (swapV k s)
      (sumAttachments g w)
      from funext (Sum.rec (fun _ => rfl) (fun _ => rfl))]
  exact ⟨_, a.trace_reindexFrames (e := Equiv.sumComm ..) _ _⟩

variable {j : AttachingMaps s t Y} {l : AttachingMaps t s Z} {d : Y → Z}

lemma FramedSurgery.flip [Nonempty X] (a : FramedSurgery f g c) (b : FramedSurgery j l d)
    (m : DisjointAttachments g j) (n : ∀i, 0 < t i) :
    ∃ W : CompactManifold, ∃ z, ∃ t' : AttachingMaps t s W, ∃ v, ∃ r : FramedSurgery z t' v,
    ∃ w : CospanClass W Z, CarriedAttachment a z j ∧ SurgeryTrace k h w ∧
      a.trace.withCylinder •• b.trace.withCylinder = r.trace.withCylinder •• w := by
  obtain ⟨z, y, e, h, _, c⟩ := a.compose_disjoint b m
  obtain ⟨i, g⟩ := swap_sumAttachments e
  obtain ⟨W, _, _, p, _, _, q, _, _, r⟩ := i.split_first n
  exact ⟨W, z, _, _, p, _, h, q.surgeryTrace, by
    rw [← a.cylinderCommutes.withCylinder_comp, ← c, ← g, r, p.cylinderCommutes.withCylinder_comp]⟩

lemma trace_invariant_isotopy {V U} {a : X ≃ₜ X} {b : Y ≃ₜ Y}
    (p : FramedSurgery f g c)
    (w : AmbientIsotopic a U) (v : AmbientIsotopic b V) :
    (p.cast w.isDiffeomorphism v.isDiffeomorphism).trace.withCylinder = p.trace.withCylinder := by
  rw [p.cast_trace w.isDiffeomorphism v.isDiffeomorphism, p.cylinderCommutes.w_ambientIsotopic
      w.symm v]

variable {r : Sphere 2 → X}
variable {u : CospanClass X M} {p : EquidimensionalMaps I 2 3 X} {q : EquidimensionalMaps I 3 2 M}

lemma exists_attachment_avoiding_loop
    (w : IndexTrace 2 u)
    (y : HasDimension X 4)
    (v : InjectiveImmersionOn r univ) :
    ∃ (I : Type) (_ : Finite I) (p : EquidimensionalMaps I 2 3 X)
      (q : EquidimensionalMaps I 3 2 M),
      ∃ c, ∃ z : FramedSurgery p q c, u = z.trace.withCylinder ∧ MapsTo r univ
        (coreExterior p) := by
  obtain ⟨J, h, p, q, c, k, rfl⟩ := w
  have t : SmoothDimLE 1 (range r) :=
    ⟨{testMap r}, countable_singleton _, fun _ u => by
      obtain ⟨t, rfl⟩ := u
      exact ⟨_, rfl, t, v.smoothAt _ trivial, (hasDimension_sphere 2 t).le, rfl⟩⟩
  obtain ⟨B, b, m⟩ := t
  obtain ⟨A, a, i⟩ := k.source.smoothDimLE
  obtain ⟨_, g, rfl, s, e⟩ :=
    (exists_transverse_ambientIsotopy isCompact_univ (U := univ) univ_mem a b).exists
  have x := e.disjoint i m (subset_univ _) (by decide) y
  refine ⟨J, h, _, _, _, _, (trace_invariant_isotopy k s (AmbientIsotopic.refl
          (univ : Set M))).symm, ?_⟩
  rw [← coreExterior_cast, coreExterior, image_compl_eq g.bijective]
  exact fun _ _ u => disjoint_left.mp x u ⟨_, rfl⟩

lemma cancellingTracePair_on [Nonempty X]
    (v : InjectiveImmersionOn r univ)
    (x : HasDimension X 4)
    (p : ExtendsSpheres X 1) (q : ExtendsSpheres X 2) :
    ∃ Y : CompactManifold, ∃ g j, ∃ t : X → Y, ∃ a : FramedSurgery
      (g : EquidimensionalMaps Unit 2 3 X) j t,
      ∃ B : CospanClass Y X, IndexTrace 3 B ∧ cyl X = a.trace.withCylinder •• B ∧ coreMap g () =
        r := by
  let w := Classical.choice (inferInstance : Nonempty X)
  obtain ⟨Y, _, _, s, d, h⟩ :=
    exists_cancellingTracePair (J := Unit) (p := 2) (q := 2) (by decide) w (x w)
  obtain ⟨f, g, _, a, rfl⟩ := s
  have n := a.source.core_injectiveImmersionOn ()
  obtain ⟨e, o, u, i⟩ :=
    HomotopicOn.isotopicOn n v isCompact_univ x (hasDimension_sphere 2) (by decide) isOpen_univ
      (q.homotopicOn p (continuousOn_univ.mp n.cont) (continuousOn_univ.mp v.cont))
  refine ⟨Y, _, _, _, a.cast o.isDiffeomorphism (AmbientIsotopic.refl univ).isDiffeomorphism, _,
      IndexTrace.mk d, ?_, ?_⟩
  · exact h.symm.trans (congr_arg (· •• _) (trace_invariant_isotopy a o
          (AmbientIsotopic.refl (univ : Set Y))).symm)
  exact funext fun z => (i.filter_mono (nhds_le_nhdsSet (mem_univ z))).eq_of_nhds

omit [CompactSpace X] [CompactSpace Y] [Finite I] [Finite J] in
lemma CarriedAttachment.coreMap_eq
    {a : FramedSurgery f g c}
    (t : CarriedAttachment a z j)
    (i : J) :
    c ∘ coreMap z i = coreMap j i :=
  funext fun x => t.sends ⟨i, x, 0⟩

lemma insert_index_two
    {d : EquidimensionalMaps Unit 2 3 M} {j : EquidimensionalMaps Unit 3 2 Y}
    [Nonempty X] [Nonempty M]
    {c : X → M} {w}
    (a : FramedSurgery p q c) (b : FramedSurgery d j w)
    (m : MapsTo r univ (coreExterior p))
    (k : coreMap d () = c ∘ r) :
    ∃ W : CompactManifold, ∃ z x h, ∃ n : FramedSurgery (z : EquidimensionalMaps Unit 2 3 X)
      (x : EquidimensionalMaps Unit 3 2 W) h,
      ∃ u : CospanClass W Y, IndexTrace 2 u ∧ a.trace.withCylinder •• b.trace.withCylinder =
        n.trace.withCylinder •• u ∧ coreMap z () = r := by
  have l : Disjoint (cores q) (cores d) := by
    refine disjoint_right.mpr fun y t => ?_
    obtain ⟨⟨⟩, x, e⟩ := mem_iUnion.mp t
    rw [k] at e
    rw [← e]
    exact a.maps (m trivial)
  obtain ⟨s, t, o⟩ := exists_pos_of_eventually (a.target.eventually_separated b.source l)
  obtain ⟨W, z, _, _, n, _, q, g, h⟩ :=
    (a.resize t).flip (b.resize t) o (fun _ => show 0 < (3 : ℕ) from by decide)
  rw [a.trace_resized t, b.trace_resized t] at h
  refine ⟨W, z, _, _, n, _, IndexTrace.mk g, h, funext fun x => ?_⟩
  apply a.regular.inj _ (m trivial)
  · exact congr_fun ((q.coreMap_eq ()).trans (show coreMap (resized s d) () = c ∘
          r by rw [resized_coreMap, k])) x
  · rw [← resized_coreExterior s]
    exact q.disjoint_source.mem_coreExterior ⟨(), x, 0⟩

/-- Expose a leading 2-handle with prescribed attaching circle. -/
lemma attach_prescribed_loop
    [Nonempty X] [Nonempty M]
    (v : InjectiveImmersionOn r univ)
    (x : HasDimension X 4)
    (p : ExtendsSpheres M 1) (q : ExtendsSpheres M 2)
    (y : IndexTrace 2 u)
    :
    ∃ Z W : CompactManifold, ∃ f : EquidimensionalMaps Unit 2 3 X, ∃ g t, ∃ a :
      FramedSurgery f (g : EquidimensionalMaps Unit 3 2 Z) t,
      ∃ w : CospanClass Z W, ∃ b : CospanClass W M, IndexTrace 2 w ∧ IndexTrace 3 b ∧
        u = a.trace.withCylinder •• w •• b ∧ coreMap f () = r := by
  have e := y.preserves_dimension (by decide) x
  obtain ⟨_, _, _, _, _, n, rfl, l⟩ := exists_attachment_avoiding_loop y x v
  obtain ⟨W, _, _, _, o, _, s, h, k⟩ :=
    cancellingTracePair_on (v.compWith n.regular.toInjectiveImmersionOn l) e p q
  obtain ⟨Z, _, _, _, m, _, b, r, u⟩ := insert_index_two n o l k
  refine ⟨Z, W, _, _, _, m, _, _, b, s, ?_, u⟩
  rw [← cospanClass_assoc, ← r, cospanClass_assoc, ← h, ← n.cylinderCommutes.withCylinder]
  exact y.idem.symm

end

end OAI.Geometry.DifferentialTopology.Surgery

namespace OAI.Geometry.DifferentialTopology.Surgery

open Set Function Filter _root_.Topology TopologicalSpace Metric Module
open scoped ContDiff
open Manifold.LocalDiffeomorphism

noncomputable section

variable {X A L M N : Type}
 [TopologicalSpace X] [SmoothRetract X] [CompactSpace X]
 [TopologicalSpace A] [SmoothRetract A] [CompactSpace A]
 [TopologicalSpace L] [SmoothRetract L] [CompactSpace L]
 [TopologicalSpace M] [SmoothRetract M] [CompactSpace M]
 [TopologicalSpace N] [SmoothRetract N] [CompactSpace N]

def MiddleTraces (p : CospanClass X A) :=
  ∃ (M : CompactManifold) (l : CospanClass X M) (u : CospanClass M A), IndexTrace 2 l ∧
    IndexTrace 3 u ∧ p = l••u

variable {r : EquidimensionalMaps Unit 4 1 L} {f : EquidimensionalMaps Unit 1 4 A} {d}
    {b : CospanClass L M} {u : CospanClass M N}
variable [Nonempty L] [Nonempty M]

lemma indexedFace_initialSlice [Nonempty A]
    (x : HasDimension L 4) (m₁ : ExtendsSpheres M 1) (m₂ : ExtendsSpheres M 2)
    (c : IsConnected (univ : Set A)) (y : HasDimension A 4)
    (a : FramedSurgery r f d)
    (p : IndexTrace 2 b)
    (q : IndexTrace 3 u) :
    MiddleTraces (a.trace.withCylinder.reverse •• b •• u) := by
  obtain ⟨_, n, e, v⟩ := a.swap
  obtain ⟨l, k, h⟩ :=
    a.source.exists_transverse_loop (n.pathConnected_target_exterior y c (by decide)) x
  obtain ⟨E, W, f, _, _, i, w, _, u, z, t, g⟩ := attach_prescribed_loop k x m₁ m₂ p
  obtain ⟨_, _, s⟩ := UniqueTransverseHit.singleCrossings (g ▸ h)
  exact ⟨W, _, _, (s.cancels (by decide) a i).extend_trace u,
      z.mul q (p.preserves_dimension (by decide) x) (by decide),
    by rw [t];simp only [cospanClass_assoc]⟩

-- Connectivity and simple connectivity of the middle manifold.
def TraceExtendsLowSpheres {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [CompactSpace X] [T2Space X] [CompactSpace Y] [T2Space Y] (p : CospanClass X Y) :=
  ∀ n, n ∈ Icc 1 2→ ExtendsSpheresInTrace n p

variable [Nonempty X] {a : CospanClass X L}

omit [SmoothRetract N] [CompactSpace N] [Nonempty M] in
lemma extendsSpheres_middle {t : ℕ} {z : CospanClass M N}
    (r : IndexTrace 1 a)
    (b' : IndexTrace 2 b)
    (q : RelativeExtensionInTrace t z)
    (m : t < 3)
    (h : ExtendsSpheresInTrace t ((a •• b) •• z)) :
    ExtendsSpheres M t := h.extends_middle
      (by
        rw [rev_mul]
        exact ((b'.rev (by decide)).relativeExtension m).mul
          ((r.rev (by decide)).relativeExtension (show t < 4 from by omega)))
      q

lemma middleTraces_of_one
    {L M : Type} [TopologicalSpace L] [SmoothRetract L] [CompactSpace L] [TopologicalSpace M]
      [SmoothRetract M] [CompactSpace M] [Nonempty L] [Nonempty M]
    {I : Type} [Finite I]
    (c : ExtendsSpheres X 1) (d : HasDimension X 4)
    {a : CospanClass X L} {b : CospanClass L M} {u : CospanClass M N}
    (r : IndexedTrace I 1 a) (p : IndexTrace 2 b) (s : IndexTrace 3 u)
    {z : CospanClass N A} (v : ∀n, n ∈ Icc 1 2→RelativeExtensionInTrace n z)
    (h : TraceExtendsLowSpheres ((a •• b •• u) •• z)) :
    MiddleTraces (a •• b •• u) := by
  cases isEmpty_or_nonempty I
  · exact ⟨toCompactManifold M, _, _, r.feed p, s, cospanClass_assoc .. |>.symm⟩
  have y : HasDimension L 4 := (IndexTrace.mk r).preserves_dimension (by decide) d
  have n k (m : k ∈ Icc 1 2) : ExtendsSpheres M k := by
    have w := Nat.lt_add_one_of_le m.2
    exact extendsSpheres_middle (IndexTrace.mk r) p ((s.relativeExtension w).mul (v _ m)) w
      (by simpa only [cospanClass_assoc] using h k m)
  obtain ⟨_, _, _, e, rfl⟩ := r
  let i := Classical.choice (show Nonempty I from ‹Nonempty I›)
  obtain ⟨W, r, f, _, j, a, b', u'⟩ := e.compose_reversed i (by decide)
  have d' : IndexTrace 1 a := IndexTrace.mk b'
  obtain ⟨R, m, o, r', s', t⟩ := indexedFace_initialSlice y (n 1 (by decide)) (n 2 (by decide))
    (d'.connected_target d c.isPathConnected.isConnected (by decide))
    (d'.preserves_dimension (by decide) d) j p s
  rw [u', cospanClass_assoc _ j.trace.withCylinder.reverse, t] at h ⊢
  exact middleTraces_of_one c d b' r' s' v h
termination_by Nat.card I
decreasing_by exact card_otherIndices i

end

end OAI.Geometry.DifferentialTopology.Surgery
