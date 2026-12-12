import OAI.Geometry.DifferentialTopology.Surgery.StandardCaps

/-!
Identify opposite attaching tubes at a single transverse crossing and compare them with the standard
model for a cancelling pair.
-/

namespace OAI.Geometry.DifferentialTopology.Surgery

open Set Function Filter _root_.Topology TopologicalSpace Metric Module
open scoped ContDiff
open Manifold.LocalDiffeomorphism

noncomputable section

variable {E : Type}
 [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

abbrev linearIsometryToCLM (e : E ≃ₗᵢ[ℝ] E) := (e.toContinuousLinearEquiv : E →L[ℝ] E)

lemma orthogonal_parity (M : E →L[ℝ] E) :
    ∃ e : E ≃ₗᵢ[ℝ] E, detSign (linearIsometryToCLM e) = detSign M := by
  by_cases h : Nontrivial E
  · rcases Int.units_eq_one_or (detSign M) with p|p
    · rw [p]; exact ⟨.refl ℝ E, detSign_one E⟩
    · have := h
      obtain ⟨e, d⟩ := exists_isometry_det_neg (E := E)
      rw [p]; exact ⟨e, detSign_minus d⟩
  · have := not_nontrivial_iff_subsingleton.mp h
    refine ⟨.refl ℝ E, congr_arg detSign ?_⟩
    ext
    exact Subsingleton.elim _ _

variable {X Y : Type} [TopologicalSpace X] [SmoothRetract X] [TopologicalSpace Y] [SmoothRetract Y]

lemma isotopic_thickenings_up_to_isometry {x : X} {f : X → Y} {j l : X × E → Y} {P U : Set Y}
    (g : CoversLocally f x P) (u : U ∈ 𝓝 (f x))
    (a : ThickeningAt j f x) (b : ThickeningAt l f x) :
    ∃ t : E ≃ₗᵢ[ℝ] E, IsotopicOn (j ∘ Prod.map id t) l {(x, 0)} U P := by
  obtain ⟨t, d⟩ := orthogonal_parity (normalTransition l j x)
  let v := fun _ : X => linearIsometryToCLM t
  have e : (linearIsometryToCLM t).IsInvertible := invertible_of_bijective t.bijective
  have c := a.reframe (M := v) (.away _ _) e
  have r := c.normalTransition_comp a l
  rw [a.normalTransition_reframe] at r
  have q : detSign (normalTransition l (reframe j v) x) = 1 := by
    have w := congr_arg detSign r
    rw [detSign_comp e (b.invert c), d, ← mul_one (detSign (normalTransition l j x))] at w
    simpa using w
  refine ⟨t, ?_⟩
  rw [← singleton_prod_singleton]
  apply isotopic_thickenings_rel isCompact_singleton (f := f)
    (by rintro _ rfl; exact c) (by rintro _ rfl; exact b) (by simp)
    (by simpa using u) (by rintro _ rfl; exact g)
  exact (HomotopicOn.of_pos_det (b.invert c) q).congr (fun _ _ => rfl) (by simp; rfl)

variable {I : Type} {U : I → Set Y} {P : Set Y}

omit [SmoothRetract X]
lemma ambientIsotopic_apart {p : I → Y ≃ₜ Y}
    (w : Pairwise (Disjoint on U))
    (a : ∀ i, AmbientIsotopic (p i) (U i))
    (b : ∀ i, EqOn (p i) id P)
    (s : Finset I) :
    ∃ q : Y ≃ₜ Y, AmbientIsotopic q univ ∧ EqOn ⇑q id P ∧
      (∀ i ∈ s, EqOn q (p i) (U i)) ∧ ∀ i ∉ s, EqOn q id (U i) := by
  classical
  induction s using Finset.induction with
  | empty =>
    exact ⟨.refl _, AmbientIsotopic.refl _, fun _ _ => rfl, by simp, fun _ _ _ _ => rfl⟩
  | insert i s h ih =>
    obtain ⟨q, v, d, e, f⟩ := ih
    refine ⟨(p i).trans q, ((a i).weaken (subset_univ _)).trans v,
      fun x t => (by rw [Homeomorph.trans_apply,b i t,id_eq,d t]; rfl),?_,?_⟩
    · intro j k x m
      rcases Finset.mem_insert.mp k with rfl|g
      · exact f j h ((a j).mapsTo m)
      change q (p i x) = _
      have r := (w (show j ≠ i by rintro rfl; exact h g)).notMem_of_mem_left m
      rw [(a i).fixed_off _ r]; exact e j g m
    · intro j k x m
      simp only [Finset.mem_insert, not_or] at k
      rw [Homeomorph.trans_apply, (a i).fixed_off _ ((w k.1).notMem_of_mem_left m)]
      exact f j k.2 m

end

end OAI.Geometry.DifferentialTopology.Surgery

/-! Adjust collar germs independently while fixing the cores and allowing normal reflection. -/

namespace OAI.Geometry.DifferentialTopology.Surgery

open Set Function Filter _root_.Topology TopologicalSpace Metric Module
open scoped ContDiff
open Manifold.LocalDiffeomorphism

noncomputable section

variable {M X : Type}
 [TopologicalSpace M] [SmoothRetract M] [CompactSpace M]
 [TopologicalSpace X] [SmoothRetract X] [CompactSpace X]
variable {I : Type} [Finite I] {k h : I → ℕ}
  {f : AttachingMaps k h M} {g : AttachingMaps h k X} {c : M → X}

omit [CompactSpace M] [Finite I] in
lemma FramedAttachment.thickeningAt (a : FramedAttachment f) (i x) :
    ThickeningAt (f i) (coreMap f i) x :=
  ⟨a.regularAt _ _ (by simp), EventuallyEq.refl _ _⟩

omit [CompactSpace M] [Finite I] in
lemma FramedAttachment.core_injectiveImmersionOn (a : FramedAttachment f) (i) :
    InjectiveImmersionOn (coreMap f i) univ := by
  refine ⟨fun x _ => (a.thickeningAt i x).immersionAt,
    fun x _ y _ h => congr_arg Prod.fst (a.coords_eq (z := (x, 0)) (w := (y, 0))
      (by simp) (by simp) h)⟩

def attachingImage (f : AttachingMaps k h M) i := f i '' attachingRegion _ _

omit [CompactSpace M] [Finite I] in
lemma FramedAttachment.disjoint_images (a : FramedAttachment f) :
    Pairwise (Disjoint on attachingImage f) :=
  fun _ _ n => disjoint_left.mpr (by
    rintro _ ⟨_, v, rfl⟩ ⟨_, w, h⟩
    exact n (a.index_eq v w h.symm))

omit [CompactSpace M] [Finite I] in
lemma FramedAttachment.attachingImage_nhds (a : FramedAttachment f) i x :
    attachingImage f i ∈ 𝓝 (coreMap f i x) :=
  (a.regularAt i (x, 0) (by simp)).image_mem_nhds
    ((continuousAt_snd.norm).eventually (ge_mem_nhds (by simp)))

omit [CompactSpace M] [Finite I] in
lemma FramedAttachment.coversLocally (a : FramedAttachment f) (i x) :
    CoversLocally (coreMap f i) x (cores f) := by
  have y : CoversLocally (coreMap f i) x (range (coreMap f i)) := by
    simpa using (a.core_injectiveImmersionOn i).coversLocally isCompact_univ (mem_univ x)
  intro W u
  filter_upwards [a.attachingImage_nhds i x, y W u] with z b d e
  obtain ⟨j, t, rfl⟩ := mem_iUnion.mp e
  by_cases n : i = j
  · subst j; exact d ⟨t, rfl⟩
  exact False.elim (((a.disjoint_images n).notMem_of_mem_left b)
      (mem_of_mem_nhds (a.attachingImage_nhds j t)))

lemma FramedSurgery.adjust_near_core {p : AttachingMaps k h M}
    (a : FramedSurgery f g c)
    (t : ∀ i, Sphere (k i))
    (d : ∀ i, ThickeningAt (p i) (coreMap f i) (t i)) :
    ∃ e b c, ∃ n : FramedSurgery e b c,
      n.trace.withCylinder = a.trace.withCylinder ∧
      (∀ i, coreMap e i = coreMap f i) ∧
      (∀ i, e i =ᶠ[𝓝 (t i, 0)] p i) := by
  have : Fintype I := Fintype.ofFinite I
  choose z m q k0 w using fun i =>
    isotopic_thickenings_up_to_isometry (a.source.coversLocally i (t i)) (a.source.attachingImage_nhds i _) (a.source.thickeningAt i _) (d i)
  obtain ⟨v, g0, v₀, e, -⟩ := ambientIsotopic_apart a.source.disjoint_images q k0 Finset.univ
  let n (i : I) := LinearIsometryEquiv.refl ℝ (Euclidean (k i))
  have r := a.reindexFrames (k' := k) (h' := h) (e := .refl I) n z
  refine ⟨_, _, _, r.cast (e := v) (d := .refl X) g0.isDiffeomorphism
      (AmbientIsotopic.refl univ).isDiffeomorphism, ?_, ?_, ?_⟩
  · rw [r.cast_trace (e := v) (d := .refl X) g0.isDiffeomorphism
        (AmbientIsotopic.refl univ).isDiffeomorphism]
    exact (r.cylinderCommutes.w_ambientIsotopic g0.symm (AmbientIsotopic.refl univ)).trans
      (congr_arg CospanClass.withCylinder (a.trace_reindexFrames (k' := k) (h' := h) (e := .refl _) n z))
  · intro i
    funext x
    change v (f i (x, z i 0)) = _
    rw [map_zero]
    exact v₀ (coreMap_mem f i x)
  · intro i
    have s := (w i).filter_mono (nhds_le_nhdsSet (mem_singleton _))
    have u : ∀ᶠ x : AttachingModel (k i) (h i) in 𝓝 (t i, 0), ‖x.2‖ ≤ 1 :=
      (continuousAt_snd.norm).eventually (ge_mem_nhds (by simp))
    filter_upwards [s, u] with x ds l
    exact (e i (Finset.mem_univ _) (show f i _ ∈ attachingImage f i from
      ⟨(x.1,z i x.2),by simpa [attachingRegion] using l,rfl⟩)).trans ds

lemma FramedSurgery.adjust_marked_points (a : FramedSurgery f g c)
    (u v : ∀ i, Sphere (k i)) :
    ∃ t : ∀ i, Euclidean (k i) ≃ₗᵢ[ℝ] Euclidean (k i),
      (∀ i, sphereIsometry (t i) (u i) = v i) ∧
      let r := a.reindexFrames (k' := k) (h' := h) (e := .refl I)
        t (fun _ => .refl ℝ _)
      r.trace.withCylinder = a.trace.withCylinder := by
  choose t d using fun i => sphereIsometry_point (u i) (v i)
  exact ⟨t, d, congr_arg CospanClass.withCylinder (a.trace_reindexFrames _ _)⟩

end

end OAI.Geometry.DifferentialTopology.Surgery

namespace OAI.Geometry.DifferentialTopology.Surgery

open Set Function Filter _root_.Topology TopologicalSpace Metric Module
open scoped ContDiff
open Manifold.LocalDiffeomorphism

noncomputable section

variable {M : Type}
 [TopologicalSpace M] [SmoothRetract M] [CompactSpace M]
variable {p q : ℕ} {I : Type} [Finite I]
 {f : EquidimensionalMaps I (q+1) p M} {g : EquidimensionalMaps I (p+1) q M}

abbrev pole (n : ℕ) := (sphereSplit n).pole

abbrev SphereProduct (p q : ℕ) := Sphere (q+1) × Sphere (p+1)

abbrev lowerCoords {n m} (z : (Euclidean m × Euclidean n) × SphereProduct m n) :
    AttachingModel (n+1) m := (z.2.1, z.1.1)

abbrev upperCoords {n m} (z : (Euclidean m × Euclidean n) × SphereProduct m n) :
    AttachingModel (m+1) n := (z.2.2, z.1.2)

abbrev lowerChart {p q} := Prod.map id (sphereSplit p).invStereo (α₁ := Sphere (q+1))

def upperChart {p q} (z : AttachingModel (p+1) q) := ((sphereSplit q).invStereo z.2, z.1)

variable {c : I → SphereProduct p q → M}

omit [CompactSpace M] [Finite I] in
lemma local_standardCrossing
    (g₀ : ∀ i y, ContinuousAt (g i) (y, 0))
    (f₀ : ∀ i x, ContinuousAt (f i) (x, 0))
    (core : ∀ i j y x, coreMap f i y = coreMap g j x →
      i = j ∧ y = pole q ∧ x = pole p)
    (t : ∀ i, DifferentialTopology.RegularAt (c i) (pole q, pole p))
    (b : ∀ i, f i =ᶠ[𝓝 (pole q, 0)] c i ∘ lowerChart)
    (d : ∀ i, g i =ᶠ[𝓝 (pole p, 0)] c i ∘ upperChart)
    (i j : I) (z : SphereProduct p q) :
    ∀ᶠ u in 𝓝 ((0 : Euclidean p × Euclidean q), z),
      f i (lowerCoords u) = g j (upperCoords u) ↔ i = j ∧ lowerChart (lowerCoords u) =
        upperChart (upperCoords u) := by
  have a : ContinuousAt lowerCoords ((0 : Euclidean p × Euclidean q),z) := by fun_prop
  have a' : ContinuousAt upperCoords ((0 : Euclidean p × Euclidean q),z) := by fun_prop
  have e : ContinuousAt (lowerChart ∘ lowerCoords) ((0 : Euclidean p × Euclidean q), z) := by
    unfold lowerChart
    exact ContinuousAt.comp (continuousAt_fst.prodMk
      (((sphereSplit p).smoothAt_invStereo _).cont.comp continuousAt_snd)) a
  have e' : ContinuousAt (upperChart ∘ upperCoords) ((0 : Euclidean p × Euclidean q), z) :=
    ContinuousAt.comp ((((sphereSplit q).smoothAt_invStereo _).cont.comp continuousAt_snd).prodMk continuousAt_fst) a'
  rcases z with ⟨m, n⟩
  by_cases h : i = j ∧ m = pole q ∧ n = pole p
  · obtain ⟨rfl, rfl, rfl⟩ := h
    obtain ⟨_, w⟩ := (t i).smoothInverseAt
    unfold ContinuousAt at e e'
    rw [show (lowerChart ∘ lowerCoords) ((0 : Euclidean p × Euclidean q), pole q, pole p) =
        (pole q, pole p) by
      simp [lowerCoords, lowerChart]] at e
    rw [show (upperChart ∘ upperCoords) ((0 : Euclidean p × Euclidean q), pole q, pole p) =
        (pole q, pole p) by
      simp [upperChart]] at e'
    filter_upwards [a.eventually (b i), a'.eventually (d i), e.eventually w.left,
      e'.eventually w.left] with _ x y u v
    rw [x, y]
    exact ⟨fun h => ⟨rfl, u.symm.trans ((congr_arg _ h).trans v)⟩,
      fun h => congr_arg _ h.2⟩
  have n0 : coreMap f i m ≠ coreMap g j n := fun p => h (core i j m n p)
  have y := ((f₀ i m).comp (f := lowerCoords) a).prodMk ((g₀ j n).comp (f := upperCoords) a')
  have ne := y.eventually
    ((isClosed_diagonal (X := M)).isOpen_compl.mem_nhds n0)
  rcases eq_or_ne i j with rfl|r
  · have u : (m, pole p) ≠ (pole q, n) :=
      fun p => h ⟨rfl, (Prod.mk.inj p).1, (Prod.mk.inj p).2.symm⟩
    have z := (e.prodMk e').eventually
      ((isClosed_diagonal (X := SphereProduct p q)).isOpen_compl.mem_nhds (by
        change _ ≠ _
        simpa [lowerChart, upperChart, lowerCoords, upperCoords] using u))
    filter_upwards [ne, z] with _ v w using iff_of_false v (fun p => w p.2)
  filter_upwards [ne] with _ v using iff_of_false v (fun p => r p.1)

omit [CompactSpace M] in
lemma standardCrossing_of
    (g₀ : ∀ i y, ContinuousAt (g i) (y, 0))
    (f₀ : ∀ i x, ContinuousAt (f i) (x, 0))
    (core : ∀ i j y x, coreMap f i y = coreMap g j x →
      i = j ∧ y = pole q ∧ x = pole p)
    (t : ∀ i, DifferentialTopology.RegularAt (c i) (pole q, pole p))
    (b : ∀ i, f i =ᶠ[𝓝 (pole q, 0)] c i ∘ lowerChart)
    (d : ∀ i, g i =ᶠ[𝓝 (pole p, 0)] c i ∘ upperChart)

    : ∀ᶠ s in 𝓝 0, StandardCrossing f g s := by
  have v : ∀ᶠ u : Euclidean p × Euclidean q in 𝓝 0, ∀ i j, ∀ z ∈ @univ (SphereProduct p q),
      f i (lowerCoords (u, z)) = g j (upperCoords (u, z)) ↔ i = j ∧ lowerChart (lowerCoords (u, z)) = upperChart (upperCoords (u, z)) :=
    eventually_all.mpr fun i => eventually_all.mpr fun j =>
      (OAI.Topology.Compactness.eventually_forall_of_prod_nhds isCompact_univ) (fun _ _ => local_standardCrossing g₀ f₀ core t b d i j _)
  obtain ⟨r, hr, e⟩ := Metric.mem_nhds_iff.mp v
  filter_upwards [gt_mem_nhds hr] with s m
  intro i j x y z w a u
  have k := e (show (z, w) ∈ ball 0 r from mem_ball_zero_iff.mpr
    (lt_of_le_of_lt (max_le a u) m)) i j (y, x) (mem_univ _)
  refine k.trans (and_congr Iff.rfl ?_)
  simp [lowerChart, upperChart, lowerCoords]
  tauto

end

end OAI.Geometry.DifferentialTopology.Surgery

/-! Normalization of a geometrically cancelling pair. -/

namespace OAI.Geometry.DifferentialTopology.Surgery

open Set Function Filter _root_.Topology TopologicalSpace Metric Module
open scoped ContDiff
open Manifold.LocalDiffeomorphism

noncomputable section

variable {M X Y : Type}
 [TopologicalSpace M] [SmoothRetract M] [CompactSpace M]
 [TopologicalSpace X] [SmoothRetract X] [CompactSpace X]
 [TopologicalSpace Y] [SmoothRetract Y] [CompactSpace Y]
variable {p q : ℕ} {I : Type} [Finite I]
 {f : EquidimensionalMaps I (q+1) p M} {g : EquidimensionalMaps I (p+1) q M}
variable {fx : EquidimensionalMaps I p (q+1) X} {gy : EquidimensionalMaps I q (p+1) Y}
 {u : M → X} {v : M → Y}

structure SingleCrossings (f : EquidimensionalMaps I (q+1) p M)
    (g : EquidimensionalMaps I (p+1) q M)
    (k : M ≃ₜ M) (l : I → Sphere (q+1)) (r : I → Sphere (p+1)) : Prop where
  transverse : ∀ i, TransverseAt (coreMap f i) (coreMap g i) (l i) (r i)
  stationary : ∀ i, ⇑k =ᶠ[𝓝 (coreMap f i (l i))] id
  unique : ∀ i j y x, coreMap f i y = k (coreMap g j x) → i = j ∧ y = l i ∧ x = r j

variable {k : M ≃ₜ M}

def CancellingAttachments (p q : ℕ) (I : Type) [Finite I] (k : M ≃ₜ M)
    (a : CospanClass M X) (b : CospanClass M Y) :=
  ∃ (f : EquidimensionalMaps I (q+1) p M) (g : EquidimensionalMaps I (p+1) q M),
    (∀ᶠ s in 𝓝 0, StandardCrossing f (castAttachingMaps k g) s) ∧
    ∃ fx gy u v, ∃ r : FramedSurgery f fx u, ∃ t : FramedSurgery g gy v,
      r.trace.withCylinder = a ∧ t.trace.withCylinder = b

lemma pole_closedUnitDisk
    (h : SingleCrossings f g k (fun _ => pole q) (fun _ => pole p))
    (a : FramedSurgery f fx u) (b : FramedSurgery g gy v) :
    CancellingAttachments p q I k a.trace.withCylinder b.trace.withCylinder := by
  have n := localDim_unitSphere (pole p); rw [euclidean_rank] at n
  choose t c d m using fun i => (h.transverse i).exists_common_chart (by
    rw [← (a.source.thickeningAt i (pole q)).dim_eq, euclidean_rank, show constantIndex I p i = p from rfl]; omega)
  have l i : ThickeningAt (t i ∘ lowerChart) (coreMap f i) (pole q) := by
    have j : DifferentialTopology.RegularAt lowerChart (pole q, (0 : Euclidean p)) :=
      (SmoothInverseAt.id _).regularAt.prodMap ((sphereSplit p).smoothInverseAt_invStereo _).regularAt
    refine ⟨j.compWith (by simpa [lowerChart] using c i), ?_⟩
    exact Eventually.of_forall fun x => by simp [lowerChart]; exact d i x
  have r i : ThickeningAt (t i ∘ upperChart) (coreMap g i) (pole p) := by
    have j : DifferentialTopology.RegularAt upperChart (pole p, (0 : Euclidean q)) :=
      (((SmoothInverseAt.id _).regularAt.prodMap ((sphereSplit q).smoothInverseAt_invStereo _).regularAt).compWith (smoothInverseAt_swap _).regularAt)
    refine ⟨j.compWith (by simpa [upperChart] using c i), ?_⟩
    exact Eventually.of_forall fun x => by simp [upperChart]; exact m i x
  obtain ⟨f', _, _, j, aj, ej, rj⟩ := a.adjust_near_core (fun _ => pole q) l
  obtain ⟨g', _, _, w, aw, ew, rw'⟩ := b.adjust_near_core (fun _ => pole p) r
  refine ⟨f', g', standardCrossing_of (c := t) ?_ ?_ ?_ c rj ?_, _, _, _, _, j, w, aj, aw⟩
  · exact fun i z => k.continuous.continuousAt.comp ((w.source.thickeningAt i z).smoothAt.cont)
  · exact fun i z => (j.source.thickeningAt i z).smoothAt.cont
  · intro i j y x u
    change _ = k (coreMap g' j x) at u
    rw [ej, ew] at u
    exact h.unique i j y x u
  · intro i
    refine EventuallyEq.trans ?_ (rw' i)
    have u := h.stationary i
    rw [(h.transverse i).eq, ← ew] at u
    exact (w.source.thickeningAt i (pole p)).smoothAt.cont.eventually u

lemma inj_sphereIsometry
    {E F : Type}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (e : E ≃ₗᵢ[ℝ] F) :
    Injective (sphereIsometry e) := fun _ _ h => Subtype.ext (e.injective (congr_arg Subtype.val h))

variable {l : I → Sphere (q+1)} {r : I → Sphere (p+1)}

lemma SingleCrossings.closedUnitDisk
    (h : SingleCrossings f g k l r) (a : FramedSurgery f fx u) (b : FramedSurgery g gy v) :
    CancellingAttachments p q I k a.trace.withCylinder b.trace.withCylinder := by
  obtain ⟨t, d, c⟩ := a.adjust_marked_points (fun _ => pole q) l
  obtain ⟨w, m, n⟩ := b.adjust_marked_points (fun _ => pole p) r
  dsimp only at c n
  rw [← c, ← n]
  apply pole_closedUnitDisk
  refine ⟨fun i => ?_, fun i => ?_, fun i j y x e => ?_⟩
  · have s := (smoothInverseAt_sphereIsometry (t i) (pole q))
    have u := (smoothInverseAt_sphereIsometry (w i) (pole p))
    have z := h.transverse i
    rw [← d, ← m] at z
    exact ((z.precomp_left s.smoothAt s.regularAt.surjectiveDeriv).swap.precomp_left u.smoothAt
        u.regularAt.surjectiveDeriv).swap
  · have z := h.stationary i
    rw [← d] at z
    exact z
  · obtain ⟨eq, v, s⟩ := h.unique i j (sphereIsometry (t i) y) (sphereIsometry (w j) x) e
    rw [← d] at v;rw [← m] at s
    exact ⟨eq, inj_sphereIsometry _ v, inj_sphereIsometry _ s⟩

omit [SmoothRetract Y] [CompactSpace Y] in
lemma withCylinder_glue {r : CospanClass X M} {s : CospanClass M Y}
    (a : CylinderCommutes r) (k : M ≃ₜ M) :
    (r •• graphClass k •• s).withCylinder = r.withCylinder •• graphClass k •• s.withCylinder := by
  rw [a.withCylinder_comp, show (graphClass k••s).withCylinder = cyl _••graphClass k••s from rfl, ← cospanClass_assoc (cyl _), cyl_graphClass, cospanClass_assoc (graphClass k)]; rfl

lemma SingleCrossings.cancels_top [Nonempty M]
    (h : SingleCrossings f g k l r)
    (a : FramedSurgery f fx u) (b : FramedSurgery g gy v) :
    ∃ e : X ≃ₜ Y, a.trace.withCylinder.reverse •• graphClass k.symm •• b.trace.withCylinder =
      (graphClass e).withCylinder := by
  obtain ⟨f, g, F, _, _, _, _, c, d, ch, dh⟩ := h.closedUnitDisk a b
  obtain ⟨s, t, W⟩ := exists_pos_of_eventually F
  have w : StandardCaps (resized s f) (castAttachingMaps k (resized s g)) s :=
    StandardCrossing.standardCaps_resize W ⟨t.1, le_rfl⟩
  obtain ⟨e, _, r⟩ := (w.composite_eq_graph t.1 (c.resize t) (d.resize t)).1
  rw [withCylinder_glue (c.resize t).cylinderCommutes.rev,
      ← (c.resize t).cylinderCommutes.withCylinder_reverse,
    c.trace_resized t, d.trace_resized t, ch, dh] at r
  exact ⟨_, r⟩

end

end OAI.Geometry.DifferentialTopology.Surgery

namespace OAI.Geometry.DifferentialTopology.Surgery

open Set Function Filter _root_.Topology TopologicalSpace Metric Module
open scoped ContDiff
open Manifold.LocalDiffeomorphism

noncomputable section

variable {I : Type} [Unique I]
variable {n m : ℕ} {M : Type}
 [TopologicalSpace M] [SmoothRetract M]

lemma FramedAttachment.uniform
    (f : AttachingModel n m → M) (c : InjectiveRegularOn f univ) :
    FramedAttachment ((fun _ => f) : EquidimensionalMaps I n m M) := by
  refine ⟨fun _ z _ => c.regularAt _ trivial, ?_⟩
  rintro ⟨i, u⟩ ⟨j, v⟩ d
  obtain rfl := Subsingleton.elim i j
  exact congr_arg (Sigma.mk i) ((continuousInjection_toAttachingModel _ _).inj
    (c.inj trivial trivial d))

variable {p q m : ℕ}
  (P : OrthogonalSplit (Euclidean m) (Euclidean (q+1)) (Euclidean p))

/-- Parametrize a sphere by the punctured product of two spheres. -/
def oppositeTube (z : SphereProduct p q) :=
  P.tubularMap (z.1, (sphereSplit p).negateRight.stereo z.2)

lemma entry_injectiveRegularOn : InjectiveRegularOn (lowerChart (p := p) (q := q)) univ :=
  ⟨fun x _ => (SmoothInverseAt.id x.1).regularAt.prodMap
      ((sphereSplit p).smoothInverseAt_invStereo _).regularAt,
    (Function.injective_id.prodMap (sphereSplit p).invStereo_inj).injOn⟩

abbrev lowerAttachmentMap (I : Type) (p q : ℕ) :
    EquidimensionalMaps I (q+1) p (SphereProduct p q) :=
  fun _ => lowerChart

omit [Unique I] in
lemma lowerAttachmentMap_coreMap (i : I) y :
    coreMap (lowerAttachmentMap I p q) i y = (y, pole p) := by
  simp [coreMap, lowerAttachmentMap, lowerChart]

lemma lowerAttachmentMap_coreExterior : coreExterior (lowerAttachmentMap I p q) = {z | z.2 ≠ pole p} := by
  ext z
  constructor
  · exact fun w e => w (mem_iUnion.mpr
      ⟨default, z.1, (lowerAttachmentMap_coreMap default _).trans (Prod.ext rfl e.symm)⟩)
  intro n h
  obtain ⟨i, y, j⟩ := mem_iUnion.mp h
  rw [lowerAttachmentMap_coreMap] at j
  exact n (congr_arg Prod.snd j.symm)

def oppositeChart : AttachingModel (q+1) p → SphereProduct p q :=
  Prod.map id (sphereSplit p).negateRight.invStereo

lemma range_oppositeChart :
    range (oppositeChart (p := p) (q := q)) = coreExterior (lowerAttachmentMap I p q) := by
  rw [oppositeChart, range_prodMap, (sphereSplit p).negateRight.range_invStereo,
      lowerAttachmentMap_coreExterior, (sphereSplit p).negateRight_negateRight]
  ext z; exact (and_iff_right (show z.1 ∈ range id by simp))

lemma oppositeTube_south (z : AttachingModel (q+1) p) :
    oppositeTube P (oppositeChart z) = P.tubularMap z := by
  simp [oppositeTube, oppositeChart, Prod.map]

abbrev lowerBeltMap (P : OrthogonalSplit (Euclidean m) (Euclidean (q+1)) (Euclidean p)) (I : Type) :
    EquidimensionalMaps I p (q+1) (Sphere m) := fun _ => P.swap.tubularMap

lemma lowerBeltMap_coreExterior : coreExterior (lowerBeltMap P I) = range P.tubularMap := by
  rw [P.range_tubularMap]
  ext z
  apply not_congr
  constructor
  · intro d
    obtain ⟨i, y, rfl⟩ := mem_iUnion.mp d
    change (P.swap.lin (P.swap.tubularMap (y, 0)).val).2 = 0
    simp [P.swap.lin_tubularMap]
  intro n
  have h := P.unit z
  have v : (P.swap.lin z.val).1 ≠ 0 := by
    change (P.lin z.val).2 ≠ 0
    intro e; simp [n, e] at h
  let : Nonempty (Sphere p) := ⟨unitDir v⟩
  have eq := P.swap.tubularMap_tubularCoords v
  let w := P.swap.tubularCoords z
  refine mem_iUnion.mpr ⟨default, w.1, Eq.trans ?_ eq⟩
  change P.swap.tubularMap (w.1, 0) = _
  apply congr_arg P.swap.tubularMap
  refine Prod.ext rfl ?_
  change (0 : Euclidean (q+1)) = ‖(P.swap.lin z.val).1‖⁻¹ • (P.lin z.val).1
  rw [n, smul_zero]

lemma oppositeChart_regularAt (z : AttachingModel (q+1) p) :
    DifferentialTopology.RegularAt oppositeChart z :=
  (SmoothInverseAt.id z.1).regularAt.prodMap ((sphereSplit p).negateRight.smoothInverseAt_invStereo
      _).regularAt

lemma lowerGraph_model :
    FramedSurgery (lowerAttachmentMap I p q) (lowerBeltMap P I) (oppositeTube P) := by
  let l : range oppositeChart = coreExterior (lowerAttachmentMap I p q) := range_oppositeChart
  refine ⟨FramedAttachment.uniform _ entry_injectiveRegularOn,
      FramedAttachment.uniform _ P.swap.injectiveRegularOn_tubularMap, ?_, ?_, ?_⟩
  · refine ⟨fun z d => ?_, ?_⟩
    · rw [← l] at d
      obtain ⟨z, rfl⟩ := d
      refine RegularAt.of_comp ?_ (oppositeChart_regularAt z)
      rw [show oppositeTube P ∘ oppositeChart = P.tubularMap from funext (oppositeTube_south P)]
      exact P.injectiveRegularOn_tubularMap.regularAt _ trivial
    · rw [← l];rintro _ ⟨u, rfl⟩ _ ⟨v, rfl⟩ e
      rw [oppositeTube_south, oppositeTube_south] at e
      rw [P.tubularMap_inj e]
  · rw [lowerBeltMap_coreExterior, ← l, ← range_comp,
      show oppositeTube P ∘ oppositeChart = P.tubularMap from funext (oppositeTube_south P)]
  intro i x y r d
  have n := d.1
  change oppositeTube P (x, (sphereSplit p).invStereo (r • y.val)) = P.swap.tubularMap
    (y, r • x.val)
  rw [oppositeTube, (sphereSplit p).negateRight_stereo_invStereo]
  rw [inversion_smul, show inversion y.val =
      y.val by simp [inversion, y.unit], P.tubularMap_swap (inv_pos.mpr n), inv_inv]

abbrev upperAttachmentMap (I : Type) (p q : ℕ) :
    EquidimensionalMaps I (p+1) q (SphereProduct p q) :=
  fun _ => upperChart

variable (Q : OrthogonalSplit (Euclidean m) (Euclidean (p+1)) (Euclidean q))

lemma upperGraph_model :
    FramedSurgery (upperAttachmentMap I p q) (lowerBeltMap Q I) (oppositeTube Q ∘ Prod.swap) := by
  have e : IsDiffeomorphism ⇑(Homeomorph.prodComm (Sphere (p+1)) (Sphere (q+1))) :=
    ⟨fun _ => (smoothInverseAt_swap _).regularAt, (Homeomorph.prodComm _ _).bijective⟩
  exact (lowerGraph_model Q).cast e (AmbientIsotopic.refl univ).isDiffeomorphism

lemma model_standardCrossing {s} :
    StandardCrossing (lowerAttachmentMap I p q) (upperAttachmentMap I p q) s := by
  intro _ _ x y z w _ _
  exact ⟨fun e => ⟨Subsingleton.elim _ _, (Prod.mk.inj e).2.symm, (Prod.mk.inj e).1⟩,
    fun h => Prod.ext h.2.2 h.2.1.symm⟩

end

end OAI.Geometry.DifferentialTopology.Surgery
