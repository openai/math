import OAI.Geometry.DifferentialTopology.Surgery.IntersectionDegree

/-!
Express sphere classes from the middle handles in an integral basis and use row operations to obtain
an identity matrix up to reindexing.
-/

namespace OAI.Geometry.DifferentialTopology.Surgery

open Set Function Filter _root_.Topology TopologicalSpace Metric Module
open scoped ContDiff
open Manifold.LocalDiffeomorphism

noncomputable section

variable {X D : Type}
 [TopologicalSpace X]
 [TopologicalSpace D]

variable {I : Type}

abbrev IndexedCopies (I D : Type) := Σ _ : I, D

open Classical

def restrictedFamily (f : I → D → X) (a : D) (s : Finset I) (x : IndexedCopies I D) :=
 if x.1 ∈ s then f x.1 x.2 else f x.1 a

def selectCopy (a : D) (i : I) (x : IndexedCopies I D) :=
 if x.1 = i then x.2 else a

lemma isOpen_index (s : Set I) :
 IsOpen {x : IndexedCopies I D | x.1 ∈ s} :=
 isOpen_sigma_iff.mpr fun _ =>
  isOpen_iff_mem_nhds.mpr fun _ m => Eventually.of_forall fun _ => m

variable {f : I → D → X}

lemma restrictedFamily_cont (c : ∀ i, Continuous (f i)) (a : D) (s) :
    Continuous (restrictedFamily f a s) := by
 rw [continuous_sigma_iff]
 intro i
 by_cases w : i ∈ s
 · simpa only [restrictedFamily, w, ite_true] using c i
 simp [restrictedFamily, w, continuous_const]

lemma selectCopy_cont (a : D) (i : I) : Continuous (selectCopy a i) := by
 rw [continuous_sigma_iff]
 intro k
 by_cases w : k = i <;> simp [selectCopy, w, continuous_id', continuous_const]

lemma restrictedFamily_empty [Nonempty X] (a : D) (d : ExtendsSpheres X 1) :
    mapH₂ (restrictedFamily f a ∅) = 0 := by
 obtain ⟨x⟩ := ‹Nonempty X›
 let p i := (d.joined (f i a) x).somePath
 let g (y : Time × IndexedCopies I D) := p y.2.1 y.1
 have c : Continuous g := by
    rw [continuous_iff_continuousAt]
    intro z
    exact ((p z.2.1).continuous.comp continuous_fst).continuousAt.congr
       ((continuous_snd.continuousAt (x := z)).eventually
          ((isOpen_index ({z.2.1} : Set I)).mem_nhds (mem_singleton z.2.1))
          |>.mono fun y m => by
            dsimp [g]; rw [ show y.2.1 = z.2.1 from m])
 have w := homotopicOn_of_homotopy (f := restrictedFamily f a ∅) c
    (fun y => by simp [g, restrictedFamily])
    (g := fun _ => x)
    (fun y => by exact (p y.1).target)
 rw [mapH₂_homotopicOn w, mapH₂_const]

lemma inducedMap_eq_sum [Nonempty X] (a : D) (d : ExtendsSpheres X 1) (c : ∀ i, Continuous (f i))
    (s : Finset I)
    (y : ReducedH₂ (IndexedCopies I D)) :
 mapH₂ (restrictedFamily f a s) y = ∑ i ∈ s, mapH₂ (f i) (mapH₂ (selectCopy a i) y) := by
 induction s using Finset.induction with
 | empty => simp [restrictedFamily_empty a d]
 | @insert i s n e =>
    rw [Finset.sum_insert n, ←e, ←sub_eq_iff_eq_add, mapH₂_comp (selectCopy_cont a i) (c _)]
    convert! mapH₂_diff ?_ (restrictedFamily_cont c a (insert i s)) (restrictedFamily_cont c a s)
       ((c i).comp (selectCopy_cont a i))
       (continuous_const (y := f i a))
       (A:={z : IndexedCopies I D | z.1 ∈ ({i}:Set I)ᶜ})
       (B:={z : IndexedCopies I D | z.1 ∈ ({i}:Set I)}) ?_ ?_ ?_ ?_ y using 1
    · simp [mapH₂_const]
    · rw [(isOpen_index _).interior_eq, (isOpen_index _).interior_eq]; exact fun _ _ => or_comm.mp (Classical.em _)
    · exact fun z m => by simp [restrictedFamily,show z.1 ≠ i from m]
    · exact fun z m => by simp [selectCopy,show z.1 ≠ i from m]
    · rintro z e; simp [restrictedFamily, selectCopy, show z.1 = i from e]
    · exact fun z m => by simp [restrictedFamily,n,show z.1=i from m]

lemma mapH₂_eq_sum [Nonempty X] [Fintype I] (d : ExtendsSpheres X 1)
     {p : IndexedCopies I D → X} (c : Continuous p) (a : D)
     (y : ReducedH₂ (IndexedCopies I D)) :
 mapH₂ p y = ∑ i, mapH₂ (fun z => p ⟨i, z⟩) (mapH₂ (selectCopy a i) y) := by
 convert! inducedMap_eq_sum a d (continuous_sigma_iff.mp c) Finset.univ y using 3
 exact funext fun z => by simp [restrictedFamily]

end

end OAI.Geometry.DifferentialTopology.Surgery

namespace OAI.Geometry.DifferentialTopology.Surgery

open Set Function Filter _root_.Topology TopologicalSpace Metric Module
open scoped ContDiff
open Manifold.LocalDiffeomorphism

noncomputable section

variable {X Y M : Type}
 [TopologicalSpace X] [SmoothRetract X] [CompactSpace X]
 [TopologicalSpace Y] [SmoothRetract Y] [CompactSpace Y]
 [TopologicalSpace M] [SmoothRetract M] [CompactSpace M]

omit [SmoothRetract Y] [CompactSpace Y] in
lemma ExtendsSpheresInTrace.of_withCylinder {p : CospanClass X Y} {n}
    (a : ExtendsSpheresInTrace n p.withCylinder) :
    ExtendsSpheresInTrace n p := by
 obtain ⟨_, i, j, c, d, rfl⟩ := exists_representative p
 obtain ⟨_, _, _, m⟩ := exists_compact_pushout (cylinderInclusion_continuousInjection X 1) c
 unfold CospanClass.withCylinder cyl at a
 rw [comp_classOf m] at a
 obtain ⟨f, u, -, e⟩ := m.paste (c.continuous.comp continuous_fst) continuous_id (fun _ => rfl)
 exact ExtendsSpheresInTrace.mk _ _ (a.extends_apex.retract m.right_inj.continuous u e)

variable {I J : Type}

abbrev twoSphereFace := AttachingFace (Euclidean 3) (Euclidean 2)

variable [Fintype I] {l : EquidimensionalMaps I 3 2 M}

omit [CompactSpace M] [Fintype I] in
lemma attachingMap_class_eq_sum (a : FramedAttachment l)
    (i : I) (z : ReducedH₂ twoSphereFace) :
 mapH₂ (fun x => attachingMap l ⟨i, x⟩) z =
    sphereH₂Equiv (mapH₂ Prod.fst z) • sphereClass (coreMap l i) := by
 let p (t : Time × twoSphereFace) : IndexedCopies I twoSphereFace :=
   ⟨i, t.2.1, ⟨(1-t.1.val) • t.2.2.val, by
     rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_nonneg
         (by simpa using t.1.prop.2)]
     exact le_trans (mul_le_of_le_one_left (norm_nonneg _) (by simpa using t.1.prop.1)) (Disk.le _)⟩⟩
 have j := homotopicOn_of_homotopy (f := fun x => attachingMap l ⟨i, x⟩)
   (g := coreMap l i ∘ Prod.fst)
   (a.continuousInjection.continuous.comp (show Continuous p by unfold p; exact continuous_sigmaMk.comp (by fun_prop)))
   (fun x => congr_arg _ (show p (0, x) = ⟨i, x⟩ by simp [p]))
   (by intro x; change l i (_, _) = l i (_, _); simp [p])
 rw [mapH₂_homotopicOn j, ←mapH₂_comp continuous_fst (continuous_iff_continuousAt.mpr
      fun x => (a.core_smoothAt i x).cont), sphereClass_all]

omit [CompactSpace M] in
lemma FramedAttachment.class_eq_sum [Nonempty M] (a : FramedAttachment l) (d : ExtendsSpheres M 1)
   (x) :
   ∃ q : I → ℤ, mapH₂ (attachingMap l) x = ∑ i, q i • sphereClass (coreMap l i) := by
 obtain ⟨z⟩ := sphere_ne (n := 3) (by decide)
 have c := mapH₂_eq_sum (D := twoSphereFace) d a.continuousInjection.continuous (z, 0) x
 simp_rw [Surgery.attachingMap_class_eq_sum a] at c
 exact ⟨_, c⟩

lemma before_slit {U : CompactHausdorff} {W : CompactHausdorff}
    {c : AttachingFaces (constantIndex I 3) (constantIndex I 2) → U}
    {m : U → W} {t}
    (p : PushoutDiagram c (attachingInclusion (constantIndex I 3) (constantIndex I 2)) m t)
    {x} (e : mapH₂ m x = 0) :
 ∃ y, mapH₂ c y = x := by
 let D := Handle (Euclidean 3) (Euclidean 2)
 have := sphere_ne (n := 3) (by decide)
 let r (z : IndexedCopies I D) : IndexedCopies I twoSphereFace :=
   ⟨z.fst, direction z.snd.1.val, z.snd.2⟩
 refine p.kernel (r := r) (fun ⟨i, x, y⟩ => by
    change (⟨i, direction x.val, y⟩ : IndexedCopies I twoSphereFace) = _
    rw [direction_at x]) ?_ e
 rintro ⟨i, x, y⟩
 change ∀ᶠz in 𝓝 (Sigma.mk i (face (x, y))), ContinuousAt r z
 rw [←IsOpenEmbedding.sigmaMk.map_nhds_eq, eventually_map]
 have b : Continuous (fun z : D => z.1.val) := continuous_subtype_val.comp continuous_fst
 filter_upwards [b.continuousAt.eventually (eventually_ne_nhds x.coe_ne_zero)] with z h
 rw [ContinuousAt, ← (IsOpenEmbedding.sigmaMk (σ := fun _ : I => D)).map_nhds_eq z,
     tendsto_map'_iff]
 exact continuous_sigmaMk.continuousAt.comp
    ((((SmoothAt.direction_smoothAt h).cont.comp (f := fun z : D => z.1.val) b.continuousAt).prodMk continuous_snd.continuousAt))

omit [CompactSpace Y] in
theorem sphereClass_middle [Fintype J] [Nonempty M]
   {p : EquidimensionalMaps J 3 2 M}
   {f : EquidimensionalMaps I 2 3 X} {g : EquidimensionalMaps J 2 3 Y}
   {u : M → X} {v : M → Y}
   (d : ExtendsSpheres M 1)
   (a : FramedSurgery l f u) (b : FramedSurgery p g v)
   (w : ExtendsSpheresInTrace 3 (a.trace.withCylinder.reverse •• b.trace.withCylinder))
   {q : Sphere₂ → M} (c : Continuous q) :
   ∃ (t : I → ℤ) (s : J → ℤ),
    sphereClass q = (∑ i, t i • sphereClass (coreMap l i)) +
       ∑ j, s j • sphereClass (coreMap p j) := by
 obtain ⟨A, m, _, _, i, i', _, e⟩ := a.gluing_trace
 obtain ⟨B, n, _, _, j, j', _, r⟩ := b.gluing_trace
 obtain ⟨D, k, z, h⟩ := exists_compact_pushout i.left_inj j.left_inj
 rw [a.cylinderCommutes.withCylinder_reverse, ← a.cylinderCommutes.rev.withCylinder_comp] at w
 have y := w.of_withCylinder
 rw [← e, ← r, reverse_class, comp_classOf h] at y
 let t := (z ∘ n) ∘ q
 have w₀ :=
   sphereClass_fills (y.extends_apex t (h.right_inj.continuous.comp (j.left_inj.continuous.comp c)))
 obtain ⟨x, x'⟩ := before_slit (U := B) (W := D) (i.paste_vertical h.swap)
    ((sphereClass_join (j.left_inj.continuous.comp c) h.right_inj.continuous).trans w₀)
 rw [←mapH₂_comp i.overlap_left_inj.continuous j.left_inj.continuous,
     ←sphereClass_join c j.left_inj.continuous] at x'
 obtain ⟨y, z'⟩ :=
   before_slit (U := toCompactHausdorff M) (W := B) j (x := sphereClass q -
       mapH₂ (attachingMap l) x)
      (by erw [map_sub, x', sub_self])
 obtain ⟨v, v'⟩ := a.source.class_eq_sum d x
 obtain ⟨w, w'⟩ := b.source.class_eq_sum d y
 refine ⟨v, w, ?_⟩
 erw [← v', ←w', z', add_sub_cancel]

end

end OAI.Geometry.DifferentialTopology.Surgery

namespace OAI.Geometry.DifferentialTopology.Surgery

open Set Function Filter _root_.Topology TopologicalSpace Metric Module
open scoped ContDiff
open Manifold.LocalDiffeomorphism

noncomputable section

variable {I J : Type} [Fintype J]

abbrev IntMatrix (I J : Type) := J → I → ℤ

variable [DecidableEq I] {A : IntMatrix I J}

def unitRow (i : I) (u : I) : ℤ := if u = i then 1 else 0

def rowCombination (A : IntMatrix I J) (t : J → ℤ) : I → ℤ :=
   fun i => ∑ j, t j * A j i

def SpansLattice (A : IntMatrix I J) := ∀i, ∃ t, rowCombination A t = unitRow i

variable [Fintype I]
variable {M X Y : Type}
 [TopologicalSpace M] [SmoothRetract M] [CompactSpace M]
 [TopologicalSpace X] [SmoothRetract X] [CompactSpace X]
 [TopologicalSpace Y] [SmoothRetract Y] [CompactSpace Y]

variable {l : SphereFrames I M} {p : SphereFrames J M} {D : I → M → Sphere₂}

def intersectionMatrix (D : I → M → Sphere₂) (p : SphereFrames J M) : IntMatrix I J :=
   fun j i => intersectionFunctional (D i) (sphereClass (coreMap p j))

omit [CompactSpace Y] in
lemma ThomMap.spansLattice
 [Nonempty M]
 {f : EquidimensionalMaps I 2 3 X} {g : EquidimensionalMaps J 2 3 Y}
 {u : M → X} {v : M → Y}
 (d : ExtendsSpheres M 1)
 (a : FramedSurgery l f u)
 (b : FramedSurgery p g v)
 (w : ExtendsSpheresInTrace 3 (a.trace.withCylinder.reverse •• b.trace.withCylinder))
 (e : ExtendsSpheres ↥(coreExterior l) 2)
 (m : ∀i, ThomMap l i (D i)) :
 SpansLattice (intersectionMatrix D p) := by
 intro i
 obtain ⟨q, h, j⟩ := a.source.intersection_eq_delta e i
 obtain ⟨t, s, y⟩ := sphereClass_middle d a b w h
 refine ⟨s, funext fun r => (Eq.trans ?_ (j r _ (m r)))⟩
 rw [y, map_add, map_sum, map_sum]
 simp [map_smul, (m r).intersection_eq_zero a.source, intersectionMatrix, rowCombination]

structure RowOperations (P : IntMatrix I J → Prop) [DecidableEq J] : Prop where
 nonempty : ∃A, P A
 spans : ∀ {A}, P A → SpansLattice A
 negate_row : ∀ {A}, P A → ∀ j, P (update A j (-A j))
 add_row : ∀ {A}, P A → ∀ j k, j ≠ k → P (update A j (A j + A k))

def RealizesRows (A : IntMatrix I J) (s : Finset I) := ∀ i ∈ s, unitRow i ∈ range A

variable [DecidableEq J] {P : IntMatrix I J → Prop}

omit [Fintype I] in
lemma RowOperations.add_multiple
 (o : RowOperations P) (p : P A)
 {u : ℤ} (q : u = 1 ∨ u = -1)
 {j k} (v : j ≠ k) :
 P (update A j (A j + fun r => u * A k r)) := by
 rcases q with rfl | rfl
 · simp only [one_mul];exact o.add_row p _ _ v
 have a := o.negate_row (o.add_row (o.negate_row p j) _ _ v) j
 rw [show (fun r => -1 * A k r) = -A k by ext;simp]; simpa [Ne.symm v, add_comm] using a

omit [Fintype J] [Fintype I] in
lemma RealizesRows.adjust
 {s : Finset I} {i : I} (h : i ∉ s)
 (e : RealizesRows A s)
 {j} (b : A j i ≠ 0) (c : I → ℤ) :
   RealizesRows (update A j c) s := by
 intro t a
 obtain ⟨k, v⟩ := e t a
 have w : k ≠ j := by
   intro m
   subst k
   have y : i ≠ t := fun z => h (z.symm ▸ a)
   exact b ((congr_fun v i).trans (ite_eq_right y))
 exact ⟨k, by simp [w, v]⟩

omit [DecidableEq I] [Fintype I] in
lemma rowCombination_step (A : IntMatrix I J)
 {j k} (q : j ≠ k) (u : ℤ) (t : J → ℤ) :
   rowCombination (update A j (A j + fun r => u*A k r)) (update t k (t k-u*t j)) =
     rowCombination A t := by
 unfold rowCombination;ext i
 have e (f : J → ℤ) := Finset.add_sum_erase Finset.univ f (Finset.mem_univ j)
 have v (f : J → ℤ) := Finset.add_sum_erase (Finset.univ.erase j) f
    (Finset.mem_erase.mpr ⟨q.symm, Finset.mem_univ k⟩)
 rw [← e, ←e (fun j => t j * A j i), ←v, ←v (fun j => t j * A j i)]
 rw [←add_assoc, ←add_assoc]
 congr 1
 · simp only [update_of_ne q, update_of_ne q.symm, update_self, Pi.add_apply]
   ring
 apply Finset.sum_congr rfl
 intro x h
 simp [update_of_ne (Finset.mem_erase.mp h).1,
    update_of_ne (Finset.mem_erase.mp (Finset.mem_erase.mp h).2).1]

omit [Fintype I] in
lemma natAbs_sub_signed_lt {a b : ℤ} (p : a ≠ 0) (q : a.natAbs ≤ b.natAbs) :
    ∃ u : ℤ, (u = 1 ∨ u = -1) ∧ (b-u*a).natAbs < b.natAbs := by
 by_cases v : (0 < a ↔ 0 < b)
 · exact ⟨1, .inl rfl, by omega⟩
 exact ⟨-1, .inr rfl, by omega⟩

def coefficientNorm (t : J → ℤ) := ∑ j, (t j).natAbs

omit [Fintype I] in
lemma RowOperations.decrease_norm
 {s : Finset I} {i}
 (o : RowOperations P)
 (p : P A) (g : RealizesRows A s) (h : i ∉ s)
 (t : J → ℤ)
 {j k} (q : j ≠ k) (a : t j ≠ 0)
 (b : (t j).natAbs ≤ (t k).natAbs) (c : A j i ≠ 0) :
 ∃ B, P B ∧ RealizesRows B s ∧ ∃ u, coefficientNorm u < coefficientNorm t ∧ rowCombination B u =
   rowCombination A t := by
 obtain ⟨u, e, v⟩ := natAbs_sub_signed_lt a b
 refine ⟨_, o.add_multiple p e q, RealizesRows.adjust h g c _, _, ?_, rowCombination_step _ q u _⟩
 refine Finset.sum_lt_sum ?_ ⟨k, Finset.mem_univ _, by simpa using v⟩
 intro z _
 by_cases w : z = k
 · simpa [w] using v.le
 simp [w]

omit [Fintype I] in
lemma RowOperations.realize_next {A : IntMatrix I J}
 {s : Finset I} {i}
 (o : RowOperations P)
 (p : P A) (g : RealizesRows A s) (h : i ∉ s)
 {t : J → ℤ} (y : rowCombination A t = unitRow i) :
 ∃ B, P B ∧ RealizesRows B (insert i s) := by
 suffices k :
  (∀ k j, A j i ≠ 0 → t j ≠ 0 → j ≠ k → (t k).natAbs < (t j).natAbs) →
    ∃ B, P B ∧ RealizesRows B (insert i s) by
   by_cases w : ∀ k j, A j i ≠ 0 → t j ≠ 0 → j ≠ k → (t k).natAbs < (t j).natAbs
   · exact k w
   push Not at w
   obtain ⟨_, _, c, a, q, b⟩ := w
   obtain ⟨B, d, v, u, e, l⟩ := o.decrease_norm p g h _ q a b c
   exact o.realize_next d v h (l.trans y)

 intro k
 have m (r) := congr_fun y r
 have f := m i
 simp only [rowCombination, unitRow, ite_true] at f
 obtain ⟨j, _, a⟩ := Finset.exists_ne_zero_of_sum_ne_zero (f.trans_ne one_ne_zero)
 simp only [mul_ne_zero_iff] at a
 have d (r) (w : r ≠ j) : t r*A r i = 0 := by
    by_contra h
    simp only [mul_ne_zero_iff] at h
    exact (k _ _ h.2 h.1 w).not_ge (k _ _ a.2 a.1 w.symm).le
 rw [Finset.sum_eq_single j (fun r _ => d r) (by simp)] at f
 have e (r) (v : r ≠ j) : t r = 0 := by
    have n := k _ _ a.2 a.1 v.symm
    rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp f with w|w <;> omega
 have u (r) := (Finset.sum_eq_single (s := Finset.univ) (f := fun j => t j*A j r)
     j (fun z _ q => by simp [e z q]) (by simp)).symm.trans (m r)

 rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp f with w|w
 · have l : A j=unitRow i := funext fun r => by simpa [w.1] using u r
   exact ⟨_, p, fun _ mem => (Finset.mem_insert.mp mem).elim (by rintro rfl; exact ⟨_, l⟩) (g _)⟩
 have l : (update A j (-A j)) j=unitRow i := funext fun r => by simpa [w.1] using u r
 exact ⟨_, o.negate_row p j, fun _ mem =>
    (Finset.mem_insert.mp mem).elim (by rintro rfl; exact ⟨_, l⟩)
     ((RealizesRows.adjust h g a.2 _) _)⟩
termination_by coefficientNorm t

omit [Fintype I] in
lemma unitRow_inj : Injective (unitRow (I := I)) := by
 intro i j e
 by_contra w
 simpa [unitRow, w] using congr_fun e i

lemma RowOperations.realize_basis (o : RowOperations P) :
   ∃ A, P A ∧ ∃ f : I → J, Injective f ∧ ∀ i, A (f i) = unitRow i := by
 suffices k : ∀ s, ∃ A, P A ∧ RealizesRows A s by
    obtain ⟨A, d, v⟩ := k Finset.univ
    choose f e using (fun i => v i (Finset.mem_univ _))
    exact ⟨_, d, f, fun i j h => unitRow_inj ((e _).symm.trans ((congr_arg _ h).trans (e _))), e⟩
 intro s
 induction s using Finset.induction_on with
 | empty =>
    exact o.nonempty.imp fun _ q => ⟨q, fun _ h => by simp at h⟩
 | @insert i s u ih =>
    obtain ⟨A, d, v⟩ := ih
    obtain ⟨_, m⟩ := o.spans d i
    exact o.realize_next d v u m

lemma RowOperations.reduce_to_identity (o : RowOperations P) {Q : IntMatrix J I → Prop}
   (u : RowOperations Q) :
   ∃ A, P A ∧ ∃ f : I ≃ J, ∀ i, A (f i) = unitRow i := by
 obtain ⟨_, a, f, b, c⟩ := o.realize_basis
 obtain ⟨_, _, _, d, _⟩ := u.realize_basis
 have e := le_antisymm (Fintype.card_le_of_injective _ b) (Fintype.card_le_of_injective _ d)
 exact ⟨_, a, Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card _).mpr ⟨b, e⟩), c⟩

end

end OAI.Geometry.DifferentialTopology.Surgery

namespace OAI.Geometry.DifferentialTopology.Surgery

open Set Function Filter _root_.Topology TopologicalSpace Metric Module
open scoped ContDiff
open Manifold.LocalDiffeomorphism

noncomputable section

variable {M : Type}
 [TopologicalSpace M] [SmoothRetract M] [CompactSpace M]

variable {I : Type} [Finite I] [DecidableEq I] {i j : I}
 {l p : SphereFrames I M} {D : I → M → Sphere₂}

structure AlgebraicDualPair (l p : SphereFrames I M) (D : I → M → Sphere₂) : Prop where
 left : FramedAttachment l
 right : FramedAttachment p
 thomMap : ∀ i, ThomMap l i (D i)
 matrix_eq : ∀ j, intersectionMatrix D p j = unitRow j

structure TransverseDualPair (l p : SphereFrames I M) (D : I → M → Sphere₂)
    : Prop extends AlgebraicDualPair l p D where
 dim : HasDimension M 4
 transverse : ∀ i j x y, coreMap l i x = coreMap p j y→TransverseAt (coreMap l i) (coreMap p j) x y

def RegularAtNorth (f : Sphere₂ → Sphere₂) :=
  Continuous f ∧ ∀ x, f x = north→DifferentialTopology.RegularAt f x

lemma RegularAtNorth.regularFiber {f : Sphere₂ → Sphere₂}
    (a : RegularAtNorth f) : ∃ K, RegularFiber f K := by
 classical
 have h :=
   OAI.Topology.Compactness.finite_of_locally_isolated isCompact_univ (p := fun x => f x = north)
     (by
    intro x _
    rw [nhdsWithin_univ]
    by_cases v : f x = north
    · obtain ⟨b, m⟩ := (a.2 x v).smoothInverseAt
      exact m.left.mono fun z h w => h.symm.trans ((congr_arg b (w.trans v.symm)).trans
          m.left_apply)
    exact (a.1.continuousAt.eventually (eventually_ne_nhds v)).mono fun _ d e => (d e).elim)
 refine ⟨h.toFinset, a.1, fun z w => a.2 _ (by simpa using w), fun x => by simp⟩

omit [CompactSpace M] [Finite I] in
lemma TransverseDualPair.regular_fibers (a : TransverseDualPair l p D) (i j : I) :
    ∃ K, RegularFiber (D i ∘ coreMap p j) K :=
  RegularAtNorth.regularFiber ⟨(a.thomMap i).continuous.comp
     (continuousOn_univ.mp (a.right.core_injectiveImmersionOn j).cont),
   fun _ w => let ⟨_, r⟩ := ((a.thomMap i).preimage_north _).mp w
              (a.thomMap i).regularAt a.left (a.transverse _ _ _ _ r).swap⟩

def positiveFiber (f : Sphere₂ → Sphere₂) (K : Finset Sphere₂) : Finset Sphere₂ :=
    K.filter (fun x => degreeSign f x = 1)

def negativeFiber (f : Sphere₂ → Sphere₂) (K : Finset Sphere₂) : Finset Sphere₂ :=
    K.filter (fun x => degreeSign f x ≠ 1)

lemma RegularFiber.degree_eq_count_difference
    {f : Sphere₂ → Sphere₂} {K : Finset Sphere₂}
    (m : RegularFiber f K) :
    degree f = (positiveFiber f K).card - (negativeFiber f K).card := by
 rw [m.degree_eq_sum, ← Finset.sum_filter_add_sum_filter_not K (fun x => degreeSign f x = 1),
     Finset.sum_congr rfl (g := fun _ => (1 : ℤ)) (by
       intro _ t; simp [(Finset.mem_filter.mp t).2]),
     Finset.sum_congr rfl (g := fun _ => (-1 : ℤ)) (s₂ := K.filter (fun x => ¬degreeSign f x = 1))
       (by intro _ t; simp [(Int.units_eq_one_or _).resolve_left (Finset.mem_filter.mp t).2])]
 simp [positiveFiber, negativeFiber, sub_eq_add_neg]

abbrev DiagonalIndex (i j : I) := {_x : Unit // i = j}

omit [CompactSpace M] [Finite I] in
lemma TransverseDualPair.pair_opposite_signs (a : TransverseDualPair l p D) (i j : I) :
    ∃ K, RegularFiber (D i ∘ coreMap p j) K ∧
     Nonempty ((DiagonalIndex i j ⊕ ↥(negativeFiber (D i ∘ coreMap p j) K)) ≃
               ↥(positiveFiber (D i ∘ coreMap p j) K)) := by
 classical
 obtain ⟨K, h⟩ := a.regular_fibers i j

 refine ⟨_, h, ⟨Fintype.equivOfCardEq ?_⟩⟩
 rw [Fintype.card_sum, Fintype.card_coe, Fintype.card_coe]
 have t := congr_fun (a.matrix_eq j) i
 rw [intersectionMatrix, intersection_eq_degree (a.thomMap i).continuous
     (continuousOn_univ.mp (a.right.core_injectiveImmersionOn j).cont),
     h.degree_eq_count_difference, unitRow] at t
 by_cases v : i = j
 · subst i; rw [ite_eq_left rfl] at t; simp [DiagonalIndex]; omega
 rw [ite_eq_right v] at t; simp [DiagonalIndex, v];omega

abbrev CrossingIndex (I N : Type) := I ⊕ (N × Bool)

def sheetIndex {I N : Type} (f : N → I) : CrossingIndex I N → I :=
   Sum.elim id (fun z => f z.1)

def crossingSign {I N : Type} : CrossingIndex I N → ℤˣ
 | .inl _ => 1
 | .inr (_, false) => -1
 | .inr (_, true) => 1

structure SignedPairing {N : Type} (l p : SphereFrames I M) (D : I → M → Sphere₂)
    (lft rgt : N → I) (x y : CrossingIndex I N → Sphere₂) : Prop where
 agrees : ∀z, coreMap l (sheetIndex lft z) (x z) = coreMap p (sheetIndex rgt z) (y z)
 sign : ∀z, degreeSign (D (sheetIndex lft z) ∘ coreMap p (sheetIndex rgt z)) (y z) = crossingSign z
 inj : Injective fun z => coreMap p (sheetIndex rgt z) (y z)
 covers : cores l ∩ cores p ⊆ range (fun z => coreMap p (sheetIndex rgt z) (y z))

abbrev PairCrossingIndex (i j : I) (U : I → I → Type) :=
    DiagonalIndex i j ⊕ (U i j × Bool)

def pairSignOfIndex {U : I → I → Type} : PairCrossingIndex i j U → ℤˣ
 | .inl _ => 1
 | .inr (_, false) => -1
 | .inr (_, true) => 1

variable (U : I → I → Type)

abbrev PairIndex := (i : I) × (j : I) × U i j

abbrev AllPairCrossings := (i : I) × (j : I) × PairCrossingIndex i j U

def toPairIndex : CrossingIndex I (PairIndex U) → AllPairCrossings U
 | .inl i => ⟨i,i,.inl ⟨(),rfl⟩⟩
 | .inr (⟨i,j,x⟩,b) => ⟨i,j,.inr (x,b)⟩

def fromPairIndex : AllPairCrossings U → CrossingIndex I (PairIndex U)
 | ⟨i,_,.inl _⟩ => .inl i
 | ⟨i,j,.inr (x,b)⟩ => .inr (⟨i,j,x⟩,b)

def crossingIndexEquiv : CrossingIndex I (PairIndex U) ≃ AllPairCrossings U :=
  ⟨toPairIndex _,fromPairIndex _,by rintro (i|⟨⟨_,_,_⟩,_⟩) <;> rfl,by
    rintro ⟨i,j,(⟨_,h⟩|⟨x,b⟩)⟩
    · subst j;rfl
    rfl⟩

omit [Finite I] [DecidableEq I] in
lemma crossingIndex_left (z : CrossingIndex I (PairIndex U)) :
    sheetIndex (fun n => n.1) z=(crossingIndexEquiv U z).1 := by cases z <;> rfl

omit [Finite I] [DecidableEq I] in
lemma crossingIndex_right (z : CrossingIndex I (PairIndex U)) :
    sheetIndex (fun n => n.2.1) z=(crossingIndexEquiv U z).2.1 := by cases z <;> rfl

omit [Finite I] [DecidableEq I] in
lemma crossingIndex_pairSignOfIndex (z : CrossingIndex I (PairIndex U)) :
    crossingSign z = pairSignOfIndex (crossingIndexEquiv U z).2.2 := by
 rcases z with (_|⟨_,b⟩)
 · exact rfl
 cases b <;> rfl

variable {U}

omit [Finite I] [DecidableEq I] in
lemma exists_parametrization
    {f : Sphere₂ → Sphere₂} {K : Finset Sphere₂}
    (E : (DiagonalIndex i j ⊕ U i j) ≃ ↥(positiveFiber f K))
    (N : U i j ≃ ↥(negativeFiber f K)) :
    ∃ g : PairCrossingIndex i j U → Sphere₂, Injective g ∧ range g = K ∧
       ∀t, degreeSign f (g t) = pairSignOfIndex t := by
 let Q : PairCrossingIndex i j U ≃ (DiagonalIndex i j ⊕ U i j) ⊕ U i j :=
   ⟨Sum.elim (fun x => .inl (.inl x))
      (fun x => if x.2 then .inl (.inr x.1) else .inr x.1),
    Sum.elim (Sum.elim Sum.inl (fun x => .inr (x, true))) (fun x => .inr (x, false)),
    by rintro (_|⟨_,_|_⟩) <;> rfl,by rintro ((_ | _)|_) <;> rfl⟩
 let h := Sum.elim (Subtype.val ∘ E) (Subtype.val ∘ N)
 have l (x) := Finset.mem_filter.mp (E x).prop
 have r (x) := Finset.mem_filter.mp (N x).prop
 refine ⟨h ∘ Q, Injective.comp ?_ Q.injective, ?_, ?_⟩
 · refine Sum.elim_injective.mpr
      ⟨Subtype.val_injective.comp E.injective, Subtype.val_injective.comp N.injective, ?_⟩
   intro i j m
   exact (r j).2 ((congr_arg _ m.symm).trans (l i).2)

 · rw [Q.surjective.range_comp]
   ext z
   constructor
   · rintro ⟨(x | x),rfl⟩
     · exact (l x).1
     exact (r x).1
   intro v
   by_cases w : degreeSign f z = 1
   · obtain ⟨x, y⟩ := E.surjective ⟨z, Finset.mem_filter.mpr ⟨v, w⟩⟩
     exact ⟨.inl x, congr_arg Subtype.val y⟩
   obtain ⟨x, y⟩ := N.surjective ⟨z, Finset.mem_filter.mpr ⟨v, w⟩⟩
   exact ⟨.inr x, congr_arg Subtype.val y⟩
 rintro (x|⟨x,_|_⟩)
 · exact (l (.inl x)).2
 · exact (Int.units_eq_one_or _).resolve_left (r x).2
 exact (l (.inr x)).2

omit [CompactSpace M] in
lemma TransverseDualPair.exists_signedPairing
    (a : TransverseDualPair l p D) :
    ∃ (N : Type) (_ : Finite N) (f g : N → I) (x y : CrossingIndex I N → Sphere₂),
      SignedPairing l p D f g x y := by
 choose K q e using a.pair_opposite_signs
 let U i j := ↥(negativeFiber (D i ∘ coreMap p j) (K i j))
 choose y m t h using fun i j =>
    exists_parametrization (U := U) (Classical.choice (e i j)) (.refl _)
 let z (w : AllPairCrossings U) : M := coreMap p w.2.1 (y w.1 w.2.1 w.2.2)
 have k (w : AllPairCrossings U) : z w ∈ range (coreMap l w.1) :=
    ((a.thomMap _).preimage_north _).mp
      (((q _ _).fiber_eq _).mpr ((t w.1 w.2.1).le (mem_range_self w.2.2)))
 choose x v using k
 have s : Injective z := by
   rintro ⟨i, j, u⟩ ⟨i', j', r⟩ d
   obtain rfl : j = j' := a.right.coreMap_apart d
   obtain rfl : i = i' := a.left.coreMap_apart (Eq.trans (v ⟨i, j, u⟩)
       (d.trans (v ⟨i', j, r⟩).symm))
   obtain rfl := m i j ((a.right.core_injectiveImmersionOn j).inj trivial trivial d)
   rfl

 let Y := (fun w : AllPairCrossings U => y w.1 w.2.1 w.2.2) ∘ crossingIndexEquiv U
 let g : PairIndex U → I := fun w => w.2.1
 have eq : (fun w => coreMap p (sheetIndex g w) (Y w)) = z ∘ crossingIndexEquiv U := funext fun w =>
    by unfold g; rw [crossingIndex_right];rfl
 refine ⟨PairIndex U, inferInstance, Sigma.fst, g, fun a => x (crossingIndexEquiv _ a), Y, ?_, ?_,
     eq.symm ▸
    Injective.comp s (crossingIndexEquiv _).injective, ?_⟩
 · intro w
   rw [congr_fun eq w, crossingIndex_left]
   exact v _
 · intro w
   unfold g
   rw [crossingIndex_left, crossingIndex_right, crossingIndex_pairSignOfIndex]
   exact h ..
 rw [eq, (crossingIndexEquiv _).surjective.range_comp]
 rintro u ⟨c, d⟩
 obtain ⟨j, b, rfl⟩ := mem_iUnion.mp d
 obtain ⟨i, m⟩ := mem_iUnion.mp c
 obtain ⟨w,rfl⟩ := (t i j).ge <|
      (q i j|>.fiber_eq b).mp (((a.thomMap i).preimage_north _).mpr m)
 exact ⟨⟨i, j, w⟩, rfl⟩

omit [CompactSpace M] [Finite I] in
lemma TransverseDualPair.sign_at_crossing
 (a : TransverseDualPair l p D) {N : Type} {f g : N → I} {x y : CrossingIndex I N → Sphere₂}
 (k : SignedPairing l p D f g x y)
 (b : Orientation M PlanePair) (z : CrossingIndex I N) :
 ∃ q, DifferentialTopology.RegularAt q (x z, y z) ∧
    (∀ u, q (u, y z) = coreMap l (sheetIndex f z) u) ∧
    (∀ u, q (x z, u) = coreMap p (sheetIndex g z) u) ∧
    localSign productOrientation b q (x z, y z) = attachmentSign b l (sheetIndex f z) *
      crossingSign z := by
 have e := a.transverse _ _ _ _ (k.agrees z)
 have t (x : Sphere₂) := hasDimension_sphere 3 x
 obtain ⟨q, d, s, r⟩ := e.exists_common_chart (by rw [a.dim, t _, t _])
 exact ⟨_, d, s, r, by rw [(a.thomMap _).sign a.left b e.swap d s r, k.sign z]⟩

end

end OAI.Geometry.DifferentialTopology.Surgery
