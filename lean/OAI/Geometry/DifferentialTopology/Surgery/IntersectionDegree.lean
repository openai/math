import OAI.Geometry.DifferentialTopology.ExtendingOrientations
import OAI.Geometry.DifferentialTopology.Surgery.CancellingPairs
import OAI.Geometry.DifferentialTopology.Surgery.SphereClasses

/-!
Compute the degree of a sphere map as a signed count of its regular fiber. A Thom map converts this
degree into an intersection number for attachments.
-/

/-! Remove, or retain, a compact part of the preimage of the pole. -/

namespace OAI.Geometry.DifferentialTopology.Surgery

open Set Function Filter _root_.Topology TopologicalSpace Metric Module
open scoped ContDiff
open Manifold.LocalDiffeomorphism

noncomputable section

variable {X : Type}
 [TopologicalSpace X]

abbrev north : Sphere₂ := (sphereSplit 2).pole

abbrev south : Sphere₂ := (sphereSplit 2).negateRight.pole

lemma north_ne_south : north ≠ south := by simpa [north, south] using (sphereSplit 2).invStereo_ne 0

lemma degree_zero_of_avoids {f : Sphere₂ → Sphere₂} (c : Continuous f) {y : Sphere₂}
    (a : ∀ x, f x ≠ y) :
    degree f = 0 := by
 obtain ⟨q, rfl⟩ := (sphereSplit 2).exists_of_pole y
 have m : Continuous (q.negateRight.stereo ∘ f) :=
   continuous_iff_continuousAt.mpr fun x =>
     (q.negateRight.smoothAt_stereo (by simpa using a x)).cont.comp c.continuousAt
 have v : HomotopicOn f (fun _ : Sphere₂ => q.negateRight.invStereo 0) univ univ := by
   apply homotopicOn_of_homotopy ((continuous_iff_continuousAt.mpr
         fun u => (q.negateRight.smoothAt_invStereo u).cont).comp
       (((continuous_const (y := (1 : ℝ))).sub (continuous_subtype_val.comp continuous_fst)).smul
          (m.comp continuous_snd)))
   · intro x
     change q.negateRight.invStereo (((1 : ℝ) - 0) • (q.negateRight.stereo (f x))) = _
     rw [sub_zero, one_smul]
     exact q.negateRight.invStereo_stereo (by simpa using a x)
   simp
 rw [degree, sphereClass, mapH₂_homotopicOn v, mapH₂_const, LinearMap.zero_apply, map_zero]

open Classical in
def shrinkSphereAtSouth (b : ℝ) (x : Sphere₂) : Sphere₂ :=
   if b = 1 then x else (sphereSplit 2).negateRight.invStereo
     (b • (sphereSplit 2).negateRight.stereo x)

@[simp] lemma shrinkSphereAtSouth_one (x : Sphere₂) : shrinkSphereAtSouth 1 x = x := ite_eq_left rfl

@[simp] lemma shrinkSphereAtSouth_zero (x : Sphere₂) : shrinkSphereAtSouth 0 x = south := by
  simp [shrinkSphereAtSouth, south]

lemma shrinkSphereAtSouth_north (b : ℝ) (x : Sphere₂) :
    shrinkSphereAtSouth b x = north ↔ b = 1 ∧ x = north := by
 unfold shrinkSphereAtSouth; split
 next h => simp [h]
 next h =>
   simp only [h, false_and, iff_false]
   simpa using (sphereSplit 2).negateRight.invStereo_ne (b • (sphereSplit 2).negateRight.stereo x)

lemma shrinkSphereAtSouth_eq {x : Sphere₂} (a : x ≠ north) (b : ℝ) :
    shrinkSphereAtSouth b x = (sphereSplit 2).negateRight.invStereo
      (b • (sphereSplit 2).negateRight.stereo x) := by
 unfold shrinkSphereAtSouth; split
 next h => simp only [h, one_smul]; exact ((sphereSplit 2).negateRight.invStereo_stereo (by simpa using a)).symm
 exact rfl

lemma continuousAt_shrinkSphereAtSouth {b : X → ℝ} {f : X → Sphere₂} {x : X}
    (q : Continuous b) (m : ContinuousAt f x) (n : f x ≠ north) :
    ContinuousAt (fun z => shrinkSphereAtSouth (b z) (f z)) x := by
 apply ((((sphereSplit 2).negateRight.smoothAt_invStereo _).cont.comp (q.continuousAt.smul
          (((sphereSplit 2).negateRight.smoothAt_stereo (by simpa using n)).cont.comp m))).congr_of_eventuallyEq)
 exact (m.eventually (eventually_ne_nhds n)).mono fun _ h => shrinkSphereAtSouth_eq h _

variable {b : X → ℝ} {f : X → Sphere₂} {K : Set X}

lemma extend_with_prescribed_north_fiber [SmoothRetract X]
    (k : IsCompact K)
    (m : ∀ᶠ z in 𝓝ˢ K, ContinuousAt f z ∧ (f z = north ↔ z ∈ K)) :
    ∃ g, Continuous g ∧ g=ᶠ[𝓝ˢ K] f ∧ ∀z, g z = north ↔ z ∈ K := by
 obtain ⟨b, v, u, e⟩ := exists_smoothCutoff k (eventually_nhdsSet_iff_forall.mp m)
 let g z := shrinkSphereAtSouth (b z) (f z)
 have a : g =ᶠ[𝓝ˢ K] f := u.mono fun z t => by simp [g,t]
 have t x (w : x ∈ K) := (m.filter_mono (nhds_le_nhdsSet w)).self_of_nhds
 refine ⟨g, continuous_iff_continuousAt.mpr (fun x => ?_), a, fun x => ?_⟩
 · by_cases w : x ∈ K
   · exact (t x w).1.congr_of_eventuallyEq (nhds_le_nhdsSet w a)
   by_cases h : x ∈ tsupport b
   · exact continuousAt_shrinkSphereAtSouth (continuous_iff_continuousAt.mpr
         fun y => (v.smoothAt y).cont)
       (e _ h).1 ((e _ h).2.not.mpr w)
   apply (continuousAt_const (y := south)).congr_of_eventuallyEq
   exact (notMem_tsupport_iff_eventuallyEq.mp h).mono fun z v => by simp [g,v]
 · constructor
   · simp only [g, shrinkSphereAtSouth_north]
     rintro ⟨p, q⟩
     exact (e x (subset_tsupport b (by simp [p]))).2.mp q
   intro w
   exact (a.filter_mono (nhds_le_nhdsSet w)).eq_of_nhds.trans ((t x w).2.mpr w)

def eraseNormalWallPatch (b : X → ℝ) (f : X → Sphere₂) (x : X) := shrinkSphereAtSouth (1-b x) (f x)

variable {x z : X}

lemma erasePatch_off_support (e : z ∉ tsupport b) : eraseNormalWallPatch b f=ᶠ[𝓝 z] f :=
 (notMem_tsupport_iff_eventuallyEq.mp e).mono fun t h => by simp [eraseNormalWallPatch,h]

omit [TopologicalSpace X] in
lemma erase_out (u : b x = 1) : eraseNormalWallPatch b f x ≠ north := by
 simpa [eraseNormalWallPatch, u] using north_ne_south.symm

lemma erase_on
    (m : Continuous f) (u : ∀ᶠ z in 𝓝 x, b z = 1)
    (v : Continuous b)
    (w : ∀z ∈ tsupport b, f z = north → z = x) :
    Continuous (eraseNormalWallPatch b f) := by
 refine continuous_iff_continuousAt.mpr (fun z => ?_)
 by_cases t : z ∈ tsupport b
 · by_cases l : f z = north
   · obtain rfl := w z t l
     exact (continuousAt_const (y := south)).congr_of_eventuallyEq
       (u.mono fun _ h => by simp [eraseNormalWallPatch, h])
   exact continuousAt_shrinkSphereAtSouth (continuous_const.sub v) m.continuousAt l
 exact m.continuousAt.congr_of_eventuallyEq (erasePatch_off_support t)

lemma erase_degree {f h : Sphere₂ → Sphere₂} {x : Sphere₂} {U : Set Sphere₂}
   (cf : Continuous f) (ch : Continuous h)
   (e : f=ᶠ[𝓝 x] h)
   (n : ∀z, h z = north → z = x)
   (m : U∈𝓝 x) :
  ∃g, Continuous g ∧
    (∀z, z ∉ U → g=ᶠ[𝓝 z] f) ∧
    (∀z, g z = north → f z = north ∧ z ≠ x) ∧
    degree f = degree g + degree h := by
 obtain ⟨W, q, o, t⟩ := _root_.mem_nhds_iff.mp (e.and m)
 obtain ⟨b, d, v, i⟩ := exists_smoothCutoff (isCompact_singleton (x := x))
   (p := fun z => z ∈ W) (by rintro _ (rfl : _ = x); exact o.mem_nhds t)
 rw [nhdsSet_singleton] at v
 have k : Continuous b := continuous_iff_continuousAt.mpr fun z => (d.smoothAt z).cont
 have g := erase_on cf v k (fun z p h => n z ((q (i z p)).1.symm.trans h))
 have j := erase_on ch v k (fun z _ => n z)
 have u {r z} (h : eraseNormalWallPatch b r z = north) : r z = north ∧ z ≠ x := by
    refine ⟨((shrinkSphereAtSouth_north _ _).mp h).2, ?_⟩
    rintro rfl; exact erase_out v.self_of_nhds h

 refine ⟨_, g, fun z p => erasePatch_off_support (fun h => p (q (i z h)).2),
    fun _ h => u h, ?_⟩
 rw [←sub_eq_iff_eq_add']
 have y : univ ⊆ interior ((tsupport b)ᶜ) ∪ interior W := by
    rw [(isClosed_tsupport b).isOpen_compl.interior_eq, o.interior_eq]
    intro z _
    by_cases p : z ∈ tsupport b
    · exact Or.inr (i _ p)
    exact Or.inl p
 have z (r : Sphere₂ → Sphere₂) : EqOn r (eraseNormalWallPatch b r) (tsupport b)ᶜ :=
    fun _ p => EventuallyEq.eq_of_nhds (erasePatch_off_support p) |>.symm
 have e := congr_arg sphereH₂Equiv (mapH₂_diff y cf g ch j (z _) (z _) (fun _ h => (q h).1)
    (by intro z h; unfold eraseNormalWallPatch; rw [(q h).1]) fundamentalClass)
 rw [map_sub, map_sub, ←sphereClass, ←sphereClass, ←sphereClass, ←sphereClass, ←degree, ←degree,
     ←degree, ←degree] at e
 rw [degree_zero_of_avoids j (y := north) (by intro z a; exact (u a).2 (n z (u a).1)), sub_zero] at e
 exact e

end

end OAI.Geometry.DifferentialTopology.Surgery

/-! Local degree formula. -/

namespace OAI.Geometry.DifferentialTopology.Surgery

open Set Function Filter _root_.Topology TopologicalSpace Metric Module
open scoped ContDiff
open Manifold.LocalDiffeomorphism

noncomputable section

abbrev sphereOrientation := outward (sphereSplit 2).lin

abbrev degreeSign (f : Sphere₂ → Sphere₂) (x : Sphere₂) : ℤˣ :=
  localSign sphereOrientation sphereOrientation f x

abbrev reflectSphere : Sphere₂ → Sphere₂ :=
  sphereIsometry ((sphereSplit 2).negateRight.change (sphereSplit 2))

lemma degreeSign_reflection (x : Sphere₂) : degreeSign reflectSphere x = -1 :=
   (localSign_sphereIsometry (sphereSplit 2).lin _ _).trans (sphereSplit 2).change_detSign

open Classical in
def signedDegree (u : ℤˣ) : ℤ := if u = 1 then 1 else degree reflectSphere

variable {f : Sphere₂ → Sphere₂}

lemma signedDegree_isDiffeomorphism (u : ℤˣ) (x : Sphere₂) :
   ∃ f, IsDiffeomorphism f ∧ degreeSign f x = u ∧ signedDegree u = degree f := by
 rw [signedDegree]
 split
 next t => exact ⟨id, ⟨DifferentialTopology.RegularAt.id, bijective_id⟩, (localSign_id _ _).trans t.symm, degree_id.symm⟩
 next t =>
   exact ⟨reflectSphere, isDiffeomorphism_sphereIsometry _, (degreeSign_reflection x).trans
       (((Int.units_eq_one_or u).resolve_left t).symm), rfl⟩

lemma signedDegree_germ {x : Sphere₂} (p : DifferentialTopology.RegularAt f x) :
   ∃ h, IsDiffeomorphism h ∧ h=ᶠ[𝓝 x] f ∧ signedDegree (degreeSign f x) = degree h := by
 have := connected_unitSphere (E := Euclidean 3) (by simp)
 obtain ⟨g, b, t, v⟩ := signedDegree_isDiffeomorphism (degreeSign f x) x
 obtain ⟨e, r, _, w⟩ :=
   isotopicAt_of_sign sphereOrientation sphereOrientation (b.regularAt x) p isPreconnected_univ
     univ_mem
    trivial trivial t
 rw [nhdsSet_singleton] at w
 have i := r.homotopicOn
 rw [compl_univ] at i
 exact ⟨_, b.compWith r.isDiffeomorphism, w, v.trans
   (congr_arg sphereH₂Equiv (congrArg (fun t : ReducedH₂ Sphere₂ →ₗ[ℤ] ReducedH₂ Sphere₂ => t fundamentalClass)
    (mapH₂_homotopicOn (i.precomp b.cont.continuousOn (mapsTo_univ g univ)))))⟩

structure RegularFiber (f : Sphere₂ → Sphere₂) (K : Finset Sphere₂) : Prop where
 continuous : Continuous f
 regular : ∀x ∈ K, DifferentialTopology.RegularAt f x
 fiber_eq : ∀x, f x = north ↔ x ∈ K

open Classical in
lemma RegularFiber.degree_eq_sum_weights {K : Finset Sphere₂}
    (u : RegularFiber f K) :
    degree f = ∑ x ∈ K, signedDegree (degreeSign f x) := by
 induction K using Finset.induction_on generalizing f with
 | empty =>
    rw [Finset.sum_empty]
    exact degree_zero_of_avoids u.continuous (fun x => mt (u.fiber_eq x).mp (Finset.notMem_empty x))
 | @insert x K p ih =>
    have q := Finset.mem_insert_self x K
    obtain ⟨h, a, b, c⟩ := signedDegree_germ (u.regular _ q)
    obtain ⟨g, t, v, w, d⟩ := erase_degree u.continuous a.cont b.symm
      (fun z h => a.bij.injective (h.trans ((u.fiber_eq x).mpr q).symm |>.trans b.eq_of_nhds.symm))
      (U := ((K : Set Sphere₂)ᶜ)) ((K.finite_toSet.isClosed).isOpen_compl.mem_nhds p)
    have e : RegularFiber g K :=
      ⟨t, fun z y => (u.regular _ (Finset.mem_insert_of_mem y)).congr (v z (by simpa using y)),
        fun z => by
          constructor
          · intro a
            have := (u.fiber_eq z).mp (w z a).1
            exact (Finset.mem_insert.mp this).resolve_left (w z a).2
          intro a
          rw [(v z (by simpa using a)).eq_of_nhds]
          exact (u.fiber_eq z).mpr (Finset.mem_insert_of_mem a)⟩

    rw [d, ←c, add_comm, ih e, Finset.sum_insert p]
    exact congr_arg _ (Finset.sum_congr rfl fun z a => congr_arg _
        (localSign_congr _ _ (v z (by simpa using a))))

lemma reflectSphere_coords (x : Sphere₂) :
    (sphereSplit 2).lin (reflectSphere x).val = (sphereSplit 2).negateRight.lin x.val :=
   (sphereSplit 2).lin.apply_symm_apply _

lemma degree_flip : degree reflectSphere = -1 := by
 classical
 let p := sphereSplit 2
 let f (x : Sphere₂) := if 0 ≤ p.latitude x then x else reflectSphere x
 have k (x : Sphere₂) : p.latitude (reflectSphere x) = -p.latitude x :=
   congr_arg Prod.snd (reflectSphere_coords x)
 have c : Continuous p.latitude :=
   continuous_iff_continuousAt.mpr fun _ => (p.smoothAt_latitude _).cont
 have u : Continuous f :=
    continuous_id.if_le (isDiffeomorphism_sphereIsometry _).cont continuous_const c
      (fun x d => (sphereSplit 2).edge_eq x _ (Prod.ext (congr_arg Prod.fst (reflectSphere_coords x)).symm
         (show p.latitude x=p.latitude (reflectSphere x) from by rw [k,←d,neg_zero])))
 have h : f =ᶠ[𝓝 north] id :=
    (c.continuousAt.eventually (eventually_gt_nhds
      (show 0 < p.latitude north from by change 0<p.latitude p.pole; simp))).mono fun _ h => ite_eq_left h.le
 have i : f =ᶠ[𝓝 south] reflectSphere :=
    (c.continuousAt.eventually (eventually_lt_nhds
      (show p.latitude south < 0 from by change p.latitude p.negateRight.pole<0; simp))).mono fun _ h => ite_eq_right h.not_ge
 have m : RegularFiber f {north, south} := by
   refine ⟨u, ?_, ?_⟩
   · intro _ d
     simp only [Finset.mem_insert, Finset.mem_singleton] at d
     rcases d with (rfl|rfl)
     · exact (DifferentialTopology.RegularAt.id _).congr h
     exact (smoothInverseAt_sphereIsometry _ _).regularAt.congr i
   intro x
   change f x = p.pole ↔ _
   simp only [Finset.mem_insert, Finset.mem_singleton, north, south,
     ←(sphereSplit 2).latitude_eq, ←(sphereSplit 2).latitude_min, ←p.latitude_eq]
   unfold f
   split
   next d => exact (or_iff_left (show p.latitude x ≠ -1 from by linarith)).symm
   next d =>
     rw [k, neg_eq_iff_eq_neg]
     exact (or_iff_right (show p.latitude x ≠ 1 from by linarith)).symm
 have v : degree f = 0 := degree_zero_of_avoids u <| show ∀x,f x≠south from by
    intro x
    apply mt p.latitude_min.mpr
    unfold f; split
    · linarith
    rw [k];linarith
 have r := m.degree_eq_sum_weights
 simp only [v, Finset.sum_pair north_ne_south, degreeSign,
    localSign_congr sphereOrientation sphereOrientation h, localSign_congr sphereOrientation sphereOrientation i, localSign_id] at r
 rw [show localSign sphereOrientation sphereOrientation reflectSphere south =
     -1 from degreeSign_reflection _, signedDegree, signedDegree,
   ite_eq_left rfl, ite_eq_right (by decide)] at r
 linarith

lemma signedDegree_eq (u : ℤˣ) : signedDegree u = (u : ℤ) := by
 rcases Int.units_eq_one_or u with rfl|rfl <;> simp [signedDegree,degree_flip,show (-1:ℤˣ) ≠ 1 by decide]

lemma RegularFiber.degree_eq_sum {K} (u : RegularFiber f K) :
    degree f = ∑ x ∈ K,(degreeSign f x:ℤ) := by simp [u.degree_eq_sum_weights,signedDegree_eq]

lemma degree_single {x} (c : Continuous f)
    (b : ∀z, f z = north ↔ z = x)
    (a : DifferentialTopology.RegularAt f x) :
    degree f = (degreeSign f x : ℤ) := by
 classical
 simpa using (RegularFiber.degree_eq_sum (f := f) (K := {x}) ⟨c,
    by simp only [Finset.mem_singleton]; rintro _ rfl;exact a,
    by simp [b]⟩)

lemma degree_homotopicOn {g} (v : HomotopicOn f g univ univ) :
    degree f=degree g := by rw [degree,degree,sphereClass,sphereClass,mapH₂_homotopicOn v]

end

end OAI.Geometry.DifferentialTopology.Surgery

/-! Compute an intersection number by collapsing a normal disk. -/

namespace OAI.Geometry.DifferentialTopology.Surgery

open Set Function Filter _root_.Topology TopologicalSpace Metric Module
open scoped ContDiff
open Manifold.LocalDiffeomorphism

noncomputable section

variable {M : Type}
 [TopologicalSpace M] [SmoothRetract M]

variable {I : Type}

abbrev SphereFrames (I M : Type) := EquidimensionalMaps I 3 2 M

variable {l : SphereFrames I M} {i j : I} {d : M → Sphere₂}

structure ThomMap (l : SphereFrames I M) (i : I) (d : M → Sphere₂) : Prop where
 continuous : Continuous d
 preimage_north : ∀ z, d z = north ↔ z ∈ range (coreMap l i)
 near_core : ∀ (x : Sphere₂), d ∘ l i =ᶠ[𝓝 (x, 0)] (sphereSplit 2).invStereo ∘ Prod.snd

variable [CompactSpace M] [Finite I]

omit [CompactSpace M] [Finite I] in
lemma FramedAttachment.coreMap_apart
    (a : FramedAttachment l) {x y : Sphere₂} (e : coreMap l i x = coreMap l j y) :
    i = j :=
  a.index_eq (z := (x, 0)) (w := (y, 0)) (by simp) (by simp) e

omit [CompactSpace M] [Finite I] in
lemma FramedAttachment.exists_thomMap
    (a : FramedAttachment l) (i : I) :
    ∃ d, ThomMap l i d := by
 have : Nonempty Sphere₂ := ⟨north⟩
 let p := sphereSplit 2
 obtain ⟨(g : M → Sphere₂×Euclidean 2), v⟩ :=
   (a.attachingRegion_injectiveRegularOn i).toInjectiveImmersionOn.smoothLeftInverseAt
     (compact_attachingRegion 3 2)
 let t : M → Sphere₂ := p.invStereo ∘ Prod.snd ∘ g
 have b (x : Sphere₂) : SmoothInverseAt (l i) g (x, 0) :=
   (v _ (by simp [attachingRegion])).partner (a.regularAt i _ (by simp)).dim_eq
 obtain ⟨d, c, m, h⟩ :=
   extend_with_prescribed_north_fiber (isCompact_range
       (a.core_injectiveImmersionOn i|>.cont|>continuousOn_univ.mp))
    (f:=t) <| eventually_nhdsSet_iff_forall.mpr (by
       rintro _ ⟨x, rfl⟩
       filter_upwards [(b x).smooth_inverse.eventually, (b x).right] with z u w
       have I : SmoothAt t z := by unfold t;fun_prop
       refine ⟨I.cont, ?_, ?_⟩

       · change p.invStereo (g z).2 = p.pole → _
         rw [←p.zero_invStereo, p.invStereo_inj.eq_iff]
         intro h
         refine ⟨(g z).1, Eq.trans ?_ w⟩
         exact congr_arg (l i) (Prod.ext rfl h.symm)
       · rintro ⟨y, rfl⟩
         change p.invStereo (g (l i (y, 0))).2 = _
         rw [(b y).left_apply, p.zero_invStereo])
 refine ⟨_, c, h, fun x => ?_⟩
 exact ((m.filter_mono (nhds_le_nhdsSet ⟨x, rfl⟩)).comp_tendsto (b x).smoothAt.cont).trans
    ((b x).left.fun_comp (p.invStereo ∘ Prod.snd))

def intersectionFunctional (d : M → Sphere₂) : ReducedH₂ M →ₗ[ℤ] ℤ :=
  sphereH₂Equiv.toLinearMap.comp (mapH₂ d)

omit [SmoothRetract M] [CompactSpace M] in
lemma intersection_eq_degree {p : Sphere₂ → M} {d : M → Sphere₂}
    (u : Continuous d) (c : Continuous p) :
    intersectionFunctional d (sphereClass p) = degree (d ∘ p) :=
  congr_arg sphereH₂Equiv (sphereClass_join c u)

omit [CompactSpace M] [Finite I] in
lemma ThomMap.intersection_eq_zero (t : ThomMap l i d) (a : FramedAttachment l) (j : I) :
    intersectionFunctional d (sphereClass (coreMap l j)) = 0 := by
 have y : Continuous (coreMap l j) := continuousOn_univ.mp (a.core_injectiveImmersionOn j).cont
 rw [intersection_eq_degree t.continuous y]
 by_cases v : i = j
 · obtain rfl := v
   exact degree_zero_of_avoids (t.continuous.comp y) fun x w =>
       north_ne_south (((t.preimage_north _).mpr (mem_range_self x)).symm.trans w)
 exact degree_zero_of_avoids (t.continuous.comp y) fun x w =>
   let ⟨_, u⟩ := (t.preimage_north _).mp w
   v (a.coreMap_apart u)

omit [CompactSpace M] [Finite I] in
lemma FramedAttachment.intersection_eq_delta
    [DecidableEq I]
    (a : FramedAttachment l) (w : ExtendsSpheres ↥(coreExterior l) 2) (i : I) :
    ∃ p : Sphere₂ → M, Continuous p ∧
      ∀ j d, ThomMap l j d → intersectionFunctional d (sphereClass p) = if j = i then 1 else 0 := by
 let r (v : Euclidean 2) := l i (north, v)
 have c : ContinuousOn r (closedBall 0 1) :=
    (a.attachingRegion_injectiveRegularOn i).cont.comp (continuous_const.prodMk continuous_id).continuousOn
     (fun _ h => mem_closedBall_zero_iff.mp h)
 obtain ⟨p, t, z, m⟩ := close_hemisphere w c (fun x =>
    (a.mem_coreExterior_iff (z := (north, x.val)) x.unit.le).mpr (UnitSphere.coe_ne_zero x))
 refine ⟨p, t, fun j d b => ?_⟩
 have k (u : Euclidean 2) (h : ‖u‖ ≤ 1) : p ((sphereSplit 2).invStereo u) = r u := by
    let v : Ball 2 := ⟨u, mem_closedBall_zero_iff.mpr h⟩
    have := z v; simpa [cap] using this
 have n (x : Sphere₂) (h : (d ∘ p) x = north) : j = i ∧ x = north := by
    have y := (b.preimage_north _).mp h
    have v : x ∈ openCap (sphereSplit 2) 1 := by
      by_contra s
      exact m s (mem_iUnion.mpr ⟨j, y⟩)
    obtain ⟨u, d, rfl⟩ := v
    have s := (mem_ball_zero_iff.mp d).le

    rw [k u s] at y
    have h := (a.mem_cores_iff (i := i) (z := (north, u)) s).mp (mem_iUnion.mpr ⟨j, y⟩)
    obtain rfl : u = 0 := h
    exact ⟨a.coreMap_apart y.choose_spec, OrthogonalSplit.zero_invStereo _⟩
 rw [intersection_eq_degree b.continuous t]
 split
 next v =>
   obtain rfl := v
   have u :=
     ((continuousAt_const (y := north)).prodMk (@continuousAt_id (Euclidean 2) _ 0)).eventually
        (b.near_core north)
   have e : d ∘ p =ᶠ[𝓝 north] id := by
     have r := ((sphereSplit 2).smoothInverseAt_invStereo 0).regularAt.image_mem_nhds
       ((u.and (closedBall_mem_nhds (0 : Euclidean 2) zero_lt_one)))
     rw [OrthogonalSplit.zero_invStereo] at r
     filter_upwards [r]
     rintro _ ⟨x, t, rfl⟩
     rw [comp_apply, k _ (mem_closedBall_zero_iff.mp t.2)]
     exact t.1
   rw [degree_single (x := north) (b.continuous.comp t)
     (fun z => ⟨fun h => (n z h).2, fun h => h.symm ▸ e.eq_of_nhds⟩)
     ((DifferentialTopology.RegularAt.id _).congr e), degreeSign, localSign_congr _ _ e, localSign_id]
   rfl
 next v => exact degree_zero_of_avoids (b.continuous.comp t) (fun x h => v (n x h).1)

omit [SmoothRetract M] [CompactSpace M] [Finite I] in
lemma ThomMap.core_eq_north (b : ThomMap l i d) (x : Sphere₂) : d (l i (x, 0)) = north :=
    (b.preimage_north _).mpr (mem_range_self x)

omit [CompactSpace M] [Finite I] in
lemma ThomMap.submersive_on_core (b : ThomMap l i d) (a : FramedAttachment l) (x : Sphere₂) :
    SmoothAt d (l i (x, 0)) ∧ SurjectiveDeriv d (l i (x, 0)) := by
 have v :=
   (((SmoothAt.snd (x, (0 : Euclidean 2))).compWith ((sphereSplit 2).smoothAt_invStereo _)).congr
   (b.near_core x)).of_comp (a.regularAt i _ (by simp))
 let f (z : Euclidean 2) := l i (x, z)
 have e := (b.near_core x).comp_tendsto (g := fun v => (x, v))
     (continuousAt_const.prodMk (continuousAt_id (x := (0 : Euclidean 2))))
 have k : SmoothAt f 0 := (a.regularAt i (x, 0) (by simp)).smoothAt.comp (by fun_prop)
 have p : DifferentialTopology.RegularAt (d ∘ f) 0 :=
   ((sphereSplit 2).smoothInverseAt_invStereo 0).regularAt.congr e
 exact ⟨v, p.surjectiveDeriv.of_comp k v⟩

omit [CompactSpace M] [Finite I] in
lemma ThomMap.regularAt (b : ThomMap l i d) (a : FramedAttachment l)
  {p : Sphere₂ → M} {x y : Sphere₂} (e : TransverseAt p (coreMap l i) x y) :
    DifferentialTopology.RegularAt (d ∘ p) x := by
 obtain ⟨v,u⟩ : SmoothAt d (p x) ∧ SurjectiveDeriv d (p x) := by rw [e.eq]; exact b.submersive_on_core a y
 have h :=
   e.surjective_normal v u (Eventually.of_forall fun z => (b.core_eq_north _).trans
       (b.core_eq_north _).symm)
 have j := e.smooth_left.compWith v
 have t : localDim x=localDim ((d ∘ p) x) := by rw [hasDimension_sphere 3 x,hasDimension_sphere 3 _]
 exact ⟨⟨j, (injectiveDeriv_iff_surjectiveDeriv j t).mpr h⟩, h⟩

end

end OAI.Geometry.DifferentialTopology.Surgery

/-! Conventions for intersection signs. -/

namespace OAI.Geometry.DifferentialTopology.Surgery

open Set Function Filter _root_.Topology TopologicalSpace Metric Module
open scoped ContDiff
open Manifold.LocalDiffeomorphism

noncomputable section

abbrev PlanePair := Euclidean 2 × Euclidean 2

abbrev tubularOrientation := sphereOrientation.prod (Orientation.std (Euclidean 2))

abbrev productOrientation := sphereOrientation.prod sphereOrientation

variable {M : Type}
 [TopologicalSpace M] [SmoothRetract M] [CompactSpace M]

variable {I : Type} [Finite I] {l : SphereFrames I M} {i : I} {d : M → Sphere₂}

def attachmentSign (b : Orientation M PlanePair) (l : SphereFrames I M) (i : I) :=
   localSign tubularOrientation b (l i) (north, 0)

omit [CompactSpace M] [Finite I] in
lemma FramedAttachment.attachmentSign_core (a : FramedAttachment l) (x : Sphere₂)
    (b : Orientation M PlanePair) :
    localSign tubularOrientation b (l i) (x, 0) = attachmentSign b l i := by
 have := connected_unitSphere (E := Euclidean 3) (by simp)
 exact localSign_constant tubularOrientation b
    (isPreconnected_univ.prod (isPreconnected_singleton (x := (0 : Euclidean 2))))
    (by
       rintro ⟨z, v⟩ ⟨-, (_ : v ∈ _)⟩
       exact a.regularAt i _ (by simp_all))
    ⟨trivial, rfl⟩ ⟨trivial, rfl⟩

variable {x y : Sphere₂}

lemma smoothAt_proj_north : SmoothAt (sphereSplit 2).stereo north :=
   (sphereSplit 2).smoothAt_stereo north_ne_south

omit [CompactSpace M] [Finite I] in
lemma ThomMap.normalComponent_eq
    (m : ThomMap l i d) (a : FramedAttachment l) (x : Sphere₂) :
    normalComponent (l i) x = ambientDeriv ((sphereSplit 2).stereo ∘ d) (l i (x, 0)) := by
 obtain ⟨p, v⟩ := (a.thickeningAt i x).regularAt.smoothInverseAt
 have e := (m.near_core x).comp_tendsto
    (show Tendsto p (𝓝 (l i (x, 0))) (𝓝 (x, 0)) from by have h := v.smooth_inverse.cont.tendsto; rwa [v.left_apply] at h)
 have h : ((sphereSplit 2).stereo ∘ d) =ᶠ[𝓝 (l i (x, 0))] Prod.snd ∘ p :=
   v.right.symm.fun_comp ((sphereSplit 2).stereo ∘ d) |>.trans <| (e.fun_comp (sphereSplit 2).stereo).trans
      (Eventually.of_forall fun _ => (sphereSplit 2).stereo_invStereo _)
 refine ContinuousLinearMap.ext fun z => ?_
 rw [DifferentialTopology.normalComponent_eq, v.inverseDeriv_eq, ambientDeriv_congr h]
 rw [d_comp v.smooth_inverse (SmoothAt.snd _)];simp [ambientDerivProc, tangentProj_euclidean]

omit [CompactSpace M] [Finite I] in
lemma ThomMap.normalTransition_eq_one
    {j : Sphere₂ × Euclidean 2 → M}
    (m : ThomMap l i d) (a : FramedAttachment l)
    (r : ThickeningAt j (coreMap l i) x)
    (t : (fun z => d (j (x, z)))=ᶠ[𝓝 (0 : Euclidean 2)] (sphereSplit 2).invStereo) :
    normalTransition j (l i) x = 1 := by
 have p : SmoothAt ((sphereSplit 2).stereo ∘ d) (l i (x, 0)) :=
    (m.submersive_on_core a x).1.compWith (by rw [m.core_eq_north];exact smoothAt_proj_north)
 have e := (t.fun_comp (sphereSplit 2).stereo).trans
    (show _=ᶠ[𝓝 (0 : Euclidean 2)] id from Eventually.of_forall fun _ => (sphereSplit 2).stereo_invStereo _)
 refine ContinuousLinearMap.ext fun v => ?_
 rw [normalTransition_eq, m.normalComponent_eq a _]

 have d := d_comp r.smoothAt.right (show SmoothAt ((sphereSplit 2).stereo ∘ d) (j (x, 0)) from by rw [r.apply_zero];exact p) v
 change ambientDeriv _ _ _ = ambientDeriv _ (j (x, 0)) (verticalDeriv j x v) at d
 rw [r.apply_zero] at d
 exact d.symm.trans ((congr_arg (· v) (ambientDeriv_congr e)).trans
     (tangentProj_euclidean_apply ..))

lemma local_inverse_preserves_sign {k : Sphere₂ → Sphere₂} {y : Sphere₂}
    (a : DifferentialTopology.RegularAt k y) (v : k y = north) :
    ∃ s : Euclidean 2 → Sphere₂, DifferentialTopology.RegularAt s 0 ∧ s 0 = y ∧
       localSign (.std _) sphereOrientation s 0 = degreeSign k y ∧
       k ∘ s=ᶠ[𝓝 (0 : Euclidean 2)] (sphereSplit 2).invStereo := by
 obtain ⟨r, w⟩ := a.smoothInverseAt
 let p := sphereSplit 2
 have b := (p.smoothInverseAt_invStereo 0).regularAt
 let s := r ∘ p.invStereo
 have t : s 0=y := by rw [show s 0=r (p.invStereo 0) from rfl,p.zero_invStereo]; exact (congr_arg r v.symm).trans w.left_apply
 have m : k ∘ s=ᶠ[𝓝 0] p.invStereo :=
    w.right.comp_tendsto (g := p.invStereo) (by rw [show k y = p.invStereo 0 from v.trans p.zero_invStereo.symm];exact b.smoothAt.cont)
 have n := b.compWith (show DifferentialTopology.RegularAt r (p.invStereo 0) from by rw [p.zero_invStereo]; exact (show DifferentialTopology.RegularAt r north from v ▸ w.flip.regularAt))
 refine ⟨_, n, t, ?_, m⟩
 have z := localSign_compWith (.std _) sphereOrientation sphereOrientation n (t.symm ▸ a)
 change localSign _ _ (k ∘ s) _ = localSign _ _ s 0 * localSign _ _ k (s 0) at z
 rw [localSign_congr _ _ m, p.localSign_invStereo, t] at z
 exact mul_right_cancel (z.symm.trans (Int.units_mul_self _).symm)

omit [CompactSpace M] [Finite I] in
lemma ThomMap.sign
    (m : ThomMap l i d) (a : FramedAttachment l)
    (b : Orientation M PlanePair)
    {g : Sphere₂ → M} {p : Sphere₂ × Sphere₂ → M}
    (u : TransverseAt g (coreMap l i) y x)
    (k : DifferentialTopology.RegularAt p (x, y))
    (f : ∀z, p (z, y) = l i (z, 0))
    (h : ∀z, p (x, z) = g z) :
    localSign productOrientation b p (x, y) = attachmentSign b l i * degreeSign (d ∘ g) y := by
 obtain ⟨s, t, e, w, j⟩ := local_inverse_preserves_sign (m.regularAt a u)
    ((congr_arg d u.eq).trans (m.core_eq_north x))
 let q := Prod.map (id : Sphere₂ → Sphere₂) s
 have r : q (x, 0) = (x, y) := Prod.ext rfl e
 have n : DifferentialTopology.RegularAt q (x, 0) := (DifferentialTopology.RegularAt.id x).prodMap t
 have c : ThickeningAt (p ∘ q) (coreMap l i) x :=
    ⟨n.compWith (r.symm ▸ k), Eventually.of_forall fun z => by simp [q, e, f]⟩
 have m := m.normalTransition_eq_one a c
    (EventuallyEq.trans (Eventually.of_forall fun z => congr_arg d (h (s z))) j)
 have z := localSign_normalTransition tubularOrientation b c (a.thickeningAt i x)
 rw [localSign_compWith tubularOrientation productOrientation b n (r.symm ▸ k), r, m, detSign_one,
     mul_one, a.attachmentSign_core] at z

 unfold tubularOrientation productOrientation q at z
 rw [localSign_prod _ _ _ _ (DifferentialTopology.RegularAt.id _) t, localSign_id, w, one_mul,
     mul_comm] at z
 rw [←z, mul_assoc, Int.units_mul_self, mul_one]

variable {Y : Type}
 [TopologicalSpace Y] [SmoothRetract Y]

omit [CompactSpace M] in
lemma FramedSurgery.exists_orientation
 {f : EquidimensionalMaps I 2 3 Y} {u : M → Y}
 (h : HasDimension M 4)
 {v : Sphere 5 → Y} (cv : IsDiffeomorphism v)
 (a : FramedSurgery l f u) :
 Nonempty (Orientation M PlanePair) := by
 let p : Euclidean 5 ≃L[ℝ] PlanePair × ℝ :=
      .ofFinrankEq (by simp [PlanePair, finrank_prod])
 have s : HasDimension M (finrank ℝ PlanePair) := by
    rw [show finrank ℝ PlanePair = 4 by simp [PlanePair]]
    exact h
 exact a.source.smoothDimLE.pullbackSign (by simp [PlanePair]) s (outward p)
    (f := cv.homeomorph.symm ∘ u) (fun x w => (a.regular.regularAt _ w).compWith
         ((IsDiffeomorphism.symm (g := cv.homeomorph) cv).regularAt _))

omit [CompactSpace M] [Finite I] in
lemma FramedSurgery.exterior_chart [Nonempty I]
 {f : EquidimensionalMaps I 2 3 Y} {u : M → Y}
 {v : Sphere 5 → Y} (cv : IsDiffeomorphism v)
 (a : FramedSurgery l f u) :
 ∃ p : M → Euclidean 4, InjectiveRegularOn p (coreExterior l) := by
 obtain ⟨i⟩ := ‹Nonempty I›
 obtain ⟨x⟩ := sphere_ne (n := 2) (by decide)
 have s := IsDiffeomorphism.symm (g := cv.homeomorph) cv
 obtain ⟨q, h⟩ := (sphereSplit 4).exists_of_pole (cv.homeomorph.symm (coreMap f i x))
 let p := q.negateRight
 have w : InjectiveRegularOn p.stereo ({q.pole}ᶜ) :=
   ⟨fun u t => p.regularAt_stereo (by simpa [p] using t), fun u b v c e =>
      (p.invStereo_stereo (by simpa [p] using b)).symm.trans
       ((congr_arg _ e).trans (p.invStereo_stereo (by simpa [p] using c)))⟩
 exact ⟨_, a.regular.compWith ((s.injectiveRegularOn (coreExterior f)).compWith w
    (fun y t k => t <|
       (cv.homeomorph.symm.injective (k.trans h)).symm ▸ coreMap_mem f i x))
     a.maps⟩

end

end OAI.Geometry.DifferentialTopology.Surgery
