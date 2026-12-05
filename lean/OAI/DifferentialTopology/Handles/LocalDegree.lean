module

public import OAI.DifferentialTopology.Handles.LocalizePreimages
public import OAI.DifferentialTopology.OrientedSpheres

namespace OAI

@[expose] public section

/-! Local degree formula. -/

open Set Function Filter Topology TopologicalSpace Metric Module
open scoped ContDiff
open GeometricTopology.SmoothEmbedding
set_option autoImplicit false
noncomputable section
namespace DifferentialTopology.Handles

abbrev sphereOrientation := outward (splitLastAxis 2).equiv
abbrev localSign (f : twoSphere → twoSphere) (x : twoSphere) : ℤˣ :=
    orientationSign sphereOrientation sphereOrientation f x

abbrev reverseSphere : twoSphere → twoSphere :=
    sphereIsometry ((splitLastAxis 2).reflect.transition (splitLastAxis 2))

lemma localSign_reverseSphere (x : twoSphere) : localSign reverseSphere x = -1 :=
   (orientationSign_sphereIsometry (splitLastAxis 2).equiv _ _).trans (splitLastAxis 2).transition_detSign

open Classical in
def signedDegree (u : ℤˣ) : ℤ := if u = 1 then 1 else degree reverseSphere

variable {f : twoSphere → twoSphere}

lemma signedDegree_diffeo (u : ℤˣ) (x : twoSphere) :
   ∃ f, IsDiffeomorphism f ∧ localSign f x = u ∧ signedDegree u = degree f := by
 rw [signedDegree]
 split
 next t => exact ⟨id, ⟨LocalDiffeoAt.id, bijective_id⟩, (orientationSign_id _ _).trans t.symm, degree_id.symm⟩
 next t =>
   exact ⟨reverseSphere, diffeo_sphereIsometry _, (localSign_reverseSphere x).trans (((Int.units_eq_one_or u).resolve_left t).symm), rfl⟩

lemma signedDegree_germ {x : twoSphere} (p : LocalDiffeoAt f x) :
   ∃ h, IsDiffeomorphism h ∧ h=ᶠ[𝓝 x] f ∧ signedDegree (localSign f x)=degree h := by
 have := connected_unitSphere (E := euclidean 3) (by simp)
 obtain ⟨g, b, t, v⟩ := signedDegree_diffeo (localSign f x) x
 obtain ⟨e, r, _, w⟩ := point_move sphereOrientation sphereOrientation (b.localDiffeoAt x) p isPreconnected_univ univ_mem
    trivial trivial t
 rw [nhdsSet_singleton] at w
 have i := r.homotopicOn
 rw [compl_univ] at i
 exact ⟨_, b.join r.diffeo, w, v.trans
   (congr_arg sphereHomologyEquiv (congrArg (fun t : reducedH₂ twoSphere →ₗ[ℤ] reducedH₂ twoSphere => t sphereGenerator)
    (inducedMapH₂_homotopicOn (i.front b.cont.continuousOn (mapsTo_univ g univ)))))⟩

structure LocalDiffeoAlong (f : twoSphere → twoSphere) (K : Finset twoSphere) : Prop where
 continuous : Continuous f
 localDiffeoAt : ∀ x ∈ K, LocalDiffeoAt f x
 northPreimage : ∀ x, f x = north ↔ x ∈ K

open Classical in
lemma LocalDiffeoAlong.degree_eq_sum_signedDegrees {K : Finset twoSphere}
    (u : LocalDiffeoAlong f K) :
    degree f = ∑ x ∈ K, signedDegree (localSign f x) := by
 induction K using Finset.induction_on generalizing f with
 | empty =>
    rw [Finset.sum_empty]
    exact degree_eq_zero_of_omitted_point u.continuous (fun x => mt (u.northPreimage x).mp (Finset.notMem_empty x))
 | @insert x K p ih =>
    have q := Finset.mem_insert_self x K
    obtain ⟨h, a, b, c⟩ := signedDegree_germ (u.localDiffeoAt _ q)
    obtain ⟨g, t, v, w, d⟩ := remove_regular_preimage u.continuous a.cont b.symm
      (fun z h => a.bijective.injective (h.trans ((u.northPreimage x).mpr q).symm |>.trans b.eq_of_nhds.symm))
      (U := ((K : Set twoSphere)ᶜ)) ((K.finite_toSet.isClosed).isOpen_compl.mem_nhds p)
    have e : LocalDiffeoAlong g K :=
      ⟨t, fun z y => (u.localDiffeoAt _ (Finset.mem_insert_of_mem y)).congrNear (v z (by simpa using y)),
        fun z => by
          constructor
          · intro a
            have := (u.northPreimage z).mp (w z a).1
            exact (Finset.mem_insert.mp this).resolve_left (w z a).2
          intro a
          rw [(v z (by simpa using a)).eq_of_nhds]
          exact (u.northPreimage z).mpr (Finset.mem_insert_of_mem a)⟩

    rw [d,←c, add_comm, ih e, Finset.sum_insert p]
    exact congr_arg _ (Finset.sum_congr rfl fun z a => congr_arg _ (orientationSign_congrNear _ _ (v z (by simpa using a))))

lemma coordinates_reverseSphere (x : twoSphere) : (splitLastAxis 2).equiv
    (reverseSphere x).val = (splitLastAxis 2).reflect.equiv x.val :=
   (splitLastAxis 2).equiv.apply_symm_apply _

lemma degree_flip : degree reverseSphere = -1 := by
 classical
 let p := splitLastAxis 2
 let f (x : twoSphere) := if 0 ≤ p.latitude x then x else reverseSphere x
 have k (x : twoSphere) : p.latitude (reverseSphere x) = -p.latitude x := congr_arg Prod.snd (coordinates_reverseSphere x)
 have c : Continuous p.latitude := continuous_iff_continuousAt.mpr fun _ => (p.smoothAt_latitude _).continuousAt
 have u : Continuous f :=
    continuous_id.if_le (diffeo_sphereIsometry _).cont continuous_const c
      (fun x d => (splitLastAxis 2).eq_of_split_eq x _ (Prod.ext (congr_arg Prod.fst (coordinates_reverseSphere x)).symm
         (show p.latitude x = p.latitude (reverseSphere x) from by rw [k,←d, neg_zero])))
 have h : f =ᶠ[𝓝 north] id :=
    (c.continuousAt.eventually (eventually_gt_nhds
      (show 0 < p.latitude north from by change 0<p.latitude p.pole; simp))).mono fun _ h => ite_eq_left h.le
 have i : f =ᶠ[𝓝 south] reverseSphere :=
    (c.continuousAt.eventually (eventually_lt_nhds
      (show p.latitude south < 0 from by change p.latitude p.reflect.pole<0; simp))).mono fun _ h => ite_eq_right h.not_ge
 have m : LocalDiffeoAlong f {north, south} := by
   refine ⟨u,?_,?_⟩
   · intro _ d
     simp only [Finset.mem_insert, Finset.mem_singleton] at d
     rcases d with (rfl|rfl)
     · exact (LocalDiffeoAt.id _).congrNear h
     exact (inverseGerms_sphereIsometry _ _).localDiffeoAt.congrNear i
   intro x
   change f x = p.pole ↔ _
   simp only [Finset.mem_insert, Finset.mem_singleton, north, south,
     ←(splitLastAxis 2).latitude_eq,←(splitLastAxis 2).latitude_min,←p.latitude_eq]
   unfold f
   split
   next d => exact (or_iff_left (show p.latitude x ≠ -1 from by linarith)).symm
   next d =>
     rw [k, neg_eq_iff_eq_neg]
     exact (or_iff_right (show p.latitude x ≠ 1 from by linarith)).symm
 have v : degree f = 0 := degree_eq_zero_of_omitted_point u <| show ∀ x, f x ≠ south from by
    intro x
    apply mt p.latitude_min.mpr
    unfold f; split
    · linarith
    rw [k]; linarith
 have r := m.degree_eq_sum_signedDegrees
 simp only [v, Finset.sum_pair north_ne_south, localSign,
    orientationSign_congrNear sphereOrientation sphereOrientation h, orientationSign_congrNear sphereOrientation sphereOrientation i, orientationSign_id] at r
 rw [show orientationSign sphereOrientation sphereOrientation reverseSphere south = -1 from localSign_reverseSphere _, signedDegree, signedDegree,
   ite_eq_left rfl, ite_eq_right (by decide)] at r
 linarith

lemma signedDegree_eq (u : ℤˣ) : signedDegree u = (u : ℤ) := by
 rcases Int.units_eq_one_or u with rfl|rfl <;> simp [signedDegree, degree_flip, show (-1 : ℤˣ) ≠ 1 by decide]

lemma LocalDiffeoAlong.degree_eq_sum_localSigns {K} (u : LocalDiffeoAlong f K) :
    degree f = ∑ x ∈ K, (localSign f x : ℤ) := by simp [u.degree_eq_sum_signedDegrees, signedDegree_eq]

lemma degree_of_unique_preimage {x} (c : Continuous f)
    (b : ∀ z, f z = north ↔ z = x)
    (a : LocalDiffeoAt f x) :
    degree f = (localSign f x : ℤ) := by
 classical
 simpa using (LocalDiffeoAlong.degree_eq_sum_localSigns (f := f) (K := {x}) ⟨c,
    by simp only [Finset.mem_singleton]; rintro _ rfl; exact a,
    by simp [b]⟩)

lemma degree_homotopicOn {g} (v : HomotopicOn f g univ univ) :
    degree f = degree g := by rw [degree, degree, sphereClass, sphereClass, inducedMapH₂_homotopicOn v]

lemma degree_sphere_isometry (t : euclidean 3 ≃ₗᵢ[ℝ] euclidean 3) :
    degree (sphereIsometry t) = (detSign (t.toContinuousLinearEquiv:euclidean 3→L[ℝ]euclidean 3) :ℤ) := by
 obtain ⟨x, v⟩ := (diffeo_sphereIsometry t).bijective.surjective north
 exact (degree_of_unique_preimage (diffeo_sphereIsometry t).cont
    (fun _ => by rw [←v, (diffeo_sphereIsometry t).bijective.injective.eq_iff]) (inverseGerms_sphereIsometry t x).localDiffeoAt).trans (by rw [localSign, orientationSign_sphereIsometry])

end DifferentialTopology.Handles

end

end

end OAI
