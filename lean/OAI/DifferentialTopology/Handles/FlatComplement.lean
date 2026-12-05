module

public import OAI.DifferentialTopology.Handles.ResolvedStage
public import OAI.DifferentialTopology.Handles.AssembleSurface

/-! Construction of a framed stage from a complementary disk. -/

namespace OAI

@[expose] public section

open Set Function Filter Topology TopologicalSpace Metric Module
open scoped ContDiff
set_option autoImplicit false
noncomputable section
namespace DifferentialTopology.Handles

variable {f : modelSphere → complexTwoSpace} {U : Set complexTwoSpace}

lemma immersionWithDoublePoints_of_generalPosition {g : modelSphere → complexTwoSpace}
    {L : Set modelSphere}
    (k : EmbeddingOn g univ)
    (r : complementaryDisk ⊆ L)
    (v : MapsTo g complementaryDisk Uᶜ)
    (h : FixedFirstJet f g L)
    (m : MapsTo f openHemisphere U)
    (w : GeneralPosition f univ L ∅) :
   ImmersionWithDoublePoints f := by
 have d (x y) (n : x ≠ y) (e : f x = f y) : x ∉ L ∨ y ∉ L := by
   rw [or_iff_not_imp_left, Classical.not_not]
   exact fun p q => n (k.injOn trivial trivial ((h.eqOn p).symm.trans (e.trans (h.eqOn q))))
 have a (x y) (n : x ≠ y) (e : f x = f y) : TransverseAt f f x y := by
   rcases d x y n e with p|q
   · exact w.transversePairs _ trivial _ trivial p n (by rw [localDim_modelSphere, localDim_modelSphere, localDim_complexTwoSpace]) e
   exact (w.transversePairs _ trivial _ trivial q n.symm (by rw [localDim_modelSphere, localDim_modelSphere, localDim_complexTwoSpace]) e.symm).swap
 refine ⟨fun x =>?_, fun x y n e => ⟨?_, a x y n e, fun z p =>?_⟩⟩
 · by_cases u:x∈L
   · exact h.immersionAt u (k.immersionAt x trivial)
   exact w.immersive _ trivial u (by rw[localDim_modelSphere, localDim_complexTwoSpace])

 · by_contra b
   have i : x ∈ complementaryDisk := b
   have u : y ∈ openHemisphere := by
     by_contra j; exact ((d _ _ n e).resolve_left (not_not.mpr (r i))) (r j)
   exact v i (h.eqOn (r i) ▸ (e.symm ▸ m u))
 by_contra! q
 rcases d _ _ n e with u|u
 · exact w.avoidsTriples _ trivial _ trivial _ trivial u n (Ne.symm q.1)
       (by rw [localDim_modelSphere, localDim_modelSphere, localDim_modelSphere, localDim_complexTwoSpace]; decide)
       (a _ _ (Ne.symm q.2) (p.trans e).symm) e
 exact w.avoidsTriples _ trivial _ trivial _ trivial u n.symm (Ne.symm q.2)
      (by rw[localDim_modelSphere, localDim_modelSphere, localDim_modelSphere, localDim_complexTwoSpace]; decide)
      (a _ _ (Ne.symm q.1) p.symm) e.symm

theorem exists_stage_from_complementary_disk {r : ℝ} (d : 0<r) (u : r<1)
    (a : EmbeddingOn f univ) (o : IsOpen U)
    (extn : MapsTo f complementaryDisk Uᶜ)
    (live : ∀ z : ℂ, r ≤‖z‖→‖z‖<1 → f (splitSphere.stereographic z) ∈ U)
    (l : TrivialBoundaryTransport U (fun v => f (splitSphere.stereographic (r • v.val)) ))
    (m : StageType)
    {j : modelSphere× ℂ → complexTwoSpace}
    (h :∀ x ∈ complementaryDisk, ThickeningAt j f x)
    (k : HasNullFrameLoop (j ∘ Prod.map splitSphere.stereographic id)) :
   ∃ z : TowerStage m, SameBoundaryGerm z.surface.attachingBoundary.chart (j ∘ Prod.map splitSphere.stereographic id) ∧ z.interiorSupport ⊆ U := by
 obtain ⟨b, t⟩ := l.exists_spanningDisk
 let K := splitSphere.stereographic '' closedDisk r
 let L := (splitSphere.stereographic '' ball 0 r)ᶜ
 have ck : IsCompact K := (isCompact_closedDisk _).image_of_continuousOn
      (splitSphere.diffeoOn_stereographic.cont.mono (subset_univ _))
 have cL : IsCompact L := ((splitSphere.diffeoOn_stereographic.mono (subset_univ _)).image
      isOpen_ball).isClosed_compl.isCompact
 have v : K ⊆ openHemisphere := image_mono (closedBall_subset_ball u)
 have y : complementaryDisk ⊆ Kᶜ := compl_subset_compl.mpr v
 have x : Kᶜ ⊆ L := compl_subset_compl.mpr (image_mono ball_subset_closedBall)

 let p (z) := r⁻¹ • splitSphere.projection z
 have mag (z : ℂ) :‖p (splitSphere.stereographic z)‖=‖z‖ /r := by
    dsimp only [p]; rw [splitSphere.projection_stereographic, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr d), div_eq_inv_mul]
 have g : MapsTo p K closedUnitDisk := by
    rintro _ ⟨z, i, rfl⟩
    rw[mem_closedUnitDisk_iff, mag, div_le_one d]
    exact closedDisk_mem.mp i
 obtain ⟨c, w, a1, b1⟩ := glued cL.isClosed ck.isClosed
       (a.cont.mono (subset_univ _))
       (t.continuousOn.comp (show ContinuousOn p _ from by
          rintro _ ⟨z, e, rfl⟩
          have := (splitSphere.inverseGerms_stereographic z).inverseSmoothAt.continuousAt
          unfold p
          exact ((continuousAt_const (y := r⁻¹)).smul this).continuousWithinAt) g) (by
         rintro _ ⟨i, z, e, rfl⟩
         have n :‖p (splitSphere.stereographic z)‖= 1 := by
            rw [mag, div_eq_one_iff_eq d.ne']
            exact (closedDisk_mem.mp e).eq_or_lt.resolve_right fun m =>
               i (mem_image_of_mem _ (mem_ball_zero_iff.mpr m))
         have q := congrFun t.boundary_eq (⟨_, mem_sphere_zero_iff_norm.mpr n⟩ : unitCircle)
         have e': r • p (splitSphere.stereographic z) = z := by dsimp only [p]; rw [splitSphere.projection_stereographic, smul_inv_smul₀ d.ne']
         conv => lhs; rw [←e']
         exact q.symm)

 have hv : univ ⊆ L ∪ K := fun z _ => or_iff_not_imp_right.mpr (fun h => x h)
 obtain ⟨e, ⟨k1, t1⟩, m1⟩ := (generalPosition_position isCompact_univ cL Set.countable_empty
        (w.mono hv) (fun z _ => a.smoothAt z trivial)
        (a1.symm.mono inter_subset_left)).and_eventually
        (compactOpenNhds_open ck (subset_univ _) o
           (show MapsTo c K U from fun z u => (b1 u) ▸ t.mapsTo (g u))) |>.exists
 have x1 : MapsTo e openHemisphere U := by
    rintro _ ⟨z, n, rfl⟩
    by_cases t : splitSphere.stereographic z ∈ K
    · exact m1 t
    rw[k1.eqOn (x t)]
    exact live _ (le_of_not_gt fun d => t ⟨_, closedDisk_mem.mpr d.le, rfl⟩) (mem_ball_zero_iff.mp n)
 exact (immersionWithDoublePoints_of_generalPosition a (y.trans x) extn k1 x1 t1).stage x1 o m
      (fun z u => (h z u).first
        ((ck.isClosed.isOpen_compl.eventually_mem (y u)).mono fun _ v => (k1.eqOn (x v)).symm)) k

end DifferentialTopology.Handles
end
end
end OAI

namespace OAI

@[expose] public section

open Set Function Filter Topology TopologicalSpace Metric Module
open scoped ContDiff
set_option autoImplicit false
noncomputable section
namespace DifferentialTopology.Handles

abbrev complexLineTimesReal := ℂ×ℝ

lemma exists_orientation_reversing_diffeomorphism (x : complexLineTimesReal) :
  ∃ (n : complexLineTimesReal → complexLineTimesReal), IsDiffeomorphism n ∧ orientationSign (.std _) (.std _) n x = -1 := by
 have s := diffeo_homothety (0 : complexLineTimesReal) (t := -1) (by norm_num)
 refine ⟨_, s,?_⟩
 rw[orientationSign_flat (s.localDiffeoAt x)]
 apply detSign_minus
 unfold ContinuousLinearMap.det
 erw[show ((differential (homothety 0 (-1)) x) : complexLineTimesReal→ₗ[ℝ]complexLineTimesReal)= (-1:ℝ) • LinearMap.id from
    LinearMap.ext fun _ => by unfold homothety; simp [differentialProc]; erw [tangentProjection_eq_id]; rfl]
 rw [LinearMap.det_smul]
 norm_num

lemma straighten_by_diffeomorphism {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
 [FiniteDimensional ℝ E] {x : E} {f : E → E} {K : Set E}
 (c : Convex ℝ K) (k : IsCompact K) (m : x ∈ K)
 (s : DiffeoOn f K)
 (j :∃ (n : E → E), IsDiffeomorphism n ∧ orientationSign (.std _) (.std _) n (f x) = -1) :
 ∃r:E→E, IsDiffeomorphism r ∧ r ∘ f =ᶠ[𝓝ˢ K]id :=by
 have e :∃ n : E → E, IsDiffeomorphism n ∧ orientationSign (.std _) (.std _) (n ∘ f) x = 1 := by
   rcases detSign_split (s.localDiffeoAt _ m).iso with e|e
   · exact ⟨_, IsDiffeomorphism.identity _, by simp [orientationSign_flat (s.localDiffeoAt _ m), e.1]⟩
   obtain ⟨n, h, p⟩ := j
   exact ⟨_, h, by
     rw[orientationSign_join (.std _) (.std _) (.std _) (s.localDiffeoAt _ m) (h.localDiffeoAt _),
       orientationSign_flat (s.localDiffeoAt _ m), e.1, p]; decide⟩

 obtain ⟨n, h, p⟩ := e
 have b := s.join (h.diffeoOn univ) (mapsTo_univ ..)
 obtain ⟨u, r, _, q⟩ := move_starConvex k (c.starConvex m) m b (.id _)
   isPreconnected_univ (univ_mem) (mapsTo_univ ..) (mapsTo_univ ..) (.std E)
   (by rw[←orientationSign_read _ (b.localDiffeoAt _ m),←orientationSign_read _ (LocalDiffeoAt.id x), p, orientationSign_id])
 exact ⟨_, h.join r.diffeo, q⟩

lemma exists_flat_sphere :
  ∃ p : modelSphere → complexLineTimesReal, EmbeddingOn p univ ∧
     p ∘ splitSphere.stereographic =ᶠ[𝓝ˢ closedUnitDisk] (fun z=>(z,0)):=by
 let u : modelSphere → complexLineTimesReal := splitSphere.equiv ∘ Subtype.val
 have k : EmbeddingOn u univ :=
   (show EmbeddingOn (Subtype.val : modelSphere → _) univ from ⟨fun x _ => (leftInverseGerm_radialDirection x).immersionAt,
     Subtype.val_injective.injOn⟩).join
    (show EmbeddingOn (⇑splitSphere.equiv) univ from ⟨fun _ _ => (LocalDiffeoAt.lin ..).toImmersionAt, splitSphere.equiv.injective.injOn⟩)
    (mapsTo_univ ..)

 let f : complexLineTimesReal → complexLineTimesReal := splitSphere.equiv ∘ fromPolar ∘ Prod.map splitSphere.stereographic (· + 1)
 let A := closedUnitDisk ×ˢ ({0} : Set ℝ)

 have h (x : ℂ) : f (x, 0) = u (splitSphere.stereographic x) := by simp [f, u, fromPolar]
 have v : DiffeoOn f A := by
   constructor
   · rintro ⟨x, _⟩ ⟨_, rfl⟩
     have a : LocalDiffeoAt (Prod.map splitSphere.stereographic (·+1)) (x, (0 : ℝ)) := LocalDiffeoAt.prodMap
       (splitSphere.diffeoOn_stereographic.localDiffeoAt _ trivial) (InverseGerms.translate _ _).localDiffeoAt
     exact a.join ((localDiffeoAt_fromPolar (by simp)).join (LocalDiffeoAt.lin ..))
   rintro ⟨x, _⟩ ⟨_, rfl⟩ ⟨y, _⟩ ⟨_, rfl⟩ e
   rw[h, h] at e
   exact Prod.ext (splitSphere.stereographic_inj (k.injOn trivial trivial e)) rfl

 obtain ⟨r, s, d⟩ := straighten_by_diffeomorphism
   (K := A) ((convex_closedBall _ _).prod (convex_singleton 0))
   (isCompact_closedUnitDisk.prod isCompact_singleton)
   (show ((0, 0) : complexLineTimesReal) ∈ A from ⟨by simp, rfl⟩) v (exists_orientation_reversing_diffeomorphism _)
 refine ⟨r ∘ u, k.join (s.diffeoOn univ).embeddingOn (mapsTo_univ ..),?_⟩
 apply eventually_nhdsSet_iff_forall.mpr
 intro x i
 filter_upwards[
    (continuousAt_id.prodMk continuousAt_const).eventually
      (d.filter_mono (nhds_le_nhdsSet (show (x, 0) ∈ A from ⟨i, rfl⟩)))]
    with v e
 exact (congrArg r (h v)).symm.trans e

/-- A sphere extending closedUnitDisk and contained in the hyperplane. -/
lemma exists_flat_sphere_in_hyperplane :
  ∃ J : modelSphere → complexTwoSpace, EmbeddingOn J univ ∧
    J ∘ splitSphere.stereographic=ᶠ[𝓝ˢ closedUnitDisk] (fun z=>(z,0)) ∧
    ∀ x, (J x).2.re = 0 := by
 obtain ⟨p, k, h⟩ := exists_flat_sphere
 let g : complexLineTimesReal → complexTwoSpace := fun y => (y.1, toComplex 0 y.2)
 let q : complexTwoSpace → complexLineTimesReal := fun x => (x.1, x.2.im)
 have s (x : complexLineTimesReal) : LeftInverseGerm g q x :=
   ⟨by unfold g; fun_prop, by unfold q; fun_prop,
      Eventually.of_forall fun y => rfl⟩
 refine ⟨g ∘ p,
    k.join (show EmbeddingOn g univ from
      ⟨fun x _ => (s x).immersionAt, (show LeftInverse q g from fun _ => rfl).injective.injOn⟩)
      (mapsTo_univ ..),?_, fun _ => rfl⟩
 filter_upwards[h] with x e
 exact (congrArg g e).trans (by simp [g])

lemma contractible_stereographic_disk :∃ x ∈ splitSphere.stereographic '' closedUnitDisk,
    HomotopicOn (fun _ => x) id (splitSphere.stereographic '' closedUnitDisk) (splitSphere.stereographic '' closedUnitDisk) := by
 let K := splitSphere.stereographic '' closedUnitDisk
 have z : (0 : ℂ) ∈ closedUnitDisk := by simp
 refine ⟨_, mem_image_of_mem _ z,?_⟩
 exact (((homotopicOn_star ((convex_closedBall 0 1).starConvex z)).join
    (splitSphere.diffeoOn_stereographic.cont.mono (subset_univ _)) (mapsTo_image splitSphere.stereographic closedUnitDisk)).comp
    (h := splitSphere.projection) (S := K)
    (by rintro _ ⟨_, _, rfl⟩; exact (splitSphere.inverseGerms_stereographic _).inverseSmoothAt.continuousAt.continuousWithinAt)
    (by rintro _ ⟨_, w, rfl⟩; rwa [(splitSphere.inverseGerms_stereographic _).leftInverse_apply])
    (mapsTo_empty _ ∅)).congrNear (fun _ _ => rfl)
    (by rintro _ ⟨_, _, rfl⟩; simp)

lemma stereographic_frame {f : modelSphere → complexTwoSpace} {t : ambientSelfMap}
  (a : EmbeddingOn f univ) (k :∀ z ∈ closedUnitDisk, ThickeningAt t (f ∘ splitSphere.stereographic) z) :
  ∃ j : modelSphere × ℂ → complexTwoSpace, (∀ x, ThickeningAt j f x) ∧
    SameBoundaryGerm (j ∘ Prod.map splitSphere.stereographic id) t := by
 obtain ⟨v, s⟩ := exists_thickening modelOrientation a
 let h := t ∘ Prod.map splitSphere.projection id

 have q (y) (i : y ∈ splitSphere.stereographic '' closedUnitDisk) : ThickeningAt h f y := by
   obtain ⟨x, d, rfl⟩ := i
   have c := (splitSphere.inverseGerms_stereographic x).flip
   refine ⟨(c.localDiffeoAt.prodMap (LocalDiffeoAt.id (0 : ℂ))).join
     (by simpa using (k x d).localDiffeoAt),?_⟩
   have u := c.smoothAt.continuousAt.eventually ((show ThickeningAt t (f ∘ splitSphere.stereographic) (splitSphere.projection (splitSphere.stereographic x))
      from by simpa using k x d).agreesOnZero)
   exact EventuallyEq.trans u (c.leftInverseNear.fun_comp f)
 obtain ⟨x, n, l⟩ := contractible_stereographic_disk
 obtain ⟨m, b, r, _⟩ := thickeningAt_handle isCompact_univ (fun x _ => s x)
    (isCompact_closedUnitDisk.image_of_continuousOn (splitSphere.diffeoOn_stereographic.cont.mono (subset_univ _))) q
    ((q x n).invert (s x)) (by rw[inter_univ]; exact homotopicOn_frameTransition (fun x _ => s x) q n l ((q x n).invert (s x)) rfl)
 refine ⟨m, fun z => b z trivial, eventually_nhdsSet_iff_forall.mpr ?_⟩
 rintro _ ⟨x, rfl⟩
 exact ((r _ (mem_image_of_mem _ (mem_closedUnitDisk_iff.mpr (mem_unitCircleSet.mp x.property).le))).comp_tendsto
    ((splitSphere.smoothAt_stereographic _).split (SmoothAt.id (0 : ℂ))).continuousAt).trans <|
     Eventually.of_forall (fun _ => congrArg t (Prod.ext (splitSphere.projection_stereographic _) rfl))

end DifferentialTopology.Handles

end

end

end OAI
