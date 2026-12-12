import OAI.Geometry.DifferentialTopology.Surgery.GluingStages

/-!
Realize a grope stage by a thickened disk in the complement of prescribed sets while keeping its
boundary framing.
-/

namespace OAI.Geometry.DifferentialTopology.Surgery

open Set Function Filter _root_.Topology TopologicalSpace Metric Module
open scoped ContDiff

noncomputable section

variable {f : SphereModel→ComplexPlanePair} {U : Set ComplexPlanePair}

lemma ordinary_of_generalPosition {g : SphereModel→ComplexPlanePair} {L : Set SphereModel}
    (k : InjectiveImmersionOn g univ)
    (r : oppositeHemisphere ⊆ L)
    (v : MapsTo g oppositeHemisphere Uᶜ)
    (h : AgreesToFirstOrder f g L)
    (m : MapsTo f openHemisphere U)
    (w : GeneralPosition f univ L ∅) :
   OrdinaryImmersion f := by
 have d(x y)(n : x ≠ y)(e : f x = f y) : x ∉ L ∨ y ∉ L := by
   rw [or_iff_not_imp_left, Classical.not_not]
   exact fun p q => n (k.inj trivial trivial ((h.eqOn p).symm.trans (e.trans (h.eqOn q))))
 have a(x y)(n : x ≠ y)(e : f x = f y) : TransverseAt f f x y := by
   rcases d x y n e with p|q
   · exact w.transverse_self _ trivial _ trivial p n
       (by rw [localDim_sphereModel, localDim_sphereModel, complexPlanePair_localDim]) e
   exact (w.transverse_self _ trivial _ trivial q n.symm
       (by rw [localDim_sphereModel, localDim_sphereModel, complexPlanePair_localDim]) e.symm).swap
 refine ⟨fun x => ?_, fun x y n e => ⟨?_, a x y n e, fun z p => ?_⟩⟩
 · by_cases u : x ∈ L
   · exact h.immersionAt u (k.immersionAt x trivial)
   exact w.immersion _ trivial u (by rw[localDim_sphereModel, complexPlanePair_localDim])

 · by_contra b
   have i : x ∈ oppositeHemisphere := b
   have u : y ∈ openHemisphere := by
     by_contra j; exact ((d _ _ n e).resolve_left (not_not.mpr (r i))) (r j)
   exact v i (h.eqOn (r i) ▸ (e.symm ▸ m u))
 by_contra! q
 rcases d _ _ n e with u|u
 · exact w.no_triple _ trivial _ trivial _ trivial u n (Ne.symm q.1)
       (by rw [localDim_sphereModel, localDim_sphereModel, localDim_sphereModel, complexPlanePair_localDim];decide)
       (a _ _ (Ne.symm q.2) (p.trans e).symm) e
 exact w.no_triple _ trivial _ trivial _ trivial u n.symm (Ne.symm q.2)
      (by rw[localDim_sphereModel, localDim_sphereModel, localDim_sphereModel, complexPlanePair_localDim];decide)
      (a _ _ (Ne.symm q.1) p.symm) e.symm

theorem exists_gropeStage {r : ℝ} (d : 0 < r) (u : r < 1)
    (a : InjectiveImmersionOn f univ)(o : IsOpen U)
    (extn : MapsTo f oppositeHemisphere Uᶜ)
    (live : ∀z : ℂ, r ≤ ‖z‖→‖z‖ < 1→ f (complexSplit.invStereo z) ∈ U)
    (l : BoundsIn U (fun v => f (complexSplit.invStereo (r • v.val)) ))
    (m : StageKind)
    {j : SphereModel× ℂ→ComplexPlanePair}
    (h : ∀x ∈ oppositeHemisphere, ThickeningAt j f x)
    (k : Untwisted (j∘Prod.map complexSplit.invStereo id)) :
   ∃z : GropeStage m, AgreesNearCircle z.surface.root.chart (j∘Prod.map complexSplit.invStereo id) ∧
     z.offRoot ⊆ U := by
 obtain ⟨b, t⟩ := l.exists_diskFilling
 let K := complexSplit.invStereo '' complexDisk r
 let L := (complexSplit.invStereo '' ball 0 r)ᶜ
 have ck : IsCompact K := (isCompact_complexDisk _).image_of_continuousOn
      (complexSplit.injectiveRegularOn_invStereo.cont.mono (subset_univ _))
 have cL : IsCompact L := ((complexSplit.injectiveRegularOn_invStereo.mono (subset_univ _)).image
      isOpen_ball).isClosed_compl.isCompact
 have v : K ⊆ openHemisphere := image_mono (closedBall_subset_ball u)
 have y : oppositeHemisphere ⊆ Kᶜ := compl_subset_compl.mpr v
 have x : Kᶜ ⊆ L := compl_subset_compl.mpr (image_mono ball_subset_closedBall)

 let p(z) := r⁻¹ • complexSplit.stereo z
 have mag(z : ℂ) : ‖p (complexSplit.invStereo z)‖ = ‖z‖ /r := by
    dsimp only [p]; rw [complexSplit.stereo_invStereo, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr d), div_eq_inv_mul]
 have g : MapsTo p K closedUnitDisk := by
    rintro _ ⟨z, i, rfl⟩
    rw[mem_closedUnitDisk, mag, div_le_one d]
    exact complexDisk_mem.mp i
 obtain ⟨c, w, a1, b1⟩ := glue_continuousOn cL.isClosed ck.isClosed
       (a.cont.mono (subset_univ _))
       (t.continuousOn.comp (show ContinuousOn p _ from by
          rintro _ ⟨z, e, rfl⟩
          have := (complexSplit.smoothInverseAt_invStereo z).smooth_inverse.cont
          unfold p
          exact ((continuousAt_const (y:=r⁻¹)).smul this).continuousWithinAt) g) (by
         rintro _ ⟨i, z, e, rfl⟩
         have n : ‖p (complexSplit.invStereo z)‖ = 1 := by
            rw [mag, div_eq_one_iff_eq d.ne']
            exact (complexDisk_mem.mp e).eq_or_lt.resolve_right fun m =>
               i (mem_image_of_mem _ (mem_ball_zero_iff.mpr m))
         have q := congrFun t.boundary_eq (⟨_, mem_sphere_zero_iff_norm.mpr n⟩ : UnitCircle)
         have e':r • p (complexSplit.invStereo z)=z:=by dsimp only [p];rw [complexSplit.stereo_invStereo,smul_inv_smul₀ d.ne']
         conv => lhs;rw [←e']
         exact q.symm)

 have hv : univ ⊆ L∪K := fun z _ => or_iff_not_imp_right.mpr (fun h => x h)
 obtain ⟨e, ⟨k1, t1⟩, m1⟩ := (generalPosition_position isCompact_univ cL Set.countable_empty
        (w.mono hv) (fun z _ => a.smoothAt z trivial)
        (a1.symm.mono inter_subset_left)).and_eventually
        (compactOpenNhds_open ck (subset_univ _) o
           (show MapsTo c K U from fun z u => (b1 u) ▸ t.mapsTo (g u))) |>.exists
 have x1 : MapsTo e openHemisphere U := by
    rintro _ ⟨z, n, rfl⟩
    by_cases t : complexSplit.invStereo z ∈ K
    · exact m1 t
    rw[k1.eqOn (x t)]
    exact live _ (le_of_not_gt fun d => t ⟨_, complexDisk_mem.mpr d.le, rfl⟩)
      (mem_ball_zero_iff.mp n)
 exact (ordinary_of_generalPosition a (y.trans x) extn k1 x1 t1).gropeStage x1 o m
      (fun z u=>(h z u).first
        ((ck.isClosed.isOpen_compl.eventually_mem (y u)).mono fun _ v => (k1.eqOn (x v)).symm)) k

end

end OAI.Geometry.DifferentialTopology.Surgery

namespace OAI.Geometry.DifferentialTopology.Surgery

open Set Function Filter _root_.Topology TopologicalSpace Metric Module
open scoped ContDiff

noncomputable section

abbrev ComplexLineHeight := ℂ×ℝ

private lemma exists_reversing_diffeomorphism (x : ComplexLineHeight) :
  ∃(n : ComplexLineHeight→ComplexLineHeight), IsDiffeomorphism n ∧ localSign (.std _) (.std _) n x =
    -1 := by
 have s := isDiffeomorphism_homothety (0 : ComplexLineHeight) (t := -1) (by norm_num)
 refine ⟨_, s, ?_⟩
 rw[localSign_euclideanRetract (s.regularAt x)]
 apply detSign_minus
 unfold ContinuousLinearMap.det
 erw[show ((ambientDeriv (homothety 0 (-1)) x) : ComplexLineHeight→ₗ[ℝ]ComplexLineHeight) =
     (-1 : ℝ) • LinearMap.id from
    LinearMap.ext fun _=>by unfold homothety; simp [ambientDerivProc]; erw [tangentProj_euclidean];rfl]
 rw [LinearMap.det_smul]
 norm_num

private lemma smooth_flatten {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
 [FiniteDimensional ℝ E] {x : E}{f : E→E}{K : Set E}
 (c : Convex ℝ K)(k : IsCompact K)(m : x ∈ K)
 (s : InjectiveRegularOn f K)
 (j : ∃(n : E→E), IsDiffeomorphism n ∧ localSign (.std _) (.std _) n (f x) = -1) :
 ∃r : E→E, IsDiffeomorphism r ∧ r ∘ f =ᶠ[𝓝ˢ K]id := by
 have e : ∃n : E→E, IsDiffeomorphism n ∧ localSign (.std _) (.std _) (n ∘ f) x = 1 := by
   rcases detSign_split (s.regularAt _ m).invertible with e|e
   · exact ⟨_, IsDiffeomorphism.id _, by simp [localSign_euclideanRetract (s.regularAt _ m), e.1]⟩
   obtain ⟨n, h, p⟩ := j
   exact ⟨_, h, by
     rw[localSign_compWith (.std _) (.std _) (.std _) (s.regularAt _ m) (h.regularAt _),
       localSign_euclideanRetract (s.regularAt _ m), e.1, p];decide⟩

 obtain ⟨n, h, p⟩ := e
 have b := s.compWith (h.injectiveRegularOn univ) (mapsTo_univ ..)
 obtain ⟨u, r, _, q⟩ := isotopicOn_star_of_sign k (c.starConvex m) m b (.id _)
   isPreconnected_univ (univ_mem) (mapsTo_univ ..) (mapsTo_univ ..) (.std E)
   (by rw[←localSign_read _ (b.regularAt _ m), ←localSign_read _ (RegularAt.id x), p, localSign_id])
 exact ⟨_, h.compWith r.isDiffeomorphism, q⟩

private lemma euclideanRetract_sphere :
  ∃p : SphereModel→ComplexLineHeight, InjectiveImmersionOn p univ ∧
     p ∘ complexSplit.invStereo =ᶠ[𝓝ˢ closedUnitDisk] (fun z => (z, 0)) := by
 let u : SphereModel→ComplexLineHeight := complexSplit.lin ∘ Subtype.val
 have k : InjectiveImmersionOn u univ :=
   (show InjectiveImmersionOn (Subtype.val : SphereModel→_) univ from ⟨fun x _ => (smoothLeftInverseAt_sphere x).immersionAt,
     Subtype.val_injective.injOn⟩).compWith
    (show InjectiveImmersionOn (⇑complexSplit.lin) univ from ⟨fun _ _ => (RegularAt.lin ..).toImmersionAt, complexSplit.lin.injective.injOn⟩)
    (mapsTo_univ ..)

 let f : ComplexLineHeight→ComplexLineHeight :=
   complexSplit.lin ∘ ofPolar ∘ Prod.map complexSplit.invStereo (· + 1)
 let A := closedUnitDisk ×ˢ ({0} : Set ℝ)

 have h(x:ℂ) : f (x,0)=u (complexSplit.invStereo x):=by simp [f,u,ofPolar]
 have v : InjectiveRegularOn f A := by
   constructor
   · rintro ⟨x, _⟩ ⟨_, rfl⟩
     have a : RegularAt (Prod.map complexSplit.invStereo (·+1)) (x, (0 : ℝ)) := RegularAt.prodMap
       (complexSplit.injectiveRegularOn_invStereo.regularAt _ trivial) (SmoothInverseAt.add_const _ _).regularAt
     exact a.compWith ((regularAt_ofPolar (by simp)).compWith (RegularAt.lin ..))
   rintro ⟨x, _⟩ ⟨_, rfl⟩ ⟨y, _⟩ ⟨_, rfl⟩ e
   rw[h, h] at e
   exact Prod.ext (complexSplit.invStereo_inj (k.inj trivial trivial e)) rfl

 obtain ⟨r, s, d⟩ := smooth_flatten
   (K := A) ((convex_closedBall _ _).prod (convex_singleton 0))
   (isCompact_closedUnitDisk.prod isCompact_singleton)
   (show ((0, 0) : ComplexLineHeight) ∈ A from ⟨by simp, rfl⟩) v (exists_reversing_diffeomorphism _)
 refine ⟨r ∘ u, k.compWith (s.injectiveRegularOn univ).toInjectiveImmersionOn (mapsTo_univ ..), ?_⟩
 apply eventually_nhdsSet_iff_forall.mpr
 intro x i
 filter_upwards[
    (continuousAt_id.prodMk continuousAt_const).eventually
      (d.filter_mono (nhds_le_nhdsSet (show (x, 0) ∈ A from ⟨i, rfl⟩)))]
    with v e
 exact (congrArg r (h v)).symm.trans e

lemma level_sphere :
  ∃J : SphereModel→ComplexPlanePair, InjectiveImmersionOn J univ ∧
    J ∘ complexSplit.invStereo=ᶠ[𝓝ˢ closedUnitDisk] (fun z => (z, 0)) ∧
    ∀x, (J x).2.re = 0 := by
 obtain ⟨p, k, h⟩ := euclideanRetract_sphere
 let g : ComplexLineHeight→ComplexPlanePair := fun y => (y.1, complexMk 0 y.2)
 let q : ComplexPlanePair→ComplexLineHeight := fun x => (x.1, x.2.im)
 have s (x : ComplexLineHeight) : SmoothLeftInverseAt g q x :=
   ⟨by unfold g;fun_prop, by unfold q;fun_prop,
      Eventually.of_forall fun y => rfl⟩
 refine ⟨g ∘ p,
    k.compWith (show InjectiveImmersionOn g univ from
      ⟨fun x _ => (s x).immersionAt, (show LeftInverse q g from fun _ => rfl).injective.injOn⟩)
      (mapsTo_univ ..), ?_, fun _ => rfl⟩
 filter_upwards[h] with x e
 exact (congrArg g e).trans (by simp [g])

lemma closedUnitDisk_contraction : ∃x ∈ complexSplit.invStereo '' closedUnitDisk,
    DifferentialTopology.HomotopicOn (fun _ => x) id (complexSplit.invStereo '' closedUnitDisk)
      (complexSplit.invStereo '' closedUnitDisk) := by
 let K := complexSplit.invStereo '' closedUnitDisk
 have z:(0:ℂ)∈closedUnitDisk:=by simp
 refine ⟨_, mem_image_of_mem _ z, ?_⟩
 exact (((homotopicOn_of_starConvex ((convex_closedBall 0 1).starConvex z)).compWith
    (complexSplit.injectiveRegularOn_invStereo.cont.mono (subset_univ _)) (mapsTo_image complexSplit.invStereo closedUnitDisk)).comp
    (h := complexSplit.stereo) (S := K)
    (by rintro _ ⟨_, _, rfl⟩;exact (complexSplit.smoothInverseAt_invStereo _).smooth_inverse.cont.continuousWithinAt)
    (by rintro _ ⟨_, w, rfl⟩;rwa [(complexSplit.smoothInverseAt_invStereo _).left_apply])
    (mapsTo_empty _ ∅)).congr (fun _ _ => rfl)
    (by rintro _ ⟨_, _, rfl⟩;simp)

lemma exists_thickening_with_boundary {f : SphereModel→ComplexPlanePair} {t : ChartMap}
  (a : InjectiveImmersionOn f univ)(k : ∀z ∈ closedUnitDisk, ThickeningAt t
      (f ∘ complexSplit.invStereo) z) :
  ∃j : SphereModel × ℂ→ComplexPlanePair, (∀x, ThickeningAt j f x) ∧
    AgreesNearCircle (j ∘ Prod.map complexSplit.invStereo id) t := by
 obtain ⟨v, s⟩ := exists_global_thickening modelOrientation a
 let h := t ∘ Prod.map complexSplit.stereo id

 have q(y)(i : y ∈ complexSplit.invStereo '' closedUnitDisk) : ThickeningAt h f y := by
   obtain ⟨x, d, rfl⟩ := i
   have c := (complexSplit.smoothInverseAt_invStereo x).flip
   refine ⟨(c.regularAt.prodMap (RegularAt.id (0 : ℂ))).compWith
     (by simpa using (k x d).regularAt),?_⟩
   have u :=
     c.smoothAt.cont.eventually ((show ThickeningAt t (f ∘ complexSplit.invStereo)
           (complexSplit.stereo (complexSplit.invStereo x))
      from by simpa using k x d).restrict_zero)
   exact EventuallyEq.trans u (c.left.fun_comp f)
 obtain ⟨x, n, l⟩ := closedUnitDisk_contraction
 obtain ⟨m, b, r, _⟩ := thickeningAt_handle isCompact_univ (fun x _ => s x)
    (isCompact_closedUnitDisk.image_of_continuousOn (complexSplit.injectiveRegularOn_invStereo.cont.mono (subset_univ _))) q
    ((q x n).invert (s x)) (by rw[inter_univ];exact normalTransition_homotopic_const (fun x _ => s x) q n l ((q x n).invert (s x)) rfl)
 refine ⟨m, fun z => b z trivial, eventually_nhdsSet_iff_forall.mpr ?_⟩
 rintro _ ⟨x, rfl⟩
 exact ((r _ (mem_image_of_mem _ (mem_closedUnitDisk.mpr
         (mem_unitCircleSet.mp x.property).le))).comp_tendsto
    ((complexSplit.smoothAt_invStereo _).split (SmoothAt.id (0:ℂ))).cont).trans <|
     Eventually.of_forall (fun _ => congrArg t (Prod.ext (complexSplit.stereo_invStereo _) rfl))

end

end OAI.Geometry.DifferentialTopology.Surgery

namespace OAI.Geometry.DifferentialTopology.Surgery

open Set Function Filter _root_.Topology TopologicalSpace Metric Module
open scoped ContDiff

noncomputable section

structure FramedIncidentSheet (f : SphereModel→ComplexPlanePair) (χ t : ChartMap)
   (r : ℝ)(A L : Set ComplexPlanePair) : Prop where
  immersion : InjectiveImmersionOn f univ
  mapsTo : MapsTo f univ L
  slice_eq : ∀z ∈ closedUnitDisk, f (complexSplit.invStereo z) = χ (r • z, 0)
  avoids : ∀v ∈ A, 0 < v.2.re→χ v ∉ range f
  thickening : ∀z ∈ closedUnitDisk, ThickeningAt (t ∘ scaleBase r) (f ∘ complexSplit.invStereo) z

variable {χ t : ChartMap} {A L : Set ComplexPlanePair}

lemma exists_framedIncidentSheet
   (s : InjectiveRegularOn χ A)(o : A∈𝓝 (0 : ComplexPlanePair))
   (k : ThickeningAt t (coreDisk χ) (0 : ℂ))
   (h : L∈𝓝 (χ 0)) :
   ∀ᶠr in 𝓝[>] (0 : ℝ), ∃f, FramedIncidentSheet f χ t r A L := by
 obtain ⟨p, v, j, u⟩ := level_sphere
 have ca := s.regularAt _ (mem_of_mem_nhds o)
 let e(x) := x ∈ A ∧ χ x ∈ L
 have i := homothety_small (isCompact_univ.image_of_continuousOn v.cont)
    (show ∀ᶠx in 𝓝 (0 : ComplexPlanePair), e x from inter_mem o (ca.smoothAt.cont h))
 have n := homothety_small isCompact_closedUnitDisk k.eventually
 simp only [homothety, smul_zero, zero_add] at i n

 filter_upwards [i.filter_mono nhdsWithin_le_nhds, n.filter_mono nhdsWithin_le_nhds,
     self_mem_nhdsWithin]
   with r i n (d : 0 < r)
 have m(x) : e (r • p x) := i.self_of_nhdsSet _ (mem_image_of_mem _ trivial)
 let f := χ ∘ homothety (0 : ComplexPlanePair) r ∘ p

 have a(x):homothety (0:ComplexPlanePair) r (p x)=r • p x:=by simp [homothety]
 have b : MapsTo (homothety (0 : ComplexPlanePair) r ∘ p) univ A := by
   intro x _;rw[comp_apply, a];exact (m x).1

 have l : f∘complexSplit.invStereo=ᶠ[𝓝ˢ closedUnitDisk] (fun z => χ (r • z, 0)) := by
   filter_upwards[j] with z w
   change χ (homothety (0 : ComplexPlanePair) r ((p ∘ complexSplit.invStereo) z)) = _
   rw[w]
   simp [homothety]

 refine ⟨f, (v.compWith ((isDiffeomorphism_homothety _ d.ne').injectiveRegularOn
         univ).toInjectiveImmersionOn (mapsTo_univ ..)).compWith
    s.toInjectiveImmersionOn b, ?_, l.self_of_nhdsSet, ?_, ?_⟩
 · intro x _; unfold f;rw[comp_apply, comp_apply, a];exact (m x).2

 · rintro y t v ⟨x, u1⟩
   have g := s.inj (b (mem_univ x)) t u1
   rw[comp_apply, a] at g;rw[←g] at v
   simp [u] at v
 intro z kz
 have p := n.self_of_nhdsSet z kz
 refine ⟨(scaleBase_regularAt d.ne' _).compWith p.regularAt, ?_⟩
 apply EventuallyEq.trans _ ((l.symm).filter_mono (nhds_le_nhdsSet kz))
 exact p.restrict_zero.comp_tendsto (continuousAt_const.smul continuousAt_id)

lemma KillsNearbyLoops.boundsIn {X : Type}[TopologicalSpace X] {K V : Set X} {f : UnitCircle→X}
    (s : KillsNearbyLoops V K)(i : ContinuousInto f K) : BoundsIn V f := by
 obtain ⟨_, _, v, w, p⟩ := s
 exact ⟨i.mono (v.trans w), fun _ t => p _ t ((i.mono v).circleParam) (by simp [circleLoop])⟩

def meridianCylinder(r d : ℝ) (t : ℝ) (x : UnitCircle) : ComplexPlanePair :=
  (r • ((1/2 : ℝ) • x.val), ↑(t*d))

def sndAxis(r : ℝ) : ComplexPlanePair := (0, r)

@[simp] lemma sndAxis_zero : sndAxis 0 = 0 := by simp [sndAxis]

variable {d r : ℝ} {F : SphereModel→ComplexPlanePair} {M O U K V J N W : Set ComplexPlanePair}

lemma realize_stage_in_open (m : StageKind)
    (p : InjectiveImmersionOn F univ)
    {j : SphereModel× ℂ→ComplexPlanePair}
    (s : ∀x, ThickeningAt j F x)
    (k : AgreesNearCircle (j∘Prod.map complexSplit.invStereo id) (t∘scaleBase r))
    (o : IsOpen U)
    (u : MapsTo F oppositeHemisphere Uᶜ)
    (a : ∀z : ℂ, 1/2 ≤ ‖z‖→‖z‖ < 1→F (complexSplit.invStereo z) ∈ U)
    (c : ∀v ∈ timeInterval, ∀x, SmoothAt χ (meridianCylinder r d v x))
    (start : ∀x : UnitCircle, F (complexSplit.invStereo ((1/2 : ℝ) • x.val)) =
        χ (meridianCylinder r d 0 x))
    (rail : ∀v ∈ timeInterval, ∀x, χ (meridianCylinder r d v x) ∈ U)
    (hit : KillsNearbyLoops U (range (χ ∘ meridianCylinder r d 1))) :
   ∃z : GropeStage m, AgreesNearCircle z.surface.root.chart (t∘scaleBase r) ∧ z.offRoot ⊆ U := by

 have g:Continuous (fun q:ℝ×UnitCircle=>meridianCylinder r d q.1 q.2):=by unfold meridianCylinder;fun_prop
 let v := χ ∘ meridianCylinder r d 1
 have h :
     DifferentialTopology.HomotopicOn (fun x : UnitCircle => F (complexSplit.invStereo
           ((1/2 : ℝ) • x.val))) v univ U :=
  ⟨_, ⟨show ContinuousOn (χ ∘ fun q : ℝ×UnitCircle => meridianCylinder r d q.1 q.2) _
         from fun q y => ((c _ y.1 q.2).cont.comp (f := fun q : ℝ×UnitCircle => meridianCylinder r d q.1 q.2) g.continuousAt).continuousWithinAt,
     fun q y=>rail _ y.1 q.2, fun _ _=> (start _).symm,fun _ _=>rfl,by simp⟩⟩
 have b := BoundsIn.from h (hit.boundsIn ⟨continuousOn_univ.mp h.swap.cont, mem_range_self⟩)

 have P : DiskCap (j∘Prod.map complexSplit.invStereo id) univ := by
    refine ⟨?_, by simp⟩
    rintro ⟨x, _⟩ ⟨_, rfl⟩
    exact ((complexSplit.smoothInverseAt_invStereo _).regularAt.prodMap
        (RegularAt.id (0 : ℂ))).compWith (s _).regularAt
 obtain ⟨y, w, l⟩ := exists_gropeStage (r := 1/2) (by norm_num) (by norm_num) p o u a b m
    (fun x _ => s x) P.untwisted
 exact ⟨_, w.chain k, l⟩

namespace FramedIncidentSheet

lemma half_mem_disk (x : UnitCircle) :
   (1/2 : ℝ) • x.val ∈ closedUnitDisk := mem_closedUnitDisk.mpr (by rw[norm_smul, UnitSphere.unit];norm_num)

lemma exists_stage (m : StageKind)
    (l : FramedIncidentSheet F χ t r A L)
    (hd : 0 < d)(yr : 0 < r)
    (v : L ⊆ O)(u : IsOpen (O\M))
    (fa : ∀z : ℂ, z ≠ 0→‖z‖ < r→χ (z, 0) ∉ M)
    (g : J ⊆ O\M) (free : Disjoint J L)
    (pay : KillsNearbyLoops J (range (χ ∘ meridianCylinder r d 1)))
    (c : InjectiveRegularOn χ A)
    (safe : ∀y ∈ timeInterval, ∀x, meridianCylinder r d y x ∈ A ∧ χ (meridianCylinder r d y x) ∈ O)
    (wall : ∀z : ComplexPlanePair, z ∈ A→z.1 ≠ 0→0 < z.2.re→χ z ∉ M) :
   ∃z : GropeStage m, AgreesNearCircle z.surface.root.chart (t∘scaleBase r) ∧ z.offRoot ⊆ O\M := by
 let V := (O\M) \ (F '' oppositeHemisphere)
 have o : IsOpen V := u.sdiff
    (isCompact_oppositeHemisphere.image_of_continuousOn (l.immersion.cont.mono (subset_univ _))).isClosed
 have w : KillsNearbyLoops V (range (χ ∘ meridianCylinder r d 1)) :=
   pay.mono Subset.rfl (fun _ h => ⟨g h,
    by rintro ⟨_,_,rfl⟩;exact disjoint_left.mp free h (l.mapsTo (mem_univ _))⟩)

 have a (z : ℂ) (i : 1/2 ≤ ‖z‖)(b : ‖z‖ < 1) : F (complexSplit.invStereo z) ∈ V := by
    refine ⟨⟨v (l.mapsTo trivial), ?_⟩, ?_⟩
    · rw[l.slice_eq _ (mem_closedUnitDisk.mpr b.le)]
      exact fa _ (smul_ne_zero yr.ne' (norm_pos_iff.mp (by linarith)))
          (by rw[norm_smul,Real.norm_eq_abs, abs_of_pos yr]; simpa using
            mul_lt_mul_of_pos_left b yr)
    rintro ⟨q, h, e⟩
    rw[l.immersion.inj trivial trivial e] at h
    exact h (mem_image_of_mem _ (mem_ball_zero_iff.mpr b))
 have n (x : UnitCircle) :
     F (complexSplit.invStereo ((1/2 : ℝ) • x.val)) = χ (meridianCylinder r d 0 x) :=
    (l.slice_eq _ (half_mem_disk x)).trans (by simp [meridianCylinder])

 have rail : ∀y ∈ timeInterval, ∀x, χ (meridianCylinder r d y x) ∈ V := by
   intro y t x
   rcases t.1.eq_or_lt with q|q
   · subst y;rw[←n]
     exact a _ (by rw[norm_smul, UnitSphere.unit];norm_num)
          (by rw[norm_smul, UnitSphere.unit];norm_num)
   have p:0<(meridianCylinder r d y x).2.re:=by simp [meridianCylinder,q,hd]
   obtain ⟨b, e⟩ := safe y t x
   exact ⟨⟨e, wall _ b (smul_ne_zero yr.ne'
     (smul_ne_zero (show (1/2:ℝ)≠0 by norm_num) (UnitSphere.coe_ne_zero _))) p⟩,
      fun h => l.avoids _ b p (image_subset_range _ _ h)⟩

 obtain ⟨j, s, t⟩ := exists_thickening_with_boundary l.immersion l.thickening
 obtain ⟨z, h, k⟩ := realize_stage_in_open m l.immersion s t o
   (fun _ w t => t.2 (mem_image_of_mem _ w)) a
   (fun _ i x => c.smoothAt _ (safe _ i x).1) n rail w
 exact ⟨z, h, k.trans sdiff_subset⟩

end FramedIncidentSheet

def KillsLocalLoops (W K : Set ComplexPlanePair) (z : ComplexPlanePair) : Prop :=
   ∀T, IsOpen T→K ⊆ T→∃N∈𝓝 z, KillsNearbyLoops (T\W) (N\W)

theorem realize_stage_in_complement
    (m : StageKind)
    (c : InjectiveRegularOn χ A)(a : IsOpen A)
    (k : ThickeningAt t (coreDisk χ) 0)
    (wall : ∀z : ComplexPlanePair, z ∈ A→z.1 ≠ 0→0 < z.2.re→χ z ∉ W)
    (hd : 0 < d)
    (e : IsOpen O)
    (p : ∀s ∈ timeInterval, sndAxis (s*d) ∈ A ∧ χ (sndAxis (s*d)) ∈ O)
    (v : IsCompact K)(u : K ⊆ O)(h : χ 0 ∉ K)
    (pay : KillsLocalLoops W K (χ (sndAxis d))) :
    ∀ᶠr in 𝓝[>] (0 : ℝ),
      ∀M ⊆ W, IsOpen (O\M)→
        (∀z : ℂ, z ≠ 0→‖z‖ < r→χ (z, 0) ∉ M)→
        ∃z : GropeStage m, AgreesNearCircle z.surface.root.chart (t∘scaleBase r) ∧ z.offRoot ⊆
          O\M := by
 have o:(0:ComplexPlanePair)∈A∧χ 0∈O:=by simpa using p 0 zero_mem_timeInterval
 obtain ⟨L, b, y, g⟩ := exists_mem_nhds_isClosed_subset
    ((e.sdiff v.isClosed).mem_nhds ⟨o.2, h⟩)
 obtain ⟨N, n, w⟩ := pay (O\L) (e.sdiff y)
    (fun x t => ⟨u t, fun a => (g a).2 t⟩)

 have safe : ∀ᶠr : ℝ in 𝓝 0, ∀z ∈ (timeInterval ×ˢ (univ : Set UnitCircle)),
   meridianCylinder r d z.1 z.2 ∈ A ∧ χ (meridianCylinder r d z.1 z.2) ∈ O := by
   apply (OAI.Topology.Compactness.eventually_forall_of_prod_nhds
       (isCompact_Icc.prod isCompact_univ))
   rintro ⟨s, x⟩ ⟨t, _⟩
   have i:meridianCylinder 0 d s x∈A ∧ χ (meridianCylinder 0 d s x)∈O:=by simpa [meridianCylinder,sndAxis] using p s t
   exact (show Continuous (fun z : ℝ×ℝ×UnitCircle => meridianCylinder z.1 d z.2.1 z.2.2) from by
     unfold meridianCylinder;fun_prop).tendsto (0,s,x) |>.eventually <|
     Eventually.and (a.eventually_mem i.1)
      ((c.smoothAt _ i.1).cont.eventually (e.eventually_mem i.2))
 have nw : ∀ᶠr : ℝ in 𝓝 0, MapsTo (χ∘meridianCylinder r d 1) univ N := by
   conv => enter [1, r];unfold MapsTo

   apply (OAI.Topology.Compactness.eventually_forall_of_prod_nhds isCompact_univ)
   intro x _
   have i: meridianCylinder 0 d 1 x=sndAxis d:=by simp [meridianCylinder,sndAxis]
   exact ((c.smoothAt _ (show meridianCylinder 0 d 1 x ∈ A by rw[i];simpa using (p 1 one_mem_timeInterval).1)).cont.comp
     (f := fun z : ℝ×UnitCircle => meridianCylinder z.1 d 1 z.2)
     (by unfold meridianCylinder;fun_prop)).tendsto (show N∈𝓝 (χ (meridianCylinder 0 d 1 x)) from i.symm ▸ n)

 filter_upwards [self_mem_nhdsWithin, safe.filter_mono nhdsWithin_le_nhds,
     nw.filter_mono nhdsWithin_le_nhds, exists_framedIncidentSheet c (a.mem_nhds o.1) k b]
     with r (i : 0 < r) z nw f
 obtain ⟨_, l⟩ := f
 intro M u x d'
 apply l.exists_stage m hd i (g.trans sdiff_subset) x d' (J := (O\L)\W)
    (fun _ t => ⟨t.1.1, fun r => t.2 (u r)⟩)
    (disjoint_left.mpr fun _ t => t.1.2)
    (w.mono (range_subset_iff.mpr ?_) Subset.rfl)
     c (fun y i x => z (y, x) ⟨i, trivial⟩) (fun _ i k e j => wall _ i k e (u j))

 intro y
 exact ⟨nw (mem_univ y), wall _ (z (1, y) ⟨one_mem_timeInterval, trivial⟩).1
    (smul_ne_zero i.ne' (smul_ne_zero (show (1/2 : ℝ) ≠ 0 by norm_num)
      (UnitSphere.coe_ne_zero _))) (by simp [meridianCylinder,hd])⟩

end

end OAI.Geometry.DifferentialTopology.Surgery
