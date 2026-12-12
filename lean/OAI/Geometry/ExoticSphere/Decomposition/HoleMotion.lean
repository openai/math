import OAI.Geometry.ExoticSphere.Decomposition.WesternPages

/-!
Compactly supported motions of the hole centers transport punctured pages along paths. Near each
moving hole the motion is a translation.
-/

/-! ## Stability of small supported transports -/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 2048

namespace Decomposition.Western.Transport
open Decomposition
open Manifold.Gluing Manifold.Cutting
open Set Function Filter _root_.Topology
open Incidence _root_.OAI.Geometry.ExoticSphere.Lattice Manifold.TorusGluing
open Lattice.AttachingRegions
open Manifold.Surface Manifold.TangentOrientation
open Sum (inl inr)
open Manifold.Surface.RiemannSphere Lattice.DoubleCover Lattice.Pants Lattice.CollarWidth
open scoped _root_.Manifold ContDiff

open Metric

lemma bijective_of_fixed {f : ℂ → ℂ}
    (pos : Manifold.Orientation.PreservesOrientation Manifold.Orientation.complexOrientation
        Manifold.Orientation.complexOrientation f)
    (fixed : ∀ z, 7 ≤ ‖z‖ → f z = z) :
    Bijective f := by
  have hl : IsLocalHomeomorph f :=
    IsLocalDiffeomorph.isLocalHomeomorph pos.regular
  have hf := hl.continuous
  let K := closedBall (0 : ℂ) 7
  have k : IsCompact K := isCompact_closedBall ..
  have e (x) (h : x ∉ K) : f x = x :=
    fixed _ (le_of_not_gt fun g => h (mem_closedBall_zero_iff.mpr g.le))
  have closed : IsClosedMap f :=
    (isProperMap_iff_tendsto_cocompact.mpr
      ⟨hf, tendsto_id.congr' (eventually_of_mem k.compl_mem_cocompact fun x h => (e x h).symm)⟩).isClosedMap
  have onto := range_eq_univ.mp (IsClopen.eq_univ
    ⟨closed.isClosed_range, hl.isOpenMap.isOpen_range⟩ (range_nonempty f))
  let s := {x | ∀ y, f y = f x → y = x}
  have op : IsOpen s := by
    rw [isOpen_iff_mem_nhds]
    intro x hx
    obtain ⟨d, hd, eq⟩ := hl x
    have nt : f x ∉ f '' d.sourceᶜ := by
      rintro ⟨y, h, e⟩
      exact h ((hx y e).symm ▸ hd)
    filter_upwards [d.open_source.mem_nhds hd, hf.continuousAt
      ((closed _ d.open_source.isClosed_compl).isOpen_compl.mem_nhds nt)]
      with w hw h
    intro y e
    have hy : y ∈ d.source := by
      by_contra n
      exact h ⟨y, n, e⟩
    rw [eq] at e
    exact d.injOn hy hw e
  have cl : IsClosed s := by
    apply isOpen_compl_iff.mp
    rw [isOpen_iff_mem_nhds]
    intro x hx
    change ¬ ∀ y, f y = f x → y = x at hx
    push Not at hx
    obtain ⟨y, he, n⟩ := hx
    obtain ⟨u, v, ou, ov, hy, hx, D⟩ := t2_separation n
    filter_upwards [ov.mem_nhds hx, hf.continuousAt
      ((hl.isOpenMap _ ou).mem_nhds ⟨y, hy, he⟩)] with w hw h
    obtain ⟨z, hz, e⟩ := h
    exact fun g => disjoint_left.mp D hz ((g z e).symm ▸ hw)
  have ne : s.Nonempty := by
    obtain ⟨z, hz⟩ := Filter.nonempty_of_mem (k.image hf).compl_mem_cocompact
    obtain ⟨x, rfl⟩ := onto z
    exact ⟨x, fun y h => (e y (fun a => hz ⟨y, a, h⟩)).symm.trans
      (h.trans (e x (fun a => hz ⟨x, a, rfl⟩)))⟩
  have all := IsClopen.eq_univ ⟨cl, op⟩ ne
  exact ⟨fun x y h => (show y ∈ s from all.symm ▸ mem_univ _) x h, onto⟩

open Skein.FramedFamily

lemma stable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    {u : P} (f : P → ℂ → ℂ) (h : ContDiff ℝ ∞ (uncurry f)) (e : f u = id) :
    ∀ᶠ w in 𝓝 u, (∀ z, 7 ≤ ‖z‖ → f w z = z) →
      Manifold.Orientation.PreservesOrientation Manifold.Orientation.complexOrientation
        Manifold.Orientation.complexOrientation (f w) := by
  let Wp : Orientation.Field (vec P) := Manifold.Orientation.basisOrientation (Module.finBasis ℝ P)
  have sm : ((vec P).prod smoothPlane).atlas.SmoothMap smoothPlane.atlas (uncurry f) :=
    show ContMDiff (𝓘(ℝ, P).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ) ∞ (uncurry f) from
      h.contMDiff.comp (contMDiff_fst.prodMk_space contMDiff_snd)
  have iff (z : P × ℂ) :
      Manifold.Orientation.PreservesOrientationAt (Manifold.Orientation.rightFirst Wp Manifold.Orientation.complexOrientation) (Manifold.Orientation.rightFirst Wp Manifold.Orientation.complexOrientation) («over» (uncurry f)) z ↔
        Manifold.Orientation.PreservesOrientationAt Manifold.Orientation.complexOrientation Manifold.Orientation.complexOrientation (f z.1) z.2 :=
    Manifold.Orientation.positiveAt_over_iff (smoothAt_of_global sm z)
  have a :
      ∀ᶠ w in 𝓝 u, ∀ z ∈ closedBall (0 : ℂ) 7, Manifold.Orientation.PreservesOrientationAt
        Manifold.Orientation.complexOrientation Manifold.Orientation.complexOrientation
        (f w) z := by
    refine (isCompact_closedBall ..).eventually_forall_of_forall_eventually fun z _ =>
      ((iff (u, z)).mpr ?_).eventually.mono fun x hx => (iff x).mp hx
    rw [e]
    exact (Manifold.Orientation.PreservesOrientation.identity _).pointwise _
  filter_upwards [a] with w hw sup
  apply Manifold.Orientation.positive_of
  intro z
  rcases le_or_gt ‖z‖ 7 with l|g
  · exact hw z (mem_closedBall_zero_iff.mpr l)
  apply ((Manifold.Orientation.PreservesOrientation.identity _).pointwise _).germ
  filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds g] with x hx
  exact (sup x (le_of_lt hx)).symm

end Decomposition.Western.Transport

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 2048

namespace Decomposition.Western.Transport
open Decomposition
open Manifold.Gluing Manifold.Cutting
open Set Function Filter _root_.Topology
open Incidence _root_.OAI.Geometry.ExoticSphere.Lattice Manifold.TorusGluing
open Lattice.AttachingRegions
open Manifold.Surface Manifold.TangentOrientation
open Sum (inl inr)
open Manifold.Surface.RiemannSphere Lattice.DoubleCover Lattice.Pants Lattice.CollarWidth
open scoped _root_.Manifold ContDiff

open Lattice.PunctureCenters Manifold.Surface.Squaring

abbrev BasePants := pants.complement

abbrev MovingHole := Fin 3

abbrev HoleCenters := MovingHole → ℂ

def centers (w : PageParameter) : HoleCenters :=
  ![coverCenter w, coverCenter (otherLift w), baseCenter (project w)]

lemma centers_small (w i) : ‖centers w i‖ ≤ 6 := by
  fin_cases i
  · exact norm_doubleCenter_le (coverCoord_overPants _)
  · exact norm_doubleCenter_le (coverCoord_overPants _)
  · exact (norm_singleCenter_le (baseCoord_mem _)).trans (by norm_num)

lemma liftCenters_gap (w) : gap ≤ dist (coverCenter w) (coverCenter (otherLift w)) := by
  rw [dist_eq_norm, coverCenter, coverCenter, liftCoord_otherLift]
  exact (separated (coverCoord_overPants _)).2

lemma liftCenters_y (w) : gap ≤ dist (coverCenter w) (baseCenter (project w)) := by
  rw [dist_eq_norm, baseCenter, project_coord]
  exact (separated (coverCoord_overPants _)).1

lemma centers_gap (w) {i j} (h : i ≠ j) : gap ≤ dist (centers w i) (centers w j) := by
  have b := liftCenters_y (otherLift w)
  rw [liftFlip_otherLift] at b
  fin_cases i <;> fin_cases j <;> try contradiction
  · exact liftCenters_gap _
  · exact liftCenters_y _
  · rw [dist_comm]; exact liftCenters_gap _
  · exact b
  · rw [dist_comm]; exact liftCenters_y _
  · rw [dist_comm]; exact b

def swapLifts := Equiv.swap (0 : MovingHole) 1

lemma centers_otherLift (w) : centers (otherLift w) = centers w ∘ swapLifts := by
  funext i; fin_cases i
  · rfl
  · exact congrArg coverCenter (otherLift_invol w)
  · exact congrArg baseCenter (liftFlip_otherLift w)

def HasCenters (p : BasePants) (a : HoleCenters) : Prop :=
  ∃ w, project w = p ∧ centers w = a

lemma centers_local (p) : ∃ g : ℂ → HoleCenters, ContDiffAt ℝ ∞ g (baseCoord p) ∧
    ∀ᶠ x in 𝓝 p, HasCenters x (g (baseCoord x)) := by
  obtain ⟨w, rfl⟩ := project_surjective p
  have h : Skein.FramedFamily.LocalDiffeoAt smoothPlane smoothPlane square (coverCoord w) :=
    Holomorphic.isLocalDiffeomorphAt_real (localBiholomorphAt_square _ (coverCoord_ne_zero w))
  refine ⟨fun z => ![doubleCenter (h.inv z), doubleCenter (-(h.inv z)), singleCenter z], ?_, ?_⟩
  · apply contDiffAt_pi.mpr
    have dinv : ContDiffAt ℝ ∞ h.inv (baseCoord (project w)) :=
      (project_coord w).symm ▸ h.localDiffeoAt_inv.smoothAt.atPoint.contDiffAt
    have e : h.inv (baseCoord (project w)) = coverCoord w := by rw [project_coord,h.at_inv]
    intro i
    fin_cases i
    · exact (show ContDiffAt ℝ ∞ doubleCenter _ by rw [e]; exact smoothAt_coverCoord w).comp _ dinv
    · have t := smoothAt_coverCoord (otherLift w)
      rw [liftCoord_otherLift, ← e] at t
      exact t.comp (baseCoord (project w)) (f := fun z => -(h.inv z)) dinv.neg
    · exact smoothAt_baseCoord _
  · have td : Tendsto baseCoord (𝓝 (project w)) (𝓝 (square (coverCoord w))) :=
      (project_coord w) ▸ baseCoord_closedEmbedding.continuous.continuousAt
    filter_upwards [td.eventually h.right] with x hx
    obtain ⟨v, r, rfl⟩ := exists_lift x (h.inv (baseCoord x)) hx
    refine ⟨v, rfl, ?_⟩
    rw [← r, ← liftCoord_otherLift]
    rfl

lemma otherLift_collar (u) : ∃ v, ∀ t,
    otherLift (fourHoledSphere.collaredSurface.collar.map (u, t)) =
      fourHoledSphere.collaredSurface.collar.map (v, t) := by
  have e := (liftFlip_otherLift _).trans (project_collar u 0)
  obtain ⟨v, hv⟩ := preimage_collar _ _ _ e
  rw [hv, project_collar] at e
  have b := (Prod.mk.inj (pants.collaredSurface.collar.emb.injective e)).1
  refine ⟨v, fun t => ?_⟩
  rcases lift_eq_or_otherLift _ _ ((project_collar v t).trans (by rw [b,project_collar u t])) with h|h
  · obtain rfl := (Prod.mk.inj (fourHoledSphere.collaredSurface.collar.emb.injective h)).1
    exact ((pair_ne _) hv.symm).elim
  exact h.symm

lemma centers_sameCenters (u s t) :
    centers (fourHoledSphere.collaredSurface.collar.map (u, t)) =
      centers (fourHoledSphere.collaredSurface.collar.map (u, s)) := by
  obtain ⟨v, h⟩ := otherLift_collar u
  simp only [centers, h, project_collar, baseCenter_collar, coverCenter_collar]

/-- Bases have the same centers. -/
def SameCenters (p q : BasePants) : Prop :=
  ∃ a, HasCenters p a ∧ HasCenters q a

lemma SameCenters.refl (p) : SameCenters p p := by
  obtain ⟨w, rfl⟩ := project_surjective p
  exact ⟨_, ⟨_, rfl, rfl⟩, _, rfl, rfl⟩

lemma sameCenters_baseCollar (i u s t) : SameCenters (baseCollar i u s) (baseCollar i u t) := by
  obtain ⟨x, h⟩ := boundaryMap_surjective (i, u)
  unfold baseCollar
  rw [← h]
  exact ⟨_, ⟨_, project_collar x s, rfl⟩, _, project_collar x t, centers_sameCenters ..⟩

def PositiveReal (p : BasePants) := (baseCoord p).im = 0 ∧ 0 < (baseCoord p).re

lemma liftCenter_positiveReal (w) (h : PositiveReal (project w)) : (coverCenter w).im = 0 := by
  unfold PositiveReal at h; rw [project_coord] at h
  have k : (coverCoord w).im = 0 := by
    simp only [square, pow_two, Complex.mul_im, Complex.mul_re] at h
    by_contra n
    have r : (coverCoord w).re = 0 :=
      (mul_eq_zero.mp (show (coverCoord w).re * (coverCoord w).im = 0 by linarith [h.1])).resolve_right n
    rw [r] at h
    nlinarith [h.2, sq_nonneg (coverCoord w).im]
  unfold coverCenter doubleCenter limitC
  split <;> simp [radialCenter, radialB, blend, offsetC, ray, h.1, k]

lemma centers_positiveReal (w) (h : PositiveReal (project w)) (i) : (centers w i).im = 0 := by
  fin_cases i
  · exact liftCenter_positiveReal _ h
  · exact liftCenter_positiveReal (otherLift w) (by rwa [liftFlip_otherLift])
  · change (baseCenter (project w)).im = 0
    simp [baseCenter, singleCenter, singleA, offsetC, ray, blend, h.1]

end Decomposition.Western.Transport

end

end OAI.Geometry.ExoticSphere

/-! A single-step short transport of centers by an explicit formula. -/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 2048

namespace Decomposition.Western.Transport
open Decomposition
open Manifold.Gluing Manifold.Cutting
open Set Function Filter _root_.Topology
open Incidence _root_.OAI.Geometry.ExoticSphere.Lattice Manifold.TorusGluing
open Lattice.AttachingRegions
open Manifold.Surface Manifold.TangentOrientation
open Sum (inl inr)
open Manifold.Surface.RiemannSphere Lattice.DoubleCover Lattice.Pants Lattice.CollarWidth
open scoped _root_.Manifold ContDiff

open Lattice.PunctureCenters

def bump : ContDiffBump (0 : ℂ) :=
  ⟨gap/16, gap/8, by norm_num [gap], by norm_num [gap]⟩

lemma bump_zero {x y : ℂ} (h : gap/8 ≤ dist x y) : bump (x-y) = 0 := by
  apply bump.zero_of_le_dist
  rw [dist_zero_right, ← dist_eq_norm]
  exact h

def weightedSum (a : HoleCenters) (z : ℂ) (f : ℂ → ℂ) :=
  ∑ i : MovingHole, bump (z - a i) • f (a i)

lemma weightedSum_perm (e : MovingHole ≃ MovingHole) (a) :
    weightedSum (a ∘ e) = weightedSum a :=
  funext fun z => funext fun f => e.sum_comp (fun i => bump (z - a i) • f (a i))

lemma weightedSum_near (w z f i) (h : dist z (centers w i) ≤ gap/16) :
    weightedSum (centers w) z f = f (centers w i) := by
  unfold weightedSum
  rw [Finset.sum_eq_single i]
  · rw [bump.one_of_mem_closedBall, one_smul]
    rwa [Metric.mem_closedBall, dist_zero_right, ← dist_eq_norm]
  · intro j _ ne
    rw [bump_zero, zero_smul]
    by_contra! h'
    apply (centers_gap w ne.symm).not_gt
    refine lt_of_le_of_lt (dist_triangle (centers w i) z (centers w j)) ?_
    rw [dist_comm (centers w i)]
    exact (add_lt_add_of_le_of_lt h h').trans (by norm_num [gap])
  · simp

def centerDisplacement (b : HoleCenters) (x : ℂ) := weightedSum b x (fun y => y-x)

def translateCenters (a b : HoleCenters) (z : ℂ) := z + weightedSum a z (centerDisplacement b)

lemma translateCenters_diag (w) : translateCenters (centers w) (centers w) = id := by
  funext z
  unfold translateCenters weightedSum
  rw [Finset.sum_eq_zero, add_zero]
  · rfl
  intro i _
  unfold centerDisplacement
  rw [weightedSum_near w _ _ i (by rw [dist_self]; norm_num [gap]), sub_self, smul_zero]

lemma translateCenters_fixed (w b z) (h : 7 ≤ ‖z‖) : translateCenters (centers w) b z = z := by
  unfold translateCenters weightedSum
  rw [Finset.sum_eq_zero, add_zero]
  intro i _
  rw [bump_zero, zero_smul]
  have a := dist_triangle z (centers w i) 0
  rw [dist_zero_right, dist_zero_right] at a
  linarith [ centers_small w i, show gap < 1 by norm_num [gap]]

lemma translateCenters_small (w v i) (h : dist (centers w i) (centers v i) ≤ gap/16)
    (z : ℂ) (k : ‖z‖ ≤ 2*epsilon) :
    translateCenters (centers w) (centers v) (centers w i + z) = centers v i + z := by
  have t : dist (centers w i+z) (centers w i) ≤ gap/16 := by
    rw [dist_eq_norm, add_sub_cancel_left]
    exact k.trans (by norm_num [epsilon, gap])
  rw [translateCenters, weightedSum_near w _ _ i t, centerDisplacement, weightedSum_near v _ _ i h]
  abel

lemma translateCenters_diff :
    ContDiff ℝ ∞ (fun x : (HoleCenters × HoleCenters) × ℂ => translateCenters x.1.1 x.1.2 x.2) := by
  unfold translateCenters centerDisplacement weightedSum
  have : ContDiff ℝ ∞ bump := bump.contDiff
  fun_prop

def liftOfBase (p : BasePants) : PageParameter := (project_surjective p).choose

lemma hinged_liftOfBase (p) : project (liftOfBase p) = p := (project_surjective p).choose_spec

def localTransport (p q : BasePants) : ℂ → ℂ :=
  translateCenters (centers (liftOfBase p)) (centers (liftOfBase q))

lemma HasCenters.weightedSum_eq {p a} (h : HasCenters p a) :
    weightedSum (centers (liftOfBase p)) = weightedSum a := by
  obtain ⟨w, rfl, rfl⟩ := h
  rcases lift_eq_or_otherLift _ _ (hinged_liftOfBase (project w)) with e|e
  · rw [e]
  rw [e, centers_otherLift, weightedSum_perm]

lemma localTransport_eq {p q a b} (h : HasCenters p a) (k : HasCenters q b) :
    localTransport p q = translateCenters a b := by
  unfold localTransport translateCenters centerDisplacement
  rw [h.weightedSum_eq, k.weightedSum_eq]

lemma sameCenters_move {p p' q q'} (h : SameCenters p p') (k : SameCenters q q') :
    localTransport p q = localTransport p' q' := by
  obtain ⟨a, h, h'⟩ := h
  obtain ⟨b, k, k'⟩ := k
  rw [localTransport_eq h k, localTransport_eq h' k']

lemma localTransport_diag (p) : localTransport p p = id := translateCenters_diag _

lemma sameCenters_id {p q} (h : SameCenters p q) : localTransport p q = id :=
  (sameCenters_move h (SameCenters.refl q)).trans (localTransport_diag q)

lemma localTransport_im {p q} (h : PositiveReal p) (k : PositiveReal q) (z) :
    (localTransport p q z).im = z.im := by
  have a := centers_positiveReal _ ((hinged_liftOfBase p).symm ▸ h)
  have b := centers_positiveReal _ ((hinged_liftOfBase q).symm ▸ k)
  simp [localTransport, translateCenters, weightedSum, centerDisplacement, a, b]

lemma localTransport_con {X : Type*} [TopologicalSpace X] {p q : X → BasePants} {z : X → ℂ}
    (cp : Continuous p) (cq : Continuous q) (cz : Continuous z) :
    Continuous (fun x => localTransport (p x) (q x) (z x)) := by
  rw [continuous_iff_continuousAt]
  intro x
  obtain ⟨a, da, ha⟩ := centers_local (p x)
  obtain ⟨b, db, hb⟩ := centers_local (q x)
  apply (translateCenters_diff.continuous.continuousAt.comp
    (((da.continuousAt.comp (f := baseCoord ∘ p) (baseCoord_closedEmbedding.continuous.comp cp).continuousAt).prodMk
     (db.continuousAt.comp (f := baseCoord ∘ q) (baseCoord_closedEmbedding.continuous.comp cq).continuousAt)).prodMk cz.continuousAt)).congr
  filter_upwards [cp.continuousAt.eventually ha, cq.continuousAt.eventually hb] with y h k
  rw [localTransport_eq h k]
  rfl

/-- Smoothness at x (complex-valued map). -/
abbrev SmoothComplexAt {n} (S : OpenManifold n) (f : S.X → ℂ) := ContMDiffAt S.atlas.I 𝓘(ℝ, ℂ) ∞ f

variable {n : ℕ} {S : OpenManifold n} {x : S.X}

lemma con_day {p : S.X → BasePants} (h : SmoothComplexAt S (baseCoord ∘ p) x) : ContinuousAt p x :=
  baseCoord_closedEmbedding.isEmbedding.continuousAt_iff.mpr h.continuousAt

lemma localTransport_smooth {p q : S.X → BasePants} {z : S.X → ℂ}
    (sp : SmoothComplexAt S (baseCoord ∘ p) x) (sq : SmoothComplexAt S (baseCoord ∘ q) x)
      (sz : SmoothComplexAt S z x) :
    SmoothComplexAt S (fun y => localTransport (p y) (q y) (z y)) x := by
  obtain ⟨a, da, ha⟩ := centers_local (p x)
  obtain ⟨b, db, hb⟩ := centers_local (q x)
  apply ((translateCenters_diff.contMDiff _).comp x
    (((da.contMDiffAt.comp x sp).prodMk_space (db.contMDiffAt.comp x sq)).prodMk_space sz)).congr_of_eventuallyEq
  filter_upwards [(con_day sp).eventually ha, (con_day sq).eventually hb] with y h k
  rw [localTransport_eq h k]
  rfl

end Decomposition.Western.Transport

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 2048

namespace Decomposition.Western.Transport
open Decomposition
open Manifold.Gluing Manifold.Cutting
open Set Function Filter _root_.Topology
open Incidence _root_.OAI.Geometry.ExoticSphere.Lattice Manifold.TorusGluing
open Lattice.AttachingRegions
open Manifold.Surface Manifold.TangentOrientation
open Sum (inl inr)
open Manifold.Surface.RiemannSphere Lattice.DoubleCover Lattice.Pants Lattice.CollarWidth
open scoped _root_.Manifold ContDiff

structure MovesHoles (w v : PageParameter) (f : ℂ → ℂ) : Prop where
  pos : Manifold.Orientation.PreservesOrientation Manifold.Orientation.complexOrientation Manifold.Orientation.complexOrientation f
  fixed : ∀ z, 7 ≤ ‖z‖ → f z = z
  bump : ∀ i z, ‖z‖ ≤ 2*epsilon → f (centers w i + z) = centers v i + z

/-- Carries page from p to q, with collars. -/
def TransportsPage (p q : BasePants) (f : ℂ → ℂ) :=
  ∃ w v, project w = p ∧ project v = q ∧ MovesHoles w v f

variable {u v w : PageParameter} {p q r : BasePants} {f g : ℂ → ℂ}

lemma MovesHoles.bij (h : MovesHoles w v f) : Bijective f :=
  bijective_of_fixed h.pos h.fixed

lemma MovesHoles.otherLift (h : MovesHoles w v f) : MovesHoles (otherLift w) (otherLift v) f :=
  ⟨h.pos, h.fixed, by rw [centers_otherLift, centers_otherLift]; exact fun i => h.bump _⟩

lemma MovesHoles.center (h : MovesHoles w v f) (i) : f (centers w i) = centers v i := by
  simpa using h.bump i 0 (by norm_num [epsilon])

lemma MovesHoles.liftCenter (h : MovesHoles w v f) :
    f (PunctureCenters.coverCenter w) = PunctureCenters.coverCenter v :=
  h.center 0

lemma MovesHoles.inverse (h : MovesHoles w v f) : MovesHoles v w (invFun f) := by
  have k := leftInverse_invFun h.bij.1
  exact ⟨h.pos.inverse k h.bij.2,
    fun z e => (congrArg _ (h.fixed z e).symm).trans (k z),
    fun i z e => (congrArg _ (h.bump i z e).symm).trans (k _)⟩

lemma MovesHoles.comp (h : MovesHoles u v g) (k : MovesHoles w u f) : MovesHoles w v (g ∘ f) :=
  ⟨k.pos.comp h.pos,
    fun z e => (congrArg _ (k.fixed z e)).trans (h.fixed z e),
    fun i z e => (congrArg _ (k.bump i z e)).trans (h.bump i z e)⟩

lemma TransportsPage.follow (h : TransportsPage p q f) (w) (hw : project w = p) :
    ∃ v, project v = q ∧ MovesHoles w v f := by
  obtain ⟨a, v, rfl, rfl, k⟩ := h
  rcases lift_eq_or_otherLift a w hw with rfl|rfl
  · exact ⟨_, rfl, k⟩
  · exact ⟨_, liftFlip_otherLift v, k.otherLift⟩

lemma TransportsPage.comp (h : TransportsPage q r g) (k : TransportsPage p q f) :
    TransportsPage p r (g ∘ f) := by
  obtain ⟨_, v, rfl, rfl, b⟩ := k
  obtain ⟨_, rfl, a⟩ := h.follow v rfl
  exact ⟨_, _, rfl, rfl, a.comp b⟩

lemma TransportsPage.bij (h : TransportsPage p q f) : Bijective f := by
  obtain ⟨_, _, _, _, k⟩ := h
  exact k.bij

lemma TransportsPage.pos (h : TransportsPage p q f) :
    Manifold.Orientation.PreservesOrientation Manifold.Orientation.complexOrientation
      Manifold.Orientation.complexOrientation f := by
  obtain ⟨_, _, _, _, k⟩ := h
  exact k.pos

lemma SameCenters.transportsPage (h : SameCenters p q) : TransportsPage p q id := by
  obtain ⟨_, ⟨w, rfl, rfl⟩, v, rfl, e⟩ := h
  exact ⟨w, v, rfl, rfl, Manifold.Orientation.PreservesOrientation.identity _, fun _ _ => rfl, by rw [e]; exact fun _ _ _ => rfl⟩

def HasLocalTransport (p q : BasePants) := TransportsPage p q (localTransport p q)

open Lattice.PunctureCenters

lemma translateCenters_near (w) :
    ∀ᶠ x in 𝓝 (centers w, centers w), ∀ p q, HasCenters p x.1 → HasCenters q x.2 →
      HasLocalTransport p q := by
  have m : ∀ᶠ x in 𝓝 (centers w, centers w), ∀ i, dist (x.1 i) (x.2 i) ≤ gap/16 := by
    refine eventually_all.mpr fun i =>
      (((continuous_apply i).comp continuous_fst).dist
        ((continuous_apply i).comp continuous_snd)).continuousAt.eventually
        (eventually_le_nhds ?_)
    simp
  filter_upwards [stable (u := (centers w, centers w)) (fun x => translateCenters x.1 x.2)
    translateCenters_diff (translateCenters_diag w), m] with x ps near p q hp hq
  unfold HasLocalTransport
  rw [localTransport_eq hp hq]
  obtain ⟨a, b⟩ := x
  obtain ⟨u, rfl, e⟩ := hp
  obtain ⟨v, rfl, k⟩ := hq
  change centers u = a at e
  change centers v = b at k
  subst a b
  exact ⟨_, _, rfl, rfl, ps (translateCenters_fixed _ _), translateCenters_fixed _ _,
    fun i => translateCenters_small u v i (near i)⟩

lemma hasLocalTransport_near (p : BasePants) :
    ∀ᶠ z in 𝓝 (p, p), HasLocalTransport z.1 z.2 := by
  obtain ⟨a, da, ha⟩ := centers_local p
  obtain ⟨w, _, e⟩ := ha.self_of_nhds
  have t := da.continuousAt.comp (baseCoord_closedEmbedding.continuous.continuousAt (x := p))
  have n := translateCenters_near w
  rw [e] at n
  have lift :
      Tendsto (Prod.map (a ∘ baseCoord) (a ∘ baseCoord)) (𝓝 (p, p))
        (𝓝 (a (baseCoord p), a (baseCoord p))) :=
    (t.tendsto.comp (continuous_fst.continuousAt (x := (p, p)))).prodMk_nhds
      (t.tendsto.comp (continuous_snd.continuousAt (x := (p, p))))
  filter_upwards [lift.eventually n,
    (continuous_fst.continuousAt (x := (p, p))).eventually ha,
    (continuous_snd.continuousAt (x := (p, p))).eventually ha] with z k h g
  exact k _ _ h g

lemma hasLocalTransport_self (p) : HasLocalTransport p p := (hasLocalTransport_near p).self_of_nhds

end Decomposition.Western.Transport

end

end OAI.Geometry.ExoticSphere

/-!
## Transport along paths of the foot

Use a *finite* chain of short steps.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 2048

namespace Decomposition.Western.Transport
open Decomposition
open Manifold.Gluing Manifold.Cutting
open Set Function Filter _root_.Topology
open Incidence _root_.OAI.Geometry.ExoticSphere.Lattice Manifold.TorusGluing
open Lattice.AttachingRegions
open Manifold.Surface Manifold.TangentOrientation
open Sum (inl inr)
open Manifold.Surface.RiemannSphere Lattice.DoubleCover Lattice.Pants Lattice.CollarWidth
open scoped _root_.Manifold ContDiff

variable {X : Type} [TopologicalSpace X]

structure PathTransport (p : unitInterval → X → BasePants) (a b : unitInterval) where
  map : X → ℂ → ℂ
  transportsPage (x) : TransportsPage (p a x) (p b x) (map x)
  con : Continuous (uncurry map)
  smooth : ∀ {n} {S : OpenManifold n} (x : S.X) (y : S.X → X) (z : S.X → ℂ),
    (∀ t, SmoothComplexAt S (baseCoord ∘ p t ∘ y) x) → SmoothComplexAt S z x →
      SmoothComplexAt S (fun u => map (y u) (z u)) x
  im (x) : (∀ t, PositiveReal (p t x)) → ∀ z, (map x z).im = z.im
  map_eq_id_of_sameCenters (x) : (∀ s t, SameCenters (p s x) (p t x)) → map x = id

variable {p : unitInterval → X → BasePants} {a b c : unitInterval}

lemma PathTransport.eval_con (j : PathTransport p a b)
    {T : Type*} [TopologicalSpace T] {x : T → X} {z : T → ℂ}
    (cx : Continuous x) (cz : Continuous z) :
    Continuous (fun u => j.map (x u) (z u)) :=
  j.con.comp (cx.prodMk cz)

def PathTransport.trans (i : PathTransport p a b) (j : PathTransport p b c) :
    PathTransport p a c where
  map x := j.map x ∘ i.map x
  transportsPage x := (j.transportsPage x).comp (i.transportsPage x)
  con := j.eval_con continuous_fst i.con
  smooth x y z h k := j.smooth x y _ h (i.smooth x y z h k)
  im x h z := (j.im x h _).trans (i.im x h z)
  map_eq_id_of_sameCenters x h := by rw [j.map_eq_id_of_sameCenters x h,i.map_eq_id_of_sameCenters x h,id_comp]

lemma step (cp : Continuous (uncurry p))
    (h : ∀ x, HasLocalTransport (p a x) (p b x)) : Nonempty (PathTransport p a b) :=
  ⟨{ map := fun x => localTransport (p a x) (p b x)
     transportsPage := h
     con := localTransport_con
       (cp.comp (continuous_const.prodMk continuous_fst))
       (cp.comp (continuous_const.prodMk continuous_fst)) continuous_snd
     smooth := fun _ _ _ h => localTransport_smooth (h a) (h b)
     im := fun _ h => localTransport_im (h a) (h b)
     map_eq_id_of_sameCenters := fun _ h => sameCenters_id (h a b) }⟩

theorem pathTransport_exists [CompactSpace X] (cp : Continuous (uncurry p)) :
    Nonempty (PathTransport p 0 1) := by
  let s := {t | Nonempty (PathTransport p 0 t)}
  have eq (a) : ∀ᶠ b in 𝓝 a, (b ∈ s ↔ a ∈ s) := by
    have h : ∀ᶠ b in 𝓝 a, ∀ x ∈ (univ : Set X),
        HasLocalTransport (p a x) (p b x) ∧ HasLocalTransport (p b x) (p a x) := by
      refine isCompact_univ.eventually_forall_of_forall_eventually fun x _ => ?_
      have d : Continuous (fun z : unitInterval × X => p a z.2) :=
        cp.comp (continuous_const.prodMk continuous_snd)
      exact (((d.prodMk cp).continuousAt (x := (a, x))).eventually (hasLocalTransport_near _)).and
        (((cp.prodMk d).continuousAt (x := (a, x))).eventually (hasLocalTransport_near _))
    filter_upwards [h] with b hb
    constructor
    · rintro ⟨i⟩
      obtain ⟨j⟩ := step (a := b) (b := a) cp (fun x => (hb x trivial).2)
      exact ⟨i.trans j⟩
    · rintro ⟨i⟩
      obtain ⟨j⟩ := step (a := a) (b := b) cp (fun x => (hb x trivial).1)
      exact ⟨i.trans j⟩
  have cl : IsClopen s :=
    ⟨isOpen_compl_iff.mp (isOpen_iff_mem_nhds.mpr fun a h =>
      (eq a).mono fun _ e => e.not.mpr h),
     isOpen_iff_mem_nhds.mpr fun a h => (eq a).mono fun _ e => e.mpr h⟩
  have ne : s.Nonempty := ⟨0, step cp (fun _ => hasLocalTransport_self _)⟩
  exact show 1 ∈ s from (cl.eq_univ ne).symm ▸ mem_univ _

def pathTransport [CompactSpace X] (cp : Continuous (uncurry p)) : PathTransport p 0 1 :=
  (pathTransport_exists cp).some

end Decomposition.Western.Transport

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 2048

namespace Decomposition.Western.Transport
open Decomposition
open Manifold.Gluing Manifold.Cutting
open Set Function Filter _root_.Topology
open Incidence _root_.OAI.Geometry.ExoticSphere.Lattice Manifold.TorusGluing
open Lattice.AttachingRegions
open Manifold.Surface Manifold.TangentOrientation
open Sum (inl inr)
open Manifold.Surface.RiemannSphere Lattice.DoubleCover Lattice.Pants Lattice.CollarWidth
open scoped _root_.Manifold ContDiff

abbrev SmoothHeightAt {n} (S : OpenManifold n) (r : S.X → ClosedBand) :=
  ContMDiffAt S.atlas.I 𝓘(ℝ, ℝ) ∞ (Subtype.val ∘ r)

abbrev SmoothAngleAt {n} (S : OpenManifold n) :=
  fun θ : S.X → Circle => ContMDiffAt S.atlas.I circleStructure.I ∞ θ

def interpolate (t : unitInterval) (a b : ClosedBand) : ClosedBand :=
  ⟨(1-t.val)*a.val + t.val*b.val, PunctureCenters.blend_lower t.prop a.prop.1 b.prop.1,
    PunctureCenters.blend_upper t.prop a.prop.2 b.prop.2⟩

lemma interpolate_left (a b) : interpolate 0 a b = a := by
  ext; simp [interpolate]

lemma interpolate_right (a b) : interpolate 1 a b = b := by
  ext; simp [interpolate]

lemma interpolate_diag (t a) : interpolate t a a = a := by
  apply Subtype.ext
  simp only [interpolate]
  ring

lemma interpolate_con {X : Type*} [TopologicalSpace X] {t : X → unitInterval} {a b : X → ClosedBand}
    (ht : Continuous t) (ha : Continuous a) (hb : Continuous b) :
    Continuous (fun x => interpolate (t x) (a x) (b x)) := by
  unfold interpolate
  fun_prop

variable {n : ℕ} {S : OpenManifold n} {x : S.X}

lemma interpolate_smooth {t : S.X → unitInterval} {a b : S.X → ClosedBand}
    (ht : ContMDiffAt S.atlas.I 𝓘(ℝ, ℝ) ∞ (Subtype.val ∘ t) x)
    (ha : SmoothHeightAt S a x) (hb : SmoothHeightAt S b x) :
    SmoothHeightAt S (fun y => interpolate (t y) (a y) (b y)) x :=
  ((contMDiffAt_const.sub ht).mul ha).add (ht.mul hb)

lemma smoothHeightAt_con {a : S.X → ClosedBand} (h : SmoothHeightAt S a x) : ContinuousAt a x :=
  IsEmbedding.subtypeVal.continuousAt_iff.mpr h.continuousAt

/-- Smoothly freeze the second coordinate near a given point. -/
structure Flattening (z : Circle × ClosedBand) where
  height : Circle × ClosedBand → ClosedBand
  con : Continuous height
  smooth : ∀ {m} {T : OpenManifold m} {θ : T.X → Circle} {r : T.X → ClosedBand} {y},
    SmoothAngleAt T θ y → SmoothHeightAt T r y → SmoothHeightAt T (fun u => height (θ u, r u)) y
  constant_near : ∀ᶠ w in 𝓝 z, height w = z.2
  fixes_height θ : height (θ, z.2) = z.2

open Metric

lemma flattening (z : Circle × ClosedBand) (K : Circle × ClosedBand → ClosedBand → Prop)
    (h : ∀ᶠ x in 𝓝 (z, z.2), K x.1 x.2) :
    ∃ u : Flattening z, ∀ w, u.height w = w.2 ∨ K w (u.height w) := by
  have g : ∀ᶠ w in 𝓝 z, ∀ t ∈ (univ : Set unitInterval), K w (interpolate t w.2 z.2) := by
    have c : Continuous (fun x : (Circle × ClosedBand) × unitInterval =>
        (x.1, interpolate x.2 x.1.2 z.2)) :=
      continuous_fst.prodMk (interpolate_con continuous_snd continuous_fst.snd continuous_const)
    refine isCompact_univ.eventually_forall_of_forall_eventually fun t _ =>
      (c.continuousAt (x := (z, t))).eventually (show ∀ᶠ x in _, K x.1 x.2 by dsimp only; rw [interpolate_diag]; exact h)
  obtain ⟨d, hd, hg⟩ := Metric.eventually_nhds_iff.mp g
  let j : Circle × ClosedBand → ℂ × ℝ := Prod.map Subtype.val Subtype.val
  let b : ContDiffBump (j z) := ⟨d/2, d, by positivity, by linarith⟩
  let t (w) : unitInterval := ⟨b (j w), b.nonneg, b.le_one⟩
  have bt : Continuous t :=
    (b.contDiff (n := ⊤) |>.continuous |>.comp
      (continuous_subtype_val.prodMap continuous_subtype_val)).subtype_mk _
  refine ⟨⟨fun w => interpolate (t w) w.2 z.2,
    interpolate_con bt continuous_snd continuous_const,
    ?_, ?_, fun _ => interpolate_diag ..⟩, ?_⟩
  · intro m T θ r y hc hr
    apply interpolate_smooth _ hr contMDiffAt_const
    have cm : SmoothComplexAt T (Subtype.val ∘ θ) y :=
      (smooth_circle_inclusion _).comp y hc
    exact b.contDiffAt.contMDiffAt.comp y (cm.prodMk_space hr)
  · filter_upwards [closedBall_mem_nhds z b.rIn_pos] with w hw
    rw [show t w = 1 from Subtype.ext (b.one_of_mem_closedBall hw), interpolate_right]
  · intro w
    rcases lt_or_ge (dist w z) d with l|g
    · exact Or.inr (hg l _ trivial)
    left
    change interpolate (t w) w.2 z.2 = _
    rw [show t w = 0 from Subtype.ext (b.zero_of_le_dist g), interpolate_left]

end Decomposition.Western.Transport

end

end OAI.Geometry.ExoticSphere
