import OAI.Geometry.ExoticSphere.VertexCharge.PlaneOrientation
import OAI.Geometry.Skein.FramedCurve.Pushforward
import OAI.Geometry.Skein.FramedFamily.FramedPoints

/-!
Positive and negative point framings give the elementary boundary markings and their charges.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace VertexCharge
open Set Function Filter _root_.Topology
open Manifold.Gluing Manifold.TangentOrientation Manifold.Cutting Manifold.Surface
open Skein
open scoped _root_.Manifold ContDiff
open Skein.FramedFamily Skein.TangleCategory Skein.FramedCurve OAI.Topology.HermitianLine
  OAI.Topology.HermitianLine.Hc

abbrev complexPlane : Manifold.Collars.OrientedManifold 2 :=
  ⟨smoothPlane, Manifold.Orientation.complexOrientation⟩

variable {Y : Manifold.Collars.OrientedManifold 2}

/-- One-point configuration. -/
def markedPoint (a : Y.X) (l : Y.atlas.E ≃L[ℝ] Skein.Euclidean 2) : Configuration Y :=
  ⟨{a}, fun _ _ => l⟩

lemma markedPoint_at (a : Y.X) (l) : (markedPoint a l).w a = l :=
  dite_eq_left (Finset.mem_singleton_self a)

lemma markedPoint_off {a x : Y.X} (l) (hne : x ≠ a) :
    (markedPoint a l).w x = 0 :=
  dite_eq_right (fun h => hne (Finset.mem_singleton.mp h))

lemma tidy_spots (p : Configuration Y) : CompactFraming Y.toOpenManifold p.w :=
  ⟨regularFrameAt_spot p, spot_compact p⟩

lemma markedPoint_supp (a : Y.X) (l) :
    TangleCategory.support (markedPoint a l).w = {a} :=
  (spot_support _).trans (Finset.coe_singleton ..)

open Skein.SeparatingCut.Phases

private abbrev origin (l : ℂ ≃L[ℝ] Skein.Euclidean 2) :=
  markedPoint (Y := complexPlane) (0 : ℂ) l

private lemma phaseLine_origin (l : ℂ ≃L[ℝ] Skein.Euclidean 2) :
    (phaseLine _ (origin l).w).IsSection (unitDirection ∘ l) := by
  intro z
  by_cases h : z = (0 : ℂ)
  · subst z
    apply (regularFrameAt_spot (origin l) _).phase
    · exact (markedPoint_supp ..).symm ▸ rfl
    refine ⟨l.contDiff.contMDiff.contMDiffAt, ?_, ?_⟩
    · exact .of_forall fun y hy => by
        have : y = (0 : ℂ) := by rwa [markedPoint_supp] at hy
        subst y
        exact map_zero _
    · rw [markedPoint_at]
      exact mfderiv_eq_fderiv.trans l.fderiv
  · have hm : z ∉ TangleCategory.support (origin l).w := by rwa [markedPoint_supp]
    apply (phaseLine_off hm).sectionWithinAt_iff_ratio.mpr
    rw [div_one]
    exact ((contAt_unitDirection (fun e => h (l.injective (e.trans (map_zero l).symm)))).comp
        l.continuous.continuousAt).continuousWithinAt

private lemma origin_degree (l : ℂ ≃L[ℝ] Skein.Euclidean 2) (f : Circle → Circle) (n : ℤ)
    (h : ∀ z, inPlane (l z.val) = (f z).val)
    (hf : IsPhase f (winding.symm n)) :
    planeDegree (cohomologyClass _ (origin l).w) = n := by
  let e := Complex.equivRealProdCLM.symm.toHomeomorph
  have p := (tidy_spots (origin l)).pic.pull e.isProperMap
  rw [← Line.has_iff_eq.mp (phaseLine_origin l), Line.pull_of e.continuous] at p
  obtain ⟨r, q, hr⟩ := (p.scaledCircle_eventually.and (eventually_gt_atTop 0)).exists
  have rim : ((unitDirection ∘ l) ∘ e) ∘ scaledCircle r = f := by
    funext z
    have k : e (scaledCircle r z) = r • z.val := by
      apply Complex.ext
      · simp [e, scaledCircle]
      · simp [e, scaledCircle]
    change unitDirection (l _) = _
    rw [k]
    have ne : l (r • z.val) ≠ 0 :=
      fun e => smul_ne_zero hr.ne' z.coe_ne_zero (l.injective (e.trans (map_zero l).symm))
    apply Subtype.ext
    rw [coe_unitDirection ne, ← inPlane.norm_map, map_smul, map_smul, h,
        norm_smul, Circle.norm_coe, mul_one, Real.norm_of_nonneg hr.le,
        inv_smul_smul₀ hr.ne']
  rw [rim] at q
  rw [planeDegree, AddEquiv.trans_apply, tr_eq_pull]
  exact winding.symm.injective (q.uniq hf)

private abbrev standardFrame : ℂ ≃L[ℝ] Skein.Euclidean 2 := inPlane.symm.toContinuousLinearEquiv

private abbrev reversedFrame : ℂ ≃L[ℝ] Skein.Euclidean 2 := Complex.conjCLE.trans standardFrame

private abbrev complexOrientation := Complex.basisOneI.orientation

private lemma clear_phaseShift :
    map standardFrame 2 complexOrientation = standardOrientation 2 := by
  rw [Manifold.Orientation.RightFirst.shift_basis]
  have k : Complex.basisOneI.map standardFrame.toLinearEquiv =
      (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [standardFrame, inPlane]
  rw [k]
  rfl

private lemma conj_phaseShift : map Complex.conjCLE 2 complexOrientation = -complexOrientation := by
  have p := Manifold.Orientation.negative_complex_conj.pointwise 0
  have e : AtlasOrientation.derivativeEquiv p.regular = Complex.conjCLE := by
    apply DFunLike.ext
    intro x
    exact DFunLike.congr_fun (mfderiv_eq_fderiv.trans Complex.conjCLE.fderiv) x
  rw [← e]
  exact p.preserves

private lemma dark_phaseShift :
    map reversedFrame 2 complexOrientation = -standardOrientation 2 := by
  rw [reversedFrame, ← map_trans, conj_phaseShift, Manifold.TangentOrientation.map_neg, clear_phaseShift]

private lemma markedPoint_turn (e : Manifold.Collars.OrientedEmbedding Y complexPlane) (a : Y.X)
    (l : Y.atlas.E ≃L[ℝ] Skein.Euclidean 2) (j : ℂ ≃L[ℝ] Skein.Euclidean 2)
    (h : map l 2 (Y.orientation.field a) = map j 2 complexOrientation) :
    push e.embedding 2 (cohomologyClass _ (markedPoint a l).w) = cohomologyClass _
      (origin j).w := by
  have p := e.preservesOrientation.pointwise a
  let L : Y.atlas.E ≃L[ℝ] ℂ := AtlasOrientation.derivativeEquiv p.regular
  have pL : map L 2 (Y.orientation.field a) = complexOrientation := p.preserves
  let u := (L.symm.trans l).trans j.symm
  have pu : map u 2 complexOrientation = complexOrientation := by
    rw [← map_trans, ← map_trans, ← pL, map_symm, map_symm, Equiv.symm_apply_apply, h,
        Equiv.symm_apply_apply]
    exact pL.symm
  have po :
      Manifold.Orientation.PreservesOrientation Manifold.Orientation.complexOrientation
        Manifold.Orientation.complexOrientation u :=
    Manifold.Orientation.positive_axis_linear u ((Manifold.Orientation.RightFirst.shift_basis ..).symm.trans pu)
  let g : Manifold.Collars.OrientedEmbedding complexPlane complexPlane := {
    f := fun z => -(u (e.f a)) + u z
    preservesOrientation := po.comp (Manifold.Orientation.positive_complex_add _)
    inj := fun _ _ hr => u.injective (add_left_cancel hr)
  }
  let i := e.comp g
  have ia : i.f a = (0 : ℂ) := neg_add_cancel _
  have dg : derivAt smoothPlane smoothPlane g.f (e.f a) = u.toContinuousLinearMap :=
    mfderiv_eq_fderiv.trans (u.hasFDerivAt.const_add _).fderiv
  have di : derivAt _ _ i.f a = u.toContinuousLinearMap.comp L.toContinuousLinearMap := by
    change derivAt _ _ (g.f ∘ e.f) _ = _
    rw [(placeHere g _).smoothAt.d_comp (placeHere e _).smoothAt, dg]
    rfl
  have hc : PushesFrame i (markedPoint a l).w (origin j).w := by
    constructor
    · funext x
      change ((origin j).w (i.f x)).comp (derivAt _ _ i.f x) = _
      by_cases hx : x = a
      · subst x
        rw [ia, markedPoint_at, markedPoint_at, di]
        apply DFunLike.ext
        intro v
        change j (j.symm (l (L.symm (L v)))) = l v
        rw [j.apply_symm_apply, L.symm_apply_apply]
      · rw [markedPoint_off _ (fun he => hx (i.inj (he.trans ia.symm))), markedPoint_off _ hx]
        rfl
    · intro z hz
      exact markedPoint_off _ fun ez => hz ⟨a, ia.trans ez.symm⟩
  rw [hc.cohomologyClass_eq (tidy_spots _), push_comp_eq e.embedding g.embedding rfl,
      push_complex g.preservesOrientation]

lemma markedPoint_degree_pos (e : Manifold.Collars.OrientedEmbedding Y complexPlane) (a : Y.X)
    (l : Y.atlas.E ≃L[ℝ] Skein.Euclidean 2)
    (h : map l 2 (Y.orientation.field a) = standardOrientation 2) :
    planeDegree (push e.embedding 2 (cohomologyClass _ (markedPoint a l).w)) = 1 := by
  rw [markedPoint_turn e a l standardFrame (h.trans clear_phaseShift.symm)]
  exact origin_degree standardFrame id _ (fun z => inPlane.apply_symm_apply _) IsPhase.circle_id

lemma markedPoint_degree_neg (e : Manifold.Collars.OrientedEmbedding Y complexPlane) (a : Y.X)
    (l : Y.atlas.E ≃L[ℝ] Skein.Euclidean 2)
    (h : map l 2 (Y.orientation.field a) = -standardOrientation 2) :
    planeDegree (push e.embedding 2 (cohomologyClass _ (markedPoint a l).w)) = -1 := by
  rw [markedPoint_turn e a l reversedFrame (h.trans dark_phaseShift.symm)]
  refine origin_degree reversedFrame Inv.inv _ (fun z => ?_) ?_
  · exact (inPlane.apply_symm_apply (Complex.conjCLE z.val)).trans (Circle.coe_inv_eq_conj z).symm
  · rw [_root_.map_neg]
    exact IsPhase.circle_id.inv

lemma markedPoint_degree (e : Manifold.Collars.OrientedEmbedding Y complexPlane) (a : Y.X)
    (l : Y.atlas.E ≃L[ℝ] Skein.Euclidean 2) :
    open Classical in planeDegree (push e.embedding 2 (cohomologyClass _ (markedPoint a l).w)) =
      if map l 2 (Y.orientation.field a) = standardOrientation 2 then 1 else -1 := by
  split_ifs with h
  · exact markedPoint_degree_pos _ _ _ h
  · exact markedPoint_degree_neg _ _ _ ((Orientation.eq_or_eq_neg _ (standardOrientation 2)
          (by simp [Skein.Euclidean])).resolve_left h)

/-- The compact charge of a configuration, measured using any planar embedding, agrees with its
geometric charge. -/
lemma spots_degree (e : Manifold.Collars.OrientedEmbedding Y complexPlane) (p : Configuration Y) :
    planeDegree (push e.embedding 2 (cohomologyClass _ p.w)) = charge p := by
  classical
  have aux (s : Finset Y.X) (q : Configuration Y) (hs : q.sites = s)
      (ha : ∀ a (h : a ∈ q.sites), ∃ h' : a ∈ p.sites, q.atSite a h = p.atSite a h') :
      planeDegree (push e.embedding 2 (cohomologyClass _ q.w)) =
        ∑ x ∈ s, if positiveAt p x then 1 else -1 := by
    induction s using Finset.induction_on generalizing q with
    | empty =>
      have : q.w = 0 := funext fun x => dite_eq_right (fun hx => Finset.notMem_empty x (hs ▸ hx))
      rw [this, cohomologyClass_zero, map_zero, map_zero, Finset.sum_empty]
    | @insert a s h ih =>
      have hq : a ∈ q.sites := hs.symm ▸ Finset.mem_insert_self ..
      have ht : ∀ x ∈ s, x ∈ q.sites :=
        fun x hx => hs.symm ▸ Finset.mem_insert_of_mem hx
      let l := q.atSite a hq
      let r : Configuration Y := ⟨s, fun x hx => q.atSite x (ht x hx)⟩
      have eqn : q.w = (markedPoint a l).w + r.w := by
        funext x
        by_cases hx : x = a
        · subst x
          rw [Pi.add_apply, markedPoint_at, FramedPoints.w, dite_eq_left hq, FramedPoints.w,
              dite_eq_right h, add_zero]
        · rw [Pi.add_apply, markedPoint_off _ hx, zero_add]
          unfold FramedPoints.w
          have : x ∈ q.sites ↔ x ∈ r.sites := by rw [hs]; simp [r, hx]
          split_ifs with hm hm' hm'
          · rfl
          · exact (hm' (this.mp hm)).elim
          · exact (hm (this.mpr hm')).elim
          · rfl
      have d : Disjoint (TangleCategory.support (markedPoint a l).w) (TangleCategory.support r.w) := by
        rw [markedPoint_supp, spot_support, disjoint_singleton_left]
        exact h
      rw [eqn, (tidy_spots _).cohomologyClass_add (tidy_spots _) d, map_add, map_add,
          ih r rfl (fun x hx => ha x (ht x hx)), markedPoint_degree, Finset.sum_insert h]
      obtain ⟨hp, hp'⟩ := ha a hq
      simp [l, hp', positiveAt, hp]
  exact aux p.sites p rfl (fun _ h => ⟨h, rfl⟩)

lemma markedPoint_choose (e : Manifold.Collars.OrientedEmbedding Y complexPlane) (a : Y.X)
    (v : Y.atlas.E) (hv : v ≠ 0) (n : ℤ) (hn : n = 1 ∨ n = -1) :
    ∃ l : Y.atlas.E ≃L[ℝ] Skein.Euclidean 2, 0 < l v 0 ∧
      planeDegree (push e.embedding 2 (cohomologyClass _ (markedPoint a l).w)) = n := by
  have p := e.preservesOrientation.pointwise a
  let B : Y.atlas.E ≃L[ℝ] ℂ := AtlasOrientation.derivativeEquiv p.regular
  have b : map B 2 (Y.orientation.field a) = complexOrientation := p.preserves
  let z : ℂ := B v
  have hz : z ≠ 0 := fun e => hv (B.injective (e.trans (map_zero B).symm))
  have q := (Manifold.Orientation.positive_complex_mul (inv_ne_zero hz)).pointwise z
  let U : ℂ ≃L[ℝ] ℂ := AtlasOrientation.derivativeEquiv q.regular
  have u : map U 2 complexOrientation = complexOrientation := q.preserves
  let V := B.trans U
  have vv : V v = 1 := by
    let L : ℂ →L[ℝ] ℂ := z⁻¹ • ContinuousLinearMap.id ℝ _
    exact (DFunLike.congr_fun (mfderiv_eq_fderiv.trans L.fderiv) z).trans (inv_mul_cancel₀ hz)
  have w : map V 2 (Y.orientation.field a) = complexOrientation := by rw [← map_trans,b,u]
  have k : 0 < standardFrame 1 0 := by simp [standardFrame,inPlane]
  rcases hn with rfl|rfl
  · refine ⟨V.trans standardFrame, ?_, markedPoint_degree_pos _ _ _ ?_⟩
    · change 0 < standardFrame (V v) 0
      rwa [vv]
    · rw [← map_trans, w, clear_phaseShift]
  · refine ⟨V.trans reversedFrame, ?_, markedPoint_degree_neg _ _ _ ?_⟩
    · change 0 < standardFrame (starRingEnd ℂ (V v)) 0
      rwa [vv, map_one]
    · rw [← map_trans, w, dark_phaseShift]

end VertexCharge

end

end OAI.Geometry.ExoticSphere
