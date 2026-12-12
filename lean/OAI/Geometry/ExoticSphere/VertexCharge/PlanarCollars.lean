import OAI.Geometry.ExoticSphere.Pages.PlanarPages
import OAI.Geometry.ExoticSphere.VertexCharge.PlaneOrientation
import OAI.Geometry.ExoticSphere.VertexCharge.TorusClasses

/-!
Polar coordinates compute the maps of phase and charge classes from collars into a planar page.
-/

/-! Compact-support cohomology of annulus and compatibility of `torusBandChargeClass` with
angular decomposition in the x coordinate. -/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace VertexCharge
open OAI.Topology.HermitianLine OAI.Topology.HermitianLine.Hc
open Set Function Filter TopologicalSpace _root_.Topology

open Manifold.Gluing Manifold.Surface
open scoped _root_.Manifold ContDiff

local instance annulusBandLoc : LocallyCompactSpace Band := isOpen_Ioo.locallyCompactSpace

abbrev AnnulusBand := Circle × Band

abbrev oriAnnulusBand :=
  Manifold.Orientation.rightFirst Manifold.Orientation.circleOrientation
    Manifold.Orientation.bandOrientation

def annulusBandChargeClass : Hc AnnulusBand 2 ≃+ ℤ :=
  (bandSuspension (by decide)).symm.trans winding

lemma annulusBandChargeClass_bandSuspension (x : Hc Circle 1) :
    annulusBandChargeClass (bandSuspension (by decide) x) = winding x := by
  rw [annulusBandChargeClass, AddEquiv.trans_apply, AddEquiv.symm_apply_apply]

lemma pos_bandHomeomorph :
    Manifold.Orientation.PreservesOrientation Manifold.Orientation.realOrientation
      Manifold.Orientation.bandOrientation bandHomeomorph := by
  apply Manifold.Orientation.positive_band_val.of_comp_left Subtype.val_injective
  rw [show Subtype.val ∘ bandHomeomorph = fun t => angle t / Real.pi from rfl]
  unfold angle
  apply Manifold.Orientation.positive_real
  · exact (contDiff_const.mul Real.contDiff_arctan).div_const _
  intro t
  rw [(((Real.hasDerivAt_arctan t).const_mul 2).div_const Real.pi).deriv]
  positivity

def polarChart (p : ℝ × ℝ) : AnnulusBand := (arc p.2, bandHomeomorph p.1)

lemma polarChart_open : IsOpenEmbedding polarChart :=
  (arc_open.prodMap bandHomeomorph.isOpenEmbedding).comp (Homeomorph.prodComm _ _).isOpenEmbedding

lemma polarChart_pos : Manifold.Orientation.PreservesOrientation xy oriAnnulusBand polarChart := by
  have a :
      Manifold.Orientation.PreservesOrientation Manifold.Orientation.realOrientation
        Manifold.Orientation.circleOrientation arc := by
    have hp :
        Manifold.Orientation.PreservesOrientation Manifold.Orientation.realOrientation
          Manifold.Orientation.realOrientation angle :=
      Manifold.Orientation.positive_real (show ContDiff ℝ ∞ angle from contDiff_const.mul Real.contDiff_arctan) fun t => by
        unfold angle
        rw [((Real.hasDerivAt_arctan t).const_mul 2).deriv]
        positivity
    exact hp.comp Manifold.Orientation.positive_circ
  exact (Manifold.Orientation.positive_swap_head_tail Manifold.Orientation.realOrientation
      Manifold.Orientation.realOrientation).comp (a.prod pos_bandHomeomorph)

lemma polarChart_index (x : Hc (ℝ × ℝ) 2) :
    annulusBandChargeClass (push polarChart_open 2 x) = index x := by
  obtain ⟨y, rfl⟩ := (suspend (by decide)).surjective x
  rw [push_comp_eq (IsOpenEmbedding.id.prodMap arc_open)
      (bandProdHomeomorph Circle).isOpenEmbedding rfl,← suspend_push (by decide) arc_open]
  change annulusBandChargeClass (bandSuspension (by decide) (push arc_open 1 y)) = _
  rw [annulusBandChargeClass_bandSuspension, winding_push, index, AddEquiv.trans_apply,
      AddEquiv.symm_apply_apply]

lemma polarChart_surj : Surjective (push polarChart_open 2) := by
  intro x
  refine ⟨index.symm (annulusBandChargeClass x), annulusBandChargeClass.injective ?_⟩
  rw [polarChart_index, index.apply_symm_apply]

lemma annulusBandChargeClass_to_plane {f : AnnulusBand → ℂ}
    (pf : Manifold.Orientation.PreservesOrientation oriAnnulusBand
      Manifold.Orientation.complexOrientation f)
    {ef : IsOpenEmbedding f} (x : Hc AnnulusBand 2) :
    planeDegree (push ef 2 x) = annulusBandChargeClass x := by
  obtain ⟨y, rfl⟩ := polarChart_surj x
  rw [← push_comp, polarChart_index, planeDegree_xy (polarChart_pos.comp pf)]

lemma annulusBandChargeClass_angular (x : Hc Band 1) (y : Hc Band 2) :
    annulusBandChargeClass (angular (by decide) (x, y)) =
      -degree (pull bandHomeomorph.isProperMap 1 x) := by
  have ey : y = 0 := (homeomorphEquiv bandHomeomorph 2).symm.injective (line_vanish.allEq _ _)
  obtain ⟨x, rfl⟩ := (homeomorphEquiv bandHomeomorph 1).surjective x
  rw [ey, angular_apply, map_zero, add_zero, tr_eq_push, pull_push,
      suspend_push, ← push_comp,
      push_comp_eq (Homeomorph.prodComm ℝ ℝ).isOpenEmbedding polarChart_open rfl,
      polarChart_index, plane_swap, map_neg, index, AddEquiv.trans_apply,
      AddEquiv.symm_apply_apply]

def regroupProduct : TorusBand ≃ₜ Circle × AnnulusBand := Homeomorph.prodAssoc _ _ _

lemma torusPhaseClass_slice (z : Hc (Circle × Circle) 1) :
    winding (pull (proper_slice antipode) 1 z) = (torusPhaseClass z).2 := by
  obtain ⟨⟨x, y⟩, rfl⟩ := (angular (by decide)).surjective z
  rw [slice_angular, torusPhaseClass_angular]

lemma torusPhaseClass_string (q : Circle) (z : Hc (Circle × Circle) 1) :
    winding (pull ((continuous_id.prodMk (continuous_const (y := q))).isProperMap) 1 z) =
      (torusPhaseClass z).1 := by
  obtain ⟨⟨x, y⟩, rfl⟩ := (angular (by decide)).surjective z
  rw [string_angular, torusPhaseClass_angular, number_const x _ 1]

lemma torusBandChargeClass_slice (z : Hc TorusBand 2) :
    (torusBandChargeClass z).1 =
      annulusBandChargeClass (pull ((proper_slice antipode).prodMap isProperMap_id) 2 z) := by
  obtain ⟨z, rfl⟩ := (bandSuspension (by decide)).surjective z
  rw [torusBandChargeClass_bandSuspension, ← bandSuspension_pull (by decide)
      (proper_slice antipode), annulusBandChargeClass_bandSuspension, torusPhaseClass_slice]

lemma torusBandChargeClass_string (q : Circle) (z : Hc TorusBand 2) :
    (torusBandChargeClass z).2 =
      -annulusBandChargeClass (pull (((continuous_id.prodMk
        (continuous_const (y := q))).isProperMap).prodMap isProperMap_id) 2 z) := by
  obtain ⟨z, rfl⟩ := (bandSuspension (by decide)).surjective z
  rw [torusBandChargeClass_bandSuspension, ← bandSuspension_pull (by decide)
      ((continuous_id.prodMk (continuous_const (y := q))).isProperMap),
      annulusBandChargeClass_bandSuspension, torusPhaseClass_string]

lemma torusBandChargeClass_angular (x : Hc AnnulusBand 1) (y : Hc AnnulusBand 2) :
    torusBandChargeClass (homeomorphEquiv regroupProduct.symm 2 (angular (by decide) (x, y))) =
      (annulusBandChargeClass y, bandSuspensionPhaseClass x) := by
  rw [tr_eq_pull]
  apply Prod.ext
  · rw [torusBandChargeClass_slice, ← pull_comp]
    change annulusBandChargeClass (pull (proper_slice antipode) 2 _) = _
    rw [slice_angular]
  · rw [torusBandChargeClass_string 1, ← pull_comp]
    change -annulusBandChargeClass (pull (isProperMap_id.prodMap (proper_slice 1)) 2 _) =
      bandSuspensionPhaseClass x
    rw [pull_angular _ (proper_slice 1), annulusBandChargeClass_angular, neg_neg,
        bandSuspensionPhaseClass_degree 1, pull_comp_eq bandHomeomorph.isProperMap (proper_slice 1) (show
          (fun t => ((1 : Circle), bandHomeomorph t)) = _ from rfl)]

lemma torusBandPhaseClass_slice (p : Circle) (z : Hc TorusBand 1) :
    torusBandPhaseClass z = bandSuspensionPhaseClass (pull ((proper_slice p).prodMap isProperMap_id)
        1 z) :=
  (bandSuspensionPhaseClass_pull (proper_slice p) z).symm

lemma torusBandPhaseClass_snd (x : Hc AnnulusBand 1) :
    torusBandPhaseClass (homeomorphEquiv regroupProduct.symm 1
        (pull isProperMap_snd_of_compactSpace 1 x)) = bandSuspensionPhaseClass x := by
  rw [torusBandPhaseClass_slice 1, tr_eq_pull, ← pull_comp]
  change bandSuspensionPhaseClass (pull (proper_slice 1) 1 _) = _
  rw [slice_snd]

def productChart {X : Type} (a : AnnulusBand → X) (z : TorusBand) := (z.1.1, a (z.1.2, z.2))

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X]
  {a : AnnulusBand → X}

omit [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X] in
lemma productChart_open (ha : IsOpenEmbedding a) :
    IsOpenEmbedding (productChart a) :=
  (IsOpenEmbedding.id.prodMap ha).comp regroupProduct.isOpenEmbedding

omit [LocallyCompactSpace X] [SecondCountableTopology X] in
lemma productChart_phaseClass (ha : IsOpenEmbedding a) (z : Hc TorusBand 1) :
    push (productChart_open ha) 1 z =
      pull isProperMap_snd_of_compactSpace 1 (push ha 1 (bandSuspensionPhaseClass.symm
            (torusBandPhaseClass z))) := by
  obtain ⟨z, rfl⟩ := (homeomorphEquiv regroupProduct.symm 1).surjective z
  obtain ⟨z, rfl⟩ := (bijective_snd (by decide) (bandSuspension_0 (X := Circle))).2 z
  rw [torusBandPhaseClass_snd, bandSuspensionPhaseClass.symm_apply_apply, tr_eq_push, ← push_comp]
  exact push_snd ha _

lemma productChart_chargeClass (ha : IsOpenEmbedding a) (z : Hc TorusBand 2) :
    push (productChart_open ha) 2 z =
      angular (by decide)
        (push ha 1 (bandSuspensionPhaseClass.symm (torusBandChargeClass z).2),
          push ha 2 (annulusBandChargeClass.symm (torusBandChargeClass z).1)) := by
  obtain ⟨z, rfl⟩ := (homeomorphEquiv regroupProduct.symm 2).surjective z
  obtain ⟨⟨x, y⟩, rfl⟩ := (angular (by decide)).surjective z
  rw [torusBandChargeClass_angular, bandSuspensionPhaseClass.symm_apply_apply,
      annulusBandChargeClass.symm_apply_apply,
      tr_eq_push, ← push_comp]
  exact push_angular _ ha x y

end VertexCharge

end

end OAI.Geometry.ExoticSphere

/-! Compact-support cohomology of `Pages.PlanarCurves` pages. -/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace VertexCharge
open OAI.Topology.HermitianLine OAI.Topology.HermitianLine.Hc
open Set Function Filter TopologicalSpace _root_.Topology

open Manifold.Gluing Manifold.Surface Pages.PlanarCurves
open scoped _root_.Manifold ContDiff
attribute [local instance] annulusBandLoc

abbrev BoundaryIndex (n : ℕ) := Option (Fin n)

abbrev Charges (n : ℕ) := Fin n → ℤ

def edge {n} : BoundaryIndex n → Charges n
  | none => fun _ => -1
  | some i => Pi.single i 1

lemma complexPhaseClass : Subsingleton (Hc ℂ 1) := by
  let e := Complex.equivRealProdCLM.toHomeomorph
  let k := (homeomorphEquiv e 1).trans (suspend (by decide)).symm
  exact ⟨fun _ _ => k.injective (zero_noncompact.allEq _ _)⟩

variable (n : ℕ)

private def puncture (i : Fin n) : ℂ := i.val

lemma page_open : IsOpenEmbedding (Subtype.val : (page n).X → ℂ) :=
  (open_puncturedPlane n).isOpenEmbedding_subtypeVal

private lemma page_pair : OpenClosedPair (Subtype.val : (page n).X → ℂ) (puncture n) := by
  refine ⟨page_open n, continuous_of_discreteTopology.isClosedEmbedding ?_,
    Subtype.range_coe⟩
  intro i j e
  exact Fin.ext (Nat.cast_injective (R := ℂ) e)

lemma pageZero : Subsingleton (Hc (page n).X 0) :=
  ⟨fun _ _ => push_injective_zero (page_open n) (zero_noncompact.allEq _ _)⟩

def pagePhaseClass : Hc (page n).X 1 ≃+ Charges n :=
  (AddEquiv.ofBijective _ ((page_pair n).delta_bijective
    (by decide) zero_noncompact complexPhaseClass)).symm.trans
      (AddEquiv.ofBijective number ⟨number_injective,
        fun _ => exists_integer continuous_of_discreteTopology Hc.eventually_cocompact⟩)

def pageChargeClass : Hc (page n).X 2 ≃+ ℤ :=
  (AddEquiv.ofBijective (push (page_open n) 2)
    ⟨(page_pair n).push_injective (by decide)
        (fun _ => ⟨0, (Hc.discrete 0).allEq _ _⟩),
      (page_pair n).push_surjective (Hc.discrete 1)⟩).trans planeDegree

variable {n}

lemma pageChargeClass_annulusBand {f : AnnulusBand → (page n).X}
    (pf : Manifold.Orientation.PreservesOrientation oriAnnulusBand (page n).orientation f)
    {ef : IsOpenEmbedding f} (x : Hc AnnulusBand 2) :
    pageChargeClass n (push ef 2 x) = annulusBandChargeClass x := by
  exact (congrArg planeDegree (push_comp ef (page_open n) x).symm).trans
    (annulusBandChargeClass_to_plane (pf.comp (positive_val n)) x)

lemma pagePhaseClass_potential (a : Charges n) {b : ℂ → ℝ}
    (cb : Continuous b) (tb : b =ᶠ[cocompact ℂ] 0)
    (hb : ∀ i : Fin n, b =ᶠ[𝓝 (i.val : ℂ)] fun _ => tau (a i)) :
    IsPhase (Circle.exp ∘ b ∘ Subtype.val) ((pagePhaseClass n).symm a) := by
  obtain ⟨x, rfl⟩ := exists_integer (a := a) continuous_of_discreteTopology Hc.eventually_cocompact
  have e : pagePhaseClass n ((page_pair n).delta (by decide) x) = number x := by
    rw [pagePhaseClass, AddEquiv.trans_apply]
    exact congrArg number ((AddEquiv.ofBijective _
      ((page_pair n).delta_bijective (by decide) zero_noncompact complexPhaseClass)).symm_apply_apply x)
  rw [← e, (pagePhaseClass n).symm_apply_apply]
  exact (page_pair n).delta_number x cb tb hb

def collarPoint (i : BoundaryIndex n) (z : AnnulusBand) : (page n).X :=
  cuff i (z.1, 4 * (1 + z.2.val))

def scaledRadius (w : Band) := 4 * (1 + w.val)

private lemma band_bound (z : AnnulusBand) :
    (Prod.map id scaledRadius z).2 ∈ Ioc (0 : ℝ) 8 := by
  change 4 * (1 + z.2.val) ∈ _
  constructor <;> linarith [z.2.property.1, z.2.property.2]

lemma collarPoint_pos (hn : n ≤ 3) (i : BoundaryIndex n) :
    Manifold.Orientation.PreservesOrientation oriAnnulusBand (page n).orientation
      (collarPoint i) := by
  have p :
      Manifold.Orientation.PreservesOrientation Manifold.Orientation.bandOrientation
        Manifold.Orientation.realOrientation scaledRadius :=
    Manifold.Orientation.positive_band_val.comp (Manifold.Orientation.positive_real (f := fun x => 4 * (1 + x)) (by fun_prop)
      (fun t => by rw [(((hasDerivAt_id' t).const_add 1).const_mul 4).deriv]; norm_num))
  exact Manifold.Orientation.positive_of fun z =>
    (((Manifold.Orientation.PreservesOrientation.identity Manifold.Orientation.circleOrientation).prod p).pointwise z).comp
      (positiveAt_cuff hn i (band_bound z))

lemma collarPoint_depth (hn : n ≤ 3) (i : BoundaryIndex n) (z : AnnulusBand) :
    depth i (collarPoint i z).val = 4 * (1 + z.2.val) :=
  depth_cuff hn i (band_bound z)

lemma collarPoint_range (hn : n ≤ 3) (i : BoundaryIndex n) (x : (page n).X) :
    x ∈ range (collarPoint i) ↔ depth i x.val < 8 := by
  constructor
  · rintro ⟨z, rfl⟩
    rw [collarPoint_depth hn]
    linarith [z.2.property.2]
  · intro h
    have k := depth_pos x.property i
    obtain ⟨θ, e⟩ := exists_collar_coordinate hn i x h.le
    refine ⟨(θ, ⟨depth i x.val / 4 - 1, by constructor <;> linarith⟩), ?_⟩
    change cuff i (θ, 4 * (1 + (depth i x.val / 4 - 1))) = x
    rwa [show 4 * (1 + (depth i x.val / 4 - 1)) = depth i x.val by ring]

lemma collarPoint_open (hn : n ≤ 3) (i : BoundaryIndex n) : IsOpenEmbedding (collarPoint i) := by
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap
    (continuous_iff_continuousAt.mpr fun x =>
      Skein.FramedFamily.LocalDiffeoAt.continuous ((collarPoint_pos hn i).pointwise x).regular) ?_
    (fun s hs => Skein.FramedFamily.LocalDiffeoAt.isOpen_image s hs fun x _ => ((collarPoint_pos hn i).pointwise x).regular)
  intro x y e
  have d := (cuff_inj (i := i) (j := i) hn (band_bound x) (band_bound y) e).2
  have a := congrArg Prod.fst d
  have b := congrArg Prod.snd d
  change 4 * (1 + x.2.val) = 4 * (1 + y.2.val) at b
  exact Prod.ext a (Subtype.ext (by linarith))

private def radialCutoff (r : ℝ) := min 1 (max 0 ((r-2)/4))

private lemma radialCutoff_low {r : ℝ} (h : r ≤ 2) : radialCutoff r = 0 := by
  rw [radialCutoff, max_eq_left (by linarith), min_eq_right (by norm_num)]

private lemma radialCutoff_high {r : ℝ} (h : 6 ≤ r) : radialCutoff r = 1 := by
  rw [radialCutoff, max_eq_right (by linarith), min_eq_left (by linarith)]

private lemma annulusBand_radialCutoff (k : ℤ) :
    IsPhase (fun z : AnnulusBand => Circle.exp (radialCutoff (scaledRadius z.2) * tau k))
      (bandSuspensionPhaseClass.symm k) := by
  let b (w : Band) := radialCutoff (scaledRadius w) * tau k
  have cb : Continuous b := by unfold b radialCutoff scaledRadius; fun_prop
  let lo : Band := ⟨-1/2, by constructor <;> norm_num⟩
  let hi : Band := ⟨1/2, by constructor <;> norm_num⟩
  have low (w : Band) (hw : w ≤ lo) : b w = 0 := by
    change w.val ≤ -1/2 at hw
    unfold b
    rw [radialCutoff_low (by unfold scaledRadius; linarith), zero_mul]
  have high (w : Band) (hw : hi ≤ w) : b w = tau k := by
    change 1/2 ≤ w.val at hw
    unfold b
    rw [radialCutoff_high (by unfold scaledRadius; linarith), one_mul]
  let u : AnnulusBand → Circle := fun z => Circle.exp (b z.2)
  have cu : Continuous u := Circle.exp.continuous.comp (cb.comp continuous_snd)
  have tail : u =ᶠ[cocompact AnnulusBand] 1 := by
    have hc : IsCompact ((univ : Set Circle) ×ˢ Icc lo hi) :=
      isCompact_univ.prod (by
        have e := bandOrderIso.symm.preimage_Icc (bandOrderIso.symm lo) (bandOrderIso.symm hi)
        have hc := bandHomeomorph.symm.isProperMap.isCompact_preimage
          (isCompact_Icc (a := bandOrderIso.symm lo) (b := bandOrderIso.symm hi))
        change IsCompact (bandOrderIso.symm ⁻¹' _) at hc
        simpa only [e, OrderIso.symm_apply_apply] using hc)
    filter_upwards [hc.compl_mem_cocompact] with z hz
    change Circle.exp (b z.2) = 1
    by_cases h : z.2 ≤ lo
    · rw [low _ h, Circle.exp_zero]
    · rw [high, exp_tau]
      exact le_of_not_ge (fun e => hz ⟨mem_univ _, (not_le.mp h).le, e⟩)
  have p := phase_spec u cu tail
  have e := bandSuspensionPhaseClass_eq 1 p cb (fun _ => rfl)
    (eventually_atBot.2 ⟨lo, low⟩) (eventually_atTop.2 ⟨hi, high⟩)
  have d : phase u cu tail = bandSuspensionPhaseClass.symm k :=
    bandSuspensionPhaseClass.eq_symm_apply.mpr e
  rw [← d]; exact p

private lemma deep_none : ∀ᶠ z in cocompact ℂ, depth (n := n) none z ≤ 2 := by
  filter_upwards [(isCompact_closedBall (0 : ℂ) 16).compl_mem_cocompact] with z hz
  have h : 16 < ‖z‖ := by
    rw [Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le] at hz
    exact hz
  unfold depth
  rw [div_le_iff₀ (by positivity)]
  linarith [le_max_right (1 : ℝ) ‖z‖]

private lemma shallow (hn : n ≤ 3) {i j : BoundaryIndex n} {z : ℂ}
    (ne : i ≠ j) (h : depth j z ≤ 2) : 6 ≤ depth i z :=
  le_of_not_ge (fun k => ne (depth_unique hn (k.trans (by norm_num))
    (h.trans (by norm_num))))

private lemma page_radialCutoff (hn : n ≤ 3) (i : BoundaryIndex n) (k : ℤ) :
    IsPhase (fun z : (page n).X => Circle.exp (radialCutoff (depth i z.val) * tau k))
      ((pagePhaseClass n).symm ((-k) • edge i)) := by
  let t := if i = none then 0 else k
  let b (z : ℂ) := radialCutoff (depth i z) * tau k - tau t
  have eq :
      (fun z : (page n).X => Circle.exp (radialCutoff (depth i z.val) * tau k)) =
        Circle.exp ∘ b ∘ Subtype.val := by
    funext z; simp [b, Circle.exp_sub, exp_tau]
  rw [eq]
  apply pagePhaseClass_potential
  · exact (((show Continuous radialCutoff by unfold radialCutoff; fun_prop).comp
      (depth_continuous i)).mul continuous_const).sub continuous_const
  · filter_upwards [deep_none (n := n)] with z hz
    by_cases h : i = none
    · simp [b, h, t, radialCutoff_low hz]
    · simp [b, t, h, radialCutoff_high (shallow hn h hz)]
  intro j
  have near : ∀ᶠ z in 𝓝 (j.val : ℂ), depth (some j) z ≤ 2 :=
    (depth_continuous _).continuousAt.eventually
      (ge_mem_nhds (by simp [depth]))
  filter_upwards [near] with z hz
  change radialCutoff (depth i z) * tau k - tau t = _
  cases i with
  | none => simp [t,edge,radialCutoff_high (shallow hn (i:=none) (by simp) hz)]
  | some l =>
    by_cases h : l = j
    · simp [t, edge, h, radialCutoff_low hz]
    · have k' : some l ≠ some j := fun e => h (Option.some.inj e)
      simp [t, edge, Ne.symm h, radialCutoff_high (shallow hn k' hz)]

lemma collarPoint_phaseClass (hn : n ≤ 3) (i : BoundaryIndex n) (x : Hc AnnulusBand 1) :
    pagePhaseClass n (push (collarPoint_open hn i) 1 x) = (-bandSuspensionPhaseClass x) • edge
      i := by
  obtain ⟨k, rfl⟩ := bandSuspensionPhaseClass.symm.surjective x
  rw [bandSuspensionPhaseClass.apply_symm_apply]
  apply (pagePhaseClass n).eq_symm_apply.mp
  refine Represents.uniq ?_ (page_radialCutoff hn i k)
  apply (annulusBand_radialCutoff k).push (collarPoint_open hn i)
  · funext z
    rw [comp_apply, collarPoint_depth hn]
    rfl
  · intro y hy
    have d := not_lt.mp ((collarPoint_range hn i y).not.mp hy)
    rw [radialCutoff_high (by linarith), one_mul, exp_tau]

end VertexCharge

end

end OAI.Geometry.ExoticSphere
