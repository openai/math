import OAI.Geometry.ExoticSphere.Decomposition.ExteriorCoordinates

/-!
In each planar base the target of compression consists of hole neighborhoods and a family of radial
curves. It is stable under contraction toward the real interval.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 2048

namespace Decomposition.Compression
open Decomposition
open Manifold.Gluing Manifold.Cutting
open Set Function Filter _root_.Topology
open Manifold.TangentOrientation
open Sum (inl inr)
open Western Western.PrismCut ExteriorCoords
open _root_.OAI.Geometry.ExoticSphere.Lattice Manifold.Surface
open Lattice.Pants Lattice.CollarWidth Manifold.Surface.Squaring Lattice.DoubleCover
  Manifold.Surface.RiemannSphere

/-! ## Vertical plane coordinates -/

section
namespace PlanarCompression

def pants (d : Bool) := cond d FourthHoleFilling.pants Pants.pants

abbrev surface (d) := (PlanarCompression.pants d).complement

abbrev interior (d) := (PlanarCompression.pants d).collaredSurface.inner.domain

def outerChart (d : Bool) := cond d DoubleCover.diskA Pants.diskA

def outerRadius (d : Bool) : ℝ := (outerChart d).scale⁻¹

def freeHole (d : Bool) : Fin 3 := cond d 0 Pants.A

def attachedHole (d c : Bool) : Fin 3 := cond d (ExteriorCoords.endIndex c) (cusp c)

lemma freeHole_slot (d) :
    (PlanarCompression.pants d).chart (freeHole d) = (outerChart d).infinityChart := by
  cases d <;> rfl

lemma pole_not_mem (d) : infty ∉ (PlanarCompression.pants d).complement := by
  intro e
  apply e
  apply mem_iUnion.mpr
  refine ⟨freeHole d, ?_⟩
  rw [freeHole_slot]
  exact (outerChart d).infty_mem_openImage

def orientCoord (d : Bool) (z : ℂ) := cond d (-z) z

lemma orientCoord_involutive (d z) : orientCoord d (orientCoord d z) = z := by
  cases d
  · rfl
  exact neg_neg _

def surfaceCoord (d) (x : surface d) := orientCoord d ((PlanarCompression.pants d).planeCoord x)

lemma surfaceCoord_emb (d) : IsClosedEmbedding (surfaceCoord d) := by
  cases d
  · exact (PlanarCompression.pants false).isClosedEmbedding_planeCoord (pole_not_mem false)
  exact (Homeomorph.neg ℂ).isClosedEmbedding.comp
    ((PlanarCompression.pants true).isClosedEmbedding_planeCoord (pole_not_mem true))

def interiorCoord (d) : (interior d).X → ℂ :=
  surfaceCoord d ∘ (PlanarCompression.pants d).collaredSurface.inner.f

lemma interiorCoord_inj (d) : Injective (interiorCoord d) :=
  (surfaceCoord_emb d).injective.comp (PlanarCompression.pants
      d).collaredSurface.inner.open_emb.injective

lemma interiorCoord_loc (d) :
    (interior d).atlas.LocalDiffeo smoothPlane.atlas (interiorCoord d) := by
  cases d
  · exact (PlanarCompression.pants false).localDiffeomorph_planeCoord (pole_not_mem false)
  have h : smoothPlane.atlas.LocalDiffeo smoothPlane.atlas (orientCoord true) :=
    fun z => Holomorphic.isLocalDiffeomorphAt_real (negatePlane.isLocalDiffeomorph z)
  exact SmoothStructure.LocalDiffeo.comp ((PlanarCompression.pants true).localDiffeomorph_planeCoord
      (pole_not_mem true)) h

lemma mem_range_surfaceCoord (d z) :
    z ∈ range (surfaceCoord d) ↔ ofComplex (orientCoord d z) ∈ surface d := by
  constructor
  · rintro ⟨x, rfl⟩
    rw [surfaceCoord, orientCoord_involutive, (PlanarCompression.pants d).ofComplex_planeCoord
        (pole_not_mem d)]
    exact x.prop
  intro e
  exact ⟨⟨_, e⟩, (congrArg (orientCoord d) (affineCoord_ofComplex _)).trans
      (orientCoord_involutive ..)⟩

def holeChart (d c : Bool) := cond c diskC (cond d DoubleCover.diskB Pants.diskB)

def collarRadius (d c : Bool) (t : Half) : ℝ :=
  (holeChart d c).scale * Real.exp ((holeChart d c).collarWidth.width * t.val)

lemma collarRadius_zero (d c) : collarRadius d c 0 = (holeChart d c).scale := by simp [collarRadius]

lemma collarRadius_pos (d c t) : 0 < collarRadius d c t :=
  mul_pos (holeChart d c).scale_pos (Real.exp_pos _)

lemma collarRadius_strict (d c) : StrictMono (collarRadius d c) :=
  fun _ _ h => mul_lt_mul_of_pos_left
    (Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left h (holeChart d c).collarWidth.positive))
      (holeChart d c).scale_pos

lemma collarRadius_cont (d c) : Continuous (collarRadius d c) := by
  unfold collarRadius
  fun_prop

lemma collarRadius_c (d t) : collarRadius d true t < 1 := by
  have k : Real.exp (thickness.width*t.val) < 9/8 := by
    rw [← breadth_eq]
    exact Real.exp_lt_exp.mpr (mul_lt_of_lt_one_right thickness.positive t.prop.2)
  change (1/16) * Real.exp (thickness.width*t.val) < 1
  linarith

def coverMap (d : Bool) (z : ℂ) := cond d (square z) z

def branchCondition (c : Bool) (z : ℂ) : Prop := c = true → 0 ≤ z.re

lemma branchCondition_closed (c) : IsClosed {z | branchCondition c z} := by
  cases c
  · simp [branchCondition]
  simp only [branchCondition, true_implies]
  exact isClosed_le continuous_const Complex.continuous_re

def holeCoord (d c : Bool) (z : ℂ) : ℂ :=
  cond c (coverMap d z - 1) (orientCoord d z)

lemma holeCoord_cont (d c) : Continuous (holeCoord d c) := by
  change Continuous (fun z => holeCoord d c z)
  cases c <;> cases d <;> simp only [holeCoord, Bool.cond_true, Bool.cond_false, coverMap, orientCoord, square] <;> fun_prop

lemma coverMap_re_pos (d z) (h : ‖holeCoord d true z‖ < 1) : 0 < (coverMap d z).re := by
  have b := lt_of_le_of_lt (Complex.abs_re_le_norm _) h
  change |(coverMap d z - 1).re| < 1 at b
  rw [Complex.sub_re, Complex.one_re] at b
  linarith [(abs_lt.mp b).1]

lemma re_pos_of_branchCondition (d z) (h : ‖holeCoord d true z‖ < 1) (k : 0 ≤ z.re) : 0 < z.re := by
  have a := coverMap_re_pos d z h
  cases d
  · exact a
  change 0 < (z^2).re at a
  rw [sq, Complex.mul_re] at a
  nlinarith

lemma branchCondition_near (d c t z)
    (h : ‖holeCoord d c z‖ ≤ collarRadius d c t) (g : branchCondition c z) :
    ∀ᶠ w in 𝓝 z, branchCondition c w := by
  cases c
  · exact .of_forall (fun _ e => by cases e)
  exact (Complex.continuous_re.continuousAt.eventually (le_mem_nhds
    (re_pos_of_branchCondition d z (h.trans_lt (collarRadius_c ..)) (g rfl)))).mono (fun _ l _ => l)

def holeDisk (d : Bool) (t : Half) (c : Bool) :=
  {z | ‖holeCoord d c z‖ < collarRadius d c t ∧ branchCondition c z}

def holeDisks (d t) := ⋃ c, holeDisk d t c

lemma holeDisk_open (d t c) : IsOpen (holeDisk d t c) := by
  refine isOpen_iff_mem_nhds.mpr ?_
  rintro z ⟨h, g⟩
  exact (((holeCoord_cont d c).norm.continuousAt.eventually (gt_mem_nhds h)).and
    (branchCondition_near d c t z h.le g))

lemma holeDisks_open (d t) : IsOpen (holeDisks d t) := isOpen_iUnion (holeDisk_open d t)

lemma closure_subset_larger_disks (d) {t u} (h : t < u) :
    closure (holeDisks d t) ⊆ holeDisks d u := by
  apply closure_minimal _ _ |>.trans (show
    (⋃ c, {z | ‖holeCoord d c z‖ ≤ collarRadius d c t ∧ branchCondition c z}) ⊆ holeDisks d u
      from iUnion_mono (fun c _ ⟨e, g⟩ => ⟨e.trans_lt (collarRadius_strict d c h), g⟩))
  · exact iUnion_mono fun _ _ ⟨e, g⟩ => ⟨e.le, g⟩
  · exact isClosed_iUnion_of_finite fun c =>
      (isClosed_le (holeCoord_cont d c).norm continuous_const).inter (branchCondition_closed c)

lemma freeHole_iff (d z) :
    ofComplex (orientCoord d z) ∈ ((PlanarCompression.pants d).chart (freeHole d)).openImage ↔
      outerRadius d < ‖z‖ := by
  have n : ‖orientCoord d z‖ = ‖z‖ := by
    cases d
    · rfl
    exact norm_neg _
  rw [freeHole_slot, (outerChart d).mem_infinity_openImage, n]
  rfl

lemma b_attachedHole_iff (d z) :
    ofComplex (orientCoord d z) ∈ ((PlanarCompression.pants d).chart
        (attachedHole d false)).openImage ↔ z ∈ holeDisk d 0 false := by
  have e : (PlanarCompression.pants d).chart (attachedHole d false) = (holeChart d false).affineChart 0 := by cases d <;> rfl
  rw [e, (holeChart d false).mem_affine_openImage, sub_zero, holeDisk, collarRadius_zero]
  exact ⟨fun a => ⟨a, fun h => by cases h⟩, And.left⟩

lemma c_attachedHole_iff (d z) :
    ofComplex (orientCoord d z) ∈ ((PlanarCompression.pants d).chart
        (attachedHole d true)).openImage ↔ z ∈ holeDisk d 0 true := by
  have base : ‖holeCoord d true z‖ < collarRadius d true 0 ↔
      ofComplex (coverMap d z) ∈ (diskC.affineChart 1).openImage := by
    rw [collarRadius_zero, diskC.mem_affine_openImage]; rfl
  cases d
  · exact base.symm.trans
      ⟨fun h => ⟨h, fun _ => (coverMap_re_pos false z (h.trans (collarRadius_c ..))).le⟩, And.left⟩
  change ofComplex (-z) ∈ negativeRootChart.openImage ↔ _
  have twin : square (-z) = coverMap true z := neg_sq z
  rw [← twin, DoubleCover.preimage_diskC] at base
  constructor
  · intro h
    refine ⟨base.mpr (.inr h), fun _ => ?_⟩
    obtain ⟨x, -, g⟩ := h
    have e : -rootAtC x = -z := isOpenEmbedding_ofComplex.injective g
    rw [← neg_inj.mp e]
    exact (root_re_pos _).le
  rintro ⟨h, k⟩
  refine (base.mp h).resolve_left ?_
  rintro ⟨x, -, g⟩
  have e : rootAtC x = -z := isOpenEmbedding_ofComplex.injective g
  have := root_re_pos x
  rw [e, Complex.neg_re] at this
  linarith [k rfl]

lemma attachedHole_iff (d c z) :
    ofComplex (orientCoord d z) ∈ ((PlanarCompression.pants d).chart (attachedHole d c)).openImage ↔
      z ∈ holeDisk d 0 c := by
  cases c
  · exact b_attachedHole_iff ..
  exact c_attachedHole_iff ..

lemma all_ports : ∀ d i, i = freeHole d ∨ ∃ c, i = attachedHole d c := by decide

lemma mem_surfaceRange (d z) :
    z ∈ range (surfaceCoord d) ↔ ‖z‖ ≤ outerRadius d ∧ z ∉ holeDisks d 0 := by
  rw [mem_range_surfaceCoord]
  constructor
  · intro h
    refine ⟨le_of_not_gt (fun e => h (mem_iUnion.mpr ⟨_, (freeHole_iff ..).mpr e⟩)), ?_⟩
    rintro k
    obtain ⟨c, g⟩ := mem_iUnion.mp k
    exact h (mem_iUnion.mpr ⟨_, (attachedHole_iff d c z).mpr g⟩)
  rintro ⟨h, k⟩ e
  obtain ⟨i, g⟩ := mem_iUnion.mp e
  rcases all_ports d i with rfl|⟨c,rfl⟩
  · exact h.not_gt ((freeHole_iff ..).mp g)
  exact k (mem_iUnion.mpr ⟨_, (attachedHole_iff ..).mp g⟩)

lemma surfaceRange_compact (d) : IsCompact (range (surfaceCoord d)) :=
  isCompact_range (surfaceCoord_emb d).continuous

def collarPoint (d c : Bool) (x : Circle) (t : Half) :=
  surfaceCoord d ((PlanarCompression.pants d).collaredSurface.collar.map ((attachedHole d c, x), t))

lemma holeCoord_collarPoint (d c x t) :
    holeCoord d c (collarPoint d c x t) = radial (holeChart d c).collarWidth
      (holeChart d c).scale x t := by
  cases c <;> cases d
  · exact baseCoord_B ..
  · change - -coverCoord (coverCollar portB x t) = _
    rw [neg_neg]
    exact coverCoord_B ..
  · change baseCoord (baseCollar Pants.C x t) - 1 = _
    rw [baseCoord_C, add_sub_cancel_left]
    rfl
  · change square (-coverCoord (coverCollar portMinus x t)) - 1 = _
    rw [coverCoord_neg, neg_neg, root_sq, add_sub_cancel_left]
    rfl

lemma collarPoint_radius (d c x t) :
    ‖holeCoord d c (collarPoint d c x t)‖ = collarRadius d c t := by
  rw [holeCoord_collarPoint]
  exact norm_radial _ _ (holeChart d c).scale_pos _ _

lemma collarPoint_branchCondition (d c x t) : branchCondition c (collarPoint d c x t) := by
  rintro rfl
  cases d
  · exact (coverMap_re_pos false _ ((collarPoint_radius ..).trans_lt (collarRadius_c ..))).le
  change 0 ≤ (-coverCoord (coverCollar portMinus x t)).re
  rw [coverCoord_neg, neg_neg]; exact (root_re_pos _).le

lemma same_collarPoint (d c x t z)
    (h : holeCoord d c (collarPoint d c x t) = holeCoord d c z) (p : branchCondition c z) :
    collarPoint d c x t = z := by
  cases c
  · exact (show Involutive (orientCoord d) from orientCoord_involutive d).injective h
  cases d
  · exact sub_left_inj.mp h
  have q :=
    re_pos_of_branchCondition true _ ((collarPoint_radius true true x t).trans_lt
        (collarRadius_c ..))
    (collarPoint_branchCondition _ _ _ _ rfl)
  refine (Squaring.square_eq_iff.mp (sub_left_inj.mp h)).resolve_right ?_
  intro e
  rw [e, Complex.neg_re] at q
  linarith [p rfl]

lemma find_collarPoint (d c t z)
    (h : ‖holeCoord d c z‖ = collarRadius d c t) (p : branchCondition c z) :
    ∃ x, collarPoint d c x t = z := by
  have n := collarRadius_pos d c t
  let y := (collarRadius d c t)⁻¹ • holeCoord d c z
  let x : Circle := ⟨y, by
    change dist y 0 = 1
    rw [dist_zero_right]
    dsimp only [y]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr n), h, inv_mul_cancel₀ n.ne']⟩
  refine ⟨x, same_collarPoint _ _ _ _ _ ?_ p⟩
  rw [holeCoord_collarPoint]
  change (holeChart d c).scale • Real.exp ((holeChart d c).collarWidth.width * t.val) • y = _
  rw [← mul_smul]
  exact smul_inv_smul₀ n.ne' _

lemma as_collarPoint (d c z) (hz : z ∈ range (surfaceCoord d)) (u) :
    z ∈ holeDisk d u c ↔ ∃ x t, t < u ∧ z = collarPoint d c x t := by
  constructor
  · rintro ⟨h, p⟩
    have lo : collarRadius d c 0 ≤ ‖holeCoord d c z‖ :=
      le_of_not_gt (fun g => ((mem_surfaceRange ..).mp hz).2 (mem_iUnion.mpr ⟨c, g, p⟩))
    have : PreconnectedSpace Half := Subtype.preconnectedSpace isPreconnected_Ico
    obtain ⟨t, -, g⟩ := isPreconnected_univ.intermediate_value
      (mem_univ _) (mem_univ _) (collarRadius_cont d c).continuousOn
      (show ‖holeCoord d c z‖ ∈ _ from ⟨lo, h.le⟩)
    obtain ⟨x, f⟩ := find_collarPoint d c t z g.symm p
    exact ⟨x, t, (collarRadius_strict d c).lt_iff_lt.mp (g.trans_lt h), f.symm⟩
  rintro ⟨x, t, h, rfl⟩
  exact ⟨(collarPoint_radius ..).trans_lt (collarRadius_strict _ _ h),
      collarPoint_branchCondition d c x t⟩

lemma freeHole_radius (d x) :
    ‖surfaceCoord d ((PlanarCompression.pants d).collaredSurface.collar.boundary (freeHole d, x))‖ =
      outerRadius d := by
  cases d
  · change ‖baseCoord (baseCollar Pants.A x 0)‖ = _
    rw [baseCoord_A, norm_inv, norm_radial _ _ Pants.diskA.scale_pos]
    change ((outerChart false).scale * Real.exp (_ * 0))⁻¹ = _
    rw [mul_zero, Real.exp_zero, mul_one]; rfl
  change ‖-coverCoord (coverCollar portA x 0)‖ = _
  rw [norm_neg, coverCoord_A, norm_inv, norm_radial _ _ DoubleCover.diskA.scale_pos]
  change ((outerChart true).scale * Real.exp (_ * 0))⁻¹ = _
  rw [mul_zero, Real.exp_zero, mul_one]; rfl

lemma interiorCoord_outer (d x) : ‖interiorCoord d x‖ < outerRadius d := by
  have h : IsOpen (range (interiorCoord d)) :=
    (interiorCoord_loc d).isLocalHomeomorph.isOpenMap.isOpen_range
  have g : range (interiorCoord d) ⊆ Metric.closedBall 0 (outerRadius d) := by
    rintro _ ⟨x, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    exact ((mem_surfaceRange ..).mp (mem_range_self _)).1
  have l := interior_maximal g h (mem_range_self x)
  rwa [interior_closedBall', Metric.mem_ball, dist_zero_right] at l

lemma collarPoint_not_interiorCoord (d c x) :
    collarPoint d c x 0 ∉ range (interiorCoord d) := by
  rintro ⟨y, e⟩
  exact (PlanarCompression.pants d).collaredSurface.inner_not_boundary y
    ⟨_, (surfaceCoord_emb d).injective e.symm⟩

lemma mapsTo_surfaceRange (d) {f : ℂ → ℂ} (j : Injective f)
    (size : ∀ z, ‖f z‖ ≤ ‖z‖)
    (fixed : ∀ z ∈ holeDisks d 0, f z = z) :
    MapsTo f (range (surfaceCoord d)) (range (surfaceCoord d)) := by
  intro z hz
  obtain ⟨h, g⟩ := (mem_surfaceRange ..).mp hz
  exact (mem_surfaceRange ..).mpr ⟨(size z).trans h,
    fun e => g ((j (fixed _ e)) ▸ e)⟩

lemma mapsTo_interiorRange (d) (f : ℂ → ℂ) (j : Injective f)
    (s : MapsTo f (range (surfaceCoord d)) (range (surfaceCoord d)))
    (size : ∀ z, ‖f z‖ ≤ ‖z‖)
    (fixed : ∀ c x, f (collarPoint d c x 0) = collarPoint d c x 0) :
    MapsTo f (range (interiorCoord d)) (range (interiorCoord d)) := by
  rintro _ ⟨x, rfl⟩
  obtain ⟨y, e⟩ := s (show interiorCoord d x ∈ _ from mem_range_self _)
  rcases (PlanarCompression.pants d).collaredSurface.inner_or_boundary y with ⟨u,rfl⟩|⟨⟨i,a⟩,rfl⟩
  · exact ⟨u, e⟩
  rcases all_ports d i with rfl|⟨c,rfl⟩
  · have b := freeHole_radius d a
    rw [e] at b
    exact False.elim ((interiorCoord_outer d x).not_ge (b ▸ size _))
  exact False.elim (collarPoint_not_interiorCoord d c a ⟨x, j ((fixed _ _).trans e).symm⟩)

def ramifiedComponent : Fin 3 → Bool := ![true, false, false]

def componentCoords : BaseSurfaces → Fin 3 × ℂ
  | .inl x => (0,surfaceCoord true x)
  | .inr (.inl x) => (1,surfaceCoord false x)
  | .inr (.inr x) => (2,surfaceCoord false x)

lemma componentCoords_inj : Injective componentCoords := by
  rintro (x|x|x) (y|y|y) h
  · exact congrArg _ ((surfaceCoord_emb true).injective (congrArg Prod.snd h))
  · cases congrArg Prod.fst h
  · cases congrArg Prod.fst h
  · cases congrArg Prod.fst h
  · exact congrArg (inr ∘ inl) ((surfaceCoord_emb false).injective (congrArg Prod.snd h))
  · cases congrArg Prod.fst h
  · cases congrArg Prod.fst h
  · cases congrArg Prod.fst h
  exact congrArg (inr ∘ inr) ((surfaceCoord_emb false).injective (congrArg Prod.snd h))

lemma componentCoords_attachedCollar (c i x t) :
    componentCoords (includeSurface (attachedCollar c i x t)) =
      (i, collarPoint (ramifiedComponent i) c x t) := by
  fin_cases i <;> rfl

def radialCurve (d c : Bool) (v : angleInterval) := liftedRadius c d (angleParam v)

lemma componentCoords_holeCenter (c i v r) :
    componentCoords (includeSurface (ExteriorCoords.holeCenter c i v r)) =
      (i, radialCurve (ramifiedComponent i) c v r) := by
  have h := congrArg baseCoord (lift_h c v r)
  fin_cases i
  · refine Prod.ext rfl ?_
    change -coverCoord (otherLift (lift c v r)) = _
    rw [liftCoord_otherLift, neg_neg]
    exact lift_branch ..
  · exact Prod.ext rfl h
  exact Prod.ext rfl h

def targetRegion (d : Bool) := holeDisks d quarter ∪ {z | ∃ c v r, radialCurve d c v r = z}

lemma projectSurface_mem_surfaceRange (y) :
    (componentCoords y).2 ∈ range (surfaceCoord (ramifiedComponent (componentCoords y).1)) := by
  rcases y with y|y|y <;> exact ⟨_,rfl⟩

lemma verticalTrim_componentCoords (x : VerticalBundles) :
    x ∈ verticalTrim ↔ (componentCoords (projectSurface x)).2 ∈ targetRegion
      (ramifiedComponent (componentCoords (projectSurface x)).1) := by
  rw [verticalTrim_iff]
  generalize projectSurface x = y
  constructor
  · intro h
    obtain ⟨c, g⟩ := mem_iUnion.mp h
    rcases g with ⟨i,x',t,l,rfl⟩|⟨i,v,r,rfl⟩
    · rw [componentCoords_attachedCollar]
      exact Or.inl (mem_iUnion.mpr ⟨c, (collarPoint_radius ..).trans_lt
        (collarRadius_strict (ramifiedComponent i) c l), collarPoint_branchCondition _ _ _ _⟩)
    rw [componentCoords_holeCenter]
    exact Or.inr ⟨c, v, r, rfl⟩
  rintro (h|⟨c,v,r,e⟩)
  · obtain ⟨c, g⟩ := mem_iUnion.mp h
    obtain ⟨x', t, l, e⟩ := (as_collarPoint _ _ _ (projectSurface_mem_surfaceRange y) _).mp g
    refine mem_iUnion.mpr ⟨c, Or.inl ⟨(componentCoords y).1, x', t, l, componentCoords_inj ?_⟩⟩
    rw [componentCoords_attachedCollar]
    exact Prod.ext rfl e
  refine mem_iUnion.mpr ⟨c, Or.inr ⟨(componentCoords y).1, v, r, componentCoords_inj ?_⟩⟩
  rw [componentCoords_holeCenter]
  exact Prod.ext rfl e.symm

lemma verticalTrim_closed_gap (d) : IsClosed (range (surfaceCoord d) \ targetRegion d) := by
  have h : IsOpen (surfaceCoord d ⁻¹' targetRegion d) := by
    cases d
    · let g : surface false → VerticalBundles := fun x => inr (inl (1, x))
      rw [show surfaceCoord false ⁻¹' targetRegion false = g ⁻¹' verticalTrim from
        Set.ext fun x => (verticalTrim_componentCoords (g x)).symm]
      exact verticalTrim_open.preimage (continuous_inr.comp
        (continuous_inl.comp (continuous_const.prodMk continuous_id)))
    let g : surface true → VerticalBundles := fun x => inl (1, x)
    rw [show surfaceCoord true ⁻¹' targetRegion true = g ⁻¹' verticalTrim from
      Set.ext fun x => (verticalTrim_componentCoords (g x)).symm]
    exact verticalTrim_open.preimage (continuous_inl.comp
      (continuous_const.prodMk continuous_id))
  have g := (surfaceCoord_emb d).isClosedMap _ h.isClosed_compl
  rwa [← preimage_compl, image_preimage_eq_inter_range, inter_comm] at g

lemma verticalTrim_gap (d) : IsCompact (range (surfaceCoord d) \ targetRegion d) :=
  (surfaceRange_compact d).of_isClosed_subset (verticalTrim_closed_gap d) sdiff_subset

end PlanarCompression
end

/-! The actual open set (even filled through both holes, in the plane) is vertically
star-shaped. -/

namespace PlanarCompression

/-- Towards [0,1] on the real axis. -/
structure ContractsTowardInterval (z w : ℂ) : Prop where
  re_lower : min z.re 1 ≤ w.re
  re_upper : w.re ≤ max z.re 0
  down : w.im ∈ Icc (min 0 z.im) (max 0 z.im)

variable {z w : ℂ}

namespace ContractsTowardInterval
variable (h : ContractsTowardInterval z w)
include h

lemma im_abs : |w.im| ≤ |z.im| := by
  have ⟨a, b⟩ := h.down
  exact abs_le.mpr ⟨(le_min (neg_nonpos_of_nonneg (abs_nonneg _)) (neg_abs_le _)).trans a,
    b.trans (max_le (abs_nonneg _) (le_abs_self _))⟩

lemma re_abs (x : ℝ) (l : 0 ≤ x) (u : x ≤ 1) :
    |w.re - x| ≤ |z.re - x| := by
  rw [abs_sub_le_iff]
  rcases h with ⟨a, b, -⟩
  rw [min_le_iff] at a
  rw [le_max_iff] at b
  constructor
  · rcases b with b|b
    · exact (sub_le_sub_right b _).trans (le_abs_self _)
    · exact (sub_nonpos.mpr (b.trans l)).trans (abs_nonneg _)
  rcases a with a|a
  · exact (sub_le_sub_left a _).trans (by rw [abs_sub_comm]; exact le_abs_self _)
  · exact (sub_nonpos.mpr (u.trans a)).trans (abs_nonneg _)

lemma re_same (l : z.re ∈ Icc (0 : ℝ) 1) : w.re = z.re :=
  le_antisymm ((max_eq_left l.1) ▸ h.re_upper) ((min_eq_left l.2) ▸ h.re_lower)

lemma branchCondition_of (l : 0 ≤ z.re) : 0 ≤ w.re :=
  (le_min l zero_le_one).trans h.re_lower

lemma dist_le (x : ℝ) (g : |w.re - x| ≤ |z.re - x|) :
    ‖w - x‖ ≤ ‖z - x‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.ofReal_re,
    Complex.ofReal_im, sub_zero, ← sq]
  exact add_le_add (sq_le_sq.mpr g) (sq_le_sq.mpr h.im_abs)

lemma size : ‖w‖ ≤ ‖z‖ := by
  simpa using h.dist_le 0 (h.re_abs 0 le_rfl zero_le_one)

lemma near_one : ‖w - 1‖ ≤ ‖z - 1‖ := by
  simpa using h.dist_le 1 (h.re_abs 1 zero_le_one le_rfl)

lemma c_le (d) (l : 0 ≤ z.re) :
    ‖holeCoord d true w‖ ≤ ‖holeCoord d true z‖ := by
  cases d
  · exact h.near_one
  have g : |w.re - -1| ≤ |z.re - -1| := by
    have a := h.re_upper
    rw [max_eq_left l] at a
    exact (abs_of_nonneg (by linarith [h.branchCondition_of l])).trans_le
      ((sub_le_sub_right a _).trans (le_abs_self _))
  have a : ‖w - -1‖ ≤ ‖z - -1‖ := by simpa using h.dist_le _ g
  change ‖w^2 - 1‖ ≤ ‖z^2 - 1‖
  rw [show w^2-1 = (w-1)*(w - -1) by ring,
    show z^2-1 = (z-1)*(z - -1) by ring, norm_mul,norm_mul]
  exact mul_le_mul h.near_one a (norm_nonneg _) (norm_nonneg _)

lemma in_holeDisk (d t c) (m : z ∈ holeDisk d t c) : w ∈ holeDisk d t c := by
  refine ⟨lt_of_le_of_lt ?_ m.1, fun k => h.branchCondition_of (m.2 k)⟩
  cases c
  · cases d
    · exact h.size
    change ‖-w‖ ≤ ‖-z‖
    simpa using h.size
  exact h.c_le d (m.2 rfl)

end ContractsTowardInterval

open Western.Transport Western.PlanarSection

/-! ## Arc pairs -/

variable (d : Bool)

lemma radialCurve_re (c v r) : (radialCurve d c v r).re ∈ Icc (0 : ℝ) 1 :=
  ⟨(branch_pos _ (lift_shallow c v r).1).le,
    (Complex.re_le_norm _).trans (branch_small _ (lift_shallow c v r).2).le⟩

lemma radialCurve_con (c) : Continuous (uncurry (radialCurve d c)) :=
  continuous_iff_continuousAt.mpr (fun z =>
    (liftedRadius_cont c d _ z.2 (angleParam_admissible _ z.1).rightHalfPlane).comp (x := z)
      (f := Prod.map angleParam id)
      (angleParam_cont.prodMap continuous_id).continuousAt)

lemma radialCurve_b (v) : StrictMono (fun r => (radialCurve d false v r).re) := by
  simpa only [radialCurve, sideSign, neg_neg, one_mul] using (angleParam_admissible false
      v).orderedLifts d

lemma radialCurve_c (v) : StrictAnti (fun r => (radialCurve d true v r).re) := by
  intro r s e
  simpa only [radialCurve, sideSign, neg_mul, one_mul, neg_lt_neg_iff] using
    (angleParam_admissible true v).orderedLifts d e

lemma radialCurve_real (c r) : (radialCurve d c PrismCut.width.center r).im = 0 :=
  liftedRadius_im ..

lemma radialCurve_tip (v) : radialCurve d false v upperEnd = radialCurve d true v upperEnd := by
  unfold radialCurve liftedRadius
  rw [(angleParam_admissible false v).transportAt.line,
      (angleParam_admissible true v).transportAt.line]

lemma low_le (r : ClosedBand) : lowerEnd ≤ r := lowerEnd_val.trans_le r.prop.1

lemma le_high (r : ClosedBand) : r ≤ upperEnd := r.prop.2.trans_eq upperEnd_val.symm

lemma radialCurve_meets (v r s)
    (e : (radialCurve d false v r).re = (radialCurve d true v s).re) :
    radialCurve d false v r = radialCurve d true v s := by
  have b := (radialCurve_b d v).monotone (le_high r)
  have c := (radialCurve_c d v).antitone (le_high s)
  have f : (radialCurve d false v r).re = (radialCurve d false v upperEnd).re :=
    le_antisymm b (by rw [radialCurve_tip, e]; exact c)
  have g : (radialCurve d true v s).re = (radialCurve d true v upperEnd).re := by
    rw [← e, f, radialCurve_tip]
  rw [(radialCurve_b d v).injective f, (radialCurve_c d v).injective g, radialCurve_tip]

lemma radialCurve_eq_of_re_eq (v b c r s)
    (e : (radialCurve d b v r).re = (radialCurve d c v s).re) :
    radialCurve d b v r = radialCurve d c v s := by
  cases b <;> cases c
  · rw [(radialCurve_b d v).injective e]
  · exact radialCurve_meets _ _ _ _ e
  · exact (radialCurve_meets _ _ _ _ e.symm).symm
  rw [(radialCurve_c d v).injective e]

def gap (v : angleInterval) :=
  Icc (radialCurve d false v lowerEnd).re (radialCurve d true v lowerEnd).re

lemma radialCurve_gap (c v r) : (radialCurve d c v r).re ∈ gap d v := by
  cases c
  · refine ⟨(radialCurve_b d v).monotone (low_le _),
      ((radialCurve_b d v).monotone (le_high r)).trans ?_⟩
    rw [radialCurve_tip]
    exact (radialCurve_c d v).antitone (low_le _)
  refine ⟨((radialCurve_b d v).monotone (low_le upperEnd)).trans ?_,
    (radialCurve_c d v).antitone (low_le _)⟩
  rw [radialCurve_tip]
  exact (radialCurve_c d v).antitone (le_high _)

lemma find_radialCurve (x v) (h : x ∈ gap d v) : ∃ c r, (radialCurve d c v r).re = x := by
  have u (c) : Continuous (fun r => (radialCurve d c v r).re) :=
    Complex.continuous_re.comp ((radialCurve_con d c).comp (continuous_const.prodMk continuous_id))
  rcases le_total x (radialCurve d false v upperEnd).re with l|l
  · obtain ⟨r, -, e⟩ := isPreconnected_univ.intermediate_value (mem_univ _) (mem_univ _)
      (u false).continuousOn (show x ∈ _ from ⟨h.1, l⟩)
    exact ⟨_, _, e⟩
  rw [radialCurve_tip] at l
  obtain ⟨r, -, e⟩ := isPreconnected_univ.intermediate_value (mem_univ _) (mem_univ _)
    (u true).continuousOn (show x ∈ _ from ⟨l, h.2⟩)
  exact ⟨_, _, e⟩

lemma radialCurve_start (c v) : ∃ x, radialCurve d c v lowerEnd = collarPoint d c x 0 := by
  cases d
  · refine ⟨angleChart c (angleParam v), ?_⟩
    exact congrArg baseCoord (annulusMap_low ..)
  refine ⟨holeAngle c v.val 1, ?_⟩
  rw [radialCurve, ← lift_branch, lift_low]
  have s := neg_neg (coverCoord (liftedParameter c v.val))
  rw [← liftCoord_otherLift] at s
  refine s.symm.trans ?_
  cases c
  · rw [liftedParameter_B']; rfl
  rw [liftedParameter_C']; rfl

lemma start_holeDisk (c v) : radialCurve d c v lowerEnd ∈ holeDisk d quarter c := by
  obtain ⟨x, e⟩ := radialCurve_start d c v
  rw [e]
  exact ⟨(collarPoint_radius ..).trans_lt (collarRadius_strict _ _ quarter_pos),
      collarPoint_branchCondition _ _ _ _⟩

/-- At phase v some arc point is in E. -/
def anglesHitting (E : Set ℂ) : Set angleInterval :=
  {v | ∃ c r, radialCurve d c v r ∈ E}

lemma anglesHitting_closed {E} (h : IsClosed E) : IsClosed (anglesHitting d E) := by
  have e : anglesHitting d E = ⋃ c, Prod.fst '' (uncurry (radialCurve d c) ⁻¹' E) := by
    ext v
    constructor
    · rintro ⟨c, r, k⟩
      exact mem_iUnion.mpr ⟨c, (v, r), k, rfl⟩
    intro k
    obtain ⟨c, ⟨v, r⟩, g, rfl⟩ := mem_iUnion.mp k
    exact ⟨_, _, g⟩
  rw [e]
  exact isClosed_iUnion_of_finite (fun c =>
    isClosedMap_fst_of_compactSpace _ (h.preimage (radialCurve_con d c)))

def anglesOutsideGap (x : ℝ) : Set angleInterval :=
  {v | x ≤ (radialCurve d false v lowerEnd).re ∨ (radialCurve d true v lowerEnd).re ≤ x}

lemma anglesOutsideGap_closed (x) : IsClosed (anglesOutsideGap d x) := by
  have h (c) : Continuous (fun v => (radialCurve d c v lowerEnd).re) :=
    Complex.continuous_re.comp ((radialCurve_con d c).comp (continuous_id.prodMk continuous_const))
  exact (isClosed_le continuous_const (h false)).union (isClosed_le (h true) continuous_const)

lemma miss_or_gap (x v) : v ∈ anglesOutsideGap d x ∨ x ∈ gap d v := by
  by_cases h : v ∈ anglesOutsideGap d x
  · exact Or.inl h
  exact Or.inr ⟨le_of_not_ge (fun g => h (.inl g)), le_of_not_ge (fun g => h (.inr g))⟩

lemma anglesOutsideGap_hits (c v r) (h : v ∈ anglesOutsideGap d (radialCurve d c v r).re) :
    ∃ b, radialCurve d c v r = radialCurve d b v lowerEnd := by
  obtain ⟨l, u⟩ := radialCurve_gap d c v r
  rcases h with e|e
  · exact ⟨_, radialCurve_eq_of_re_eq _ _ _ _ _ _ (le_antisymm e l)⟩
  exact ⟨_, radialCurve_eq_of_re_eq _ _ _ _ _ _ (le_antisymm u e)⟩

/-- A point vertically between a span point and its shadow either lies on a (possibly different)
span or is below an endpoint (= inside a shell). -/
lemma vertical_intersection (w : ℂ) (c v r)
    (x : (radialCurve d c v r).re = w.re)
    (f : ℝ → ℝ) (cf : Continuous f) (jf : Injective f)
    (l : f 0 ≤ f w.im) (u : f w.im ≤ f (radialCurve d c v r).im) :
    w ∈ targetRegion d := by
  let H : Set ℂ := {z | z.re = w.re ∧ f w.im ≤ f z.im}
  let L : Set ℂ := {z | z.re = w.re ∧ f z.im ≤ f w.im}
  have ch : IsClosed H := (isClosed_eq Complex.continuous_re continuous_const).inter
    (isClosed_le continuous_const (cf.comp Complex.continuous_im))
  have cl : IsClosed L := (isClosed_eq Complex.continuous_re continuous_const).inter
    (isClosed_le (cf.comp Complex.continuous_im) continuous_const)

  have cover : univ ⊆ anglesHitting d H ∪ (anglesHitting d L ∪ anglesOutsideGap d w.re) := by
    intro a _
    rcases miss_or_gap d w.re a with h|h
    · exact Or.inr (Or.inr h)
    obtain ⟨b, s, e⟩ := find_radialCurve _ _ _ h
    rcases le_total (f w.im) (f (radialCurve d b a s).im) with l|l
    · exact Or.inl ⟨_, _, e, l⟩
    exact Or.inr (Or.inl ⟨_, _, e, l⟩)
  have other : PrismCut.width.center ∈ anglesHitting d L ∪ anglesOutsideGap d w.re := by
    rcases miss_or_gap d w.re PrismCut.width.center with h|h
    · exact Or.inr h
    obtain ⟨b, s, e⟩ := find_radialCurve _ _ _ h
    refine Or.inl ⟨_, _, e, ?_⟩
    rwa [radialCurve_real]

  have := angleInterval_connected
  obtain ⟨a, -, ⟨b, s, e, k⟩, g⟩ := isPreconnected_closed_iff.mp isPreconnected_univ _ _
    (anglesHitting_closed d ch) ((anglesHitting_closed d cl).union (anglesOutsideGap_closed ..)) cover
    ⟨v, trivial, c, r, x, u⟩ ⟨_, trivial, other⟩
  rcases g with ⟨b',s',e',k'⟩|h
  · rw [radialCurve_eq_of_re_eq _ _ _ _ _ _ (e'.trans e.symm)] at k'
    exact Or.inr ⟨_, _, _, Complex.ext e (jf (le_antisymm k' k))⟩
  obtain ⟨b', t⟩ := anglesOutsideGap_hits d b a s (e.symm ▸ h)
  rw [t] at e k
  refine Or.inl (mem_iUnion.mpr ⟨_, ContractsTowardInterval.in_holeDisk ?_ _ _ _
        (start_holeDisk d b' a)⟩)
  refine ⟨by rw [e]; exact min_le_left .., by rw [e]; exact le_max_left .., ?_⟩
  let y := (radialCurve d b' a lowerEnd).im
  have i : (0 : ℝ) ∈ Icc (min 0 y) (max 0 y) := ⟨min_le_left .., le_max_left ..⟩
  have j : y ∈ Icc (min 0 y) (max 0 y) := ⟨min_le_right .., le_max_right ..⟩
  obtain ⟨p, m, kp⟩ := isPreconnected_Icc.intermediate_value i j cf.continuousOn
    (show f w.im ∈ _ from ⟨l, k⟩)
  exact jf kp ▸ m

lemma contract_mem_targetRegion (h : ContractsTowardInterval z w) (t : z ∈ targetRegion d) :
    w ∈ targetRegion d := by
  rcases t with t|⟨c,v,r,rfl⟩
  · obtain ⟨c, g⟩ := mem_iUnion.mp t
    exact Or.inl (mem_iUnion.mpr ⟨c, h.in_holeDisk _ _ _ g⟩)
  have e := (h.re_same (radialCurve_re d c v r)).symm
  obtain ⟨l, u⟩ := h.down
  rcases le_total 0 (radialCurve d c v r).im with p|p
  · rw [min_eq_left p] at l
    rw [max_eq_right p] at u
    exact vertical_intersection d w _ _ _ e _ continuous_id injective_id l u
  rw [min_eq_right p] at l
  rw [max_eq_left p] at u
  exact vertical_intersection d w _ _ _ e _ continuous_id.neg neg_injective (neg_le_neg u)
    (neg_le_neg l)

lemma holeCoord_axis_b (x : ℝ) (p : 0 ≤ x) : ‖holeCoord d false x‖ = x := by
  cases d
  · exact (Complex.norm_real _).trans (Real.norm_of_nonneg p)
  exact (norm_neg _).trans ((Complex.norm_real _).trans (Real.norm_of_nonneg p))

lemma holeCoord_axis_c (x : ℝ) (p : x ∈ Icc (0 : ℝ) 1) :
    ‖holeCoord d true x‖ = 1 - cond d (x^2) x := by
  have a (u : ℝ) (l : u ≤ 1) : ‖(u : ℂ)-1‖ = 1-u := by
    rw [norm_sub_rev, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real]
    exact Real.norm_of_nonneg (sub_nonneg.mpr l)
  cases d
  · exact a _ p.2
  change ‖(x : ℂ)^2 - 1‖ = 1 - x^2
  rw [← Complex.ofReal_pow]
  exact a _ (pow_le_one₀ p.1 p.2)

lemma interval_subset_targetRegion (x : ℝ) (p : x ∈ Icc (0 : ℝ) 1) :
    (x : ℂ) ∈ targetRegion d := by
  let y (c) := (radialCurve d c PrismCut.width.center lowerEnd).re
  have py (c) : y c ∈ Icc (0 : ℝ) 1 := radialCurve_re ..
  have g (c) : (y c : ℂ) ∈ holeDisk d quarter c := by
    rw [show (y c : ℂ) = radialCurve d c PrismCut.width.center lowerEnd from Complex.ext rfl
        (radialCurve_real d c lowerEnd).symm]
    exact start_holeDisk ..
  rcases miss_or_gap d x PrismCut.width.center with e|e
  · left; apply mem_iUnion.mpr
    rcases e with l|l
    · refine ⟨false, (lt_of_le_of_lt ?_ (g false).1), fun k => by cases k⟩
      rw [holeCoord_axis_b _ _ p.1, holeCoord_axis_b _ _ (py false).1]
      exact l
    refine ⟨true, (lt_of_le_of_lt ?_ (g true).1), fun _ => p.1⟩
    rw [holeCoord_axis_c _ _ p, holeCoord_axis_c _ _ (py true)]
    apply sub_le_sub_left
    cases d
    · exact l
    exact pow_le_pow_left₀ (py true).1 l _
  obtain ⟨c, r, h⟩ := find_radialCurve _ _ _ e
  exact Or.inr ⟨_, _, _, Complex.ext h (radialCurve_real ..)⟩

end PlanarCompression

end Decomposition.Compression

end

end OAI.Geometry.ExoticSphere
