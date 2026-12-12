import OAI.Geometry.ExoticSphere.Decomposition.Bars

/-!
The punctured torus of a handle carries two generator loops. The diagonal represents their product
and the peripheral loop their commutator.
-/

namespace OAI.Geometry.ExoticSphere

/-!
## The handle graph and annular charts

Picture U by its square [-π,π]² with open radius 1/4 disk removed.
-/
noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Decomposition.Bars
open Decomposition
open Manifold.Gluing Manifold.Cutting
open Set Function Filter _root_.Topology

open Incidence _root_.OAI.Geometry.ExoticSphere.Lattice Manifold.TorusGluing
open Lattice.AttachingRegions
open Manifold.Surface Manifold.TangentOrientation

open Seams _root_.OAI.Geometry.ExoticSphere.Decomposition.Bars
open Bars.Pairing Bars.Transport
open Sum (inl inr)

open Bars.Handle hiding PageSpace
open Real

abbrev surfaceInterior := surface.body.inner.domain

namespace PuncturedTorus

abbrev arg (u : Circle) := Complex.arg (u : ℂ)

abbrev rad (p : Angles) := ‖(⟨arg p.1, arg p.2⟩ : ℂ)‖

lemma abs_arg_exp {x : ℝ} (hx : |x| ≤ π) : |arg (Circle.exp x)| = |x| := by
  unfold arg
  rw [abs_le] at hx
  rcases hx.1.eq_or_lt with e|e
  · rw [← e, ← Circle.exp_add_two_pi, show -π + 2 * π = π by ring]
    rw [Circle.arg_exp (by linarith [pi_pos]) le_rfl, abs_neg]
  rw [Circle.arg_exp e hx.2]

lemma rad_well (z : openDisk holeChart.radius) : rad (holeChart.map z) = 1/4 * ‖(z : ℂ)‖ := by
  have h : ‖scaleQuarter z‖ < π := (norm_scaleQuarter_lt z).trans (by linarith [pi_gt_three])
  change ‖(⟨arg (Circle.exp _), arg (Circle.exp _)⟩ : ℂ)‖ = _
  have x := abs_lt.mp ((Complex.abs_re_le_norm _).trans_lt h)
  have y := abs_lt.mp ((Complex.abs_im_le_norm _).trans_lt h)
  unfold arg
  rw [Circle.arg_exp x.1 x.2.le, Circle.arg_exp y.1 y.2.le]
  change ‖scaleQuarter z‖ = _
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num)]

lemma inside (p : Angles) : p ∈ puncturedTorus.oneSidedRegion.inside ↔ 1/4 < rad p := by
  change p ∈ puncturedTorus.complement \ range (fun t => puncturedTorus.collar (t, 0)) ↔ _
  rw [puncturedTorus.complement_diff_rim, DiskFamily.interiorSet, mem_compl_iff, mem_iUnion]
  change (¬ ∃ _ : Unit, p ∈ holeChart.closedImage) ↔ _
  rw [exists_const]
  rw [← not_le, not_iff_not]
  constructor
  · rintro ⟨z, h, rfl⟩
    rw [rad_well]
    linarith [(mem_closedUnitDisk _).mp h]
  intro h
  let w : ℂ := ⟨arg p.1, arg p.2⟩
  let z := (4 : ℝ) • w
  have hw : ‖w‖ ≤ 1/4 := h
  have hz : ‖z‖ ≤ 1 := by rw [norm_smul]; norm_num; linarith
  refine ⟨⟨z, mem_openDisk.mpr (hz.trans_lt holeChart.one_lt_radius)⟩,
      (mem_closedUnitDisk z).mpr hz, ?_⟩
  change torusExp (scaleQuarter z) = p
  rw [show scaleQuarter z = w by unfold scaleQuarter z; rw [smul_smul]; norm_num]
  exact Prod.ext (Circle.exp_arg _) (Circle.exp_arg _)

abbrev point (p : Angles) (h : 1/4 < rad p) : surfaceInterior.X :=
  ⟨p, (inside p).mpr h⟩

lemma large (u : surfaceInterior.X) : 1/4 < rad u.val := (inside _).mp u.prop

lemma rad_sq (p : Angles) : rad p ^ 2 = arg p.1 ^ 2 + arg p.2 ^ 2 := by
  rw [rad, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  ring

lemma x_le (p : Angles) : |arg p.1| ≤ rad p := Complex.abs_re_le_norm ⟨_,_⟩

lemma y_le (p : Angles) : |arg p.2| ≤ rad p := Complex.abs_im_le_norm ⟨_,_⟩

abbrev antipode := Circle.exp π

lemma antipode_neg : Circle.exp (-π) = antipode := by
  rw [← Circle.exp_add_two_pi, show -π + 2 * π = π by ring]

open scoped unitInterval

abbrev AngleRange := Icc (-π) π

lemma arg_mem (u) : arg u ∈ AngleRange :=
  ⟨(Complex.neg_pi_lt_arg _).le, Complex.arg_le_pi _⟩

lemma arg_antipode : arg antipode = π := Circle.arg_exp (by linarith [pi_pos]) le_rfl

def clampAngle (x : ℝ) := max (-π) (min π (8 * π * x))

lemma clampAngle_right {x} (h : 1/8 ≤ x) : clampAngle x = π := by
  unfold clampAngle
  rw [min_eq_left (by nlinarith [pi_pos]), max_eq_right (by linarith [pi_pos])]

lemma clampAngle_left {x} (h : x ≤ -(1/8)) : clampAngle x = -π := by
  unfold clampAngle
  rw [max_eq_left (min_le_of_right_le (by nlinarith [pi_pos]))]

def angleHomotopy (t : I) (x : ℝ) := (1 - (t : ℝ)) * x + (t : ℝ) * clampAngle x

lemma angleHomotopy_antipode (t) : angleHomotopy t π = π := by
  rw [angleHomotopy, clampAngle_right (by linarith [pi_gt_three])]
  ring

lemma angleHomotopy_neg_antipode (t) : angleHomotopy t (-π) = -π := by
  rw [angleHomotopy, clampAngle_left (by linarith [pi_gt_three])]
  ring

def circleHomotopy (t : I) (u : Circle) := Circle.exp (angleHomotopy t (arg u))

lemma circleHomotopy_antipode (t) : circleHomotopy t antipode = antipode := by
  rw [circleHomotopy, arg_antipode, angleHomotopy_antipode]

lemma circleHomotopy_exp (t) {x} (h : x ∈ AngleRange) :
    circleHomotopy t (Circle.exp x) = Circle.exp (angleHomotopy t x) := by
  rcases h.1.eq_or_lt with e|e
  · rw [← e, antipode_neg, circleHomotopy_antipode, angleHomotopy_neg_antipode, antipode_neg]
  rw [circleHomotopy, arg, Circle.arg_exp e h.2]

lemma circleHomotopy_zero (u) : circleHomotopy 0 u = u := by
  simp [circleHomotopy, angleHomotopy, arg]

lemma circleHomotopy_one {x} (h : x ∈ AngleRange) :
    circleHomotopy 1 (Circle.exp x) = Circle.exp (clampAngle x) := by
  rw [circleHomotopy_exp _ h]; simp [angleHomotopy]

lemma circleHomotopy_far {x} (h : x ∈ AngleRange) (k : 1/8 ≤ |x|) :
    circleHomotopy 1 (Circle.exp x) = antipode := by
  rw [circleHomotopy_one h]
  rcases le_abs.mp k with k|k
  · rw [clampAngle_right k]
  · rw [clampAngle_left (by linarith), antipode_neg]

lemma cont_circleHomotopy : Continuous (fun z : I × Circle => circleHomotopy z.1 z.2) := by
  let f : I × AngleRange → I × Circle := fun z => (z.1, Circle.exp z.2.val)
  have c : Continuous f := by fun_prop
  have q := c.isClosedMap.isQuotientMap c (fun ⟨t, u⟩ => ⟨(t, ⟨_, arg_mem u⟩),
    Prod.ext rfl (Circle.exp_arg u)⟩)
  apply q.continuous_iff.mpr
  have e := funext (fun z : I × AngleRange => circleHomotopy_exp z.1 z.2.property)
  change Continuous (fun z : I × AngleRange => circleHomotopy z.1 (Circle.exp z.2.val))
  rw [e]
  unfold angleHomotopy clampAngle
  fun_prop

lemma arg_circleHomotopy (t) (u) : |arg u| ≤ |arg (circleHomotopy t u)| := by
  let x := arg u
  have h : |angleHomotopy t x| ≤ π := by
    have s : clampAngle x ∈ AngleRange :=
      ⟨le_max_left .., max_le (by linarith [pi_pos]) (min_le_left ..)⟩
    exact abs_le.mpr ((convex_Icc (-π) π) (arg_mem u) s
      (sub_nonneg.mpr t.property.2) t.property.1 (sub_add_cancel ..))
  rw [circleHomotopy, abs_arg_exp h]
  rcases le_total 0 x with k|k
  · have l : x ≤ clampAngle x :=
      le_sup_of_le_right (le_min (arg_mem u).2 (by nlinarith [pi_gt_three]))
    rw [abs_of_nonneg k]
    apply le_trans _ (le_abs_self _)
    unfold angleHomotopy
    change x ≤ _ * x + _ * clampAngle x
    nlinarith [t.property.1]
  · have l : clampAngle x ≤ x :=
      max_le (arg_mem u).1 (min_le_of_right_le (by nlinarith [pi_gt_three]))
    rw [abs_of_nonpos k]
    apply le_trans _ (neg_le_abs _)
    unfold angleHomotopy
    change -x ≤ -(_ * x + _ * clampAngle x)
    nlinarith [t.property.1]

def retractionHomotopy (t : I) (u : surfaceInterior.X) : surfaceInterior.X :=
  point (circleHomotopy t u.val.1, circleHomotopy t u.val.2) ((large u).trans_le (by
    apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [rad_sq, rad_sq]
    exact add_le_add (sq_le_sq.mpr (arg_circleHomotopy ..)) (sq_le_sq.mpr (arg_circleHomotopy ..))))

lemma cont_retractionHomotopy :
    Continuous (fun z : I × surfaceInterior.X => retractionHomotopy z.1 z.2) :=
  ((cont_circleHomotopy.comp (continuous_fst.prodMk
          ((continuous_subtype_val.comp continuous_snd).fst))).prodMk
    (cont_circleHomotopy.comp (continuous_fst.prodMk ((continuous_subtype_val.comp continuous_snd).snd)))).subtype_mk _

lemma retractionHomotopy_zero (u) : retractionHomotopy 0 u = u :=
  Subtype.ext (Prod.ext (circleHomotopy_zero _) (circleHomotopy_zero _))

def retract : C(surfaceInterior.X, surfaceInterior.X) :=
  ⟨retractionHomotopy 1, cont_retractionHomotopy.comp (continuous_const.prodMk continuous_id)⟩

def axisA : C(Circle, surfaceInterior.X) where
  toFun z := point (antipode, z)
    ((show 1/4 < |arg antipode| from by rw [arg_antipode, abs_of_pos pi_pos]; linarith [pi_gt_three]).trans_le
      (x_le (antipode, z)))
  continuous_toFun := (continuous_const.prodMk continuous_id).subtype_mk _

def axisB : C(Circle, surfaceInterior.X) where
  toFun z := point (z⁻¹, antipode)
    ((show 1/4 < |arg antipode| from by rw [arg_antipode, abs_of_pos pi_pos]; linarith [pi_gt_three]).trans_le
      (y_le (z⁻¹, antipode)))
  continuous_toFun := (ContinuousInv.continuous_inv.prodMk continuous_const).subtype_mk _

abbrev origin := axisA antipode

lemma antipode_inv : antipode⁻¹ = antipode := (Circle.exp_neg π).symm.trans antipode_neg

lemma b_antipode : axisB antipode = origin := Subtype.ext (Prod.ext antipode_inv rfl)

end PuncturedTorus

/-! ## Annular charts -/

open PuncturedTorus

abbrev OpenAnnulus := smoothCircle.prod openBand

abbrev annulusOrientation : Orientation.Field OpenAnnulus :=
  Manifold.Orientation.rightFirst Manifold.Orientation.circleOrientation
    Manifold.Orientation.bandOrientation

structure AnnulusEmbedding where
  f : C(OpenAnnulus.X, surfaceInterior.X)
  inj : Injective f
  pos : Manifold.Orientation.PreservesOrientation annulusOrientation surface.cell.orientation f

namespace PuncturedTorus

/-- Extended a,b strip width (-2,2), scaled down to (-1,1). -/
def transverseAngle (w : Band) := -π + (2 * δ) * w.val

lemma transverseAngle_bounds (w) : -π - 1/4 ≤ transverseAngle w ∧ transverseAngle w ≤ -π + 1/4 := by
  unfold transverseAngle
  constructor <;> nlinarith [width_le, width_pos, w.prop.1, w.prop.2]

def transversePoint (w) := Circle.exp (transverseAngle w)

lemma large_transversePoint (w) : 2 < |arg (transversePoint w)| := by
  obtain ⟨h, k⟩ := transverseAngle_bounds w
  rcases le_total (-π) (transverseAngle w) with l|l
  · rw [transversePoint, abs_arg_exp (abs_le.mpr ⟨l, by linarith [pi_gt_three]⟩)]
    linarith [neg_le_abs (transverseAngle w), pi_gt_three]
  · rw [transversePoint, ← Circle.exp_add_two_pi,
      abs_arg_exp (abs_le.mpr (by constructor <;> linarith [pi_gt_three]))]
    linarith [le_abs_self (transverseAngle w + 2*π), pi_gt_three]

lemma transversePoint_inj : Injective transversePoint := by
  intro x y h
  have e := Circle.exp_injOn_Icc (by linarith [pi_gt_three])
    (show transverseAngle x ∈ Icc _ _ from transverseAngle_bounds x)
    (show transverseAngle y ∈ Icc _ _ from transverseAngle_bounds y) h
  exact Subtype.ext (mul_left_cancel₀ (mul_ne_zero (by norm_num) width_pos.ne')
    (add_left_cancel e))

abbrev annulusCoord : OpenAnnulus.X → Angles := fun p => (transversePoint p.2, p.1)

lemma positive_annulusCoord :
    Manifold.Orientation.PreservesOrientation annulusOrientation
      Manifold.Orientation.torusOrientation annulusCoord := by
  have h :
      Manifold.Orientation.PreservesOrientation Manifold.Orientation.bandOrientation
        Manifold.Orientation.circleOrientation transversePoint :=
    (Manifold.Orientation.positive_band_val.comp (Manifold.Orientation.positive_real (f := fun t => -π + (2*δ) * t)
      (by fun_prop) (fun t => by simp; linarith [width_pos]))).comp Manifold.Orientation.positive_circ
  have s :
      Manifold.Orientation.PreservesOrientation annulusOrientation
        (Manifold.Orientation.leftFirst Manifold.Orientation.bandOrientation
          Manifold.Orientation.circleOrientation) Prod.swap :=
    (Manifold.Orientation.positive_swap_head_tail Manifold.Orientation.bandOrientation Manifold.Orientation.circleOrientation).inverse (fun _ => rfl) (fun x => ⟨x.swap, rfl⟩)
  exact s.comp (h.leftProd (Manifold.Orientation.PreservesOrientation.identity
        Manifold.Orientation.circleOrientation))

lemma annulusCoord_inj : Injective annulusCoord :=
  fun _ _ e => Prod.ext (congrArg Prod.snd e) (transversePoint_inj (congrArg Prod.fst e))

lemma one_lt_rad_annulusCoord (p) : 1 < rad (annulusCoord p) :=
  (lt_trans (by norm_num) (large_transversePoint p.2)).trans_le (x_le (annulusCoord p))

lemma one_lt_rad_generator (b) (p) : 1 < rad (directionEquiv b (annulusCoord p)) := by
  cases b
  · rw [directionEquiv_false]; exact one_lt_rad_annulusCoord p
  · rw [annulusCoord, directionEquiv_true]
    exact (lt_trans (by norm_num) (large_transversePoint p.2)).trans_le
      (y_le (p.1⁻¹, transversePoint p.2))

def diagonal := TorusMatrix.shear (-1)

lemma diagonal_map (x y) :
    diagonal.act (x,y) = (x * y⁻¹,y) := by rw [diagonal,TorusMatrix.shear_act]; simp

lemma one_lt_rad_diag (p) : 1 < rad (diagonal.act (annulusCoord p)) := by
  rw [annulusCoord, diagonal_map]
  by_contra! h
  let x := transversePoint p.2 * p.1⁻¹
  let y := p.1
  have small : |arg x + arg y| ≤ 2 :=
    (abs_add_le _ _).trans (by linarith [(x_le (x, y)).trans h, (y_le (x, y)).trans h])
  have e : Circle.exp (arg x + arg y) = transversePoint p.2 :=
    (Circle.exp_add _ _).trans ((congrArg₂ (·*·) (Circle.exp_arg x) (Circle.exp_arg y)).trans
      (inv_mul_cancel_right (transversePoint p.2) y))
  apply (large_transversePoint p.2).not_ge
  rw [← e, abs_arg_exp (by linarith [pi_gt_three])]
  exact small

def annulusOfMatrix (m : TorusMatrix) (d : 0 < m.det)
    (r : ∀ p, 1 < rad (m.act (annulusCoord p))) : AnnulusEmbedding where
  f := ⟨fun p => point _ (lt_trans (by norm_num) (r p)),
    (positive_annulusCoord.comp (Manifold.Orientation.positive_turn d)).regular.contMDiff.continuous.subtype_mk _⟩
  inj := fun _ _ h => annulusCoord_inj (m.diffeomorph.injective (congrArg Subtype.val h))
  pos := positive_surface.of_comp_left Subtype.val_injective (positive_annulusCoord.comp (Manifold.Orientation.positive_turn d))

end PuncturedTorus

def generatorAnnulus (b : Bool) : AnnulusEmbedding :=
  annulusOfMatrix (quarterTurn b) (by cases b <;> decide) (one_lt_rad_generator b)

def diagonalAnnulus : AnnulusEmbedding :=
  annulusOfMatrix diagonal (by decide) one_lt_rad_diag

lemma generatorAnnulus_clear (b p) : 1 < rad ((generatorAnnulus b).f p).val :=
  one_lt_rad_generator ..

def depth (w : Band) : OpenUnit :=
  ⟨(w.val + 1)/2, by constructor <;> linarith [w.prop.1, w.prop.2]⟩

def slotDepth (t : OpenUnit) : Band :=
  ⟨2 * t.val - 1, by constructor <;> linarith [t.prop.1, t.prop.2]⟩

lemma depth_slot (t) : depth (slotDepth t) = t :=
  Subtype.ext (by dsimp [depth, slotDepth]; ring)

lemma slot_depth (w) : slotDepth (depth w) = w :=
  Subtype.ext (by dsimp [depth, slotDepth]; ring)

lemma positive_depth :
    Manifold.Orientation.PreservesOrientation Manifold.Orientation.bandOrientation
      Manifold.Orientation.openIntervalOrientation depth :=
  Manifold.Orientation.positive_pos_val.of_comp_left Subtype.val_injective
    (Manifold.Orientation.positive_band_val.comp
    (Manifold.Orientation.positive_real (f := fun t => (t+1)/2) (by fun_prop) (fun t => by simp)))

abbrev peripheralAnnulusMap (p : OpenAnnulus.X) :=
  surface.body.innerCollar (((), p.1), depth p.2)

lemma positive_peripheralAnnulusMap :
    Manifold.Orientation.PreservesOrientation annulusOrientation surface.cell.orientation
      peripheralAnnulusMap := by
  have h :=
    (Manifold.Orientation.Boundary.positive_boundary_iff surface.cell.toRegionOver _
        surface.cell.orientation negative_leg.regular).mp negative_leg
  rw [Manifold.Orientation.rightFirst_neg_left, AtlasOrientation.neg_neg] at h
  exact ((Manifold.Orientation.PreservesOrientation.identity
        Manifold.Orientation.circleOrientation).prod positive_depth).comp h

def peripheralAnnulus : AnnulusEmbedding where
  f := ⟨peripheralAnnulusMap, positive_peripheralAnnulusMap.regular.contMDiff.continuous⟩
  inj := by
    intro x y e
    apply_fun surface.body.inner.f at e
    change surface.body.inner.f (surface.body.innerCollar _) = surface.body.inner.f
      (surface.body.innerCollar _) at e
    rw [surface.body.map_innerCollar, surface.body.map_innerCollar] at e
    have h := surface.body.collar.emb.injective e
    exact Prod.ext (congrArg (Prod.snd ∘ Prod.fst) h)
      ((show LeftInverse slotDepth depth from slot_depth).injective
        (Subtype.ext (congrArg (fun t : Half => t.val) (congrArg Prod.snd h))))
  pos := positive_peripheralAnnulusMap

abbrev onPage (a : AnnulusEmbedding) (x : Angles) (w : Band) : handlePage.X :=
  handlePage.body.inner.f (x.1, a.f (x.2, w))

lemma onPage_d (x w) :
    onPage peripheralAnnulus x w =
    handlePage.body.collar.map (pageParametrization.chart () x, toHalf (depth w)) :=
  Prod.ext rfl (surface.body.map_innerCollar _)

lemma rad_peripheral (z t) :
    rad (surface.body.collar.map (((), z), t)).val < 1 := by
  change rad (holeChart.map (holeChart.annulusMap (z, Band.pos t))) < 1
  rw [rad_well]
  have : ‖(holeChart.annulusMap (z, Band.pos t)).val‖ < 3/2 :=
    mem_openDisk.mp (holeChart.annulusMap (z, Band.pos t)).prop
  linarith

lemma outside_collar (x : Circle) (u : surfaceInterior.X) (r : 1 < rad u.val) :
    handlePage.body.inner.f (x, u) ∉ range handlePage.body.collar.map := by
  rintro ⟨⟨⟨y, ⟨⟨⟩, z⟩⟩, t⟩, e⟩
  exact (r.trans (show rad u.val < 1 from
    lt_of_eq_of_lt (congrArg (fun p : Bars.Handle.PageSpace => rad p.2.val) e.symm)
      (rad_peripheral z t))).false

lemma generator_outside_collar (b x w) :
    onPage (generatorAnnulus b) x w ∉ range handlePage.body.collar.map :=
  outside_collar x.1 _ (generatorAnnulus_clear _ _)

lemma ontoBand_eq (b x) (h : ClosedBand) (w : Band) (hw : 2*w.val = -h.val) :
    includeBand b (x, h) = onPage (generatorAnnulus b) x w := by
  refine pageInclusion_injective ?_
  change (_, directionEquiv b (complementaryArc h, x.2)) =
    (_, directionEquiv b (transversePoint w, x.2))
  rw [complementaryArc, transversePoint, phase, transverseAngle, mul_comm 2 δ, mul_assoc, hw,
      mul_neg]
  rfl

/-! ## Word calculation -/

open scoped unitInterval

abbrev PathClass {X : Type} [TopologicalSpace X] (x y : X) :=
  Path.Homotopic.Quotient x y

namespace PuncturedTorus

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

lemma homotopic_congr {x y x' y' : X}
    {p q : Path x y} {p' q' : Path x' y'}
    (hp : ∀ t, p t = p' t) (hq : ∀ t, q t = q' t) (h : p'.Homotopic q') :
    p.Homotopic q := by
  obtain rfl : x = x' := by simpa using hp 0
  obtain rfl : y = y' := by simpa using hp 1
  obtain rfl : p = p' := by ext; exact hp _
  obtain rfl : q = q' := by ext; exact hq _
  exact h

lemma conjugate_of_freeHomotopy {x y : X} (p : Path x x) (q : Path y y)
    (F : C(I × I, X))
    (l : ∀ t, F (0, t) = p t) (r : ∀ t, F (1, t) = q t)
    (wrap : ∀ s, F (s, 0) = F (s, 1)) :
    ∃ u : PathClass x y, (Path.Homotopic.Quotient.mk p).trans u =
      u.trans (.mk q) := by
  let b : Path x y := {
    toFun := fun t => F (t, 0)
    continuous_toFun := by fun_prop
    source' := (l 0).trans p.source
    target' := (r 0).trans q.source }
  refine ⟨.mk b, Path.Homotopic.Quotient.eq.mpr
    (show (p.trans b).Homotopic (b.trans q) from ?_)⟩

  let i : Path (0 : I) 1 := ⟨⟨id, continuous_id⟩, rfl, rfl⟩
  have h := (SimplyConnectedSpace.paths_homotopic
    (((Path.refl 0).prod i).trans (i.prod (.refl 1)))
    ((i.prod (.refl 0)).trans ((Path.refl 1).prod i))).map F
  rw [Path.map_trans, Path.map_trans] at h
  refine homotopic_congr ?_ ?_ h
  · intro t; rw [Path.trans_apply, Path.trans_apply]; split
    · exact (l _).symm
    · exact wrap _
  · intro t; rw [Path.trans_apply, Path.trans_apply]; split
    · rfl
    · exact (r _).symm

abbrev LoopClass := PathClass origin origin

def Represents (f : I → surfaceInterior.X) (g : LoopClass) :=
  ∃ p : Path origin origin, (∀ t, p t = f t) ∧ Path.Homotopic.Quotient.mk p = g

def left (t : I) : I := ⟨t.val / 2, by constructor <;> linarith [t.prop.1, t.prop.2]⟩

def right (t : I) : I := ⟨(1+t.val)/2, by constructor <;> linarith [t.prop.1, t.prop.2]⟩

lemma represents_trans {f : I → surfaceInterior.X} {g h : LoopClass}
    (hg : Represents (f ∘ left) g) (hh : Represents (f ∘ right) h) :
    Represents f (g.trans h) := by
  obtain ⟨p, P, rfl⟩ := hg
  obtain ⟨q, Q, rfl⟩ := hh
  refine ⟨p.trans q, fun t => ?_, rfl⟩
  rw [Path.trans_apply]
  split
  · rw [P, comp_apply]
    exact congrArg f (Subtype.ext (by unfold left; dsimp; ring))
  · rw [Q, comp_apply]
    exact congrArg f (Subtype.ext (by unfold right; dsimp; ring))

lemma represents_symm {f : I → surfaceInterior.X} {g : LoopClass}
    (h : Represents (f ∘ unitInterval.symm) g) : Represents f g.symm := by
  obtain ⟨p, P, rfl⟩ := h
  refine ⟨p.symm, fun t => ?_, rfl⟩
  rw [Path.symm_apply, comp_apply, P]
  simp

def axis (b : Bool) : C(Circle, surfaceInterior.X) := cond b axisB axisA

lemma axis_antipode (b) : axis b antipode = origin := by
  cases b; rfl; exact b_antipode

def anglePath : Path (-π) π where
  toFun t := -π + 2 * π * t.val
  continuous_toFun := by fun_prop
  source' := by simp
  target' := by simp; ring

def generatorPath (b : Bool) (d : Path (-π) π) : Path origin origin where
  toFun t := axis b (Circle.exp (d t))
  continuous_toFun := by fun_prop
  source' := by rw [d.source,antipode_neg,axis_antipode]
  target' := by rw [d.target]; exact axis_antipode b

def generator (b : Bool) : LoopClass := .mk (generatorPath b anglePath)

lemma generator_eq (b d) : Path.Homotopic.Quotient.mk (generatorPath b d) = generator b :=
  Path.Homotopic.Quotient.eq.mpr
    (homotopic_congr (fun _ => rfl) (fun _ => rfl)
      ((SimplyConnectedSpace.paths_homotopic d anglePath).map
        ((axis b).comp ⟨Circle.exp, by fun_prop⟩)))

lemma through_y (f : I → surfaceInterior.X) (d : I → ℝ) (c : Continuous d)
    (s : d 0 ≤ -(1/8)) (r : 1/8 ≤ d 1)
    (h : ∀ t, circleHomotopy 1 (f t).val.1 = antipode ∧ (f t).val.2 = Circle.exp (d t) ∧ d t ∈
        AngleRange) :
    Represents (retract ∘ f) (generator false) := by
  let p : Path (-π) π :=
    ⟨⟨fun t => clampAngle (d t), by unfold clampAngle; fun_prop⟩, clampAngle_left s, clampAngle_right r⟩
  refine ⟨generatorPath false p, fun t => ?_, generator_eq ..⟩
  obtain ⟨x, y, z⟩ := h t
  refine Subtype.ext (Prod.ext x.symm ?_)
  change Circle.exp (clampAngle (d t)) = circleHomotopy 1 _
  rw [y, circleHomotopy_one z]

lemma through_x (f : I → surfaceInterior.X) (d : I → ℝ) (c : Continuous d)
    (s : 1/8 ≤ d 0) (r : d 1 ≤ -(1/8))
    (h : ∀ t, circleHomotopy 1 (f t).val.2 = antipode ∧ (f t).val.1 = Circle.exp (d t) ∧ d t ∈
        AngleRange) :
    Represents (retract ∘ f) (generator true) := by
  let p : Path (-π) π :=
    ⟨⟨fun t => -clampAngle (d t), by unfold clampAngle; fun_prop⟩, congrArg Neg.neg (clampAngle_right s),
      (congrArg Neg.neg (clampAngle_left r)).trans (neg_neg _)⟩
  refine ⟨generatorPath true p, fun t => ?_, generator_eq ..⟩
  obtain ⟨x, y, z⟩ := h t
  refine Subtype.ext (Prod.ext ?_ x.symm)
  change (Circle.exp (-_))⁻¹ = circleHomotopy 1 _
  rw [y, circleHomotopy_one z, Circle.exp_neg, inv_inv]

end PuncturedTorus

/-- Positive turn path. -/
def circleLoop : Path (1 : Circle) 1 where
  toFun t := Circle.exp (2*π*t.val)
  continuous_toFun := by fun_prop
  source' := by simp
  target' := by simp

def annularLoop (w : Band) : PathClass ((1, w) : OpenAnnulus.X) (1, w) :=
  .mk (circleLoop.map (continuous_id.prodMk continuous_const))

def RepresentsLoop (a : AnnulusEmbedding) (g : LoopClass) : Prop :=
  ∀ w : Band, ∃ u : PathClass (a.f (1, w)) origin,
    ((annularLoop w).map a.f).trans u = u.trans g

namespace PuncturedTorus

abbrev coreLoop (a : AnnulusEmbedding) (θ : ℝ) (t : I) :=
  a.f (Circle.exp (θ + 2*π*t.val), 0)

theorem representsLoop_of (a : AnnulusEmbedding) (θ : ℝ) (g : LoopClass)
    (h : Represents (retract ∘ coreLoop a θ) g) : RepresentsLoop a g := by
  intro w
  obtain ⟨q, H, rfl⟩ := h
  let height (s : I) : Band := ⟨(1 - s.val) * w.val, by
    obtain ⟨l, r⟩ := w.prop
    constructor <;> nlinarith [s.prop.1, s.prop.2]⟩
  let f : C(I × I, surfaceInterior.X) :=
    ⟨fun p => retractionHomotopy p.1 (a.f (Circle.exp (p.1.val*θ + 2*π*p.2.val), height p.1)),
      cont_retractionHomotopy.comp (continuous_fst.prodMk (a.f.continuous.comp (by unfold height; fun_prop)))⟩
  refine conjugate_of_freeHomotopy
    ((circleLoop.map (continuous_id.prodMk (continuous_const (y := w)))).map a.f.continuous)
    q f ?_ ?_ ?_
  · intro t
    change retractionHomotopy 0 (a.f (Circle.exp (0*θ + _), height 0)) = _
    rw [retractionHomotopy_zero, zero_mul, zero_add, show height 0 = w from Subtype.ext
        (by simp [height])]
    rfl
  · intro t
    change retractionHomotopy 1 (a.f (Circle.exp (1*θ + _), height 1)) = _
    rw [one_mul, show height 1 = 0 from Subtype.ext (by simp [height]; rfl), H]
    rfl
  · simp [f]

lemma transversePoint_zero : transversePoint 0 = antipode := by
  unfold transversePoint transverseAngle
  change Circle.exp (-π + _ * 0) = _
  rw [mul_zero, add_zero, antipode_neg]

lemma ab_axis (b z) : (generatorAnnulus b).f (z, 0) = axis b z := by
  apply Subtype.ext
  change directionEquiv b (transversePoint 0, z) = _
  rw [transversePoint_zero]
  cases b
  · exact directionEquiv_false _
  · exact directionEquiv_true _ _

theorem ab_coreLoop (b t) : coreLoop (generatorAnnulus b) (-π) t = generatorPath b anglePath t :=
  ab_axis ..

lemma anglePath_mem (t) : anglePath t ∈ AngleRange := by
  change -π + 2*π*t.val ∈ AngleRange
  constructor <;> nlinarith [pi_pos, t.prop.1, t.prop.2]

theorem ab_representsLoop (b) : RepresentsLoop (generatorAnnulus b) (generator b) := by
  apply representsLoop_of _ (-π)
  rw [show coreLoop (generatorAnnulus b) (-π) = generatorPath b anglePath from funext
      (ab_coreLoop b)]
  cases b
  · refine through_y _ anglePath anglePath.continuous ?_ ?_ (fun t => ⟨circleHomotopy_antipode _,
          rfl, anglePath_mem _⟩)
    · rw [anglePath.source]; linarith [pi_gt_three]
    · rw [anglePath.target]; linarith [pi_gt_three]
  · refine through_x _ (fun t => -anglePath t) anglePath.continuous.neg ?_ ?_
      (fun t => ⟨circleHomotopy_antipode _, (Circle.exp_neg _).symm,
        ⟨neg_le_neg (anglePath_mem t).2, neg_le.mpr (anglePath_mem t).1⟩⟩)
    · rw [anglePath.source]; linarith [pi_gt_three]
    · rw [anglePath.target]; linarith [pi_gt_three]

lemma c_diag (y : ℝ) : (diagonalAnnulus.f (Circle.exp y, 0)).val =
    (Circle.exp (-π - y), Circle.exp y) := by
  change diagonal.act (transversePoint 0, _) = _
  rw [diagonal_map, transversePoint_zero, sub_eq_add_neg, Circle.exp_add, antipode_neg,
      Circle.exp_neg y]

lemma clip_negativeArc {x : ℝ} (l : -(3*π/2) ≤ x) (r : x ≤ -(π/2)) :
    circleHomotopy 1 (Circle.exp x) = antipode := by
  rcases le_total (-π) x with k|k
  · apply circleHomotopy_far ⟨k, by linarith [pi_pos]⟩
    linarith [pi_gt_three, neg_le_abs x]
  · rw [← Circle.exp_add_two_pi]
    apply circleHomotopy_far ⟨by linarith [pi_pos], by linarith⟩
    linarith [pi_gt_three, le_abs_self (x+2*π)]

lemma clip_positiveArc {x : ℝ} (l : π/2 ≤ x) (r : x ≤ 3*π/2) :
    circleHomotopy 1 (Circle.exp x) = antipode := by
  rw [← Circle.exp_sub_two_pi]
  exact clip_negativeArc (by linarith) (by linarith)

theorem c_representsLoop :
    RepresentsLoop diagonalAnnulus ((generator false).trans (generator true)) := by
  apply representsLoop_of _ (-(π/2))
  apply represents_trans
  · refine through_y (coreLoop diagonalAnnulus (-(π/2)) ∘ left)
      (fun t => -(π/2) + 2*π*(t.val/2)) (by fun_prop)
      (by norm_num; linarith [pi_gt_three]) (by norm_num; linarith [pi_gt_three]) ?_
    intro t
    rw [comp_apply, coreLoop, c_diag]
    dsimp [left]
    exact ⟨clip_negativeArc (by nlinarith [pi_pos, t.prop.2]) (by nlinarith [pi_pos, t.prop.1]),
        rfl,
      by constructor <;> nlinarith [pi_pos,t.prop.2,t.prop.1]⟩
  · refine through_x (coreLoop diagonalAnnulus (-(π/2)) ∘ right)
      (fun t => -π - (-(π/2) + 2*π*((1+t.val)/2)) + 2*π) (by fun_prop)
      (by norm_num; linarith [pi_gt_three]) (by norm_num; linarith [pi_gt_three]) ?_
    intro t
    rw [comp_apply, coreLoop, c_diag]
    dsimp [right]
    exact ⟨clip_positiveArc (by nlinarith [pi_pos, t.prop.1]) (by nlinarith [pi_pos, t.prop.2]),
      (Circle.exp_add_two_pi _).symm,
      by constructor <;> nlinarith [pi_pos,t.prop.2,t.prop.1]⟩

namespace PeripheralLoop

def r := (1 : ℝ)/4 * Real.exp (δ * (depth 0).val)

lemma lower : 1/4 ≤ r :=
  le_mul_of_one_le_right (by norm_num) (Real.one_le_exp (mul_nonneg width_pos.le
        (depth 0).prop.1.le))

lemma upper : r ≤ π := by
  have h : Real.exp (δ * (depth 0).val) ≤ Real.exp δ :=
    Real.exp_le_exp.mpr (mul_le_of_le_one_right width_pos.le (depth 0).prop.2.le)
  rw [show Real.exp δ = _ from CollarWidth.breadth_eq] at h
  unfold r
  linarith [pi_gt_three]

abbrev peripheralPoint (φ : ℝ) := peripheralAnnulus.f (Circle.exp φ, 0)

lemma angles (φ) : (peripheralPoint φ).val =
    (Circle.exp (r * cos φ), Circle.exp (r * sin φ)) := by
  change (surface.body.inner.f (surface.body.innerCollar _)).val = _
  rw [surface.body.map_innerCollar]
  change torusExp (((1 : ℝ)/4) • (Real.exp (δ * (depth 0).val) • (Circle.exp φ : ℂ))) = _
  rw [smul_smul, Circle.coe_exp, torusExp, Complex.smul_re, Complex.smul_im,
    Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  rfl

def θ (t : I) := -(π/4) + π/2*t.val

def xCoord (t) := r * cos (θ t)

def yCoord (t) := r * sin (θ t)

lemma xCoord_lower (t) : 1/8 ≤ xCoord t := by
  have h : cos (π/3) ≤ cos |θ t| :=
    Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [pi_pos])
      (abs_le.mpr (by unfold θ; constructor <;> nlinarith [pi_pos, t.prop.1, t.prop.2]))
  rw [Real.cos_pi_div_three, Real.cos_abs] at h
  exact (show (1 : ℝ)/8 = 1/4*(1/2) by norm_num).le.trans
    (mul_le_mul lower h (by norm_num) (by linarith [lower]))

lemma xCoord_mem (t) : xCoord t ∈ AngleRange := by
  constructor
  · linarith [xCoord_lower t, pi_pos]
  · exact (mul_le_of_le_one_right (by linarith [lower]) (Real.cos_le_one _)).trans upper

lemma far_pos (t) : circleHomotopy 1 (Circle.exp (xCoord t)) = antipode :=
  circleHomotopy_far (xCoord_mem t) ((xCoord_lower t).trans (le_abs_self _))

lemma far_neg (t) : circleHomotopy 1 (Circle.exp (-xCoord t)) = antipode :=
  circleHomotopy_far ⟨neg_le_neg (xCoord_mem t).2, neg_le.mpr (xCoord_mem t).1⟩
    (by rw [abs_neg]; exact (xCoord_lower t).trans (le_abs_self _))

lemma yCoord_cont : Continuous yCoord := by unfold yCoord θ; fun_prop

lemma yCoord_mem (t) : yCoord t ∈ AngleRange :=
  abs_le.mp (by
    rw [yCoord, abs_mul, abs_of_nonneg (show 0 ≤ r by linarith [lower])]
    exact (mul_le_of_le_one_right (by linarith [lower]) (Real.abs_sin_le_one _)).trans upper)

lemma negYCoord_mem (t) : -yCoord t ∈ AngleRange :=
  ⟨neg_le_neg (yCoord_mem t).2, neg_le.mpr (yCoord_mem t).1⟩

lemma yCoord_start : yCoord 0 ≤ -(1/8) := by
  suffices yCoord 0 = -xCoord 0 by rw [this]; exact neg_le_neg (xCoord_lower _)
  rw [yCoord,xCoord,show θ 0 = -(π/4) by simp [θ], sin_neg, cos_neg,
    sin_pi_div_four, cos_pi_div_four, mul_neg]

lemma yCoord_end : 1/8 ≤ yCoord 1 := by
  suffices yCoord 1 = xCoord 1 by rw [this]; exact xCoord_lower _
  rw [yCoord,xCoord,show θ 1 = π/4 by simp [θ]; ring,
    sin_pi_div_four, cos_pi_div_four]

theorem represents_commutator :
    Represents (retract ∘ coreLoop peripheralAnnulus (-(π/4)))
      (((generator false).trans (generator true)).trans ((generator false).symm.trans
            (generator true).symm)) := by
  apply represents_trans
  · apply represents_trans
    · refine through_y (coreLoop peripheralAnnulus (-(π/4)) ∘ left ∘ left)
        yCoord yCoord_cont yCoord_start yCoord_end ?_
      intro t
      rw [comp_apply, comp_apply,
        show coreLoop peripheralAnnulus (-(π/4)) (left (left t)) = peripheralPoint (θ t) from
          congrArg peripheralPoint (by unfold θ left; dsimp; ring),
        angles]
      exact ⟨far_pos t, rfl, yCoord_mem t⟩
    · refine through_x (coreLoop peripheralAnnulus (-(π/4)) ∘ left ∘ right)
        (fun t => -yCoord t) yCoord_cont.neg
        (by linarith [yCoord_start]) (neg_le_neg yCoord_end) ?_
      intro t
      rw [comp_apply, comp_apply,
        show coreLoop peripheralAnnulus (-(π/4)) (left (right t)) = peripheralPoint (θ t + π/2) from
          congrArg peripheralPoint (by unfold θ left right; dsimp; ring),
        angles, cos_add_pi_div_two, sin_add_pi_div_two, mul_neg]
      exact ⟨far_pos t, rfl, negYCoord_mem t⟩
  · apply represents_trans
    · apply represents_symm
      refine through_y (coreLoop peripheralAnnulus (-(π/4)) ∘ right ∘ left ∘ unitInterval.symm)
        yCoord yCoord_cont yCoord_start yCoord_end ?_
      intro t
      rw [comp_apply, comp_apply, comp_apply,
        show coreLoop peripheralAnnulus (-(π/4)) (right (left (unitInterval.symm t))) =
            peripheralPoint (-θ t + π) from
          congrArg peripheralPoint (by unfold θ left right unitInterval.symm; dsimp; ring),
        angles, cos_add_pi, sin_add_pi, sin_neg, cos_neg, neg_neg, mul_neg]
      exact ⟨far_neg t, rfl, yCoord_mem t⟩
    · apply represents_symm
      refine through_x (coreLoop peripheralAnnulus (-(π/4)) ∘ right ∘ right ∘ unitInterval.symm)
        (fun t => -yCoord t) yCoord_cont.neg
        (by linarith [yCoord_start]) (neg_le_neg yCoord_end) ?_
      intro t
      rw [comp_apply, comp_apply, comp_apply,
        show coreLoop peripheralAnnulus (-(π/4)) (right (right (unitInterval.symm t))) =
            peripheralPoint (-θ t + π/2 + π) from
          congrArg peripheralPoint (by unfold θ right unitInterval.symm; dsimp; ring),
        angles, cos_add_pi, sin_add_pi, cos_add_pi_div_two, sin_add_pi_div_two,
        sin_neg, cos_neg, neg_neg, mul_neg, mul_neg]
      exact ⟨far_neg t, rfl, negYCoord_mem t⟩

end PeripheralLoop

end PuncturedTorus

abbrev basepoint := origin

abbrev loopA : LoopClass := generator false

abbrev loopB : LoopClass := generator true

abbrev loopC := loopA.trans loopB

abbrev loopD := (loopC.trans loopA.symm).trans loopB.symm

theorem representsLoop_a : RepresentsLoop (generatorAnnulus false) loopA := ab_representsLoop _

theorem representsLoop_b : RepresentsLoop (generatorAnnulus true) loopB := ab_representsLoop _

theorem representsLoop_c : RepresentsLoop diagonalAnnulus loopC := c_representsLoop

theorem representsLoop_d : RepresentsLoop peripheralAnnulus loopD := by
  rw [loopD, Path.Homotopic.Quotient.trans_assoc]
  exact representsLoop_of _ _ _ PeripheralLoop.represents_commutator

abbrev cableIdentification : Manifold.Collars.BodyMap (vertex 6).body (vertex 7).body :=
  .suit cableEquiv.preservesCollar

lemma cableIdentification_negative :
    Manifold.Orientation.PreservesOrientation (vertex 6).cell.orientation
      (vertex 7).cell.orientation.neg cableIdentification.inside := by
  have := vertex_inside_conn 6
  apply (Manifold.Orientation.Boundary.bodyMap_positive_iff_on_boundary _ _ _ cableIdentification
      (by infer_instance) angles_nonempty
    (positive_boundaryCharts 6 (leftCableLeg (0 : Fin 2)))).mpr
  rw [show cableIdentification.edge ∘ (Seams.boundaryCharts 6).chart (leftCableLeg (0 : Fin 2)) =
      (Seams.boundaryCharts 7).chart (rightCableLeg 0) ∘ (matchPath (cableMatch 0)).turn.act from funext (cable_angle (0 : Fin 2))]
  rw [Orientation.boundary_neg]
  exact (Manifold.Orientation.negative_turn (P := (matchPath (cableMatch 0)).turn) (by decide)).comp
    (positive_boundaryCharts 7 (rightCableLeg 0)).neg

end Decomposition.Bars

end

end OAI.Geometry.ExoticSphere
