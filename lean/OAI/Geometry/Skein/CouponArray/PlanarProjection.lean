import OAI.Geometry.Skein.CouponArray.CommonRefinements
import OAI.Geometry.Skein.CouponArray.SeparatedEnds
import OAI.Geometry.Skein.CouponArray.UnmarkedGrids

/-!
A small rotation of the end frames yields planar representatives with injective projection.
-/

namespace OAI.Geometry.Skein.CouponArray.FreeCoupon.GridResolution

noncomputable section

set_option backward.isDefEq.respectTransparency false

open LittleDisks FramedFamily Manifold.Gluing Set Function Filter _root_.Topology
  _root_.CategoryTheory
open scoped Classical
open TangleCategory SpatialAlgebra PhasedTangle Skein
open _root_.OAI.Geometry.Skein.Cylinder (TestPlot plotFilter plotFilter_iff)

open Diagram

namespace Rotation

open scoped ContDiff

def quarterTurn : Diagram.Plane →L[ℝ] Plane :=
  LinearMap.toContinuousLinearMap
    { toFun := fun y => .toLp 2 ![y 1, -(y 0)]
      map_add' := by
        intro a b
        ext i; fin_cases i
        · rfl
        · exact neg_add _ _
      map_smul' := by
        intro a b
        ext i; fin_cases i
        · rfl
        · exact (mul_neg ..).symm }

def rotate (t : ℝ) : Diagram.Plane →L[ℝ] Plane :=
  Real.cos t • .id ℝ Diagram.Plane + Real.sin t • quarterTurn

lemma first (t : ℝ) (y) :
    rotate t y 0 = Real.cos t * y 0 + Real.sin t * y 1 := rfl

lemma second (t : ℝ) (y) :
    rotate t y 1 = Real.cos t * y 1 + Real.sin t * -(y 0) := rfl

lemma zero (y) : rotate 0 y = y := by
  erw [rotate, Real.cos_zero, Real.sin_zero, one_smul, zero_smul ℝ quarterTurn, add_zero]; rfl

lemma quarter : rotate (Real.pi / 2) = quarterTurn := by
  erw [rotate, Real.cos_pi_div_two, Real.sin_pi_div_two, one_smul,
      zero_smul ℝ (.id ℝ Diagram.Plane : Diagram.Plane →L[ℝ] Diagram.Plane), zero_add]

lemma vert : quarterTurn (basisVector 1) = basisVector 0 := by
  ext i; fin_cases i; rfl; exact neg_zero

lemma norm_rotate (t : ℝ) (y) : ‖rotate t y‖ = ‖y‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
    Fin.sum_univ_two,Fin.sum_univ_two,first,second]
  simp only [Real.norm_eq_abs, sq_abs]
  linear_combination ((y 0)^2 + (y 1)^2) * Real.sin_sq_add_cos_sq t

lemma inj (t : ℝ) : Injective (rotate t) := by
  intro x y e
  rw [← sub_eq_zero, ← norm_eq_zero, ← norm_rotate t, map_sub, e, sub_self, norm_zero]

lemma surj (t : ℝ) : Surjective (rotate t) :=
  (rotate t).toLinearMap.surjective_of_injective (inj t)

lemma smoothAt {k : ℕ} {A : OpenManifold k} {x}
    {t : A.X → ℝ} (h : SmoothAt A R t x) {f} (hf : SmoothAt A smoothPlane f x) :
    SmoothAt A smoothPlane (fun y => rotate (t y) (f y)) x :=
  SmoothAt.add ((h.post _ Real.contDiff_cos rfl).smul hf)
    ((h.post _ Real.contDiff_sin rfl).smul (hf.post _ quarterTurn.contDiff smoothPlane.atlas.dim))

lemma angle (y : Diagram.Plane) (hy : y ≠ 0) :
    ∃ t : ℝ, 0 < rotate t y 0 ∧ rotate t y 1 = 0 := by
  let z : ℂ := ⟨y 0, y 1⟩
  have nz : z ≠ 0 := by
    intro e
    apply hy
    ext i; fin_cases i
    · exact congrArg Complex.re e
    · exact congrArg Complex.im e
  refine ⟨z.arg, ?_⟩
  rw [first,second,Complex.cos_arg nz,Complex.sin_arg]
  change 0 < z.re / _ * z.re + z.im / _ * z.im ∧
    z.re / _ * z.im + z.im / _ * -z.re = 0
  constructor
  · rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, ← Complex.normSq_apply,
      Complex.normSq_eq_norm_sq]
    exact div_pos (pow_pos (norm_pos_iff.mpr nz) _) (norm_pos_iff.mpr nz)
  · ring

lemma d_rotate (t : ℝ) (y : Diagram.Plane) :
    derivAt smoothPlane smoothPlane (rotate t) y = rotate t :=
  (d_self smoothPlane.atlas.dim smoothPlane.atlas.dim _ _).trans (rotate t).fderiv

private lemma d_eval (s : ℝ) (t : ℝ) (y : Diagram.Plane) :
    derivAt (R.prod smoothPlane) smoothPlane (fun z => rotate z.1 z.2) (s, 0) (t, y) =
      rotate s y := by
  let D := derivAt (R.prod smoothPlane) smoothPlane (fun z => rotate z.1 z.2) (s, 0)
  have h z : SmoothAt (R.prod smoothPlane) smoothPlane (fun z => rotate z.1 z.2) z :=
    smoothAt smoothAt_fst smoothAt_snd
  have h₁ : D (t, 0) = 0 := by
    have e :=
      (h _).d_comp ((smoothAt_id (A := R) (x := s)).pair (smoothAt_const (B := smoothPlane) 0))
    change derivAt R smoothPlane (fun x => rotate x 0) s = _ at e
    erw [show (fun x => rotate x 0) = (fun _ => 0) from funext fun _ => map_zero (rotate _),
      d_const, SmoothAt.d_pair smoothAt_id (smoothAt_const _), d_id, d_const] at e
    exact DFunLike.congr_fun e.symm t
  have h₂ : D (0, y) = rotate s y := by
    have e :=
      (h _).d_comp ((smoothAt_const (B := R) s).pair (smoothAt_id (A := smoothPlane) (x := 0)))
    change derivAt smoothPlane smoothPlane (rotate s) 0 = _ at e
    rw [d_rotate, SmoothAt.d_pair (smoothAt_const _) smoothAt_id, d_const, d_id] at e
    exact DFunLike.congr_fun e.symm y
  change D _ = _
  rw [show (t, y) = (t, 0) + (0, y) from Prod.ext (add_zero _).symm (zero_add _).symm,
    map_add, h₁, h₂, zero_add]

variable {k l : ℕ} {A : OpenManifold k} {P : OpenManifold l}

lemma d_cone {t f x}
    (ht : SmoothAt A R t x) (hf : SmoothAt A smoothPlane f x) (e : f x = 0) :
    derivAt A smoothPlane (fun y => rotate (t y) (f y)) x = (rotate (t x)).comp
      (derivAt A smoothPlane f x) := by
  refine ((smoothAt smoothAt_fst smoothAt_snd).d_comp (ht.pair hf)).trans ?_
  dsimp only
  rw [e, ht.d_pair hf]
  exact ContinuousLinearMap.ext fun _ => d_eval ..

def rotateFrame (w : Frame A) (t : A.X → ℝ) : Frame A :=
  fun x => (rotate (t x)).comp (w x)

lemma rotateFrame_zero {w : Frame A} {t x} : rotateFrame w t x = 0 ↔ w x = 0 := by
  constructor
  · intro h
    exact ContinuousLinearMap.ext fun v => inj (t x) ((DFunLike.congr_fun h v).trans
      (map_zero (rotate _)).symm)
  · intro h; rw [rotateFrame, h]; exact ContinuousLinearMap.ext fun _ => map_zero (rotate (t x))

lemma rotateFrame_eq_self {w : Frame A} {t x} (h : t x = 0) :
    rotateFrame w t x = w x := by
  rw [rotateFrame, h]
  exact ContinuousLinearMap.ext fun v => zero _

lemma nice {s : Set P.X} {w : P.X → Frame A} {z}
    (h : RegularFamilyAt P A s w z) {t} (ht : SmoothAt (P.prod A) R t z) :
    RegularFamilyAt P A s (fun p => rotateFrame (w p) (fun x => t (p, x))) z := by
  obtain ⟨f, hf, k⟩ := h
  refine ⟨_, smoothAt ht hf, ?_⟩
  filter_upwards [k, ht.near, hf.near] with r k ht hf
  rcases r with ⟨p, x⟩
  intro m
  change (rotate (t (p, x)) (f (p, x)) = 0 ↔ ¬ rotateFrame _ _ _ = 0) ∧
    (¬ rotateFrame _ _ _ = 0 → _)
  rw [rotateFrame_zero, map_eq_zero_iff _ (inj _)]
  refine ⟨(k m).1, ?_⟩
  intro q
  obtain ⟨onto, eq⟩ := (k m).2 q
  refine ⟨(surj _).comp onto, ?_⟩
  have slice {j : ℕ} {B : OpenManifold j} {g : P.X × A.X → B.X}
      (h : SmoothAt (P.prod A) B g (p, x)) : SmoothAt A B (fun y => g (p, y)) x :=
    SmoothAt.comp (A := A) (B := P.prod A) (C := B) (g := g) (f := Prod.mk p) (x := x) h ((smoothAt_const (B := P) p).pair smoothAt_id)
  refine (d_cone (slice ht) (slice hf) ((k m).1.mpr q)).trans ?_
  rw [eq]
  rfl

end Rotation

end

end OAI.Geometry.Skein.CouponArray.FreeCoupon.GridResolution

namespace OAI.Geometry.Skein.CouponArray.FreeCoupon.GridResolution

noncomputable section

set_option backward.isDefEq.respectTransparency false

open LittleDisks FramedFamily Manifold.Gluing Set Function Filter _root_.Topology
  _root_.CategoryTheory
open scoped Classical
open TangleCategory SpatialAlgebra PhasedTangle Skein
open _root_.OAI.Geometry.Skein.Cylinder (TestPlot plotFilter plotFilter_iff)

open Diagram

namespace Rotation

def PathFrom (v w : WiredDiagram) :=
  ∃ f : Topology.Prism.interval → WiredDiagram, WiredDiagram.plot.IsPlot f ∧
    (∀ p, (f p).slots = ∅) ∧ f 0 = v ∧ f 1 = w

structure TangleHomotopy (v : WiredDiagram) (t : ℝ → WireFrame) : Prop where
  empty : v.slots = ∅
  start : t 0 = v.wire
  regular : ∀ r, RegularFamilyAt (vec ℝ) smoothBox univ t r
  side : ∀ s (x : BoxCoordinates), 1 ≤ ‖x.1‖ → t s x = 0
  locallyVertical_at_end : ∀ s (x : BoxCoordinates), BoundaryHeight x.2 → LocallyVertical t s x

variable {v : WiredDiagram} {t : ℝ → WireFrame}

lemma TangleHomotopy.framedCylinder (h : TangleHomotopy v t) :
    FramedCylinder (fun p : Topology.Prism.interval => t p.val) (fun _ => ∅) := by
  refine ⟨SlotSetFamily.empty, ?_, fun _ _ e => (e (blank_outsideSlots _)).elim,
    fun _ _ _ => h.side _ _, fun _ _ k => LocallyVertical.pull continuous_subtype_val (h.locallyVertical_at_end _ _ k)⟩
  have m : ∀ᶠ q in Cylinder.plotFilter Topology.Prism.interval.s,
      ∀ y ∈ q.s, SmoothGermWithin q.P (vec ℝ) (fun s => (q.r s).val) q.s y :=
    plotFilter_iff.mpr (.of_forall fun _ _ r => r.smooth)
  filter_upwards [m] with q m y hy x _ _

  exact (h.regular _).reparam (i := fun s => (q.r s).val) hy (m y hy) (.of_forall fun _ => trivial)

lemma ext {w : WiredDiagram} (t : v.wire = w.wire) (g : v.slots = w.slots) : v = w :=
  WiredDiagram.ext (DiagramData.ext
    (DiskConfig.ext (funext fun y => (straight_eq _ _ (y, -1)).mp (by
      rw [← v.low le_rfl, ← w.low le_rfl, t])))
    (DiskConfig.ext (funext fun y => (straight_eq _ _ (y, 1)).mp (by
      rw [← v.high le_rfl, ← w.high le_rfl, t])))
    t g)

lemma TangleHomotopy.endPt (h : TangleHomotopy v t) :
    ∃ w, PathFrom v w ∧ w.slots = ∅ ∧
      ∀ x : BoxCoordinates, x.2 ∈ Icc (-1 : ℝ) 1 → w.wire x = t 1 x := by
  refine ⟨_, ⟨_, h.framedCylinder.diagramFamily.isPlot, fun _ => rfl, ?_, rfl⟩, rfl, ?_⟩
  · refine ext ?_ h.empty.symm
    funext x
    change t 0 (x.1, frameClamp x.2) = _
    rw [h.start]
    exact stableField ..
  · intro x hx
    change t 1 (x.1, frameClamp x.2) = _
    rw [clamp_id hx]

lemma const_nice (e : v.slots = ∅) (r) :
    RegularFamilyAt (vec ℝ) smoothBox univ (fun _ => v.wire) r :=
  (v.regular (by rw [e]; exact blank_outsideSlots _)).family

lemma const_locallyVertical (v : WiredDiagram) (s : ℝ) (x : BoxCoordinates)
    (e : BoundaryHeight x.2) :
    LocallyVertical (fun _ => v.wire) s x :=
  have h : DiagramFamily (fun _ : Topology.Prism.interval => v.toDiagramData) :=
    DiagramFamily.valid.mp (Topology.AffinePlot.IsPlot.const _ Topology.Prism.interval.cell v)
  LocallyVertical.pull (t := fun _ => v.wire) (x := x)
    (continuous_const (y := (0 : Topology.Prism.interval))) (h.verticalSlice_end 0 e.not x.1)

structure AngleFamily (a : ℝ → BoxCoordinates → ℝ) : Prop where
  zero : ∀ x, a 0 x = 0
  smoothAt : ∀ z, SmoothAt ((vec ℝ).prod smoothBox) R (uncurry a) z
  cuff : ∀ z, BoundaryHeight z →
    ∀ᶠ u in 𝓝 z, ∀ s y, a s (y, u) = a s (y, z)

lemma joined {m : DiskFrame} {x : BoxCoordinates} {w : WireFrame} {a : BoxCoordinates → ℝ}
    {b : Diagram.Plane → ℝ}
    (e : w x = straight m x) (f : a x = b x.1) :
    rotateFrame (A := smoothBox) w a x = straight (rotateFrame (A := smoothPlane) m b) x := by
  rw [rotateFrame, e, f]
  rfl

lemma angleFamily {a} (h : AngleFamily a) (e : v.slots = ∅) :
    TangleHomotopy v (fun s => rotateFrame (A := smoothBox) v.wire (a s)) := by
    refine ⟨e, funext fun x => rotateFrame_eq_self (A := smoothBox) (h.zero x), ?_, ?_, ?_⟩
    · intro r
      exact nice (t := uncurry a) (const_nice e r) (h.smoothAt r)
    · exact fun _ _ k => (rotateFrame_zero (A := smoothBox)).mpr (v.side k)
    rintro s ⟨y, z⟩ k
    obtain ⟨m, p⟩ := const_locallyVertical v s (y, z) k
    refine ⟨fun t => rotateFrame (A := smoothPlane) (m t) (fun b => a t (b, z)), ?_⟩
    filter_upwards [p, (continuous_snd.snd.tendsto (s, y, z)).eventually (h.cuff z k)]
      with ⟨t, b, u⟩ eq c
    exact joined eq (c t b)

def pivot (s : ℝ) (x : BoxCoordinates) : BoxCoordinates := (rotate s x.1, x.2)

lemma rotate_smoothAt (s : ℝ) (y) : SmoothAt smoothPlane smoothPlane (rotate s) y :=
  (smoothAt_id (A := smoothPlane)).post _ (rotate s).contDiff smoothPlane.atlas.dim

lemma pivot_d (s : ℝ) (x v : BoxCoordinates) :
    derivAt smoothBox smoothBox (pivot s) x v = pivot s v := by
  have f : SmoothAt smoothBox smoothPlane Prod.fst x := smoothAt_fst
  have g : SmoothAt smoothBox R Prod.snd x := smoothAt_snd
  unfold pivot
  erw [((rotate_smoothAt s _).comp f).d_pair g,
    (rotate_smoothAt s _).d_comp f, d_rotate, d_fst, d_snd]
  rfl

lemma pivot_here (s : ℝ) (x : BoxCoordinates) : LocalDiffeoAt smoothBox smoothBox (pivot s) x := by
  rcases x with ⟨y, z⟩
  have h : LocalDiffeoAt smoothPlane smoothPlane (rotate s) y := by
    apply (rotate_smoothAt s y).localDiffeoAt_inj _ rfl
    rw [d_rotate]; exact inj s
  exact h.prod localDiffeoAt_id

def tilt (w : WireFrame) (s : ℝ) : WireFrame :=
  pullFrame smoothBox (B := smoothBox) (pivot s) w

lemma tilt_value (w : WireFrame) (s : ℝ) (x v : BoxCoordinates) :
    tilt w s x v = w (pivot s x) (pivot s v) := by
  rw [← pivot_d s x v]; rfl

lemma tilt_supp (w : WireFrame) (s : ℝ) (x : BoxCoordinates) :
    tilt w s x ≠ 0 ↔ w (pivot s x) ≠ 0 :=
  (pivot_here s x).supp_iff

def shift (s : ℝ) (m : DiskFrame) : DiskFrame := fun y =>
  (m (rotate s y)).comp (rotate s)

lemma straighten {m : DiskFrame} {x : BoxCoordinates} {w : WireFrame} {s : ℝ}
    (eq : w (pivot s x) = straight m (pivot s x)) :
    tilt w s x = straight (shift s m) x := by
  apply ContinuousLinearMap.ext; intro d
  rw [tilt_value, eq, straight_value, straight_value]
  rfl

lemma tilt_tangleHomotopy {a : ℝ → ℝ} (e : v.slots = ∅) (start : a 0 = 0)
    (ha : ∀ s, SmoothAt (vec ℝ) R a s) :
    TangleHomotopy v (fun s => tilt v.wire (a s)) := by
  have h z : SmoothAt ((vec ℝ).prod smoothBox) smoothBox (fun r => pivot (a r.1) r.2) z :=
    (smoothAt ((ha _).comp smoothAt_fst) smoothAt_snd.fst).pair smoothAt_snd.snd
  refine ⟨e, ?_, ?_, ?_, ?_⟩
  · rw [start, tilt, show pivot 0 = id by funext x; rw [pivot, zero]; rfl, pullFrame_id]
  · intro r
    have k : FiberwiseDiffeoAt (vec ℝ) smoothBox smoothBox (fun r => pivot (a r.1) r.2) univ r :=
      ⟨trivial, (h r).smoothGermWithin, pivot_here (a r.1) r.2⟩
    exact k.pull (const_nice e _)
  · intro s x l
    by_contra n
    apply (tilt_supp ..).mp n
    apply v.side
    rwa [pivot, norm_rotate]

  · intro s x k
    obtain ⟨m, r⟩ := const_locallyVertical v s (pivot (a s) x) k
    refine ⟨fun t => shift (a t) (m t), ?_⟩
    have g : ContinuousAt (fun z : ℝ × BoxCoordinates => (z.1, pivot (a z.1) z.2)) (s, x) :=
      continuousAt_fst.prodMk (h _).continuous
    exact (g.eventually r).mono fun _ eq => straighten eq

lemma tilt_path (e : v.slots = ∅) (θ : ℝ) :
    ∃ w, PathFrom v w ∧ w.slots = ∅ ∧
      ∀ x : BoxCoordinates, x.2 ∈ Icc (-1 : ℝ) 1 → w.wire x = tilt v.wire θ x := by
  have h := tilt_tangleHomotopy (a := fun s => s * θ) e (zero_mul _)
    (fun _ => smoothAt_id.post _ (contDiff_id.mul contDiff_const) R.atlas.dim)
  simpa only [one_mul] using h.endPt

end Rotation

end

end OAI.Geometry.Skein.CouponArray.FreeCoupon.GridResolution

namespace OAI.Geometry.Skein.CouponArray.FreeCoupon.GridResolution

noncomputable section

set_option backward.isDefEq.respectTransparency false

open LittleDisks FramedFamily Manifold.Gluing Set Function Filter _root_.Topology
  _root_.CategoryTheory
open scoped Classical
open TangleCategory SpatialAlgebra PhasedTangle Skein
open _root_.OAI.Geometry.Skein.Cylinder (TestPlot plotFilter plotFilter_iff)

open Diagram

namespace Rotation

open scoped ContDiff

lemma interpolate (s : Set Diagram.Plane) (h : s.Finite) (f : Diagram.Plane → ℝ) :
    ∃ g : Diagram.Plane → ℝ, ContDiff ℝ ∞ g ∧ EqOn g f s := by
  induction s, h using Set.Finite.induction_on generalizing f with
  | empty => exact ⟨_,contDiff_const (c := (0:ℝ)),fun _ hx => hx.elim⟩
  | @insert a s n _ ih =>
    let k x := ‖x - a‖ ^ 2
    obtain ⟨g, c, e⟩ := ih (fun x => (f x - f a) / k x)
    have ck : ContDiff ℝ ∞ k :=
      (contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const)
    refine ⟨fun x => g x * k x + f a, (c.mul ck).add contDiff_const, ?_⟩
    rintro x (rfl|hx)
    · simp [k]
    have nz : k x ≠ 0 :=
      pow_ne_zero _ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr (by rintro rfl; exact n hx)))
    dsimp only
    rw [show g x = (f x - f a) / k x from e hx, div_mul_cancel₀ _ nz, sub_add_cancel]

lemma finite_frame_support (i : DiskConfig) : {y | i.frame y ≠ 0}.Finite := by
  let p := asDiskConfig.symm i
  refine ((p.sites.finite_toSet).image diskVal).subset ?_
  intro y hy

  let x : Manifold.Collars.planeDisk.X := ⟨y, (in_disk _).mpr (i.inside _ hy)⟩
  refine ⟨x, ?_, rfl⟩
  rw [← spot_support]
  change p.w x ≠ 0
  rw [show p.w = _ from read_diskConfig i]
  exact hy

lemma straight_supp (m : DiskFrame) (y z) :
    straight m (y, z) ≠ 0 ↔ m y ≠ 0 := by
  rw [Ne, ← show straight (0 : DiskFrame) (y, z) = 0 by rw [map_zero]; rfl, straight_eq]
  rfl

lemma finite_endSupport (v : WiredDiagram) {z} (hz : BoundaryHeight z) :
    {y | v.wire (y,z) ≠ 0}.Finite := by
  rcases hz with rfl|rfl
  · exact (finite_frame_support v.bot).subset fun y hy =>
      (straight_supp _ _ (-1)).mp (by
        rw [← v.low (x := (y, -1)) le_rfl]; exact hy)
  · exact (finite_frame_support v.top).subset fun y hy =>
      (straight_supp _ _ 1).mp (by
        rw [← v.high (x := (y, 1)) le_rfl]; exact hy)

abbrev heightRange := Icc (-1 : ℝ) 1

def VerticalProjection (v : WiredDiagram) :=
  ∀ z ∈ heightRange, InjectiveProjection 1 v.wire univ z

def PositiveHorizontal (y : Diagram.Plane) := 0 < y 0 ∧ y 1 = 0

def PositiveEnds (v : WiredDiagram) :=
  ∀ z, BoundaryHeight z → ∀ y, v.wire (y, z) ≠ 0 → PositiveHorizontal
    (v.wire (y, z) (basisVector 1, 0))

variable {v : WiredDiagram}

lemma aligned_iff_fst_eq (y y' : Diagram.Plane) :
    aligned 1 y y' ↔ y 0 = y' 0 := by
  refine ⟨fun h => h 0 (by decide), ?_⟩
  intro h i; fin_cases i
  · exact fun _ => h
  · exact fun k => (k rfl).elim

lemma point (k : Fin 2) :
    ∃ t : ℝ, rotate t (basisVector 1) = basisVector k ∧
      ∀ y y', aligned 1 y y' → aligned k (rotate t y) (rotate t y') := by
  fin_cases k
  · refine ⟨Real.pi / 2, ?_⟩
    rw [quarter]
    refine ⟨vert, ?_⟩
    intro y y' h i n
    fin_cases i
    · exact (n rfl).elim
    · exact congrArg Neg.neg ((aligned_iff_fst_eq ..).mp h)
  · exact ⟨0, zero _, fun _ _ h => by rw [zero, zero]; exact h⟩

lemma inside (y z) (h : v.wire (y, z) ≠ 0) : y ∈ (1 : LittleDisk Diagram.Plane).closedBall := by
  rw [Homothety.mem_closedBall]
  change ‖y - 0‖ ≤ 1
  rw [sub_zero]
  exact le_of_not_ge fun l => h (v.side l)

lemma outsideSlots (e : v.slots = ∅) (s : HasInjectiveProjection v.wire
      (1 : LittleDisk Diagram.Plane).closedBall heightRange) :
    ∃ w, PathFrom v w ∧ w.slots = ∅ ∧ VerticalProjection w := by
  obtain ⟨k, hk⟩ := s
  obtain ⟨t, kt, al⟩ := point k
  obtain ⟨w, p, f, h⟩ := tilt_path e t
  refine ⟨w, p, f, ?_⟩
  intro z hz
  have eq (y) : w.wire (y, z) ≠ 0 ↔ v.wire (rotate t y, z) ≠ 0 := by
    rw [h _ hz]
    exact tilt_supp ..

  constructor
  · intro y _ m
    rw [eq] at m
    rw [h _ hz, tilt_value, show pivot t (basisVector 1, 0) = (basisVector k, 0)
      from Prod.ext kt rfl, show pivot t (y, z) = (rotate t y, z) from rfl]
    exact (hk z hz).direction_ne_zero _ (inside _ _ m) m
  · intro y _ y' _ m n a
    rw [eq] at m n
    exact inj t ((hk z hz).unique _ (inside _ _ m) _ (inside _ _ n) m n (al _ _ a))

lemma exists_positive_rotation (c : VerticalProjection v) {z} (hz : BoundaryHeight z) :
    ∃ f : Diagram.Plane → ℝ, ContDiff ℝ ∞ f ∧ ∀ y, v.wire (y, z) ≠ 0 →
      PositiveHorizontal (rotate (f y) (v.wire (y, z) (basisVector 1, 0))) := by
  have k (y : Diagram.Plane) : ∃ t : ℝ, v.wire (y, z) ≠ 0 →
      PositiveHorizontal (rotate t (v.wire (y, z) (basisVector 1, 0))) := by
    by_cases n : v.wire (y, z) ≠ 0
    · obtain ⟨t, ht⟩ := angle _ ((c z hz.mem).direction_ne_zero y trivial n)
      exact ⟨t, fun _ => ht⟩
    · exact ⟨0, fun h => (n h).elim⟩
  choose t ht using k
  obtain ⟨f, h, e⟩ := interpolate _ (finite_endSupport v hz) t
  refine ⟨f, h, fun y m => ?_⟩
  rw [e (show y ∈ _ from m)]
  exact ht y m

open Real (smoothTransition)

lemma angleFamily_flare (c : VerticalProjection v) :
    ∃ a, AngleFamily a ∧ ∀ z, BoundaryHeight z → ∀ y, v.wire (y, z) ≠ 0 →
      PositiveHorizontal (rotate (a 1 (y, z)) (v.wire (y, z) (basisVector 1, 0))) := by
  obtain ⟨f, df, hf⟩ := exists_positive_rotation c (.inl rfl)
  obtain ⟨g, dg, hg⟩ := exists_positive_rotation c (.inr rfl)
  let r (z : ℝ) := smoothTransition (2*z)
  have dr : ContDiff ℝ ∞ r := Real.smoothTransition.contDiff.comp
    (contDiff_const.mul contDiff_id)
  let a (s : ℝ) (x : BoxCoordinates) := s * (f x.1 + r x.2 * (g x.1 - f x.1))
  have low : ∀ᶠ z in 𝓝 (-1 : ℝ), r z = 0 := by
    filter_upwards [gt_mem_nhds (show (-1 : ℝ) < 0 by norm_num)] with z (lz : z < 0)
    exact Real.smoothTransition.zero_of_nonpos (by linarith)
  have high : ∀ᶠ z in 𝓝 (1 : ℝ), r z = 1 := by
    filter_upwards [lt_mem_nhds (show (1/2 : ℝ) < 1 by norm_num)] with z (lz : 1/2 < z)
    exact Real.smoothTransition.one_of_one_le (by linarith)

  refine ⟨a, ⟨fun _ => zero_mul _, ?_, ?_⟩, ?_⟩
  · intro z
    have hy : SmoothAt ((vec ℝ).prod smoothBox) smoothPlane (fun r => r.2.1) z := smoothAt_snd.fst
    have hu : SmoothAt ((vec ℝ).prod smoothBox) R (fun r => r.2.2) z := smoothAt_snd.snd
    have hs : SmoothAt ((vec ℝ).prod smoothBox) R Prod.fst z :=
      smoothAt_fst.post _ contDiff_id R.atlas.dim
    have dy := hy.post f df R.atlas.dim
    exact hs.mul (dy.add ((hu.post r dr R.atlas.dim).mul
      ((hy.post g dg R.atlas.dim).sub dy)))
  · intro z hz
    have k : ∀ᶠ u in 𝓝 z, r u = r z := by
      rcases hz with rfl|rfl
      · rwa [low.self_of_nhds]
      · rwa [high.self_of_nhds]
    filter_upwards [k] with u e s y
    dsimp only [a]
    rw [e]
  · rintro z (rfl|rfl) y n
    · dsimp only [a]
      rw [low.self_of_nhds, zero_mul, add_zero, one_mul]; exact hf y n
    · dsimp only [a]
      rw [high.self_of_nhds, one_mul, one_mul, add_sub_cancel]
      exact hg y n

lemma exists_positiveEnds (e : v.slots = ∅) (c : VerticalProjection v) :
    ∃ w, PathFrom v w ∧ w.slots = ∅ ∧ VerticalProjection w ∧ PositiveEnds w := by
  obtain ⟨a, q, r⟩ := angleFamily_flare c
  obtain ⟨w, p, f, k⟩ := (angleFamily q e).endPt

  have ne {y z} (hz : z ∈ heightRange) (h : w.wire (y, z) ≠ 0) : v.wire (y, z) ≠ 0 :=
    fun eq => h ((k (y, z) hz).trans ((rotateFrame_zero (A := smoothBox)).mpr eq))
  refine ⟨w, p, f, ?_, ?_⟩
  · intro z hz
    constructor
    · intro y _ n
      rw [k _ hz]
      change rotate (a 1 (y, z)) (v.wire (y, z) (basisVector 1, 0)) ≠ 0
      exact (map_ne_zero_iff _ (inj _)).mpr ((c z hz).direction_ne_zero y trivial (ne hz n))
    · exact fun _ hy _ hy' m n => (c z hz).unique _ hy _ hy' (ne hz m) (ne hz n)
  · intro z hz y n
    rw [k _ hz.mem]
    exact r z hz y (ne hz.mem n)

end Rotation

end

end OAI.Geometry.Skein.CouponArray.FreeCoupon.GridResolution

namespace OAI.Geometry.Skein.CouponArray.FreeCoupon.GridResolution

noncomputable section

set_option backward.isDefEq.respectTransparency false

open LittleDisks FramedFamily Manifold.Gluing Set Function Filter _root_.Topology
  _root_.CategoryTheory
open scoped Classical
open TangleCategory SpatialAlgebra PhasedTangle Skein
open _root_.OAI.Geometry.Skein.Cylinder (TestPlot plotFilter plotFilter_iff)

open Diagram

namespace Rotation

open _root_.OAI.Geometry.Skein.SignedDisk (OrderedConfig vertical yc Ordered)
open _root_.OAI.Geometry.Skein.CouponArray (LabelPair SeparatedEnds DistinctProjections)

lemma no_fold {c : Diagram.Boundary} (v : Diagram.Tangle c)
    (h : VerticalProjection v.toWiredDiagram) :
    DistinctProjections v.act := by
  have val (x) : v.act.tangle.w x = v.wire (diskVal x.1, x.2.val) :=
    congrFun v.act_w x
  have nz {x} (hx : x ∈ TangleCategory.support v.act.tangle.w) :
      v.wire (diskVal x.1,x.2.val) ≠ 0 := by rw [← val]; exact hx
  constructor
  · rintro ⟨y, z⟩ m ⟨y', z'⟩ n e
    obtain rfl : z = z' := Subtype.ext (congrArg Prod.fst e)
    exact Prod.ext (Subtype.ext
      ((h z.val (Ioo_subset_Icc_self z.prop)).unique _ trivial _ trivial
        (nz m) (nz n) ((aligned_iff_fst_eq ..).mpr (congrArg Prod.snd e)))) rfl
  · intro x m
    rw [val]
    exact (h x.2.val (Ioo_subset_Icc_self x.2.prop)).direction_ne_zero _ trivial (nz m)

variable {v : WiredDiagram}

lemma ordered (c : VerticalProjection v) (s : PositiveEnds v) (z : ℝ) (hz : BoundaryHeight z)
    (p : Configuration Manifold.Collars.planeDisk)
    (h : ∀ y, v.wire (y, z) = straight (asDiskConfig p).frame (y, z)) :
    Nonempty (Ordered p) := by
  have eq (y : Manifold.Collars.planeDisk.X) : (asDiskConfig p).frame (diskVal y) = p.w y :=
    congrFun (extendFrame_val _) _
  have nz (y : Manifold.Collars.planeDisk.X) (hy : y ∈ p.sites) : v.wire (diskVal y, z) ≠ 0 := by
    rw [h, straight_supp, eq]
    change y ∈ TangleCategory.support p.w
    rw [spot_support]; exact hy
  have inj : Injective (fun y : p.sites => yc y.val) :=
    fun x y e => Subtype.ext (Subtype.ext
      ((c z hz.mem).unique _ trivial _ trivial (nz _ x.prop) (nz _ y.prop) ((aligned_iff_fst_eq ..).mpr e)))
  let := LinearOrder.lift' _ inj
  let k := Fintype.orderIsoFinOfCardEq p.sites rfl
  refine ⟨⟨_, fun i => (k i).val, ?_, k.strictMono, ?_⟩⟩
  · intro y
    exact ⟨fun hy => ⟨k.symm ⟨y, hy⟩, congrArg Subtype.val (k.apply_symm_apply _)⟩,
      by rintro ⟨i,rfl⟩; exact (k i).prop⟩
  · intro y hy
    have b := s z hz _ (nz y hy)
    erw [h, straight_value, eq, FramedPoints.w, dite_eq_left hy] at b
    exact b

def RepresentsPlanar (v : WiredDiagram) :=
  ∀ {x : LabelPair Topology.Prism.unit} (p : TangleFamily x),
    (p.get Topology.Prism.unit.point).toWiredDiagram = v → SeparatedEnds _ (p.name p.feasible)

lemma positiveEnds_representsPlanar (c : VerticalProjection v) (s : PositiveEnds v) :
    RepresentsPlanar v := by
  rintro x p rfl
  let d := boundary x Topology.Prism.unit.point
  let b : Diagram.Tangle d := p.get Topology.Prism.unit.point
  obtain ⟨l⟩ := ordered c s (-1) (.inl rfl) d.1 (fun y => by
    rw [← b.bot_eq]
    exact b.low (x := (y, -1)) le_rfl)
  obtain ⟨r⟩ := ordered c s 1 (.inr rfl) d.2 (fun y => by
    rw [← b.top_eq]
    exact b.high (x := (y, 1)) le_rfl)
  exact SeparatedEnds.ofSeparated ⟨_, l⟩ ⟨_, r⟩ rfl (no_fold b c)

lemma representsPlanar {x : LabelPair Topology.Prism.unit} (p : TangleFamily x)
    (h : SeparatedEnds _ (p.name p.feasible)) : RepresentsPlanar
      (p.get Topology.Prism.unit.point).toWiredDiagram := by
  intro y q e
  have k (t) : (q.get t).toWiredDiagram = (p.get t).toWiredDiagram :=
    (Topology.Prism.unit_eq Topology.Prism.unit.point t) ▸ e
  have l : y = x := by
    apply Prod.ext
    · exact VertexLabel.ext fun t => asDiskConfig.injective
        ((q.get t).bot_eq.symm.trans
          ((congrArg (fun r => r.bot) (k t)).trans (p.get t).bot_eq))
    · exact VertexLabel.ext fun t => asDiskConfig.injective
        ((q.get t).top_eq.symm.trans
          ((congrArg (fun r => r.top) (k t)).trans (p.get t).top_eq))
  subst y
  obtain rfl : q = p := TangleFamily.ext fun t => Tangle.ext (k t)
  exact h

lemma back_representsPlanar {w} (m : PathFrom v w) (h : RepresentsPlanar w) :
    RepresentsPlanar v := by
  obtain ⟨f, r, no, rfl, rfl⟩ := m
  have a := DiagramFamily.valid.mp r
  let x : LabelPair Topology.Prism.interval :=
    (VertexLabel.ofDiskConfig _ a.bot, VertexLabel.ofDiskConfig _ a.top)
  let p : TangleFamily x := {
    get := fun t =>
      ⟨f t, (VertexLabel.round _ a.bot t).symm, (VertexLabel.round _ a.top t).symm, no t⟩
    isPlot := r
  }
  let l : Topology.Prism.unit ⟶ Topology.Prism.interval := Topology.Prism.const _ 0
  let r : Topology.Prism.unit ⟶ Topology.Prism.interval := Topology.Prism.const _ 1
  intro y q e; exact representsPlanar (p.pull l) (SeparatedEnds.ofFamily (p.name p.feasible) l r (h (p.pull r) rfl)) q e

lemma hasInjectiveProjection_representsPlanar (e : v.slots = ∅)
    (s : HasInjectiveProjection v.wire (1 : LittleDisk Diagram.Plane).closedBall
      (1 : LittleDisk ℝ).closedBall) :
    RepresentsPlanar v := by
  rw [one_body] at s
  obtain ⟨w, m, k, c⟩ := outsideSlots e s
  obtain ⟨u, p, _, c, s⟩ := exists_positiveEnds k c
  exact back_representsPlanar m (back_representsPlanar p (positiveEnds_representsPlanar c s))

end Rotation

def Resolves.atomicGrid (R : Resolves True emptyColors) :
    AtomicGrid gridOperations separatedEnds where
  toGridResolution := Unmarked.tangleGrid R.grid
  atom k x hgen :=
    let p := Unmarked.familyOfGrid ((R.grid.aug.app k).on x) (0, 0)
    Rotation.hasInjectiveProjection_representsPlanar (p.get Topology.Prism.unit.point).empty (R.hasInjectiveProjection k x hgen _) p rfl

end

end OAI.Geometry.Skein.CouponArray.FreeCoupon.GridResolution
