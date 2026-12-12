import OAI.Geometry.ExoticSphere.AnnularWords.AngularCoordinates
import OAI.Geometry.LittleDisks

/-!
Rectangular footprints embed in the open disk by rescaling their coordinates.
-/

namespace OAI.Geometry.Manifold.Collars

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Gluing Cutting Set Function
open Skein SupportedIsotopy
open LittleDisks

def openSquare : OrientedManifold 2 where
  toOpenManifold := openBand.prod openBand
  orientation := Orientation.leftFirst Orientation.bandOrientation Orientation.bandOrientation
  hausdorff := inferInstanceAs (T2Space (Band × Band))
  secondCountable := inferInstanceAs (SecondCountableTopology (Band × Band))

namespace SquareCoordinates

variable (a b : LittleDisk ℝ)

def line (y : Band) : Band :=
  ⟨a.f y.val,(abs_lt.mp <| a.fits_openBall <| (a.openBall_f _).mpr <| abs_lt.mpr y.2)⟩

lemma line_core (y : Band) : (line a y).val ∈ a.openBall :=
  (a.openBall_f _).mpr <| abs_lt.mpr y.2

lemma line_mem {x : Band} : x ∈ range (line a) ↔ x.val ∈ a.openBall :=
  ⟨by rintro ⟨_,rfl⟩; exact line_core ..,
    fun h => ⟨⟨_, abs_lt.mp h⟩, Subtype.ext (a.f_inv _)⟩⟩

lemma line_mono : StrictMono (line a) := fun _ _ h => a.mono h

lemma line_pos :
    Orientation.PreservesOrientation Orientation.bandOrientation Orientation.bandOrientation
      (line a) := by
  refine Orientation.positive_band_val.of_comp_left Subtype.val_injective
    (Orientation.positive_band_val.comp (Orientation.positive_real (f := a.f) ?_ ?_))
  · unfold Homothety.f
    fun_prop
  · intro x
    have d : HasDerivAt a.f a.r x := by
      have h := ((hasDerivAt_id' x).const_mul a.r).const_add a.c
      rw [mul_one] at h
      exact h
    rw [d.deriv]
    exact a.pos

lemma line_mul (y : Band) : line (a*b) y = line a (line b y) :=
  Subtype.ext (a.mul_f b _)

/-- Rectangle scaling, both axes. -/
def scaleBoth : OrientedEmbedding openSquare openSquare where
  f := Prod.map (line a) (line b)
  preservesOrientation := (line_pos a).leftProd (line_pos b)
  inj := (line_mono a).injective.prodMap (line_mono b).injective

def scaleFirst : OrientedEmbedding openSquare openSquare where
  f := Prod.map (line a) id
  preservesOrientation := (line_pos a).leftProd (.identity Orientation.bandOrientation)
  inj := (line_mono a).injective.prodMap injective_id

lemma scaleFirst_mem (x : openSquare.X) : x ∈ range (scaleFirst a).f ↔ x.1.val ∈ a.openBall :=
  (Iff.intro
    (fun ⟨y, e⟩ => ⟨y.1, congrArg Prod.fst e⟩)
    (fun ⟨y, e⟩ => ⟨(y, x.2), Prod.ext e rfl⟩)).trans (line_mem a)

lemma scaleFirst_mul : scaleFirst (a*b) = (scaleFirst b).comp (scaleFirst a) :=
  OrientedEmbedding.ext_fun <| funext fun y => Prod.ext (line_mul a b y.1) rfl

lemma rad_le : a.r ≤ 1 :=
  (le_add_of_nonneg_left (norm_nonneg _)).trans a.bound

def ofDisk : OrientedEmbedding planeDisk openSquare where
  f p := (⟨_, openDisk_apply p 0⟩, ⟨_, openDisk_apply p 1⟩)
  preservesOrientation := (Orientation.positive_band_val.leftProd Orientation.positive_band_val).of_comp_left
    (Subtype.val_injective.prodMap Subtype.val_injective)
    ((openDisk_pos 2).comp Orientation.positive_axes)
  inj := fun _ _ h => Subtype.ext <| axes.injective <|
    congrArg (Prod.map Subtype.val Subtype.val) h

lemma axes_norm_sq (x y : ℝ) :
    ‖axes.symm (x, y)‖ ^ 2 = x^2 + y^2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [Fin.sum_univ_two]

lemma axes_norm_zero (x : ℝ) :
    ‖axes.symm (x,0)‖ = |x| := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _), axes_norm_sq]
  simp

lemma ofDisk_mid (y : Band) :
    (y, 0) ∈ range ofDisk.f :=
  ⟨⟨axes.symm (y.val,0),mem_ball_zero_iff.mpr <|
      (axes_norm_zero y.val).trans_lt (abs_lt.mpr y.2)⟩,
    Prod.ext (Subtype.ext (axes_symm_zero _ _)) (Subtype.ext (axes_symm_one _ _))⟩

def dilation (t : Ioc (0 : ℝ) 1) : LittleDisk ℝ where
  c := 0
  r := t
  pos := t.2.1
  bound := by simpa using t.2.2

lemma dilation_line (t : Ioc (0 : ℝ) 1) (y : Band) :
    (line (dilation t) y).val = t.val * y.val :=
  zero_add _

def half : LittleDisk ℝ := dilation ⟨1/2, by constructor <;> norm_num⟩

lemma half_line (y : Band) :
    (line half y).val = (1/2)*y.val := dilation_line ..

private def toDiskMap (p : openSquare.X) : planeDisk.X :=
  ⟨axes.symm ((1/2)*p.1.val, (1/2)*p.2.val), mem_ball_zero_iff.mpr <| by
    rw [← sq_lt_sq₀ (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 1), axes_norm_sq]
    have h (x : Band) := sq_lt_sq.mpr ((abs_lt.mpr x.2).trans_eq abs_one.symm)
    nlinarith [h p.1, h p.2]⟩

private lemma toDiskFe : ofDisk.f ∘ toDiskMap = (scaleBoth half half).f :=
  funext fun p => Prod.ext
    (Subtype.ext ((axes_symm_zero _ _).trans (half_line p.1).symm))
    (Subtype.ext ((axes_symm_one _ _).trans (half_line p.2).symm))

def toDisk : OrientedEmbedding openSquare planeDisk where
  f := toDiskMap
  preservesOrientation := ofDisk.preservesOrientation.of_comp_left ofDisk.inj (toDiskFe.symm ▸ (scaleBoth half half).preservesOrientation)
  inj := Injective.of_comp (toDiskFe.symm ▸ (scaleBoth half half).inj)

lemma toDisk_val (p : openSquare.X) :
    axes (toDisk.f p).val = ((1/2)*p.1.val, (1/2)*p.2.val) :=
  axes.apply_symm_apply _

structure Scales where
  y : Ioc (0 : ℝ) 1
  z : Ioc (0 : ℝ) 1

def scales (c : Scales) : OrientedEmbedding planeDisk openSquare :=
  ofDisk.comp (scaleBoth (dilation c.y) (dilation c.z))

lemma scales_mid (c : Scales) (y : Band) (h : |y.val| < c.y.val) :
    (y, 0) ∈ range (scales c).f := by
  obtain ⟨w,e⟩ := (line_mem (dilation c.y) (x:=y)).mpr <|
    ((dilation c.y).mem_openBall _).mpr (by simpa [dilation])
  obtain ⟨p, ep⟩ := ofDisk_mid w
  refine ⟨p, ?_⟩
  change (scaleBoth _ _).f (ofDisk.f p) = _
  rw [ep]
  exact Prod.ext e (Subtype.ext ((dilation_line _ 0).trans (mul_zero _)))

variable (t : Ioo (0 : ℝ) 1)

def diskScales : Scales where
  y := ⟨t.val, t.2.1, t.2.2.le⟩
  z := ⟨a.r*t.val, mul_pos a.pos t.2.1,
    (mul_le_mul_of_nonneg_right (rad_le a) t.2.1.le).trans <| by simpa using t.2.2.le⟩

lemma diskScales_mid (s : Set Band) (hs : s.Finite) :
    ∃ t : Ioo (0 : ℝ) 1, ∀ (a : LittleDisk ℝ) (y : Band), y ∈ s →
      (y, 0) ∈ range (scales (diskScales a t)).f := by
  obtain ⟨m,_,hm⟩ := Set.exists_max_image _ (fun y => |y.val|) (hs.insert 0) (insert_nonempty _ _)
  obtain ⟨t, l, r⟩ := exists_between (abs_lt.mpr m.2)
  exact ⟨⟨t, (abs_nonneg _).trans_lt l, r⟩,
    fun a y hy => scales_mid _ y ((hm y (mem_insert_of_mem _ hy)).trans_lt l)⟩

def disk : LittleDisk (Skein.Euclidean 2) where
  c := axes.symm ((1/2)*a.c, 0)
  r := (1/2)*a.r*t.val
  pos := mul_pos (mul_pos (by norm_num) a.pos) t.2.1
  bound := by
    change ‖axes.symm _‖ + (1/2)*a.r*t.val ≤ 1
    rw [axes_norm_zero, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1/2)]
    nlinarith [show |a.c| + a.r ≤ 1 from a.bound,a.pos,t.2.2]

lemma disk_gap (p : Skein.Euclidean 2) (h : p ∈ (SquareCoordinates.disk a t).closedBall) :
    2*(axes p).1 ∈ a.openBall := by
  have h₁ :=
    (PiLp.norm_apply_le (p-(SquareCoordinates.disk a t).c) 0).trans
      (((SquareCoordinates.disk a t).mem_closedBall _).mp h)
  change |(axes p).1 - axes.symm ((1/2)*a.c,0) 0| ≤ (1/2)*a.r*t.val at h₁
  rw [axes_symm_zero, abs_le] at h₁
  rw [Homothety.mem_openBall, Real.norm_eq_abs, abs_lt]
  constructor <;> nlinarith [a.pos, t.2.2]

end SquareCoordinates

end

end OAI.Geometry.Manifold.Collars
