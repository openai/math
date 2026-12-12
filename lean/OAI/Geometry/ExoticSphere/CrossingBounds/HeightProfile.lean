import OAI.Geometry.ExoticSphere.AnnularWords.AngularCoordinates
import OAI.Geometry.Skein.FramedFamily.AngularVelocity
import OAI.Topology.PlotCovers

/-!
Scaled coordinates, tangent maps and height adjustments describe the moving hoop relative to the
fixed strands.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace CrossingBounds
open Manifold.Gluing Manifold.Cutting Manifold.Surface
open Set Filter Function _root_.Topology
open scoped ContDiff
open Skein.FramedFamily
open Skein
open Manifold.SupportedIsotopy (axes)

variable {m n k : ℕ} {A : OpenManifold m} {B : OpenManifold n} {C : OpenManifold k}

structure TangentMap (A : OpenManifold m) (B : OpenManifold n) (f : A.X → B.X) (x : A.X)
    (v : ModelSpace A) (w : ModelSpace B) : Prop where
  smooth : SmoothAt A B f x
  speed : derivAt A B f x v = w

namespace TangentMap
variable {x : A.X} {v : ModelSpace A}

lemma self (x : A.X) (v : ModelSpace A) : TangentMap A A id x v v :=
  ⟨smoothAt_id, by rw [d_id]; rfl⟩

lemma of {f : A.X → B.X} (hf : SmoothAt A B f x) : TangentMap A B f x v (derivAt A B f x v) :=
  ⟨hf, rfl⟩

lemma const (c : B.X) : TangentMap A B (fun _ => c) x v 0 :=
  ⟨smoothAt_const _, by rw [d_const]; rfl⟩

section
variable {f g : A.X → B.X} {w : ModelSpace B}

lemma eq (h : TangentMap A B f x v w) {u} (e : w = u) : TangentMap A B f x v u := e ▸ h

lemma uniq (h : TangentMap A B f x v w) {u} (g : TangentMap A B f x v u) : w = u :=
  h.speed.symm.trans g.speed

lemma germ (h : TangentMap A B f x v w) (e : f =ᶠ[𝓝 x] g) : TangentMap A B g x v w :=
  ⟨h.smooth.congr e, (d_congr e : derivAt A B f x = _) ▸ h.speed⟩

lemma outgoingResolution (h : TangentMap A B f x v w)
    {p : B.X → C.X} {u} (g : TangentMap B C p (f x) w u) :
    TangentMap A C (p ∘ f) x v u :=
  ⟨g.smooth.comp h.smooth, by
    rw [g.smooth.d_comp h.smooth, ContinuousLinearMap.comp_apply, h.speed, g.speed]⟩

lemma pair (h : TangentMap A B f x v w)
    {p : A.X → C.X} {u} (g : TangentMap A C p x v u) :
    TangentMap A (B.prod C) (fun y => (f y, p y)) x v (w, u) :=
  ⟨h.smooth.pair g.smooth, by
    rw [h.smooth.d_pair g.smooth]
    exact Prod.ext h.speed g.speed⟩

end

lemma fst {f : A.X → B.X × C.X} {w}
    (h : TangentMap A (B.prod C) f x v w) :
    TangentMap A B (fun y => (f y).1) x v w.1 :=
  h.outgoingResolution ⟨smoothAt_fst, by rw [d_fst]; rfl⟩

lemma snd {f : A.X → B.X × C.X} {w}
    (h : TangentMap A (B.prod C) f x v w) :
    TangentMap A C (fun y => (f y).2) x v w.2 :=
  h.outgoingResolution ⟨smoothAt_snd, by rw [d_snd]; rfl⟩

lemma rc (c : ℝ) : TangentMap A R (fun _ => c) x v (0 : ℝ) := const (B := R) c

section
variable {f g : A.X → ℝ} {p q : ℝ}

lemma add (h : TangentMap A R f x v p) (l : TangentMap A R g x v q) :
    TangentMap A R (fun y => f y + g y) x v (p + q) :=
  ⟨h.smooth.add l.smooth, by
    erw [h.smooth.d_add l.smooth]
    exact congrArg₂ (· + ·) h.speed l.speed⟩

lemma sub (h : TangentMap A R f x v p) (l : TangentMap A R g x v q) :
    TangentMap A R (fun y => f y - g y) x v (p - q) :=
  ⟨h.smooth.sub l.smooth, by
    erw [h.smooth.d_sub l.smooth]
    exact congrArg₂ (· - ·) h.speed l.speed⟩

lemma neg (h : TangentMap A R f x v p) : TangentMap A R (fun y => - f y) x v (-p) := by
  simpa only [zero_sub] using (rc 0).sub h

lemma mul (h : TangentMap A R f x v p) (l : TangentMap A R g x v q) :
    TangentMap A R (fun y => f y * g y) x v (f x * q + p * g x) :=
  ⟨h.smooth.mul l.smooth, by
    erw [h.smooth.d_smul l.smooth]
    exact congrArg₂ (· + ·) (congrArg (fun t : ℝ => f x * t) l.speed)
      (congrArg (fun t : ℝ => t * g x) h.speed)⟩

lemma scale (h : TangentMap A R f x v p) (c : ℝ) : TangentMap A R (fun y => c * f y) x v (c * p) :=
  ((rc c).mul h).eq (by rw [zero_mul, add_zero])

lemma div (h : TangentMap A R f x v p) (c : ℝ) :
    TangentMap A R (fun y => f y / c) x v (p / c) := by
  simp_rw [div_eq_mul_inv]
  exact (h.mul (rc c⁻¹)).eq (by rw [mul_zero, zero_add])

lemma comp_real (h : TangentMap A R f x v p) {g : ℝ → ℝ} (s : SmoothAt R R g (f x)) :
    TangentMap A R (fun y => g (f y)) x v (p * deriv g (f x)) := by
  refine h.outgoingResolution ⟨s, ?_⟩
  erw [d_self]
  exact (congrArg (fderiv ℝ g (f x)) (show p = p • (1 : ℝ) by simp)).trans
    (map_smul (fderiv ℝ g (f x)) p (1 : ℝ))

end

lemma band (x : Band) (v : ℝ) : TangentMap openBand R Subtype.val x v v :=
  ⟨LocalDiffeoAt.smoothAt (Manifold.Orientation.positive_band_val.regular x), DFunLike.congr_fun
    (show derivAt openBand R Subtype.val x = ContinuousLinearMap.id ℝ ℝ from
      mfderiv_extChartAt_self (I := openBand.atlas.I) (x := x)) v⟩

lemma scalar {f : A.X → Band} {p : ℝ} (h : TangentMap A openBand f x v p) :
    TangentMap A R (fun y => (f y).val) x v p :=
  h.outgoingResolution (band _ _)

section
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {e : Module.finrank ℝ E = n} {b : Module.finrank ℝ F = k}
  {f : A.X → E} {g : A.X → F} {p : E} {q : F}

lemma clm (h : TangentMap A (.self E e) f x v p) (L : E →L[ℝ] F)
    (b : Module.finrank ℝ F = k) :
    TangentMap A (.self F b) (L ∘ f) x v (L p) :=
  ⟨h.smooth.post L L.contDiff b, by rw [h.smooth.d_post]; exact congrArg L h.speed⟩

lemma vecPair (h : TangentMap A (.self E e) f x v p) (l : TangentMap A (.self F b) g x v q) :
    TangentMap A (vec (E × F)) (fun y => (f y, g y)) x v (p, q) :=
  ⟨h.smooth.prodVec l.smooth, by
    rw [h.smooth.d_prodVec l.smooth]
    exact Prod.ext h.speed l.speed⟩

end

lemma axesPair {f g : A.X → ℝ} {p q : ℝ}
    (h : TangentMap A R f x v p) (l : TangentMap A R g x v q) :
    TangentMap A (TangleCategory.Euclidean 2) (fun y => axes.symm (f y, g y)) x v
      (axes.symm (p, q)) :=
  (h.vecPair l).clm axes.symm.toContinuousLinearMap (TangleCategory.Euclidean 2).atlas.dim

lemma toAxes {f : A.X → Skein.Euclidean 2} {p : Skein.Euclidean 2}
    (h : TangentMap A (TangleCategory.Euclidean 2) f x v p) :
    TangentMap A (R.prod R) (fun y => axes (f y)) x v (axes p) :=
  let t := h.clm axes.toContinuousLinearMap rfl
  (t.clm (.fst ℝ ℝ ℝ) R.atlas.dim).pair (t.clm (.snd ℝ ℝ ℝ) R.atlas.dim)

end TangentMap

end CrossingBounds

namespace CrossingBounds
open Manifold.Gluing Manifold.Cutting Manifold.Surface
open Set Filter Function _root_.Topology
open scoped ContDiff
open Skein.FramedFamily
open Skein
open Manifold.SupportedIsotopy (axes)

/-- Positive even travel sizes. No global instances. -/
class EvenSize (m : ℕ) : Prop where
  pos : 0 < m
  even : Even m

def length (m : ℕ) : ℝ := 100 * m

def angle (m : ℕ) (t : ℝ) := FramedCurve.spin (t / length m)

variable (m : ℕ) [EvenSize m]

lemma two_le_evenSize : 2 ≤ m := by
  obtain ⟨k, hk⟩ := EvenSize.even (m := m)
  have := EvenSize.pos (m := m)
  omega

lemma floor_length : 200 ≤ length m := by
  have : (2:ℝ) ≤ m := by exact_mod_cast two_le_evenSize m
  unfold length; linarith

lemma length_pos : 0 < length m := by linarith [floor_length m]

lemma positive_angle :
    Manifold.Orientation.PreservesOrientation Manifold.Orientation.realOrientation
      Manifold.Orientation.circleOrientation (angle m) :=
  (Manifold.Orientation.positive_real (f := fun x => x / length m) (by fun_prop)
    (fun x => by simpa using length_pos m)).comp FramedCurve.spin_positive

lemma here_angle (x) : LocalDiffeoAt R smoothCircle (angle m) x := (positive_angle m).regular x

def scaledTangent (y : Circle) : ModelSpace smoothCircle ≃L[ℝ] ℝ :=
  Units.mk0 (length m) (length_pos m).ne' • angularCoord y

lemma scaledTangent_def (y v) : scaledTangent m y v = length m * angularCoord y v := rfl

lemma scaledTangent_angle (x v : ℝ) :
    scaledTangent m (angle m x) (derivAt R smoothCircle (angle m) x v) = v := by
  rw [scaledTangent_def]
  have h :=
    ((TangentMap.self (A := R) x v).div (length m)).outgoingResolution
      (TangentMap.of (smoothAt_spin _))
  change TangentMap R smoothCircle (angle m) x v (derivAt R smoothCircle FramedCurve.spin
      (x/length m) (v/length m)) at h
  rw [h.speed, angle, angularCoord_d_spin]
  exact mul_div_cancel₀ _ (length_pos m).ne'

lemma tangentMap_angle (x v : ℝ) :
    TangentMap R smoothCircle (angle m) x v ((scaledTangent m (angle m x)).symm v) :=
  (TangentMap.of (here_angle m x).smoothAt).eq ((scaledTangent m (angle m x)).injective
    ((scaledTangent_angle m x v).trans ((scaledTangent m _).apply_symm_apply v).symm))

lemma angle_eq {x y : ℝ} :
    angle m x = angle m y ↔ ∃ k : ℤ, x = y + length m * k := by
  rw [angle, angle, FramedCurve.spin_eq]
  refine exists_congr fun k => ?_
  rw [div_eq_iff (length_pos m).ne', add_mul, div_mul_cancel₀ _ (length_pos m).ne',
    mul_comm (k : ℝ)]

lemma angle_inj {x y : ℝ} (e : angle m x = angle m y)
    (h : |x-y| < length m) : x = y := by
  obtain ⟨k, rfl⟩ := (angle_eq m).mp e
  rw [add_sub_cancel_left, abs_mul, abs_of_pos (length_pos m)] at h
  have : |k| < 1 := by
    exact_mod_cast (show |(k:ℝ)| < 1 from
      (mul_lt_mul_iff_right₀ (length_pos m)).mp (by rwa [mul_one]))
  rw [abs_lt] at this
  simp [show k = 0 by omega]

lemma angle_inj_small {x y : ℝ} (e : angle m x = angle m y)
    (h : |x-y| < 200) : x = y :=
  angle_inj m e (h.trans_le (floor_length m))

lemma angle_sub_length (x : ℝ) : angle m (x - length m) = angle m x :=
  (angle_eq m).mpr ⟨-1, by simp [sub_eq_add_neg]⟩

lemma angle_periodic : Periodic (angle m) (length m) :=
  fun _ => (angle_eq m).mpr ⟨1, by simp⟩

lemma exists_angle_preimage (y : Circle) (a : ℝ) :
    ∃ x ∈ Ioc a (a + length m), angle m x = y := by
  change y ∈ angle m '' Ioc _ _
  rw [(angle_periodic m).image_Ioc (length_pos m) a]
  obtain ⟨u, rfl⟩ := Manifold.PlanarIsotopy.spin_surj y
  exact ⟨u * length m, by rw [angle, mul_div_cancel_right₀ _ (length_pos m).ne']⟩

def first : Fin m := ⟨0,EvenSize.pos⟩

variable {m}

section
omit [EvenSize m]
def oddIndex (i : Fin m) : Bool := decide (i.val % 2 = 1)

def alternatingSign (i : Fin m) : ℝ := if oddIndex i then 1 else -1

lemma sq_n (i : Fin m) : alternatingSign i ^ 2 = 1 := by unfold alternatingSign; split <;> norm_num

lemma abs_n (i : Fin m) : |alternatingSign i| = 1 := by unfold alternatingSign; split <;> simp

def axialPosition (i : Fin m) : ℝ := 100 * i.val + 50

def transversePosition (i : Fin m) : ℝ := - axialPosition i

def foot (i : Fin m) := (angle m (axialPosition i), angle m (transversePosition i))

lemma limits_Y (i : Fin m) : 50 ≤ axialPosition i ∧ axialPosition i ≤ length m - 50 := by
  have h : (i.val:ℝ) + 1 ≤ m := by exact_mod_cast i.isLt
  dsimp [axialPosition, length]
  constructor <;> linarith [Nat.cast_nonneg (α := ℝ) i.val]

lemma limits_X (i : Fin m) : 50 - length m ≤ transversePosition i ∧ transversePosition i ≤ -50 := by
  unfold transversePosition; constructor <;> linarith [limits_Y i]

abbrev successor (i : Fin m) := finRotate m i

def seam (i : Fin m) : Bool := decide (i.val + 1 = m)

def periodOffset (i : Fin m) : ℝ := if seam i then length m else 0

lemma val_successorIndex (i : Fin m) :
    (successor i).val = if i.val + 1 = m then 0 else i.val + 1 := by
  cases m with
  | zero => exact i.elim0
  | succ m =>
    unfold successor
    rw [finRotate_apply, Fin.val_add_one]
    simp only [Fin.ext_iff, Fin.val_last, Nat.add_right_cancel_iff]

lemma successorIndex_Y (i : Fin m) :
    axialPosition (successor i) = axialPosition i + 100 - periodOffset i := by
  rw [axialPosition, val_successorIndex, axialPosition, periodOffset, seam]
  simp only [decide_eq_true_eq]
  split
  · rename_i h
    rw [length]
    have he : (i.val:ℝ) + 1 = m := by exact_mod_cast h
    rw [← he, Nat.cast_zero]; ring
  · push_cast; ring

lemma successorIndex_X (i : Fin m) :
    transversePosition (successor i) = transversePosition i - 100 + periodOffset i := by
  rw [transversePosition, transversePosition, successorIndex_Y]; ring

end

lemma oddIndex_successorIndex (i : Fin m) : oddIndex (successor i) = !oddIndex i := by
  simp only [oddIndex, val_successorIndex, ← decide_not]
  obtain ⟨k, hk⟩ := EvenSize.even (m := m)
  split <;> apply decide_eq_decide.mpr <;> omega

lemma successorIndex_ne (i : Fin m) : successor i ≠ i := by
  intro h
  have := oddIndex_successorIndex i
  simp [h] at this

lemma oddIndex_first : oddIndex (first m) = false := by simp [first,oddIndex]

lemma angle_periodOffset_sub (i : Fin m) (x : ℝ) : angle m (x - periodOffset i) = angle m x := by
  unfold periodOffset; split
  · exact angle_sub_length ..
  · rw [sub_zero]

lemma angle_periodOffset_add (i : Fin m) (x : ℝ) : angle m (x + periodOffset i) = angle m x := by
  unfold periodOffset; split
  · exact angle_periodic m _
  · rw [add_zero]

lemma angle_neg_both {x y : ℝ} (e : angle m x = angle m y) :
    angle m (-x) = angle m (-y) := by
  obtain ⟨k, rfl⟩ := (angle_eq m).mp e
  exact (angle_eq m).mpr ⟨-k, by rw [Int.cast_neg]; ring⟩

lemma Y_injective : Injective (fun i : Fin m => angle m (axialPosition i)) := by
  intro i j e
  have h := angle_inj _ e (by
    apply abs_lt.mpr; constructor <;> linarith [limits_Y i, limits_Y j])
  apply Fin.ext
  unfold axialPosition at h
  exact_mod_cast (show (i.val : ℝ) = j.val by linarith)

lemma X_injective : Injective (fun i : Fin m => angle m (transversePosition i)) := by
  intro i j e
  apply Y_injective
  simpa only [transversePosition, neg_neg] using angle_neg_both e

lemma foot_injective : Injective (@foot m) :=
  fun _ _ e => Y_injective (congrArg Prod.fst e)

lemma near_Y (i : Fin m) {j : Fin m} {y : ℝ} (e : angle m y = angle m (axialPosition j))
    (h : |y - axialPosition i| < 100) : i = j ∧ y = axialPosition i := by
  obtain ⟨k, rfl⟩ := (angle_eq m).mp e
  let z := (j.val : ℤ) + m * k - i.val
  have hy : axialPosition j + length m * k = axialPosition i + 100 * z := by
    dsimp [axialPosition, length, z]; push_cast; ring
  rw [hy] at h
  have hk : -1 < z ∧ z < 1 := by
    exact_mod_cast (show -1 < (z : ℝ) ∧ (z : ℝ) < 1 by
      constructor <;> linarith [abs_lt.mp h])
  rw [show z = 0 by omega, Int.cast_zero, mul_zero, add_zero] at hy
  rw [hy] at e
  exact ⟨Y_injective e, hy⟩

lemma near_X (i : Fin m) {j : Fin m} {x : ℝ} (e : angle m x = angle m (transversePosition j))
    (h : |x - transversePosition i| < 100) : i = j ∧ x = transversePosition i := by
  have e' : angle m (-x) = angle m (axialPosition j) := by simpa only [transversePosition,neg_neg] using angle_neg_both e
  unfold transversePosition at *
  obtain ⟨a, b⟩ := near_Y i e' (abs_lt.mpr (by constructor <;> linarith [abs_lt.mp h]))
  exact ⟨a, by linarith⟩

end CrossingBounds

/-! Alternating feet configuration and frame calculus. -/

namespace CrossingBounds
open Manifold.Gluing Manifold.Cutting Manifold.Surface
open Set Filter Function _root_.Topology
open scoped ContDiff
open Skein.FramedFamily
open Skein
open Manifold.SupportedIsotopy (axes)

open Skein.TangleCategory Manifold.TangentOrientation

variable (M : AnnularWords.Models)
variable {m : ℕ} [EvenSize m] (i : Fin m)

abbrev page : OpenManifold 2 := smoothCircle.prod smoothCircle

abbrev ThickenedPage : OpenManifold 3 := page.prod openBand

def approach (i : Fin m) (v : Skein.Euclidean 2) : Circle × Circle :=
  (angle m (axialPosition i - 2 * alternatingSign i * (axes v).2),
      angle m (transversePosition i - (axes v).1))

omit [EvenSize m] in
lemma approach_zero : approach i 0 = foot i := by
  simp [approach, foot]

private def signedOrientation (i : Fin m) : Orientation.Field page :=
  if oddIndex i then Manifold.Orientation.rightFirst Manifold.Orientation.circleOrientation
    Manifold.Orientation.circleOrientation else (Manifold.Orientation.rightFirst
      Manifold.Orientation.circleOrientation Manifold.Orientation.circleOrientation).neg

private lemma pos_approach :
    Manifold.Orientation.PreservesOrientation (Manifold.Collars.euclidean 2).orientation
      (signedOrientation i) (approach i) := by
  have f :=
    Manifold.Orientation.positive_axes.comp (Manifold.Orientation.positive_swap_head_tail
        Manifold.Orientation.realOrientation Manifold.Orientation.realOrientation)
  have g := (Manifold.Orientation.negative_real (f := fun x => transversePosition i - x) (by fun_prop) (by intro x; simp)).comp
    (positive_angle m).neg
  unfold signedOrientation
  split
  · rename_i hi
    have l :=
      (Manifold.Orientation.negative_real (f := fun y => axialPosition i - 2 * alternatingSign i *
            y) (by fun_prop)
      (by intro y; norm_num [alternatingSign,hi,deriv_const_mul_field])).comp
        (positive_angle m).neg
    have p := f.comp (l.prod g)
    rw [Manifold.Orientation.rightFirst_neg_left, Manifold.Orientation.rightFirst_neg_right,
        AtlasOrientation.neg_neg] at p
    exact p
  · rename_i hi
    have l :=
      (Manifold.Orientation.positive_real (f := fun y => axialPosition i - 2 * alternatingSign i *
            y) (by fun_prop)
      (by intro y; norm_num [alternatingSign,hi,deriv_const_mul_field])).comp
        (positive_angle m)
    have p := f.comp (l.prod g)
    rw [Manifold.Orientation.rightFirst_neg_right] at p
    exact p

def inverseChartDeriv : ModelSpace page ≃L[ℝ] Skein.Euclidean 2 :=
  (AtlasOrientation.derivativeEquiv ((pos_approach i).regular 0)).symm

lemma inverseChartDeriv_symm (w : Skein.Euclidean 2) :
    (inverseChartDeriv i).symm w =
      ((scaledTangent m (foot i).1).symm (- (2 * alternatingSign i * (axes w).2)),
        (scaledTangent m (foot i).2).symm (- (axes w).1)) := by
  rw [← approach_zero i]
  have v := (TangentMap.self (A := TangleCategory.Euclidean 2) 0 w).toAxes
  have a :=
    ((TangentMap.rc (axialPosition i)).sub (v.snd.scale (2 * alternatingSign i))).outgoingResolution
      (tangentMap_angle m _ _)
  have b :=
    ((TangentMap.rc (transversePosition i)).sub v.fst).outgoingResolution (tangentMap_angle m _ _)
  rw [zero_sub] at a b
  exact (a.pair b).speed

lemma inverseChartDeriv_apply (v : ModelSpace page) :
    axes (inverseChartDeriv i v) =
      (- scaledTangent m (foot i).2 v.2, - alternatingSign i * scaledTangent m
          (foot i).1 v.1 / 2) := by
  obtain ⟨w, rfl⟩ := (inverseChartDeriv i).symm.surjective v
  rw [ContinuousLinearEquiv.apply_symm_apply, inverseChartDeriv_symm]
  refine Prod.ext ?_ ?_
  · simp
  · simp only [ContinuousLinearEquiv.apply_symm_apply]
    linear_combination - (axes w).2 * sq_n i

lemma inverseChartDeriv_sign :
    map (inverseChartDeriv i) 2 (M.torus.orientation.field (foot i)) = standardOrientation 2 ↔
      oddIndex i := by
  rw [inverseChartDeriv, map_symm, Equiv.symm_apply_eq]
  have h := ((pos_approach i).pointwise 0).preserves
  unfold AtlasOrientation.PreservesAt at h
  rw [approach_zero] at h
  rw [M.torus_dir]
  erw [show standardOrientation 2 = (Manifold.Collars.euclidean 2).orientation.field 0 from rfl, h]
  unfold signedOrientation
  split
  · exact iff_of_true rfl ‹_›
  · exact iff_of_false (Module.Ray.ne_neg_self _) ‹_›

private def indices : Fin m ↪ Circle × Circle := ⟨foot, foot_injective⟩

private def index (m : ℕ) [EvenSize m] : Circle × Circle → Fin m :=
  letI : Nonempty (Fin m) := ⟨first m⟩
  invFun foot

private lemma index_foot : index m (foot i) = i :=
  letI : Nonempty (Fin m) := ⟨first m⟩
  Function.leftInverse_invFun foot_injective i

/-- A subset of feet. -/
def subconfiguration (I : Finset (Fin m)) : Configuration M.torus where
  sites := I.map indices
  atSite p _ := inverseChartDeriv (index m p)

lemma subconfiguration_sites (I : Finset (Fin m)) (p) :
    p ∈ (subconfiguration M I).sites ↔ ∃ i ∈ I, foot i = p :=
  Finset.mem_map

lemma subconfiguration_card (I : Finset (Fin m)) : (subconfiguration M I).sites.card = I.card :=
  Finset.card_map indices

lemma subconfiguration_at (I : Finset (Fin m)) (h) :
    (subconfiguration M I).atSite (foot i) h = inverseChartDeriv i :=
  congrArg inverseChartDeriv (index_foot i)

lemma subconfiguration_w {I : Finset (Fin m)} (hi : i ∈ I) :
    (subconfiguration M I).w (foot i) = (inverseChartDeriv i).toContinuousLinearMap := by
  rw [FramedPoints.w, dite_eq_left ((subconfiguration_sites M I _).mpr ⟨i, hi, rfl⟩),
      subconfiguration_at]

lemma subconfiguration_sign {I : Finset (Fin m)} (hi : i ∈ I) :
    positiveAt (subconfiguration M I) (foot i) = oddIndex i := by
  classical
  rw [Bool.eq_iff_iff, positiveAt, decide_eq_true_eq]
  constructor
  · rintro ⟨_, h⟩
    rw [subconfiguration_at] at h
    exact (inverseChartDeriv_sign M i).mp h
  · intro h
    refine ⟨(subconfiguration_sites M I _).mpr ⟨i, hi, rfl⟩, ?_⟩
    rw [subconfiguration_at]
    exact (inverseChartDeriv_sign M i).mpr h

variable (m)

/-- The alternating configuration. -/
def feet : Configuration M.torus := subconfiguration M (m := m) Finset.univ

lemma feet_sites (p) : p ∈ (feet M m).sites ↔ ∃ i : Fin m, foot i = p := by
  erw [feet, subconfiguration_sites]; simp

lemma feet_card : (feet M m).sites.card = m := by
  rw [feet, subconfiguration_card, Finset.card_univ, Fintype.card_fin]

variable {m}

lemma feet_w :
    (feet M m).w (foot i) = (inverseChartDeriv i).toContinuousLinearMap :=
  subconfiguration_w M i (Finset.mem_univ i)

lemma feet_sign : positiveAt (feet M m) (foot i) = oddIndex i :=
  subconfiguration_sign M i (Finset.mem_univ i)

variable (m)

lemma feet_charge : charge (feet M m) = 0 := by
  let s (p : M.torus.X) : ℤ := if positiveAt (feet M m) p then 1 else -1
  have e : charge (feet M m) = ∑ i : Fin m, s (foot i) :=
    Finset.sum_map Finset.univ indices s
  have neg : ∑ i : Fin m, s (foot i) = - ∑ i : Fin m, s (foot i) := by
    conv => lhs; rw [← Equiv.sum_comp (finRotate m) (fun i => s (foot i))]
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    dsimp only [s]
    rw [feet_sign, feet_sign, oddIndex_successorIndex]
    cases oddIndex i <;> decide
  omega

end CrossingBounds

namespace CrossingBounds
open Manifold.Gluing Manifold.Cutting Manifold.Surface
open Set Filter Function _root_.Topology
open scoped ContDiff
open Skein.FramedFamily
open Skein
open Manifold.SupportedIsotopy (axes)

open OAI.Topology.AffinePlot

structure SmoothGraph where
  val : Circle → ℝ
  smooth : ∀ y, SmoothAt smoothCircle R val y

instance : CoeFun SmoothGraph (fun _ => Circle → ℝ) := ⟨SmoothGraph.val⟩

lemma SmoothGraph.ext {a b : SmoothGraph} (e : ∀ y, a y = b y) : a = b := by
  cases a; cases b; cases funext e; rfl

def SmoothGraph.const (c : ℝ) : SmoothGraph := ⟨fun _ => c, fun _ => smoothAt_const _⟩

instance : Add SmoothGraph := ⟨fun a b => ⟨_, fun y => (a.smooth y).add (b.smooth y)⟩⟩

instance : Sub SmoothGraph := ⟨fun a b => ⟨_, fun y => (a.smooth y).sub (b.smooth y)⟩⟩

instance : Mul SmoothGraph := ⟨fun a b => ⟨_, fun y => (a.smooth y).mul (b.smooth y)⟩⟩

instance : Zero SmoothGraph := ⟨.const 0⟩

def SmoothGraph.scale (a : SmoothGraph) (c : ℝ) := SmoothGraph.const c * a

def SmoothGraph.blend (a b : SmoothGraph) (t : ℝ) := a.scale (1-t) + b.scale t

lemma SmoothGraph.blend_val (a b : SmoothGraph) (t : ℝ) (y) :
    a.blend b t y = (1-t)*a y+t*b y := rfl

def SmoothGraphWide {k : ℕ} (A : OpenManifold k) (s : Set A.X) (f : A.X → SmoothGraph) : Prop :=
  ∀ z : A.X × Circle, z.1 ∈ s →
    SmoothGermWithin (A.prod smoothCircle) R (fun y => (f y.1) y.2) (Prod.fst ⁻¹' s) z

def SmoothGraph.plot : Topology.AffinePlot SmoothGraph where
  Admissible {E} _ _ _ {s} _ f := SmoothGraphWide (vec E) s f
  const _ a _ _ := ((a.smooth _).comp smoothAt_snd).smoothGermWithin
  pull h a i e z hz := by
    refine ((h _ (i hz)).comp (((smoothAt_affine a _).comp smoothAt_fst).pair
          smoothAt_snd).smoothGermWithin
      hz (mem_of_superset self_mem_nhdsWithin (fun _ hy => i hy))).congr ?_
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact congrArg (fun l : SmoothGraph => l y.2) (e hy).symm

variable {P : Topology.Prism}

/-- Piecewise smooth real functions. -/
def SmoothReal (f : P → ℝ) := (smoothPlot R).IsPlot f

namespace SmoothReal
variable {f g : P → ℝ}

lemma const (c : ℝ) : SmoothReal (fun _ : P => c) := IsPlot.const _ P.cell c

lemma sub (h : SmoothReal f) (k : SmoothReal g) : SmoothReal (fun p => f p - g p) :=
  (IsPlot.prod h k).map (Q := smoothPlot R) (q := fun (z : ℝ × ℝ) => z.1 - z.2)
    (Map.piece (by intro E _ _ _ s hs _ a z hz; exact (a.1 z hz).sub (a.2 z hz)))

lemma pl (h : IsPL f) : SmoothReal f := by
  refine IsPlot.map (q := id) (Q := smoothPlot R) h (Map.piece ?_)
  intro E _ _ _ s hs g e x hx
  obtain ⟨a, e⟩ := e
  refine ((smoothAt_affine a x).post id contDiff_id R.atlas.dim).smoothGermWithin.congr
    (mem_of_superset self_mem_nhdsWithin ?_)
  exact fun _ hy => (e hy).symm

lemma time : SmoothReal (fun t : Topology.Prism.interval => (t.val : ℝ)) :=
  pl (IsPlot.coord Topology.Prism.interval.cell)

end SmoothReal

def SmoothGraphFamily (f : P → SmoothGraph) := SmoothGraph.plot.IsPlot f

namespace SmoothGraphFamily
variable {f g : P → SmoothGraph}

open scoped _root_.CategoryTheory in
lemma reindex (h : SmoothGraphFamily f) {Q : Topology.Prism} (r : Q ⟶ P) :
    SmoothGraphFamily (fun p => f (r p)) :=
  IsPlot.reindex h (Topology.Prism.piecewiseLinear r)

lemma const (a : SmoothGraph) : SmoothGraphFamily (fun _ : P => a) := IsPlot.const _ P.cell a

lemma varying_constant {t : P → ℝ} (h : SmoothReal t) :
    SmoothGraphFamily (fun p => SmoothGraph.const (t p)) := by
  refine IsPlot.map (q := SmoothGraph.const) (Q := SmoothGraph.plot) h (Map.piece ?_)
  intro E _ _ _ s hs g a z hz
  exact (a z.1 hz).comp smoothAt_fst.smoothGermWithin hz self_mem_nhdsWithin

lemma mul (h : SmoothGraphFamily f) (k : SmoothGraphFamily g) :
    SmoothGraphFamily (fun p => f p * g p) :=
  (IsPlot.prod h k).map (q := fun z => z.1 * z.2) (Q := SmoothGraph.plot)
    (Map.piece (by intro E _ _ _ s hs _ a z hz; exact (a.1 z hz).mul (a.2 z hz)))

lemma add (h : SmoothGraphFamily f) (k : SmoothGraphFamily g) :
    SmoothGraphFamily (fun p => f p + g p) :=
  (IsPlot.prod h k).map (q := fun z => z.1 + z.2) (Q := SmoothGraph.plot)
    (Map.piece (by intro E _ _ _ s hs _ a z hz; exact (a.1 z hz).add (a.2 z hz)))

lemma sub (h : SmoothGraphFamily f) (k : SmoothGraphFamily g) :
    SmoothGraphFamily (fun p => f p - g p) :=
  (IsPlot.prod h k).map (q := fun z => z.1 - z.2) (Q := SmoothGraph.plot)
    (Map.piece (by intro E _ _ _ s hs _ a z hz; exact (a.1 z hz).sub (a.2 z hz)))

lemma scale (h : SmoothGraphFamily f) {t : P → ℝ} (b : SmoothReal t) :
    SmoothGraphFamily (fun p => (f p).scale (t p)) :=
  (varying_constant b).mul h

lemma blend (h : SmoothGraphFamily f) (k : SmoothGraphFamily g) {t : P → ℝ} (b : SmoothReal t) :
    SmoothGraphFamily (fun p => (f p).blend (g p) (t p)) :=
  (h.scale ((SmoothReal.const 1).sub b)).add (k.scale b)

end SmoothGraphFamily

structure Profile where
  position : SmoothGraph
  tilt : SmoothGraph

namespace Profile

lemma ext {a b : Profile} (eh : ∀ y, a.position y = b.position y) (ek : ∀ y, a.tilt y = b.tilt y) :
    a = b := by
  cases a; cases b; cases SmoothGraph.ext eh; cases SmoothGraph.ext ek; rfl

def level (x : ℝ) : Profile := ⟨.const x, 0⟩

def blend (a b : Profile) (t : ℝ) : Profile :=
  ⟨a.position.blend b.position t, a.tilt.blend b.tilt t⟩

def segment (a b : Profile) (t : Topology.Prism.interval) := a.blend b t.val

lemma segment_zero (a b : Profile) : a.segment b 0 = a := by
  change blend _ _ (0 : ℝ) = _
  apply ext <;> simp [blend, SmoothGraph.blend_val]

lemma segment_one (a b : Profile) : a.segment b 1 = b := by
  change blend _ _ (1 : ℝ) = _
  apply ext <;> simp [blend, SmoothGraph.blend_val]

def subtract (a : Profile) (x : ℝ) : Profile :=
  ⟨a.position - SmoothGraph.const x, a.tilt⟩

lemma subtract_h (a : Profile) (x y) : (a.subtract x).position y = a.position y - x := rfl

lemma subtract_k (a : Profile) (x) : (a.subtract x).tilt = a.tilt := rfl

def subtractPeriod (a : Profile) (m : ℕ) := a.subtract (length m)

lemma thickenedPage_segment (m : ℕ) (a b : Profile) (t) :
    (a.segment b t).subtractPeriod m = (a.subtractPeriod m).segment (b.subtractPeriod m) t := by
  refine ext (fun y => ?_) (fun _ => rfl)
  simp only [subtractPeriod, segment, subtract_h, blend, SmoothGraph.blend_val]
  ring

def carry {m : ℕ} (a : Profile) (i : Fin m) :=
  if seam i then a.subtractPeriod m else a

lemma carry_h {m : ℕ} (a : Profile) (i : Fin m) (y) :
    (a.carry i).position y = a.position y - periodOffset i := by
  unfold carry periodOffset; split; rfl; rw [sub_zero]

lemma carry_k {m : ℕ} (a : Profile) (i : Fin m) :
    (a.carry i).tilt = a.tilt := by
  unfold carry; split <;> rfl

end Profile

structure SmoothProfiles (f : P → Profile) : Prop where
  position : SmoothGraphFamily (fun p => (f p).position)
  tilt : SmoothGraphFamily (fun p => (f p).tilt)

open scoped _root_.CategoryTheory
namespace SmoothProfiles

variable {f g : P → Profile}

lemma reindex (h : SmoothProfiles f) {Q : Topology.Prism} (r : Q ⟶ P) :
    SmoothProfiles (fun p => f (r p)) :=
  ⟨h.position.reindex _, h.tilt.reindex _⟩

lemma const (a : Profile) : SmoothProfiles (fun _ : P => a) := ⟨.const _, .const _⟩

lemma blend (h : SmoothProfiles f) (k : SmoothProfiles g) {t : P → ℝ} (b : SmoothReal t) :
    SmoothProfiles (fun p => (f p).blend (g p) (t p)) :=
  ⟨h.position.blend k.position b, h.tilt.blend k.tilt b⟩

lemma segment (a b : Profile) : SmoothProfiles (a.segment b) :=
  (const a).blend (const b) SmoothReal.time

end SmoothProfiles

structure HeightAdjustment extends SmoothGraph where
  bound : ∀ y, |val y| ≤ 90

instance : CoeFun HeightAdjustment (fun _ => Circle → ℝ) := ⟨fun a => a.val⟩

instance : Zero HeightAdjustment := ⟨⟨0,fun _ => show |(0:ℝ)| ≤ 90 by norm_num⟩⟩

end CrossingBounds

end

end OAI.Geometry.ExoticSphere
