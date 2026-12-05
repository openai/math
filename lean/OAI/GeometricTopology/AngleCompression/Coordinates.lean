module

public import OAI.GeometricTopology.CircleHomeomorphism.Isotopy
public import OAI.GeometricTopology.SquareCircle.Angles
public import OAI.GeometricTopology.TorusCompression.Reduction

namespace OAI

@[expose] public section

/-! The two horizontal edges of the square give complementary angle parametrizations. -/

open Set Function Filter Topology TopologicalSpace Metric Module
set_option autoImplicit false
noncomputable section
namespace GeometricTopology

open TorusSubdivision TorusCompression SquareCircle
open CircleHomeomorphism
local notation "J" => Icc (0:ℝ) 1

def horizontalCoord (y : SquareBoundary) : ℝ := (circlePoint y).1
def verticalCoord (y : SquareBoundary) : ℝ := (circlePoint y).2

@[fun_prop] lemma continuous_horizontalCoord : Continuous horizontalCoord := continuous_circlePoint.fst
@[fun_prop] lemma continuous_verticalCoord : Continuous verticalCoord := continuous_circlePoint.snd

def LowerEdgeAngle (y t : SquareBoundary) : Prop :=
    horizontalCoord t = horizontalCoord y ∧ (|horizontalCoord y| ≠ 1 → verticalCoord t = -1)
def UpperEdgeAngle (y t : SquareBoundary) : Prop :=
    horizontalCoord t = -horizontalCoord y ∧ (|horizontalCoord y| ≠ 1 → verticalCoord t = 1)

namespace AngleCompression
variable {s a b : ℝ}
-- tilt warp
def compressAngle (a b s : ℝ) :=
  a + (b-a)*edgeParameter 0 s + (a+1-b)*edgeParameter 2 s
@[fun_prop] lemma continuous_compressAngle (a b) : Continuous (compressAngle a b) := by unfold compressAngle edgeParameter; fun_prop
@[simp] lemma compressAngle_zero (a b) : compressAngle a b 0 = a := by
 rw [compressAngle, edgeParameter_of_le (by norm_num), edgeParameter_of_le (by norm_num)]; ring
@[simp] lemma compressAngle_one (a b) : compressAngle a b 1 = a+1 := by
 rw[compressAngle, edgeParameter_of_ge (by norm_num), edgeParameter_of_ge (by norm_num)]; ring

def compressionFamily (a b : ℝ) (p : unitInterval) : SquareBoundary → SquareBoundary :=
 periodicCurve_squarePath.push (fun s => circleAt (interpolate p (compressAngle a b s) (a+s)))

lemma endpoints_eq (p : unitInterval) (a b) : circleAt (interpolate p (compressAngle a b 0) (a+0)) =
  circleAt (interpolate p (compressAngle a b 1) (a+1)) := by
 simp only [compressAngle_zero, compressAngle_one, add_zero, interpolate_diag]
 exact congrArg Prod.snd (periodic_coreAt a).symm

@[fun_prop] lemma continuous_compressionFamily (a b) : Continuous (uncurry (compressionFamily a b)) :=
  periodicCurve_squarePath.push_family (m := fun p s => circleAt (interpolate p (compressAngle a b s) (a+s))) (fun p => endpoints_eq p a b)
    (Continuous.continuousOn (by unfold uncurry interpolate; fun_prop))
lemma compression_zero_apply (a b) (i : s ∈ J) : compressionFamily a b 0
    (squarePath s) = circleAt (compressAngle a b s) := by
 rw[compressionFamily, periodicCurve_squarePath.push_apply _ (endpoints_eq 0 a b) i, interpolate_none]

lemma monotone_compressAngle (u : a<b) (v : b<a+1) : Monotone (compressAngle a b) := by
 intro s t k
 unfold compressAngle
 exact add_le_add
    (add_le_add_right (mul_le_mul_of_nonneg_left (monotone_edgeParameter _ k) (sub_nonneg.mpr u.le)) _)
    (mul_le_mul_of_nonneg_left (monotone_edgeParameter _ k) (sub_nonneg.mpr v.le))

lemma exists_homeomorph_of_pos (u : a<b) (v : b<a+1) (p : unitInterval) (i : 0<p.val) :
    ∃ b': CircleHomeomorphism, (b': SquareBoundary → SquareBoundary) = compressionFamily a b p := by
 have h : IncreasingLift fun r => interpolate p (compressAngle a b r) (a+r) :=
     ⟨by unfold interpolate; exact Continuous.continuousOn (by fun_prop),
      fun _ _ _ _ k => interpolate_soft i (monotone_compressAngle u v k.le) (add_lt_add_right k a),
      by simp⟩
 exact ⟨ periodicCurve_squarePath.homeomorphOfParametrizations h.periodicCurve_squareBoundary, rfl⟩

lemma compressAngle_half (r) : compressAngle 0 (1/2) r = (edgeParameter 0 r+edgeParameter 2 r)/2 := by
 rw [compressAngle]; ring
lemma horizontalCoord_of_angle (y : SquareBoundary) (l : s ∈ J)
    (e : compressionFamily 0 (1/2) 0 y = circleAt s) : horizontalCoord y = 4*min s (1-s)-1 := by
 obtain ⟨r, i, rfl⟩ := periodicCurve_squarePath.surj y
 rw [compression_zero_apply _ _ i] at e
 have l0 := clamp_mem (4*r-0)
 have l1 := clamp_mem (4*r-2)
 rw[mem_Icc,←edgeParameter] at l0 l1
 have x := (increasingLift_add 0).periodicCurve_squareBoundary.eq_iff (s := compressAngle 0 (1/2) r) (t := s)
     (by rw [compressAngle_half]; constructor<;>linarith) l
 rw[zero_add, zero_add, compressAngle_half] at x; rw[compressAngle_half] at e
 replace e := x.mp e
 change (circlePoint _).1 = _
 rw[squarePath_apply i, squareCoordinates, edgeDifference]

 have d : edgeParameter 0 r = 1 ∨ edgeParameter 2 r = 0 :=
     (le_total 1 (4*r)).imp (fun h => edgeParameter_of_ge (by linarith))
         (fun h => edgeParameter_of_le (by linarith))
 rw[zero_add]
 unfold SameAngle at e
 simp only[]
 rcases le_total s (1-s) with h|h
 · rw[min_eq_left h]; grind
 rw[min_eq_right h]; grind

variable {q y : SquareBoundary}
lemma circleAt_add_one (r : ℝ) : circleAt (r+1) = circleAt r := congrArg Prod.snd (periodic_coreAt r)
lemma upperParameter_of_lowerEdge {r : ℝ} (i : r ∈ J) (d : LowerEdgeAngle y (squarePath r)) :
    edgeParameter 2 r = 1 ∨ edgeParameter 2 r = 0 := by
 rcases le_or_gt (2+1) (4*r) with h|h
 · exact Or.inl (edgeParameter_of_ge h)
 rcases le_or_gt (4*r) 2 with k|k
 · exact Or.inr (edgeParameter_of_le k)
 obtain ⟨p, v⟩ := d
 unfold verticalCoord horizontalCoord at *
 rw [squarePath_apply i, squareCoordinates_top k.le (by linarith)] at p v
 exfalso
 have := v (by rw [← p]; dsimp; grind)
 simp at this; norm_num at this

lemma lowerParameter_of_upperEdge {r : ℝ} (i : r ∈ J) (d : UpperEdgeAngle y (squarePath r)) :
    edgeParameter 0 r = 1 ∨ edgeParameter 0 r = 0 := by
 rcases le_or_gt (0+1) (4*r) with h|h
 · exact Or.inl (edgeParameter_of_ge h)
 rcases le_or_gt (4*r) 0 with k|k
 · exact Or.inr (edgeParameter_of_le k)
 obtain ⟨p, v⟩ := d
 unfold verticalCoord horizontalCoord at *
 rw[squarePath_apply i, squareCoordinates_bottom k.le (by linarith)] at p v
 exfalso
 have := v (by rw [← neg_neg (circlePoint y).1,← p]; dsimp; grind)
 simp at this; norm_num at this

lemma compressed_lowerEdge (a b) (l : s ∈ J) (e : compressionFamily 0 (1/2) 0 y = circleAt s)
    (d : LowerEdgeAngle y q) :
 compressionFamily a b 0 q = circleAt (oscillatingProfile a b s) := by
 obtain ⟨r, i, rfl⟩ := periodicCurve_squarePath.surj q
 rw [compression_zero_apply _ _ i, compressAngle, oscillatingProfile]
 have j : 2*min s (1-s) = edgeParameter 0 r-edgeParameter 2 r := by
   have m := d.1
   rw [horizontalCoord_of_angle _ l e, horizontalCoord, squarePath_apply i, squareCoordinates, edgeDifference, zero_add] at m
   dsimp only at m; linarith
 rw [(show ∀ x : ℝ, 2*x*min s (1-s) = x*(2*min s (1-s)) from fun _ => by ring), j]
 rcases upperParameter_of_lowerEdge i d with h | h
 · rw [h]; rw [← circleAt_add_one (a+_)]; congr 1; ring
 rw [h]; congr 1; ring

lemma compressed_upperEdge (a b) (l : s ∈ J) (e : compressionFamily 0 (1/2) 0 y = circleAt s)
    (d : UpperEdgeAngle y q) :
  compressionFamily a b 0 q = circleAt (oscillatingProfile b (a+1) s) := by
 obtain ⟨r, i, rfl⟩ := periodicCurve_squarePath.surj q
 rw[compression_zero_apply _ _ i, compressAngle, oscillatingProfile]
 have j : 2*min s (1-s) = 1-(edgeParameter 0 r-edgeParameter 2 r) := by
   have m := d.1
   rw [horizontalCoord_of_angle _ l e, horizontalCoord, squarePath_apply i, squareCoordinates, edgeDifference, zero_add] at m
   dsimp only at m; linarith
 rw [(show ∀ x : ℝ, 2*x*min s (1-s) = x*(2*min s (1-s)) from fun _ => by ring), j]
 rcases lowerParameter_of_upperEdge i d with h | h
 · rw[h]; congr 1; ring
 rw[h,← circleAt_add_one (a+_+_)]; congr 1; ring

lemma isClosed_lowerEdgeAngle : IsClosed
    {z : SquareBoundary×SquareBoundary|LowerEdgeAngle z.1 z.2} := by
 unfold LowerEdgeAngle
 rw [show {z : SquareBoundary×SquareBoundary | horizontalCoord z.2 = horizontalCoord z.1 ∧ _}
     = {z|horizontalCoord z.2 = horizontalCoord z.1} ∩
         ({z| |horizontalCoord z.1|= 1} ∪ {z|verticalCoord z.2 = -1}) from by ext; simp; tauto]
 exact (isClosed_eq (by fun_prop) (by fun_prop)).inter
   ((isClosed_eq (by fun_prop) continuous_const).union
     (isClosed_eq (by fun_prop) continuous_const))

lemma isClosed_upperEdgeAngle : IsClosed
    {z : SquareBoundary×SquareBoundary|UpperEdgeAngle z.1 z.2} := by
 unfold UpperEdgeAngle
 rw [show {z : SquareBoundary×SquareBoundary | horizontalCoord z.2 = -horizontalCoord z.1 ∧ _}
     = {z|horizontalCoord z.2 = -horizontalCoord z.1} ∩
         ({z| |horizontalCoord z.1|= 1} ∪ {z|verticalCoord z.2 = 1}) from by ext; simp; tauto]
 exact (isClosed_eq (by fun_prop) (by fun_prop)).inter
   ((isClosed_eq (by fun_prop) continuous_const).union
     (isClosed_eq (by fun_prop) continuous_const))

theorem uniform_approximation {R:SquareBoundary×SquareBoundary→Prop}{x b':ℝ} -- ramp x b'
   (cl : IsClosed {z|R z})
   (g : ∀ y t (s : unitInterval), compressionFamily 0 (1/2) 0 y = circleAt s.val → R (y, t) →
     compressionFamily a b 0 t = circleAt (oscillatingProfile x b' s.val))
   {ε : ℝ} (e : 0<ε) :
   ∀ᶠ p:unitInterval in 𝓝 0, ∀ z:(SquareBoundary×SquareBoundary)×unitInterval, R z.1 →
      compressionFamily 0 (1/2) p z.1.1 = circleAt z.2.val →
         dist (compressionFamily a b p z.1.2) (circleAt (oscillatingProfile x b' z.2.val))< ε := by

 let A : Set (unitInterval×((SquareBoundary×SquareBoundary)×unitInterval)) := {z|R z.2.1 ∧ compressionFamily 0 (1/2) z.1 z.2.1.1 = circleAt z.2.2.val}

 have c : IsClosed A := by
   dsimp only [A]
   apply IsClosed.and
   · exact cl.preimage continuous_snd.fst
   exact isClosed_eq (by fun_prop)
     (by fun_prop)

 let B : Set (unitInterval×((SquareBoundary×SquareBoundary)×unitInterval)) := {z|dist (compressionFamily a b z.1 z.2.1.2) (circleAt (oscillatingProfile x b' z.2.2.val)) < ε}
 have d : IsOpen B := isOpen_lt (by unfold oscillatingProfile; fun_prop) continuous_const
 have w:∀ᶠ p in 𝓝 (0:unitInterval), ∀k∈univ, (p,k)∈ Aᶜ∪B:=by
   apply isCompact_univ.eventually_uniform_on_compact
   intro k _
   apply (c.isOpen_compl.union d).mem_nhds
   by_cases j : (0, k) ∈ A
   · exact Or.inr (by simpa only [B, mem_ofPred, g _ _ _ j.2 j.1, dist_self] using e)
   exact Or.inl j
 exact w.mono (fun p i z r y => (i z trivial).resolve_left (by intro h; exact h ⟨r, y⟩))

def AngleControl (a b ε : ℝ) (Q : SquareBoundary → SquareBoundary → Prop)
    (clock child : CircleHomeomorphism) : Prop :=
    ∀ (t y : SquareBoundary) (r : ℝ), Q y t → r ∈ J → child y = circleAt r →
       dist (clock t) (circleAt (oscillatingProfile a b r)) < ε
lemma exists_angleControl (u : a<b) (w : b<a+1) {ε : ℝ} (e : 0<ε) :
   ∃ clock child, AngleControl a b ε LowerEdgeAngle clock child ∧ AngleControl b (a+1) ε UpperEdgeAngle clock child := by
 have v := (uniform_approximation (R := fun z => LowerEdgeAngle z.1 z.2) isClosed_lowerEdgeAngle (fun _ _ r h j => compressed_lowerEdge a b r.prop h j) e).and
   (uniform_approximation (R := fun z => UpperEdgeAngle z.1 z.2) isClosed_upperEdgeAngle (fun _ _ r h j => compressed_upperEdge a b r.prop h j) e)
 have : NeBot (𝓝[>] (0 : unitInterval)) := nhdsGT_neBot_of_exists_gt ⟨1, show (0 : ℝ)<1 from zero_lt_one⟩
 obtain ⟨p, i, j, k⟩ := ((frequently_gt_nhds (0 : unitInterval)).and_eventually v).exists
 obtain ⟨c, l⟩ := exists_homeomorph_of_pos u w p i
 obtain ⟨d, m⟩ := exists_homeomorph_of_pos (a := 0) (b := 1/2) (by norm_num) (by norm_num) p i
 refine ⟨c, d,?_,?_⟩

 · intro t y r u w h
   rw[l]; rw[m] at h; exact j ((y, t), ⟨r, w⟩) u h
 intro t y r u w h
 rw [l]; rw[m] at h; exact k ((y, t), ⟨r, w⟩) u h

def mkPoint (x v : ℝ) (p :‖(x, v)‖= 1) : SquareBoundary :=
    boundaryEquivSphere.symm ⟨(x, v), mem_sphere_zero_iff_norm.mpr p⟩

def negateHorizontal (w : SquareBoundary) : SquareBoundary :=
    mkPoint (-horizontalCoord w) (verticalCoord w) (by
 rw [Prod.norm_def, norm_neg]
 exact norm_ring w)
def negateVertical (w : SquareBoundary) : SquareBoundary :=
    mkPoint (horizontalCoord w) (-verticalCoord w) (by
 rw [Prod.norm_def, norm_neg]; exact norm_ring w)

def horizontalReflection : CircleHomeomorphism :=
 let k : Continuous negateHorizontal := by
    unfold negateHorizontal mkPoint; fun_prop
 let u : LeftInverse negateHorizontal negateHorizontal := fun z => injective_circlePoint (show (- -horizontalCoord z, verticalCoord z) = _ from Prod.ext (neg_neg _) rfl)
 ⟨⟨negateHorizontal, negateHorizontal, u, u⟩, k, k⟩
def verticalReflection : CircleHomeomorphism :=
 let k : Continuous negateVertical := by unfold negateVertical mkPoint; fun_prop
 let u : LeftInverse negateVertical negateVertical := fun z => injective_circlePoint (show (horizontalCoord z,- -verticalCoord z) = _ from Prod.ext rfl (neg_neg _))
 ⟨⟨negateVertical, negateVertical, u, u⟩, k, k⟩

def east := mkPoint 1 0 (by simp)
def south := mkPoint 0 (-1) (by simp)

lemma isReflection_horizontal : Reflection horizontalReflection :=
    ⟨⟨south, injective_circlePoint (Prod.ext (neg_zero) rfl)⟩,
    ⟨east, fun j => (by norm_num : (1 : ℝ) ≠ -1) (congrArg horizontalCoord j.symm)⟩,
    horizontalReflection.symm_apply_apply⟩
lemma isReflection_vertical : Reflection verticalReflection :=
    ⟨⟨east, injective_circlePoint (Prod.ext rfl (neg_zero))⟩,
    ⟨south, fun j => (by norm_num : (1 : ℝ) ≠ -1) ((neg_neg (1 : ℝ)).symm.trans (congrArg verticalCoord j))⟩,
    verticalReflection.symm_apply_apply⟩

lemma lowerEdge_horizontalReflection (d : LowerEdgeAngle y q) : LowerEdgeAngle
    (horizontalReflection y) (horizontalReflection q) := by
 refine ⟨congrArg Neg.neg d.1,?_⟩
 change |-horizontalCoord y| ≠ 1 → _
 rw[abs_neg]
 exact d.2
lemma upperEdge_horizontalReflection (d : UpperEdgeAngle y q) : UpperEdgeAngle
    (horizontalReflection y) (horizontalReflection q) := by
 refine ⟨congrArg Neg.neg d.1,?_⟩
 change |-horizontalCoord y| ≠ 1 → _
 rw[abs_neg]; exact d.2
lemma lowerEdge_verticalReflection (d : LowerEdgeAngle y q) : LowerEdgeAngle
    (verticalReflection y) q := d
lemma upperEdge_verticalReflection (d : UpperEdgeAngle y q) : UpperEdgeAngle
    (verticalReflection y) q := d

theorem exists_angleControl_joined (u : a<b) (w : b<a+1) {ε : ℝ} (e : 0<ε) (M : CircleHomeomorphism) :
  ∃ clock, Joined clock M ∧ ∀ p : CircleHomeomorphism, ∃ child, Joined child p ∧
      AngleControl a b ε LowerEdgeAngle clock child ∧ AngleControl b (a+1) ε UpperEdgeAngle clock child := by
 obtain ⟨c, y, r, l⟩ := exists_angleControl u w e
 have z : ∃ clock child, Joined clock M ∧
      AngleControl a b ε LowerEdgeAngle clock child ∧ AngleControl b (a+1) ε UpperEdgeAngle clock child :=
   (either_joined isReflection_horizontal c M).elim (fun h => ⟨_, _, h, r, l⟩)
      (fun h => ⟨_, horizontalReflection.trans y, h,
         fun _ _ _ g => r _ _ _ (lowerEdge_horizontalReflection g),
         fun _ _ _ g => l _ _ _ (upperEdge_horizontalReflection g)⟩)
 obtain ⟨a, b, t, s, u⟩ := z
 exact ⟨_, t, fun p => (either_joined isReflection_vertical b p).elim (fun d => ⟨_, d, s, u⟩)
     (fun h => ⟨_, h, fun _ _ _ j => s _ _ _ (lowerEdge_verticalReflection j), fun _ _ _ j => u _ _ _ (upperEdge_verticalReflection j)⟩)⟩

end AngleCompression

end GeometricTopology

end

end

end OAI
