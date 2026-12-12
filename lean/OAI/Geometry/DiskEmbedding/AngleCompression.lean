import OAI.Geometry.DiskEmbedding.CircleHomeomorphisms

/-!
Approximate a folded angular parametrization by circle homeomorphisms in a prescribed path
component.
-/

namespace OAI.Geometry.DiskEmbedding

open Set Function Filter _root_.Topology TopologicalSpace Metric Module

noncomputable section

open Replication TowerReduction SquareParam
open CircleHomeo
local notation "J" => Icc (0:ℝ) 1

def horiz (y : Topology.Cell.SquareCircle) : ℝ := (circleVec y).1

def vert (y : Topology.Cell.SquareCircle) : ℝ := (circleVec y).2

@[fun_prop] lemma continuous_horiz : Continuous horiz := continuous_circleVec.fst

@[fun_prop] lemma continuous_vert : Continuous vert := continuous_circleVec.snd

def ProjectsToBottom (y t:Topology.Cell.SquareCircle):Prop:= horiz t=horiz y ∧ (|horiz y|≠1 → vert t= -1)

def ProjectsToTop (y t:Topology.Cell.SquareCircle):Prop:= horiz t= -horiz y ∧ (|horiz y|≠1 → vert t=1)

namespace AngleCompression
variable {s a b : ℝ}

def angleLift (a b s : ℝ) :=
  a + (b-a)*sideFraction 0 s + (a+1-b)*sideFraction 2 s

@[fun_prop] lemma continuous_angleLift (a b) : Continuous (angleLift a b) := by
  unfold angleLift sideFraction;fun_prop

@[simp] lemma angleLift_zero (a b) : angleLift a b 0 = a := by
 rw [angleLift, sideFraction_zero (by norm_num), sideFraction_zero (by norm_num)];ring

@[simp] lemma angleLift_one (a b) : angleLift a b 1 = a+1 := by
 rw[angleLift, sideFraction_one (by norm_num), sideFraction_one (by norm_num)];ring

def deform(a b : ℝ) (p : unitInterval) : Topology.Cell.SquareCircle→Topology.Cell.SquareCircle :=
 circleParam.descend (fun s => squareParam (interpolate p (angleLift a b s) (a+s)))

lemma endpoints_eq (p : unitInterval) (a b) : squareParam (interpolate p (angleLift a b 0) (a+0)) =
  squareParam (interpolate p (angleLift a b 1) (a+1)) := by
 simp only [angleLift_zero, angleLift_one, add_zero, interpolate_self]
 exact congrArg Prod.snd (periodic_coreParam a).symm

@[fun_prop] lemma continuous_deform (a b) : Continuous (uncurry (deform a b)) :=
  circleParam.continuous_descend_family (m := fun p s => squareParam
      (interpolate p (angleLift a b s) (a+s))) (fun p => endpoints_eq p a b)
    (Continuous.continuousOn (by unfold uncurry interpolate;fun_prop))

lemma deform_zero (a b) (i : s ∈ J) : deform a b 0 (param s) = squareParam (angleLift a b s) := by
 rw[deform, circleParam.descend_apply _ (endpoints_eq 0 a b) i, interpolate_zero]

lemma monotone_angleLift (u : a < b) (v : b < a+1) : Monotone (angleLift a b) := by
 intro s t k
 unfold angleLift
 exact add_le_add
    (add_le_add_right (mul_le_mul_of_nonneg_left (monotone_sideFraction _ k) (sub_nonneg.mpr u.le)) _)
    (mul_le_mul_of_nonneg_left (monotone_sideFraction _ k) (sub_nonneg.mpr v.le))

lemma exists_homeo (u : a < b) (v : b < a+1) (p : unitInterval) (i : 0 < p.val) :
    ∃b' : CircleHomeo, (b' : Topology.Cell.SquareCircle→Topology.Cell.SquareCircle) =
      deform a b p := by
 have h : IncreasingLift fun r => interpolate p (angleLift a b r) (a+r) :=
     ⟨by unfold interpolate; exact Continuous.continuousOn (by fun_prop),
      fun _ _ _ _ k => interpolate_lt i (monotone_angleLift u v k.le) (add_lt_add_right k a),
      by simp⟩
 exact ⟨ circleParam.homeo h.squareParam, rfl⟩

private lemma angleLift_half (r) : angleLift 0 (1/2) r = (sideFraction 0 r+sideFraction 2 r)/2 := by
 rw [angleLift];ring

private lemma folded_mid (y : Topology.Cell.SquareCircle) (l : s ∈ J)
    (e : deform 0 (1/2) 0 y = squareParam s) : horiz y = 4*min s (1-s)-1 := by
 obtain ⟨r, i, rfl⟩ := circleParam.surj y
 rw [deform_zero _ _ i] at e
 have l0 := clamp_mem (4*r-0)
 have l1 := clamp_mem (4*r-2)
 rw[mem_Icc, ←sideFraction] at l0 l1
 have x := (increasingLift_translate 0).squareParam.eq_iff (s := angleLift 0 (1/2) r) (t := s)
     (by rw [angleLift_half]; constructor<;>linarith) l
 rw[zero_add, zero_add, angleLift_half] at x;rw[angleLift_half] at e
 replace e := x.mp e
 change (circleVec _).1 = _
 rw[vec_param i, coords, progress]

 have d : sideFraction 0 r = 1 ∨ sideFraction 2 r = 0 :=
     (le_total 1 (4*r)).imp (fun h => sideFraction_one (by linarith))
         (fun h => sideFraction_zero (by linarith))
 rw[zero_add]
 unfold SameCircleTime at e
 simp only[]
 rcases le_total s (1-s) with h|h
 · rw[min_eq_left h]; grind
 rw[min_eq_right h]; grind

variable {q y : Topology.Cell.SquareCircle}

private lemma period (r : ℝ) : squareParam (r+1) = squareParam r :=
  congrArg Prod.snd (periodic_coreParam r)

private lemma top_fraction_cases {r : ℝ} (i : r ∈ J) (d : ProjectsToBottom y (param r)) :
    sideFraction 2 r = 1 ∨ sideFraction 2 r = 0 := by
 rcases le_or_gt (2+1) (4*r) with h|h
 · exact Or.inl (sideFraction_one h)
 rcases le_or_gt (4*r) 2 with k|k
 · exact Or.inr (sideFraction_zero k)
 obtain ⟨p, v⟩ := d
 unfold vert horiz at *
 rw [vec_param i, coords_top k.le (by linarith)] at p v
 exfalso
 have := v (by rw [← p];dsimp;grind)
 simp at this; norm_num at this

private lemma bottom_fraction_cases {r : ℝ} (i : r ∈ J) (d : ProjectsToTop y (param r)) :
    sideFraction 0 r = 1 ∨ sideFraction 0 r = 0 := by
 rcases le_or_gt (0+1) (4*r) with h|h
 · exact Or.inl (sideFraction_one h)
 rcases le_or_gt (4*r) 0 with k|k
 · exact Or.inr (sideFraction_zero k)
 obtain ⟨p, v⟩ := d
 unfold vert horiz at *
 rw[vec_param i, coords_bottom k.le (by linarith)] at p v
 exfalso
 have := v (by rw [← neg_neg (circleVec y).1, ← p];dsimp;grind)
 simp at this;norm_num at this

lemma bottom_arc (a b) (l : s ∈ J) (e : deform 0 (1/2) 0 y = squareParam s)
    (d : ProjectsToBottom y q) :
 deform a b 0 q = squareParam (foldAngle a b s) := by
 obtain ⟨r, i, rfl⟩ := circleParam.surj q
 rw [deform_zero _ _ i, angleLift, foldAngle]
 have j : 2*min s (1-s) = sideFraction 0 r-sideFraction 2 r := by
   have m := d.1
   rw [folded_mid _ l e, horiz, vec_param i, coords, progress, zero_add] at m
   dsimp only at m;linarith
 rw [(show ∀x : ℝ, 2*x*min s (1-s) = x*(2*min s (1-s)) from fun _ => by ring), j]
 rcases top_fraction_cases i d with h | h
 · rw [h]; rw [← period (a+_)];congr 1;ring
 rw [h];congr 1;ring

lemma top_arc (a b) (l : s ∈ J) (e : deform 0 (1/2) 0 y = squareParam s) (d : ProjectsToTop y q) :
  deform a b 0 q = squareParam (foldAngle b (a+1) s) := by
 obtain ⟨r, i, rfl⟩ := circleParam.surj q
 rw[deform_zero _ _ i, angleLift, foldAngle]
 have j : 2*min s (1-s) = 1-(sideFraction 0 r-sideFraction 2 r) := by
   have m := d.1
   rw [folded_mid _ l e, horiz, vec_param i, coords, progress, zero_add] at m
   dsimp only at m;linarith
 rw [(show ∀x : ℝ, 2*x*min s (1-s) = x*(2*min s (1-s)) from fun _ => by ring), j]
 rcases bottom_fraction_cases i d with h | h
 · rw[h];congr 1;ring
 rw[h, ← period (a+_+_)];congr 1;ring

private lemma closed_bottom_relation : IsClosed {z:Topology.Cell.SquareCircle×Topology.Cell.SquareCircle|ProjectsToBottom z.1 z.2}:=by
 unfold ProjectsToBottom
 rw [show {z:Topology.Cell.SquareCircle×Topology.Cell.SquareCircle | horiz z.2=horiz z.1 ∧ _}
     ={z|horiz z.2=horiz z.1}∩
         ({z| |horiz z.1|=1}∪{z|vert z.2= -1}) from by ext;simp;tauto]
 exact (isClosed_eq (by fun_prop) (by fun_prop)).inter
   ((isClosed_eq (by fun_prop) continuous_const).union
     (isClosed_eq (by fun_prop) continuous_const))

private lemma closed_top_relation : IsClosed {z:Topology.Cell.SquareCircle×Topology.Cell.SquareCircle|ProjectsToTop z.1 z.2}:=by
 unfold ProjectsToTop
 rw [show {z:Topology.Cell.SquareCircle×Topology.Cell.SquareCircle | horiz z.2= -horiz z.1 ∧ _}
     ={z|horiz z.2= -horiz z.1}∩
         ({z| |horiz z.1|=1}∪{z|vert z.2=1}) from by ext;simp;tauto]
 exact (isClosed_eq (by fun_prop) (by fun_prop)).inter
   ((isClosed_eq (by fun_prop) continuous_const).union
     (isClosed_eq (by fun_prop) continuous_const))

private theorem uniform_approx {R : Topology.Cell.SquareCircle×Topology.Cell.SquareCircle→Prop}
    {x b' : ℝ}
   (cl:IsClosed {z|R z})
   (g : ∀ y t (s : unitInterval), deform 0 (1/2) 0 y = squareParam s.val → R (y, t) →
     deform a b 0 t = squareParam (foldAngle x b' s.val))
   {ε : ℝ}(e : 0 < ε) :
   ∀ᶠ p : unitInterval in 𝓝 0, ∀ z :
     (Topology.Cell.SquareCircle×Topology.Cell.SquareCircle)×unitInterval, R z.1 →
      deform 0 (1/2) p z.1.1 = squareParam z.2.val →
         dist (deform a b p z.1.2) (squareParam (foldAngle x b' z.2.val)) < ε := by

 let A: Set (unitInterval×((Topology.Cell.SquareCircle×Topology.Cell.SquareCircle)×unitInterval)):={z|R z.2.1 ∧ deform 0 (1/2) z.1 z.2.1.1=squareParam z.2.2.val}

 have c : IsClosed A := by
   dsimp only [A]
   apply IsClosed.and
   · exact cl.preimage continuous_snd.fst
   exact isClosed_eq (by fun_prop)
     (by fun_prop)

 let B:Set (unitInterval×((Topology.Cell.SquareCircle×Topology.Cell.SquareCircle)×unitInterval)):={z|dist (deform a b z.1 z.2.1.2) (squareParam (foldAngle x b' z.2.2.val)) < ε}
 have d : IsOpen B := isOpen_lt (by unfold foldAngle;fun_prop) continuous_const
 have w : ∀ᶠ p in 𝓝 (0 : unitInterval), ∀k ∈ univ, (p, k) ∈ Aᶜ∪B := by
   apply (OAI.Topology.Compactness.eventually_forall_of_prod_nhds isCompact_univ)
   intro k _
   apply (c.isOpen_compl.union d).mem_nhds
   by_cases j : (0, k) ∈ A
   · exact Or.inr (by simpa only [B, mem_ofPred, g _ _ _ j.2 j.1, dist_self] using e)
   exact Or.inl j
 exact w.mono (fun p i z r y => (i z trivial).resolve_left (by intro h; exact h ⟨r, y⟩))

def ApproximatesArc (a b ε : ℝ) (Q : Topology.Cell.SquareCircle→Topology.Cell.SquareCircle→Prop)
    (clock child : CircleHomeo) :
    Prop :=
    ∀(t y : Topology.Cell.SquareCircle)(r : ℝ), Q y t → r ∈ J → child y = squareParam r →
       dist (clock t) (squareParam (foldAngle a b r)) < ε

private lemma exists_arc_approx (u : a < b) (w : b < a+1) {ε : ℝ} (e : 0 < ε) :
   ∃ clock child, ApproximatesArc a b ε ProjectsToBottom clock child ∧ ApproximatesArc b
     (a+1) ε ProjectsToTop clock child := by
 have v :=
   (uniform_approx (R := fun z => ProjectsToBottom z.1 z.2) closed_bottom_relation
       (fun _ _ r h j => bottom_arc a b r.prop h j) e).and
   (uniform_approx (R := fun z => ProjectsToTop z.1 z.2) closed_top_relation (fun _ _ r h j => top_arc a b r.prop h j) e)
 have : NeBot (𝓝[>] (0 : unitInterval)) :=
   nhdsGT_neBot_of_exists_gt ⟨1, show (0 : ℝ) < 1 from zero_lt_one⟩
 obtain ⟨p, i, j, k⟩ := ((frequently_gt_nhds (0 : unitInterval)).and_eventually v).exists
 obtain ⟨c, l⟩ := exists_homeo u w p i
 obtain ⟨d, m⟩ := exists_homeo (a := 0) (b := 1/2) (by norm_num) (by norm_num) p i
 refine ⟨c, d, ?_, ?_⟩

 · intro t y r u w h
   rw[l]; rw[m] at h; exact j ((y, t), ⟨r, w⟩) u h
 intro t y r u w h
 rw [l]; rw[m] at h; exact k ((y, t), ⟨r, w⟩) u h

private def point (x v : ℝ) (p : ‖(x, v)‖ = 1) : Topology.Cell.SquareCircle :=
  squareSphereHomeo.symm ⟨(x, v), mem_sphere_zero_iff_norm.mpr p⟩

private def negHoriz(w : Topology.Cell.SquareCircle) : Topology.Cell.SquareCircle := point (-horiz w) (vert w) (by
 rw [Prod.norm_def, norm_neg]
 exact norm_circleVec w)

private def negVert(w : Topology.Cell.SquareCircle) : Topology.Cell.SquareCircle := point (horiz w) (-vert w) (by
 rw [Prod.norm_def, norm_neg];exact norm_circleVec w)

private def reflectHoriz : CircleHomeo :=
 let k : Continuous negHoriz := by
    unfold negHoriz point; fun_prop
 let u : LeftInverse negHoriz negHoriz :=
   fun z => circleVec_injective (show (- -horiz z, vert z) = _ from Prod.ext (neg_neg _) rfl)
 ⟨⟨negHoriz, negHoriz, u, u⟩, k, k⟩

private def reflectVert : CircleHomeo :=
 let k:Continuous negVert:=by unfold negVert point; fun_prop
 let u : LeftInverse negVert negVert :=
   fun z => circleVec_injective (show (horiz z, - -vert z) = _ from Prod.ext rfl (neg_neg _))
 ⟨⟨negVert, negVert, u, u⟩, k, k⟩

private def east := point 1 0 (by simp)

private def south := point 0 (-1) (by simp)

private lemma reflection_flipH : Reflection reflectHoriz :=
  ⟨⟨south, circleVec_injective (Prod.ext (neg_zero) rfl)⟩,
    ⟨east, fun j => (by norm_num : (1 : ℝ) ≠ -1) (congrArg horiz j.symm)⟩,
    reflectHoriz.symm_apply_apply⟩

private lemma reflection_flipV : Reflection reflectVert :=
  ⟨⟨east, circleVec_injective (Prod.ext rfl (neg_zero))⟩,
    ⟨south, fun j => (by norm_num : (1 : ℝ) ≠ -1) ((neg_neg (1 : ℝ)).symm.trans (congrArg vert j))⟩,
    reflectVert.symm_apply_apply⟩

private lemma bottom_flipH (d : ProjectsToBottom y q) :
    ProjectsToBottom (reflectHoriz y) (reflectHoriz q) := by
 refine ⟨congrArg Neg.neg d.1, ?_⟩
 change |-horiz y|≠1 → _
 rw[abs_neg]
 exact d.2

private lemma top_flipH (d : ProjectsToTop y q) :
    ProjectsToTop (reflectHoriz y) (reflectHoriz q) := by
 refine ⟨congrArg Neg.neg d.1, ?_⟩
 change |-horiz y|≠1 → _
 rw[abs_neg];exact d.2

private lemma bottom_flipV(d : ProjectsToBottom y q) : ProjectsToBottom (reflectVert y) q := d

private lemma top_flipV(d : ProjectsToTop y q) : ProjectsToTop (reflectVert y) q := d

theorem approx_in_path_component (u : a < b) (w : b < a+1) {ε : ℝ} (e : 0 < ε) (M : CircleHomeo) :
  ∃ clock, Joined clock M ∧ ∀p : CircleHomeo, ∃ child, Joined child p ∧
      ApproximatesArc a b ε ProjectsToBottom clock child ∧ ApproximatesArc b
        (a+1) ε ProjectsToTop clock child := by
 obtain ⟨c, y, r, l⟩ := exists_arc_approx u w e
 have z : ∃ clock child, Joined clock M ∧
      ApproximatesArc a b ε ProjectsToBottom clock child ∧ ApproximatesArc b (a+1) ε ProjectsToTop clock child :=
   (either_joined reflection_flipH c M).elim (fun h => ⟨_, _, h, r, l⟩)
      (fun h => ⟨_, reflectHoriz.trans y, h,
         fun _ _ _ g => r _ _ _ (bottom_flipH g),
         fun _ _ _ g => l _ _ _ (top_flipH g)⟩)
 obtain ⟨a, b, t, s, u⟩ := z
 exact ⟨_, t, fun p => (either_joined reflection_flipV b p).elim (fun d => ⟨_, d, s, u⟩)
     (fun h => ⟨_, h, fun _ _ _ j => s _ _ _ (bottom_flipV j), fun _ _ _ j => u _ _ _ (top_flipV j)⟩)⟩

end AngleCompression

end

end OAI.Geometry.DiskEmbedding
