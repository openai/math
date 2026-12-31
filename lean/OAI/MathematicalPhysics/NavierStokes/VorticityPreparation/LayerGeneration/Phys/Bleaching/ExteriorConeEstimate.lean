module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LayerGeneration.Phys.PurifyLaw
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LayerGeneration.Lights
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LayerGeneration.Phys.Sonar
import OAI.Analysis.NormEstimates.Triangle
import Mathlib.Analysis.Normed.Module.DoubleDual


open OAI.Analysis.Fourier.RectangularTorus OAI.Analysis.IncompressibleFlow.VolumePreserving
open OAI.Analysis.NormEstimates OAI.Analysis.PotentialTheory.BiotSavart
open OAI.Analysis.VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace VorticityPreparation.LayerGeneration.Phys.Bleaching.Slot

open Filter Set
open scoped Topology ContDiff FastVector

open Purify Purify.Executive Metric LP LocalizedVorticity.Lens

variable {K : Type} [RCLike K] {d : Rigging} {r : Slot d}

attribute [local trop_rule] bleach.eq_1

/-- Replay frame (reference deformation gradient, evaluated at Eulerian position). -/
abbrev reed (r : Slot d) := replay r.F
abbrev fwd (r : Slot d) := r.reed.B
abbrev bwd (r : Slot d) := r.reed.C

def OnStage (r : Slot d) (t : ℝ) := r.place t '' r.S.dom

/-- Timewise choice of viewing depth. -/
structure Focus (r : Slot d) (t : ℝ) (q : Depth) : Prop extends r.Good where
  time : t ∈ r.c.I
  eye : r.S.View d.p d.h r.F t q
  cap : Cap d.p d.h q

/-- Prices l,n for forward and inverse at an Eulerian point x. -/
structure Stamp (r : Slot d) (t : ℝ) (q : Depth) (x : R3) (l n : ℝ) : Prop
    extends r.Focus t q where
  le : l ≤ q.m
  ne_le : n ≤ q.m
  prod : l * n = q.m / q.d
  warp : r.F.Warp t (r.F.symm t x) (geo d.p) l n
  full : x ∈ r.OnStage t → l = q.m
  cone : ∀ X ∈ r.S.dom, r.F.Cone t (r.F.symm t x) (r.S.label X) (geo d.p) l

variable {t l n : ℝ} {x y : R3} {q : Depth}

lemma fwd_mul_bwd (r : Slot d) (t x) : r.fwd t x * r.bwd t x = 1 := r.F.D_mul_B ..
lemma bwd_mul_fwd (r : Slot d) (t x) : r.bwd t x * r.fwd t x = 1 := r.F.B_mul_D ..

lemma pull_place (r : Slot d) (t X) : r.F.symm t (r.place t X) = r.S.label X :=
  r.F.symm_apply_apply ..

lemma Good.regular (h : r.Good) : r.S.Regular d.h :=
  h.stage.toRegular

lemma Good.D_place (h : r.Good) (t) {X} (hX : X ∈ r.S.dom) :
    r.D t X = r.fwd t (r.place t X) * fderiv ℝ r.S.label X := by
  change _ = r.F.D t _ * _
  rw [h.D_eq t hX, pull_place]

lemma Good.focus (h : r.Good) (ht : t ∈ r.c.I) : ∃ q, r.Focus t q := by
  obtain ⟨q, he, hc⟩ := h.view ht
  exact ⟨q, h, ht, he, hc⟩

namespace Focus
variable (h : r.Focus t q)
include h

lemma ord : 0 < q.d ∧ q.d ≤ q.e ∧ q.e ≤ 1 ∧ 1 ≤ q.m ∧ q.d * q.e * q.m = 1 := by
  obtain ⟨_, _, _, _, _⟩ := h.eye.ordered; exact ⟨‹_›, ‹_›, ‹_›, ‹_›, ‹_›⟩

lemma swept : q.m / (d.p.V * q.d) ≤ d.p.E ^ (-1.1 : ℝ) := by
  payfund [h.cap.swept, h.hpos, h.ord]

lemma crude : q.m ≤ d.p.V ^ (0.7 : ℝ) := by
  payfund [h.cap.span, h.ok.pitch, h.ord]

lemma stamp (x) : ∃ l n, r.Stamp t q x l n := by
  obtain ⟨l, n, hl, hn, he, w, s, c⟩ := h.eye.global (r.F.symm t x)
  refine ⟨l, n, h, hl, hn, he, w, ?_, c⟩
  rintro ⟨X, hX, rfl⟩
  exact s (by rw [pull_place]; exact mem_image_of_mem _ hX)

/-- Comparing alternate viewing depths. -/
lemma compare {q'} (he : r.S.View d.p d.h r.F t q') {X} (hX : X ∈ r.S.dom) :
    q'.d ≤ d.p.tierBudget 110000 * q.d := by
  -- Read the short axis by the inverse norm in the cell.
  have lift : Screen.lift d.h q =
      (r.D t X).inverse * r.S.R d.h q r.F t X := by
    rw [Screen.R, ← mul_assoc, mat_inverse_mul (h.regular.det_ne r.F t hX), one_mul]
  have lo := (Screen.lift d.h q).le_opNorm (unitVec 0)
  rw [Screen.lift_aim, show q.scale 0 = q.d from rfl, norm_smul, aim,
    LinearIsometryEquiv.norm_map, norm_unitVec, lift] at lo
  have up := norm_mul_le (r.D t X).inverse (r.S.R d.h q r.F t X)
  payfund [h.hpos, h.ord, he.ordered.pos, lo, up, he.norm_inv_D h.hpos hX, h.eye.norm_R hX]

end Focus

namespace Stamp
variable (h : r.Stamp t q x l n)
include h

lemma costs : 1 ≤ l ∧ l ≤ q.m ∧ 1 ≤ n ∧ n ≤ q.m ∧ l * n = q.m / q.d :=
  ⟨h.warp.one_le_l, h.le, h.warp.one_le_n, h.ne_le, h.prod⟩
lemma norm_fwd : ‖r.fwd t x‖ ≤ geo d.p * l := h.warp.norm_D
lemma norm_bwd : ‖r.bwd t x‖ ≤ geo d.p * n := h.warp.norm_B

end Stamp

namespace Focus
variable (h : r.Focus t q)
include h

lemma norms (x : R3) :
    ‖r.fwd t x‖ ≤ geo d.p * q.m ∧ ‖r.bwd t x‖ ≤ geo d.p * q.m := by
  obtain ⟨l, n, s⟩ := h.stamp x
  constructor
  · payfund [s.norm_fwd, s.costs]
  · payfund [s.norm_bwd, s.costs]

lemma onstage (hx : x ∈ r.OnStage t) :
    ‖r.bwd t x‖ ≤ geo d.p / q.d := by
  obtain ⟨l, n, s⟩ := h.stamp x
  payfund [s.norm_bwd, s.costs, h.ord, s.full hx]

lemma product (x) :
    ‖r.fwd t x‖ * ‖r.bwd t x‖ ≤ d.p.V / d.p.E := by
  obtain ⟨l, n, s⟩ := h.stamp x
  payfund [s.norm_fwd, s.norm_bwd, s.costs, h.ord, h.swept]

end Focus

lemma adjug_bwd (r : Slot d) (t x) : adjug (r.bwd t x) = r.fwd t x := by
  have hd : (r.bwd t x).det = 1 := r.F.det_B ..
  have he := congrArg (· * r.fwd t x) (adjug_mul_self (r.bwd t x))
  rwa [mul_assoc, bwd_mul_fwd, mul_one, hd, one_smul, one_mul] at he

lemma resolve_cross (r : Slot d) (t x) (v w : V 3 K) :
    ofRealMat K (transp (r.fwd t x)) (cross v w) =
      cross (ofRealMat K (r.bwd t x) v) (ofRealMat K (r.bwd t x) w) := by
  rw [← cof_cross, cof, ← ofRealMat_adjug, adjug_bwd, ofRealMat_transp]

/-- Wedge estimate by cofactors. -/
lemma cross_control (r : Slot d) (t x) (v w : V 3 K) :
    ‖cross v w‖ ≤ ‖r.bwd t x‖ *
      (‖ofRealMat K (r.bwd t x) v‖ * ‖ofRealMat K (r.bwd t x) w‖) := by
  have h := (ofRealMat K (transp (r.bwd t x))).le_opNorm
    (ofRealMat K (transp (r.fwd t x)) (cross v w))
  rw [← mul_apply_eq_comp, ← ofRealMat_mul, ← transp_mul, fwd_mul_bwd, transp_one,
      ofRealMat_one, norm_ofRealMat, norm_transp, resolve_cross] at h
  exact h.trans (mul_le_mul_of_nonneg_left (norm_cross_le ..) (norm_nonneg _))

/-- A long direction at a point on stage. -/
structure Axis (r : Slot d) (t : ℝ) (q : Depth) (y z : R3) : Prop where
  point : y ∈ r.OnStage t
  norm : ‖z‖ = 1
  short : ‖r.bwd t y z‖ ≤ d.p.tierBudget 110000 / q.m

lemma Focus.axis (h : r.Focus t q) (hy : y ∈ r.OnStage t) :
    ∃ z, r.Axis t q y z := by
  obtain ⟨X, hX, rfl⟩ := hy
  let y := r.place t X
  let R := r.S.R d.h q r.F t X
  let v := R (unitVec 2)
  have lo : 1 ≤ geo d.p * ‖v‖ := by
    have hR : R.det ≠ 0 := h.regular.det_R_ne _ _ hX h.eye.ordered
    have b := R.inverse.le_opNorm (R (unitVec 2))
    rw [← mul_apply_eq_comp, mat_inverse_mul hR, one_apply_eq_self, norm_unitVec] at b
    payfund [b, h.eye.norm_inv_R hX]
  refine ⟨‖v‖⁻¹ • v, ⟨X, hX, rfl⟩, ?_, ?_⟩
  · rw [norm_smul]
    payfund [lo]
  · rw [map_smul, norm_smul]
    have e : r.bwd t y v = fderiv ℝ r.S.label X (Screen.lift d.h q (unitVec 2)) := by
      change r.bwd t y ((r.D t X * Screen.lift d.h q) (unitVec 2)) = _
      rw [h.D_place t hX,
        ← mul_apply_eq_comp, ← mul_assoc, ← mul_assoc, bwd_mul_fwd, one_mul, mul_apply_eq_comp]
    rw [e]
    refine (mul_le_mul_of_nonneg_left ((fderiv _ _ _).le_opNorm _) (norm_nonneg _)).trans ?_
    rw [Screen.lift_aim, show q.scale 2 = q.m from rfl, norm_smul, aim,
      LinearIsometryEquiv.norm_map, norm_unitVec]
    payfund [h.stage.jac hX, lo, h.hpos, h.ord]

namespace Stamp
variable (h : r.Stamp t q x l n) {z : R3}
include h

/-- Compare derivatives from x to any point on stage,
  after applying a linear map T to both. -/
lemma cone_diff (hy : y ∈ r.OnStage t) (T : Mat 3 3) (v : R3) :
    ‖T (r.fwd t x v) - T (r.fwd t y v)‖ ≤
      max ‖T‖ ‖T * r.fwd t y‖ * (geo d.p * l) * dist x y * ‖v‖ := by
  apply NormedSpace.norm_le_dual_bound ℝ _ (by payfund [h.costs])
  intro g
  have c : r.F.Cone t (r.F.symm t x) (r.F.symm t y) (geo d.p) l := by
    obtain ⟨X, hX, rfl⟩ := hy
    rw [pull_place]; exact h.cone X hX
  have c := c (g.comp T)
  rw [Motion.apply_symm_apply, Motion.apply_symm_apply] at c
  rw [← map_sub]
  refine (((g.comp T).comp (r.fwd t x - r.fwd t y)).le_of_opNorm_le c v).trans ?_
  change max ‖g.comp T‖ ‖g.comp (T * r.fwd t y)‖ * _ * _ * _ ≤ _
  payfund [g.opNorm_comp_le T, g.opNorm_comp_le (T * r.fwd t y), h.costs]

/-- The rough cone already forces separation for short l. -/
lemma cone_gap (a : r.Axis t q y z) :
    l⁻¹ ≤ d.p.tierBudget 111000 * (q.m⁻¹ + dist x y) := by
  have b := h.cone_diff a.point 1 (r.bwd t y z)
  rw [one_apply_eq_self, one_apply_eq_self, ← mul_apply_eq_comp (r.fwd t y),
      fwd_mul_bwd, one_apply_eq_self, one_mul, norm_one] at b
  have hlow := (norm_sub_le (r.fwd t x (r.bwd t y z)) (r.fwd t x (r.bwd t y z) - z))
  rw [sub_sub_cancel, a.norm] at hlow
  payfund [b, hlow, (r.fwd t x).le_opNorm (r.bwd t y z), a.short, h.costs, h.norm_fwd,
    (h.norms y).1]

/-- After crossing with long direction we pay only the middle stretch e. -/
lemma lateral (a : r.Axis t q y z) :
    ‖crossCLM ℝ z * r.fwd t y‖ ≤ d.p.tierBudget 111000 * q.e := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by payfund [h.ord])
  intro v
  refine (r.cross_control t y z (r.fwd t y v)).trans ?_
  rw [ofRealMat_real, ← mul_apply_eq_comp, bwd_mul_fwd, one_apply_eq_self]
  payfund [h.onstage a.point, a.short, h.ord]

/-- Compatibility of directions at x (arbitrary) and y (on stage)
  to Lipschitz error plus e/m. -/
lemma angle {u : R3} (hu : ‖r.bwd t x u‖ ≤ d.p.tierBudget 110000 / l)
    (a : r.Axis t q y z) :
    ‖cross z u‖ ≤ d.p.tierBudget 112000 * (q.e / q.m + dist x y) := by
  let T := crossCLM ℝ z
  let v := r.bwd t x u
  have e : r.fwd t x v = u := by
    rw [show v = r.bwd t x u from rfl, ← mul_apply_eq_comp, fwd_mul_bwd]; rfl
  rw [← e]
  have hT : ‖T‖ ≤ 1 := ((crossCLM ℝ).le_opNorm z).trans
    (by pay [norm_crossCLM_le (𝕜 := ℝ), a.norm])
  refine norm_chain (h.cone_diff a.point T v) ((T * r.fwd t y).le_opNorm v) ?_
  payfund [hT, h.lateral a, hu, h.cone_gap a, h.ord, h.costs]

end Stamp

private def projectOnto (z u : R3) := dot u z • z

private lemma miss {z : R3} (hz : ‖z‖ = 1) (u) :
    ‖u - projectOnto z u‖ ≤ ‖cross z u‖ := by
  have h := norm_cross_le (cross z u) z
  rwa [cross_cross_left, dot_self, hz, one_pow, one_smul, mul_one] at h

private lemma wobble {z w : R3} (hz : ‖z‖ = 1) (hw : ‖w‖ = 1) (u) :
    ‖projectOnto z u - projectOnto w u‖ ≤ 2 * ‖u‖ * ‖cross w z‖ := by
  have e : projectOnto z u - projectOnto w u =
      dot u z • (z - projectOnto w z) - dot u (w - projectOnto z w) • w := by
    unfold projectOnto
    rw [dot_sub_right, dot_smul_right, smul_sub, smul_smul, dot_comm w z, sub_smul,
      mul_comm (dot z w) (dot u z)]
    abel
  rw [e]
  refine (norm_sub_le ..).trans ?_
  rw [norm_smul, norm_smul]
  have h := miss hz w
  rw [cross_skew, norm_neg] at h
  pay [miss hw z, h, norm_dot_le u z, norm_dot_le u (w - projectOnto z w), hz, hw]

namespace Stamp
variable (h : r.Stamp t q x l n) {u : R3}
include h

lemma norm_ray (hu : ‖r.bwd t x u‖ ≤ d.p.tierBudget 110000 / l) :
    ‖u‖ ≤ d.p.tierBudget 111000 := by
  have h' := (r.fwd t x).le_opNorm (r.bwd t x u)
  rw [← mul_apply_eq_comp, fwd_mul_bwd, one_apply_eq_self] at h'
  payfund [h', h.norm_fwd, h.costs, hu]

/-- Partial field of directions for BS estimate. Keep prescribed u at x
  and add its long-axis projections on stage. -/
lemma steer
    (hu : ‖r.bwd t x u‖ ≤ d.p.tierBudget 110000 / l)
    {w : R3 → V 3 K} {B : ℝ} (hB : 0 ≤ B)
    (hstage : ∀ y ∈ r.OnStage t, ‖ofRealMat K (r.bwd t y) (w y)‖ ≤ B)
    (hoff : ∀ y ∈ perBox d.L, y ∉ r.OnStage t → ‖w y‖ ≤ q.e * B) :
    Steer x u w d.L (d.p.tierBudget 113000) (q.e / q.m) (d.p.tierBudget 113000 * q.e * B) := by
  have nu := h.norm_ray hu
  refine ⟨fun y v => (x = y ∧ v = u) ∨ ∃ z, r.Axis t q y z ∧ v = projectOnto z u,
    Or.inl ⟨rfl, rfl⟩, ?_, ?_, ?_⟩
  · have single y z (a : r.Axis t q y z) :
        dist u (projectOnto z u) ≤ d.p.tierBudget 113000 * (q.e / q.m + dist x y) := by
      rw [dist_eq_norm]
      payfund [h.ord, miss a.norm u, h.angle hu a]
    rintro y y' _ _ (⟨rfl, rfl⟩ | ⟨z, a, rfl⟩) (⟨rfl, rfl⟩ | ⟨z', a', rfl⟩)
    · rw [dist_self]; payfund [h.ord]
    · exact single _ _ a'
    · rw [dist_comm, dist_comm y]; exact single _ _ a
    · obtain ⟨l₁, n₁, s⟩ := h.stamp y
      have hz : ‖r.bwd t y z‖ ≤ d.p.tierBudget 110000 / l₁ := s.full a.point ▸ a.short
      rw [dist_eq_norm]
      payfund [wobble a.norm a'.norm u, s.angle hz a', nu, h.ord]
  · payfund [nu]
  · intro y hy
    by_cases hys : y ∈ r.OnStage t
    · obtain ⟨z, a⟩ := h.axis hys
      right
      refine ⟨?_, _, Or.inr ⟨z, a, rfl⟩, (r.cross_control t y _ _).trans ?_⟩
      · obtain ⟨X, hX, rfl⟩ := hys
        payfund [h.place_size t hX, h.ok.length_lower]
      rw [ofRealMat_ofRealVec, norm_ofRealVec, projectOnto, map_smul, norm_smul]
      payfund [hstage _ hys, h.onstage hys, a.short, norm_dot_le u z, nu, a.norm, h.ord]
    · left; payfund [hoff y hy hys, h.ord, hB]

/-- Strain estimate. -/
lemma bent (hx : x ∈ perBox d.L)
    {w : R3 → V 3 K} {M B : ℝ} (s : SonarAt d.p d.L w M d.L)
    (hM : 0 ≤ M) (hB : 0 ≤ B)
    (hw : ∀ y, ‖w y‖ ≤ q.m * B)
    (hstage : ∀ y ∈ r.OnStage t, ‖ofRealMat K (r.bwd t y) (w y)‖ ≤ B)
    (hoff : ∀ y ∈ perBox d.L, y ∉ r.OnStage t → ‖w y‖ ≤ q.e * B) :
    ‖(fderiv ℝ (biotSavart d.L w) x).comp (r.fwd t x)‖ ≤
      d.p.tierBudget 114000 * l * (M + q.e * B) := by
  apply ContinuousLinearMap.opNorm_le_of_unit_norm (by payfund [h.ord, h.costs, hM, hB])
  intro v hv
  have hu : ‖r.bwd t x (l⁻¹ • r.fwd t x v)‖ ≤ d.p.tierBudget 110000 / l := by
    rw [map_smul, norm_smul, ← mul_apply_eq_comp, bwd_mul_fwd, one_apply_eq_self]
    payfund [hv, h.costs]
  have b := s.steer hx (by payfund []) (by payfund [h.ord])
    (by payfund [hB, h.ord]) hw (h.steer hu hB hstage hoff)
  rw [map_smul, norm_smul] at b
  rw [ContinuousLinearMap.comp_apply]
  payfund [b, hM, hB, h.ord, h.costs]

end Stamp

end VorticityPreparation.LayerGeneration.Phys.Bleaching.Slot

end

end OAI.MathematicalPhysics.NavierStokes
