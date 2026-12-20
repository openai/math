module

public import OAI.NumberTheory.BSD.RADCOM.C05.Frames.Covariance
public import OAI.NumberTheory.BSD.RADCOM.C05.Frames.Mesh

/-!

# Deterministic extension from the mesh

-/

@[expose] public section
noncomputable section

open Filter
open scoped RealInnerProductSpace Topology

namespace OAI.NumberTheory.BSD.RADCOM.Frames

open OAI.NumberTheory.BSD.RADCOM.Gauss OAI.NumberTheory.RankCircuits.Growth

universe u v w

open Room Arena.Valid
open scoped Fast

variable {κ : Bool → ℝ}

variable {l : ℕ}

theorem target_quad_left (α : ℝ) (i j) (t : Param l) :
    IsQuad (fun s => targetCov κ α i j s t) :=
  ((J_quad_left t).add ((J_quad.mul _).mul' _)).mul _

theorem target_quad_right (α : ℝ) (i j) (s : Param l) :
    IsQuad (targetCov κ α i j s) :=
  ((J_quad_right s).add (J_quad.mul _)).mul _

theorem IsQuad.inner_r {E V : Type*} [AddCommGroup E] [Module ℝ E]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (q : QuadraticMap ℝ E V) (x : V) : IsQuad (fun s => ⟪x,q s⟫) :=
  IsQuad.post (innerₛₗ ℝ x) q

theorem IsQuad.norm_sq {E V : Type*} [AddCommGroup E] [Module ℝ E]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (f : E →ₗ[ℝ] V) : IsQuad (fun x => ‖f x‖ ^ 2) := by
  intro x y t
  simp only [map_add, map_smul, ← real_inner_self_eq_norm_sq, inner_add_left,
    inner_add_right, real_inner_smul_left, real_inner_smul_right]
  ring

section

variable {A : Arena κ} {m : ℕ}

namespace Shape

variable (p : Shape A m)

theorem err_quad (i j u) : IsQuad (fun z => p.err i j z u) := by
  simp only [err_formula]
  exact (IsQuad.post (A.e.flip _) (p.test i)).sub
    ((IsQuad.inner_l p.c _).sub
      ((IsQuad.norm_sq (p.c.associated.flip u)).mul _))

theorem err_quad' (i j z) : IsQuad (fun u => p.err i j z u) := by
  simp only [err_formula]
  exact (IsQuad.post (A.e _) (p.test j)).sub
    ((IsQuad.inner_r p.c _).sub
      ((IsQuad.norm_sq (p.c.associated z)).mul _))

def entry (w : Col m l) (a b : Fin l) := p.cxy (w.1 a) (w.2 b)

theorem c_eval_le (w : Col m l) (s) :
    ‖p.c (eval w s)‖ ≤ ∑ a, ∑ b, |s.1 a| * (|s.2 b| * ‖p.entry w a b‖) := by
  rw [c_xy, eval]
  rw [map_sum p.cxy, LinearMap.sum_apply]
  simp only [map_sum, map_smul, LinearMap.smul_apply]
  apply (norm_sum_le ..).trans
  refine Finset.sum_le_sum fun a _ => ?_
  apply (norm_sum_le ..).trans
  exact Finset.sum_le_sum fun _ _ => by simp [entry, norm_smul, mul_left_comm]

theorem pol_eval_le (w : Col m l) (s t) :
    ‖p.c.associated (eval w s) (eval w t)‖ ≤
      (2:ℝ)⁻¹ * (‖p.c (eval w (s.1,t.2))‖ + ‖p.c (eval w (t.1,s.2))‖) := by
  rw [pol_xy, norm_smul, Real.norm_of_nonneg (by norm_num)]
  exact mul_le_mul_of_nonneg_left (norm_add_le ..) (by norm_num)

end Shape

namespace Plan
variable (p : Plan A m)

def errorCov (α : ℝ) (w : Col m l) (i j : Bool) (s t : Param l) :=
  p.H i j (eval w s) (eval w t) - targetCov κ α i j s t

def off (i : Bool) (z) := p.R.off (p.G i z)

def checkD (i : Bool) (z t) :=
  A.rem p.h (p.G i z) (p.test i t)

theorem check_quad (i z) : IsQuad (p.checkD i z) :=
  IsQuad.post _ _

theorem off_nn (i z) : 0 ≤ p.off i z := Room.off_nn _

theorem H_self (i z) :
    p.H i i z z = ‖p.g i z‖ ^ 2 - ‖p.c z‖ ^ 2 := by
  simp only [H, real_inner_self_eq_norm_sq]

variable [A.Valid]

theorem check_le (i z t) : p.checkD i z t ≤ p.off i t * p.off i z :=
  A.rem_le _ (p.good_test i t) _

theorem check_diag (i z) : p.checkD i z z = p.off i z ^ 2 :=
  A.rem_G _ (p.good_test i z)

theorem check_lower (i z t) :
    p.err i i z t - p.H i i z t - κ i * ‖p.c.associated z t‖ ^ 2 ≤ p.checkD i z t := by
  have hb := bonus p.h (p.good_test i z) (p.good_test i t)
  rw [p.b_test, kij_self] at hb
  rw [Shape.err_formula, kij_self, H, checkD, Arena.rem_eq, p.proj_G,
    ← g_apply, real_inner_comm (p.g i t)]
  unfold G
  linarith only [hb, mul_nonneg (k_pos (A := A) i).le (sq_nonneg ‖(p.g i).associated z t‖)]

theorem dist_pc_le (i z) :
    dist (p.G i z) (p.pc z) ^ 2 ≤ p.off i z ^ 2 + p.H i i z z := by
  have h := p.dot_pc i z z
  rw [real_inner_self_eq_norm_sq] at h
  rw [sqdist, p.norm_pc, off, off_sq, p.proj_G, H_self]
  linarith only [h]

end Plan
end

abbrev FramesOn (m : ℕ → ℕ) (l : ℕ) := ∀ n, Col (m n) l

variable {A : ℕ → Arena κ} {m : ℕ → ℕ}

/-- The mesh tests pass. -/
structure Pass (u : Line) (p : Plans A m) (α : ℝ) (w : FramesOn m l) : Prop where
  entry (a b : Fin l) : u.g (fun n => ‖(p n).entry (w n) a b‖) ≼ 1
  meshErr (i j : Bool) (a b) :
    u.g (fun n => (p n).err i j (eval (w n) (onMesh a)) (eval (w n) (onMesh b))) ≺ 1
  meshCov (i j : Bool) (a b) :
    u.g (fun n => (p n).errorCov α (w n) i j (onMesh a) (onMesh b)) ≺ 1
  meshOff (i : Bool) (a) :
    u.g (fun n => (p n).off i (eval (w n) (onMesh a))) ≺ 1

theorem Line.mesh_pair {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    (u : Line) (f : ℕ → E → E → ℝ)
    (hl : ∀ n t, IsQuad (fun s => f n s t)) (hr : ∀ n s, IsQuad (f n s))
    (hm : ∀ a b, u.g (fun n => f n (onMesh a) (onMesh b)) ≺ 1) (s t) :
    u.g (fun n => f n s t) ≺ 1 :=
  u.mesh_zero (fun n => hl n t)
    (fun a => u.mesh_zero (fun n => hr n (onMesh a)) (hm a) t) s

variable {u : Line} {p : Plans A m} {α : ℝ} {w : FramesOn m l}

namespace Pass
variable (h : Pass u p α w)
include h

theorem c (s) : u.g (fun n => ‖(p n).c (eval (w n) s)‖) ≼ 1 := by
  refine u.bdd_of_le (fun _ => norm_nonneg _) (fun n => (p n).c_eval_le (w n) s) ?_
  rw [Line.g_sum]
  refine Line.sum_bound fun a _ => ?_
  rw [Line.g_sum]
  refine Line.sum_bound fun b _ => ?_
  gtrop u [h.entry a b]

theorem pol (s t) :
    u.g (fun n => ‖(p n).c.associated (eval (w n) s) (eval (w n) t)‖) ≼ 1 := by
  refine u.bdd_of_le (fun _ => norm_nonneg _) (fun n => (p n).pol_eval_le (w n) s t) ?_
  gtrop u [h.c (s.1,t.2), h.c (t.1,s.2)]

theorem err (i j s t) :
    u.g (fun n => (p n).err i j (eval (w n) s) (eval (w n) t)) ≺ 1 :=
  u.mesh_pair (fun n s t => (p n).err i j (eval (w n) s) (eval (w n) t))
    (fun n t => ((p n).err_quad i j (eval (w n) t)).comp (evalLin _))
    (fun n s => ((p n).err_quad' i j (eval (w n) s)).comp (evalLin _))
    (h.meshErr i j) s t

theorem cov (i j s t) :
    u.g (fun n => (p n).H i j (eval (w n) s) (eval (w n) t)) ≈ᵢ
      u.c (targetCov κ α i j s t) := by
  have he := u.mesh_pair (fun n => (p n).errorCov α (w n) i j)
    (fun n t => (((p n).H_quad i j (eval (w n) t)).comp (evalLin _)).sub (target_quad_left α i j t))
    (fun n s => by
      unfold Plan.errorCov
      simp_rw [Plan.H_symm _ i j]
      exact (((p n).H_quad j i (eval (w n) s)).comp (evalLin _)).sub (target_quad_right α i j s))
    (h.meshCov i j) s t
  gtrop u [he] with [Plan.errorCov]

theorem g (i s) : u.g (fun n => ‖(p n).g i (eval (w n) s)‖) ≼ 1 := by
  gtrop u [h.c s, h.cov i i s s] with [Plan.H_self]

variable [∀ n, (A n).Valid]

/-- The normalized degree quadratic at s is bounded below by bonus.
It has upper bound o(1) on the mesh, hence everywhere; evaluating
it back at s finishes. -/
theorem off (i s) : u.g (fun n => (p n).off i (eval (w n) s)) ≺ 1 := by
  let z n t := eval (w n) t
  let d n := (1 + (p n).off i (z n s))⁻¹
  have hd n : 0 ≤ d n := inv_nonneg.mpr (add_nonneg zero_le_one ((p n).off_nn ..))
  have ho := fun n => (p n).off_nn i (z n s)
  let f n t := d n * (p n).checkD i (z n s) (z n t)
  have hq (n) : IsQuad (f n) :=
    (((p n).check_quad i _).comp (evalLin _)).mul _
  have hl (t) : ∃ b, b ≼ 1 ∧ b ≤ u.g (fun n => f n t) := by
    refine ⟨_, ?_, u.le fun n => mul_le_mul_of_nonneg_left
      ((p n).check_lower i (z n s) (z n t)) (hd n)⟩
    gtrop +zetaDelta u [ho, h.err i i s t, h.cov i i s t, h.pol s t]
  have hm (a) : u.g (fun n => f n (onMesh a)) ≤ᵢ 0 := by
    refine (AlmostLE.of_le (u.le fun n => mul_le_mul_of_nonneg_left
      ((p n).check_le i (z n s) (z n (onMesh a))) (hd n))).trans ?_
    gtrop +zetaDelta u [ho, h.meshOff i a]
  gtrop +zetaDelta u [ho, u.mesh_ale hq hl hm s] with [Plan.check_diag]

theorem residual (i s) :
    u.g (fun n => dist ((p n).G i (eval (w n) s)) ((p n).center i (eval (w n) s))) ≺ 1 := by
  simp only [Plan.dist_center]
  exact h.off i s

theorem comparison (i s) (hs : J s s = 0) :
    u.g (fun n => dist ((p n).center i (eval (w n) s)) ((p n).pc (eval (w n) s))) ≺ 1 := by
  apply u.small (fun _ => dist_nonneg)
  refine (AlmostLE.of_le (u.le fun n => dist_triangle_left _ _ ((p n).G i (eval (w n) s)))).trans ?_
  gtrop u [h.residual i s, h.off i s, h.cov i i s s, fun n => (p n).dist_pc_le i (eval (w n) s)]
    with [targetCov, hs]

end Pass

abbrev Plans.init (A : ℕ → Arena κ) (g : ∀ n, (A n).Grade) : Plans A (fun n => (A n).r) :=
  fun n => Plan.init _ (g n)

theorem Pass.output [∀ n, (A n).Valid] {g : ∀ n, (A n).Grade}
    {W : FramesOn (fun n => (A n).r) l}
    (h : Pass u (Plans.init A g) α W)
    {M : ℕ → ℝ}
    (hm : ∀ j a b, ∀ᶠ n in u.l,
      (A n).moment j ((A n).cxy ((W n).1 a) ((W n).2 b)) ≤ M j) :
    Output u.l A α M g W where
  c_bound s := u.upper (h.c s)
  g_bound i s := u.upper (h.g i s)
  moment := hm
  err i j s t := u.much_iff.mp (h.err i j s t)
  covariance i j s t := u.limit_iff.mp (h.cov i j s t)
  residual i s := u.much_iff.mp (h.residual i s)
  comparison i s hs := u.much_iff.mp (h.comparison i s hs)

end OAI.NumberTheory.BSD.RADCOM.Frames
