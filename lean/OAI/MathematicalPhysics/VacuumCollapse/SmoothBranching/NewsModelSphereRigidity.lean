module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP.Alt.Sphere.Green
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSliced

/-!
# Möbius rigidity

An isometric immersion of the round 2-sphere into the null cone is linear:
an 𝒪(1,3) image of the standard one. Proof via round trace-free Hessians.

* Write U for the null excursion; E its differential, H = HH U
  (twice trace-free Hessian), W = U + ΔU/2.
* First-order pairings imply W·U = −1, W·E = 0, H = A U with A
  symmetric tracefree tangent.
* By Hessian commutation, 2 grad W = div H = div A U + A E.
  Differentiating W·E now gives W·W = −1, so pairing with W gives div A = 0.
* Test div A against gradients of U; get A = 0 by positivity.
* Thus H = 0 and U is affine by Green.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

open scoped VacuumCollapse.Extensions.Matrix

set_option autoImplicit false
sb_fix_matrix

@[expose] public section
noncomputable section
open scoped TensorLinear

section
namespace NP.Alt.Sphere
open News Set

lemma connected_sky : IsConnected sky := by
  have : range incl = sky := Set.ext fun _ =>
    ⟨by rintro ⟨x, rfl⟩; exact sky_incl x, sky_surj⟩
  rw [← this]
  exact isConnected_range cont_incl

lemma sky_positive {f : V 3 → ℝ} (c : ContinuousOn f sky)
    (ne : ∀ n ∈ sky, f n ≠ 0) {b} (hb : b ∈ sky) (hp : 0 < f b) :
    ∀ n ∈ sky, 0 < f n := by
  intro n hn
  by_contra! he
  obtain ⟨x, hx, z⟩ := connected_sky.isPreconnected.intermediate_value hn hb c ⟨he, hp.le⟩
  exact ne x hx z

lemma time_ne {x : V 4} (h : bil (eta 4) x x ≤ 0) (ne : x ≠ 0) : x 0 ≠ 0 :=
  abs_pos.mp ((norm_pos_iff.mpr ne).trans_le (eta_speed h))

end NP.Alt.Sphere
end

section
namespace NP.Alt.Sphere.Rigid

open Filter Set MeasureTheory
open scoped ContDiff Topology Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
open News

local notation "I" => Fin 3
local notation "Scalar" => V 3 → ℝ
local notation "β" => bil (eta 4)

abbrev Feed := V 3 → V 4

structure Iso (U : Feed) : Prop where
  sm : Sm U
  ne : ∀ n ∈ sky, U n ≠ 0
  null : ∀ n ∈ sky, β (U n) (U n) = 0
  iso : ∀ n ∈ sky, ∀ i j, β (da3 i U n) (da3 j U n) = proj n i j

namespace Iso
open scoped SmoothAt TangentTactic TensorRing.Gen
variable {U : Feed} {n : V 3} (h : Iso U)

def slot (U : Feed) (t : Fin 4) : Scalar := fun n => U n t
def E (U : Feed) (i : I) : Feed := da3 i U

def W (U : Feed) : Feed := fun n t => shifted (slot U t) n / 2
def H (U : Feed) (i j : I) : Feed := fun n t => HH (slot U t) n i j
def Hess (U : Feed) n i j := da3 i (E U j) n + n j • E U i n
def A (U : Feed) (n : V 3) : Mat 3 3 :=
  Matrix.of fun i j => -β (W U n) (H U i j n)

include h

lemma sf (t) : Sm (slot U t) := by
  intro n hn; have := h.sm n hn; unfold slot; smooth_at

lemma se (i) : Sm (E U i) := h.sm.da i
lemma sw : Sm (W U) := by
  intro n hn; unfold W; smooth_at; exact (h.sf _).shift _ hn

lemma hh (t) : Plane.TT ∞ (HH (slot U t)) := tt_HH (h.sf _)

lemma sh (i j) : Sm (H U i j) := by
  intro n hn; unfold H; smooth_at; exact (h.sf _).hh _ hn

lemma e_slot (hn : n ∈ sky) (i t) :
    da3 i (slot U t) n = E U i n t := by
  unfold slot; tangent_deriv (along := da3) (disch := exact h.sm.df hn)
  rfl

lemma dg_slot (hn : n ∈ sky) (i j t) :
    da3 i (grad (slot U t)) n j = da3 i (E U j) n t := by
  rw [da_grad (h.sf t) hn]
  apply da3_congr_tan hn (fun _ hm => h.e_slot hm j t) i
  · exact HasTan.of_diff (((h.sf _).da _).df hn)
  · tangent_deriv (disch := exact (h.se j).df hn); rfl

lemma H_def (hn : n ∈ sky) (i j) :
    H U i j n = (2 : ℝ) • (Hess U n i j - proj n i j • (W U n - U n)) := by
  funext t
  simp only [H, HH, Matrix.of_apply, h.dg_slot hn, Hess, W, shifted, Pi.smul_apply, Pi.sub_apply,
    Pi.add_apply, smul_eq_mul]
  rw [grad, h.e_slot hn]
  unfold slot; ring

lemma W_def (hn : n ∈ sky) :
    W U n = U n + (1 / 2 : ℝ) • (∑ i, Hess U n i i) := by
  funext t
  have tr : ∑ i, H U i i n t = 0 := (h.hh t).trace n hn
  tensor_linear [tr, h.H_def hn => [1], proj_trace hn]

lemma sym (hn : n ∈ sky) (i j) : Hess U n i j = Hess U n j i :=
  da3_comm ((h.sm _ hn).of_le (by decide)) i j

omit h in
lemma da_bil {X Y : Feed} {f : Scalar} (hx : Sm X) (hy : Sm Y)
    (e : ∀ n ∈ sky, β (X n) (Y n) = f n) (hn : n ∈ sky) (i) {a}
    (hf : HasTan n ((proj n).col i) f a) :
    β (da3 i X n) (Y n) + β (X n) (da3 i Y n) = a := by
  apply da3_congr_tan hn e i _ hf
  unfold bil da3
  tangent_deriv (disch := exact Sm.df (by assumption) hn)
  tensor_linear

lemma EE (hn : n ∈ sky) (i j) : β (E U i n) (E U j n) = proj n i j := h.iso n hn i j

lemma UE (hn : n ∈ sky) (i) : β (U n) (E U i n) = 0 := by
  have z := da_bil h.sm h.sm h.null hn i (HasTan.const ..)
  rw [bil_comm (isSymm_eta _)] at z
  unfold E; linarith

lemma U_hess (hn : n ∈ sky) (i j) : β (U n) (Hess U n i j) = -proj n i j := by
  have z := da_bil h.sm (h.se j) (fun _ hm => h.UE hm j) hn i (HasTan.const ..)
  rw [Hess, bil_add_right, bil_smul_right, h.UE hn]
  rw [← h.EE hn i j]
  change β (E U i n) (E U j n) + _ = 0 at z; linarith

lemma E_hess (hn : n ∈ sky) (i j k) : β (E U k n) (Hess U n i j) = 0 := by
  have d (i j k) :
      β (E U k n) (Hess U n i j) + β (E U j n) (Hess U n i k) = 0 := by
    have t : HasTan n ((proj n).col i) (fun n => proj n j k) (da3 i proj n j k) := by
      tangent_deriv (disch := exact (cd_proj _).differentiableAt one_ne_zero)
      rfl
    have z := da_bil (h.se j) (h.se k) (fun _ hm => h.EE hm j k) hn i t
    rw [bil_comm (isSymm_eta _), da3_proj] at z
    simp only [Hess, bil_add_right, bil_smul_right, h.EE hn]; linarith
  tensor_linear unfolding [bil] [d, h.sym hn]

lemma UW (hn : n ∈ sky) : β (U n) (W U n) = -1 := by
  tensor_linear unfolding [bil]
    [h.W_def hn, h.U_hess hn, h.null n hn, proj_trace hn]

lemma EW (hn : n ∈ sky) (i) : β (E U i n) (W U n) = 0 := by
  tensor_linear unfolding [bil]
    [h.W_def hn, h.E_hess hn, h.UE hn, (isSymm_eta 4).apply]

lemma U_H (hn : n ∈ sky) (i j) : β (U n) (H U i j n) = 0 := by
  tensor_linear unfolding [bil]
    [h.H_def hn, h.U_hess hn, h.UW hn, h.null n hn]

lemma E_H (hn : n ∈ sky) (i j k) : β (E U k n) (H U i j n) = 0 := by
  tensor_linear unfolding [bil]
    [h.H_def hn, h.E_hess hn, h.EW hn, h.UE hn, (isSymm_eta 4).apply]

/-- If a vector pairs to zero with the frame it vanishes. -/
lemma ext (hn : n ∈ sky) (x : V 4) (hu : β (U n) x = 0)
    (he : ∀ i, β (E U i n) x = 0) (hw : β (W U n) x = 0) : x = 0 := by
  let P (y : V 4) := fun i => β (E U i n) y + n i * β (U n) y
  let L : V 4 →ₗ[ℝ] V 4 :=
    { toFun := fun y => tx (β (W U n) y) (P y)
      map_add' := by
        intros; rw [bil_add_right, ← tx_add]; congr 1
        unfold P
        tensor_linear unfolding [bil]
      map_smul' := by
        intros; rw [RingHom.id_apply, bil_smul_right, ← tx_smul]; congr 1
        unfold P
        tensor_linear unfolding [bil] }
  have surj : Function.Surjective L := by
    suffices ∀ t v, ∃ y, L y = tx t v from fun z => by
      simpa using this (z 0) (sp z)
    intro t v
    refine ⟨(∑ i, v i • E U i n) - (n ⬝ᵥ v) • W U n -
      (t + (n ⬝ᵥ v) * β (W U n) (W U n)) • U n, ?_⟩
    simp only [L, P, LinearMap.coe_mk, AddHom.coe_mk]
    congr 1
    · tensor_linear unfolding [bil] [h.EW hn, h.UW hn, (isSymm_eta 4).apply]
    · tensor_linear unfolding [bil]
        [h.EW hn, h.UW hn, h.EE hn, h.UE hn, h.null n hn, (isSymm_eta 4).apply, proj_def n]
  apply L.injective_iff_surjective.mpr surj
  have : P x = 0 := by ext; simp [P, he, hu]
  rw [map_zero]
  change tx (β _ x) (P x) = 0
  rw [hw, this]; simp

lemma H_eq (hn : n ∈ sky) (i j) : H U i j n = A U n i j • U n := by
  apply sub_eq_zero.mp
  apply h.ext hn
  · rw [bil_sub_right, bil_smul_right, h.U_H hn, h.null n hn]; simp
  · intro k
    tensor_linear unfolding [bil] [h.E_H hn, h.UE hn, (isSymm_eta 4).apply]
  · tensor_linear unfolding [bil, A] [h.UW hn, (isSymm_eta 4).apply]

lemma tt : Plane.TT ∞ (A U) := by
  constructor
  · intro n hn; have := h.sw n hn
    unfold A bil; smooth_at; exact h.sh _ _ n hn
  · intro n hn
    have hs (i j) : H U i j n = H U j i n := by
      funext t; exact ((h.hh t).symm n hn).apply _ _
    apply Matrix.IsSymm.ext; intro i j
    tensor_linear unfolding [A, bil] [hs]
  · intro n hn
    have tr (t) : ∑ i, H U i i n t = 0 := (h.hh t).trace _ hn
    change ∑ i, A U n i i = 0
    tensor_linear unfolding [A, bil] [tr]
  · intro n hn
    have tg (t i) : (∑ j, H U i j n t * n j) = 0 :=
      congrFun ((h.hh t).tangent _ hn) i
    tensor_linear unfolding [A, bil] [tg]

lemma grad_W_slot (hn : n ∈ sky) (i t) :
    divQ (HH (slot U t)) n i = 2 * da3 i (W U) n t := by
  rw [div_HH (h.sf t) hn]
  unfold grad W
  tangent_deriv (along := da3)
  · ring
  · exact fun _ => (h.sf _).shift.df hn

lemma grad_W (hn : n ∈ sky) (i) :
    (2 : ℝ) • da3 i (W U) n =
      divQ (A U) n i • U n + ∑ j, A U n j i • E U j n := by
  funext t
  have d (j) : da3 j (HH (slot U t)) n j i =
      da3 j (A U) n j i * U n t + A U n j i * E U j n t := by
    have eq : EqOn (fun m => HH (slot U t) m j i)
        (fun m => A U m j i * U m t) sky := fun _ hm => congrFun (h.H_eq hm j i) t
    apply da3_congr_tan hn eq j
    · tangent_deriv (disch := exact (h.sf t).hh.df hn)
      rfl
    · tangent_deriv
      · rfl
      · exact (smTT h.tt).df hn
      · exact h.sm.df hn
  rw [Pi.smul_apply, smul_eq_mul, ← h.grad_W_slot hn, divQ]
  simp_rw [d]
  tensor_linear unfolding [divQ]

lemma WW (hn : n ∈ sky) : β (W U n) (W U n) = -1 := by
  -- Trace the derivative of E · W = 0.
  have e : ∑ i, (β (da3 i (E U i) n) (W U n) + β (E U i n) (da3 i (W U) n)) = 0 :=
    Finset.sum_eq_zero fun i _ =>
      da_bil (h.se i) h.sw (fun _ hm => h.EW hm i) hn i (HasTan.const ..)
  have tr : ∑ i, A U n i i = 0 := h.tt.trace n hn
  conv_lhs => lhs; rw [h.W_def hn]
  tensor_linear unfolding [bil, Hess] [e, h.UW hn, h.grad_W hn, h.EW hn, h.UE hn,
    (isSymm_eta 4).apply, h.EE hn, proj_def n, tr, h.tt.tangent n hn]

lemma div_A (hn : n ∈ sky) : divQ (A U) n = 0 := by
  funext i
  have e := da_bil h.sw h.sw (fun _ hm => h.WW hm) hn i (HasTan.const ..)
  have z : β ((2 : ℝ) • da3 i (W U) n) (W U n) = 0 := by
    tensor_linear unfolding [bil] [e, (isSymm_eta 4).apply]
  rw [h.grad_W hn, bil_add_left, bil_smul_left, h.UW hn] at z
  change _ = 0
  tensor_linear unfolding [bil] [z, h.EW hn]

lemma A_zero (hn : n ∈ sky) (i j) : A U n i j = 0 := by
  let f := slot U 0
  have sf : Sm f := h.sf 0
  have ne (x) (hx : x ∈ sky) : f x ≠ 0 := time_ne (h.null _ hx).le (h.ne _ hx)
  have hp : ∀ x ∈ sky, 0 < f n * f x :=
    sky_positive (continuousOn_const.mul sf.co)
      (fun _ hx => mul_ne_zero (ne _ hn) (ne _ hx)) hn (mul_self_pos.mpr (ne _ hn))
  let F x := f n * (∑ a, ∑ b, HH f x a b * A U x a b)
  have z : M F = 0 := by
    have z : M (fun x => grad f x ⬝ᵥ divQ (A U) x) = 0 := by
      rw [← M_const 0]; apply M_congr
      intro x hx; rw [h.div_A hx, dotProduct_zero]
    unfold F
    rw [M_smul, M_HH sf h.tt, z, mul_zero, mul_zero]
  have c : Sm F := by
    intro x hx
    have := h.tt.cd _ hx
    have := sf.hh _ hx
    unfold F; smooth_at
  have eq (x) (hx : x ∈ sky) : F x = f n * f x * ∑ a, ∑ b, A U x a b ^ 2 := by
    have t (a b) : HH f x a b = A U x a b * f x := congrFun (h.H_eq hx a b) 0
    unfold F
    simp_rw [t]
    tensor_ring
  have s (x a) : 0 ≤ ∑ b, A U x a b ^ 2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  by_contra e
  refine (M_pos c.co ?_ hn ?_).ne' z
  · intro x hx; rw [eq x hx]
    exact mul_nonneg (hp x hx).le (Finset.sum_nonneg (fun a _ => s x a))
  · rw [eq n hn]
    apply mul_pos (hp _ hn)
    refine Finset.sum_pos' (fun a _ => s n a) ⟨i, Finset.mem_univ _, ?_⟩
    exact Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨j, Finset.mem_univ _, sq_pos_of_ne_zero e⟩

lemma grad_W_zero (hn : n ∈ sky) (i) : da3 i (W U) n = 0 := by
  have d := h.grad_W hn i
  rw [h.div_A hn] at d
  simpa [h.A_zero hn] using d

lemma paneitz_zero (hn : n ∈ sky) (t) : paneitz (slot U t) n = 0 := by
  rw [← dd_HH (h.sf t) hn]
  let X := divQ (HH (slot U t))
  have z : EqOn X (fun _ => 0) sky := by
    intro m hm; funext i; unfold X
    rw [h.grad_W_slot hm, h.grad_W_zero hm]
    simp
  change Div X n = 0
  rw [div_congr (h.sf t).hh.divQ (fun _ _ => contDiffAt_const) z hn]
  simp [Div, da3]

def center (U : Feed) (t) := M (slot U t)
def b (U : Feed) (t) := (-3 : ℝ) • sp (mom (slot U t))

lemma affine (t) : EqOn (slot U t) (aff (center U t) (b U t)) sky := by
  intro n hn
  have z : 2 * (slot U t n - M (slot U t) - 3 * (n ⬝ᵥ sp (mom (slot U t)))) = 0 := by
    rw [← green hn (h.sf _), ← M_const 0]
    apply M_congr; intro x hx; rw [h.paneitz_zero hx, mul_zero]
  rw [aff, center, b, smul_dotProduct, smul_eq_mul, dotProduct_comm]
  linarith

def frame (U : Feed) : Mat 4 4 := Matrix.of fun t => tx (center U t) (-b U t)

omit h in
lemma frame_mul (U : Feed) (x) (t) :
    (frame U *ᵥ x) t = x 0 * center U t - b U t ⬝ᵥ sp x := by
  simp [frame, Matrix.mulVec, dotProduct, Fin.sum_univ_succ, sp, sub_eq_add_neg, mul_comm]

lemma align (hn : n ∈ sky) : U n = frame U *ᵥ tx 1 n := by
  funext t; rw [frame_mul, tx_zero, sp_tx, one_mul]
  exact h.affine t hn

lemma via_sky (hn : n ∈ sky) (x) :
    frame U *ᵥ x =
      x 0 • W U n + (n ⬝ᵥ sp x) • (U n - W U n) +
      ∑ i, sp x i • E U i n := by
  funext t
  have w : W U n t = center U t := by
    rw [W, shifted,
      lap_congr (h.sf t) (sm_aff _ _) (h.affine t) hn,
      h.affine t hn, lap_aff _ _ hn, aff]; ring
  have u : U n t = aff (center U t) (b U t) n := h.affine t hn
  have e (i) : E U i n t = -(proj n *ᵥ b U t) i := by
    rw [← h.e_slot hn]
    change grad (slot U t) n i = _
    rw [grad_congr (h.sf t) (sm_aff _ _) (h.affine t) hn, grad_aff]
    rfl
  rw [frame_mul]
  tensor_linear unfolding [aff] [w, u, e, proj_def n]

lemma lorentz : pull (eta 4) (frame U) = eta 4 := by
  obtain ⟨n, hn⟩ := connected_sky.nonempty
  apply bil_ext; intro x y
  rw [bil_eta x y]
  change _ = -(x 0 * y 0) + sp x ⬝ᵥ sp y
  rw [bil_pull, h.via_sky hn, h.via_sky hn]
  tensor_linear unfolding [bil] [h.UW hn, h.WW hn, h.EW hn, h.UE hn,
    h.EE hn, h.null n hn, proj_def n, (isSymm_eta 4).apply]

end Iso
end NP.Alt.Sphere.Rigid
end

namespace sph
open NP.Alt NP.Alt.Sphere
open scoped Matrix ContDiff

/-- Möbius rigidity: a parametrized isometric null immersion
of the round sphere is necessarily standard. -/
theorem rigidity {U : V 3 → V 4} (cd : ∀ n, rad n = 1 → ContDiffAt ℝ ∞ U n)
    (ne : ∀ n, rad n = 1 → U n ≠ 0)
    (null : ∀ n, rad n = 1 → bil (eta 4) (U n) (U n) = 0)
    (iso : ∀ n, rad n = 1 → ∀ a b, n ⬝ᵥ a = 0 → n ⬝ᵥ b = 0 →
      bil (eta 4) (fderiv ℝ U n a) (fderiv ℝ U n b) = a ⬝ᵥ b) :
    ∃ A, pull (eta 4) A = eta 4 ∧ ∀ n, rad n = 1 → U n = A *ᵥ tx 1 n := by
  have h : Rigid.Iso U := by
    refine ⟨cd, ne, null, ?_⟩
    intro n hn i j
    unfold da3
    refine (iso n hn _ _ (proj_tan hn i) (proj_tan hn j)).trans ?_
    tensor_linear [proj_symm n, NP.Alt.proj_mul hn]
  exact ⟨_, h.lorentz, fun _ => h.align⟩

end sph

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
