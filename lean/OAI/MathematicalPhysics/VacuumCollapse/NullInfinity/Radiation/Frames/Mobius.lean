module

public import OAI.MathematicalPhysics.VacuumCollapse.NullInfinity.Radiation.Frames.Basic
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP.Alt.Sphere.Moment

/-!
# Diffeomorphism from the conformal factor

The angular cut identities directly imply `SkyDiffeo` by
Möbius rigidity (applied to the isometric immersion into the
null cone). Thus no global-coordinate hypothesis such as
injectivity is needed for a partial round marking.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.NullInfinity.Radiation.Frames.Mobius

open scoped Extensions.Matrix

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false
sb_fix_matrix

noncomputable section

open SmoothBranching.News SmoothBranching.NP Set Filter
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed

open SmoothBranching SmoothBranching.Extensions
open scoped SmoothBranching.TangentTactic
open SmoothBranching.NP.Alt SmoothBranching.NP.Alt.Sphere

public lemma sky_diffeo_of_frame {ψ : V 3 → V 3} {b : V 3 → ℝ}
    (hm : MapsTo ψ sky sky)
    (hc : ∀ n ∈ sky, ContDiffAt ℝ ∞ ψ n)
    (hp : ∀ n ∈ sky, 0 < b n)
    {A} (k : Frame A) (e : ∀ n ∈ sky, A *ᵥ ray n = (b n)⁻¹ • ray (ψ n)) :
    SkyDiffeo ψ := by
  have he {n} (hn : n ∈ sky) : aim A n = ψ n := by
    rw [aim, e _ hn, sp_smul, dir_smul (inv_pos.mpr (hp n hn)), ray, sp_tx, dir_eq (hm hn)]
  refine ⟨hm, hc, aim A⁻¹, fun _ => k.inv.aim_sky, k.inv.sm_aim,
    fun _ hn => by rw [← he hn, k.undo_aim hn], fun _ hn => ?_⟩
  have t := k.inv.undo_aim hn
  rw [Matrix.nonsing_inv_nonsing_inv A (isUnit_iff_ne_zero.mpr (det_ne k.lor)),
      he (k.inv.aim_sky hn)] at t
  exact t

lemma induced {U : V 3 → V 4} {A} (k : Frame A) (hc : Sm U)
    (e : EqOn U (fun n => A *ᵥ ray n) sky) {n} (hn : n ∈ sky) (i j) :
    bil (eta 4) (da3 i U n) (da3 j U n) = Alt.proj n i j := by
  have d l : da3 l U n = A *ᵥ tx 0 ((Alt.proj n).col l) := by
    rw [da3_congr hn e.eventuallyEq_nhdsWithin (hc.df hn)]
    · dsimp only [ray, da3]
      tangent_deriv
      rw [Matrix.zero_mulVec, zero_add]
    · exact (differentiableAt_const _).matrix_mulVec
        ((differentiableAt_const _).tx differentiableAt_id)
  rw [d i, d j, k.bil_mul, bil_eta_tx]
  simpa only [mul_zero, neg_zero, zero_add, dotProduct, Matrix.col_apply, Alt.proj_symm n _ i]
    using Alt.proj_mul hn i j

variable {ψ : V 3 → V 3} {b : V 3 → ℝ}
    (hm : MapsTo ψ sky sky)
    (hc : ∀ n ∈ sky, ContDiffAt ℝ ∞ ψ n)
    (hb : ∀ n ∈ sky, ContDiffAt ℝ ∞ b n)
    (hp : ∀ n ∈ sky, 0 < b n)
    (ht : ∀ n ∈ sky, ∀ i, ψ n ⬝ᵥ da i (ψ ∘ sp) (tx 0 n) = 0)
include hm hc hb hp ht

public lemma frame_iff :
    (∀ n ∈ sky, ∀ i j,
      da i (ψ ∘ sp) (tx 0 n) ⬝ᵥ da j (ψ ∘ sp) (tx 0 n) = b n ^ 2 * q (tx 0 n) i j) ↔
    ∃ A, Frame A ∧ ∀ n ∈ sky, A *ᵥ ray n = (b n)⁻¹ • ray (ψ n) := by
  let a := fun n => (b n)⁻¹
  have ha n hn : 0 < a n := inv_pos.mpr (hp n hn)
  have ca n hn : ContDiffAt ℝ ∞ a n := (hb n hn).inv (hp n hn).ne'
  let U := fun n => a n • ray (ψ n)
  have time n : U n 0 = a n := mul_one _
  have cu : Sm U := fun n hn => (ca n hn).smul (contDiffAt_const.tx (hc n hn))
  have m n (hn : n ∈ sky) i j :
      bil (eta 4) (da3 i U n) (da3 j U n) = Alt.proj n i j ↔
      da i (ψ ∘ sp) (tx 0 n) ⬝ᵥ da j (ψ ∘ sp) (tx 0 n) = b n ^ 2 * q (tx 0 n) i j := by
    have key k : da3 k U n =
        a n • tx 0 (da k (ψ ∘ sp) (tx 0 n)) + da3 k a n • ray (ψ n) := by
      have da' := (ca n hn).differentiableAt infinity
      have ds := (hc n hn).differentiableAt infinity
      have ds' : DifferentiableAt ℝ (ψ ∘ sp) (tx 0 n) :=
        DifferentiableAt.comp _ (by rwa [sp_tx]) (differentiable_sp _)
      rw [← da3_cyl 0 ds' k]
      simp only [Function.comp_apply, sp_tx]
      dsimp only [da3, U, ray]
      tangent_deriv
      · exact add_comm ..
      · exact da'
      · exact ds
    have ti : da i (ψ ∘ sp) (tx 0 n) ⬝ᵥ ψ n = 0 := (dotProduct_comm ..).trans (ht n hn i)
    rw [key i, key j, bil_add_left, bil_add_right, bil_add_right]
    simp only [bil_smul_left]
    simp only [bil_smul_right, ray_null (hm hn)]
    simp only [ray, bil_eta_tx, ht n hn, ti, mul_zero, zero_mul, neg_zero, add_zero, zero_add]
    dsimp only [a]
    rw [← mul_assoc, ← pow_two, inv_pow, inv_mul_eq_iff_eq_mul₀ (pow_ne_zero _ (hp n hn).ne')]
    rfl
  constructor
  · intro hq
    have h : Rigid.Iso U := by
      refine ⟨cu, ?_, ?_, fun n hn i j => (m n hn i j).mpr (hq n hn i j)⟩ <;> intro n hn
      · intro e
        exact (ha n hn).ne' ((time n).symm.trans (congrFun e 0))
      · dsimp only [U]
        rw [bil_smul_left, bil_smul_right, ray_null (hm hn), mul_zero, mul_zero]
    let A := Rigid.Iso.frame U
    have e {n} (hn : n ∈ sky) : A *ᵥ ray n = a n • ray (ψ n) := (h.align hn).symm
    have k : Frame A := ⟨h.lorentz, fun n hn => by
      rw [factor, e hn]
      change 0 < a n * 1
      exact mul_pos (ha n hn) one_pos⟩
    exact ⟨A, k, fun _ => e⟩
  · rintro ⟨A, k, e⟩ n hn i j
    exact (m n hn i j).mp (induced k cu (fun _ h => (e _ h).symm) hn i j)

public lemma sky_diffeo
    (hq : ∀ n ∈ sky, ∀ i j,
      da i (ψ ∘ sp) (tx 0 n) ⬝ᵥ da j (ψ ∘ sp) (tx 0 n) = b n ^ 2 * q (tx 0 n) i j) :
    SkyDiffeo ψ := by
  obtain ⟨_, k, e⟩ := (frame_iff hm hc hb hp ht).mp hq
  exact sky_diffeo_of_frame hm hc hp k e

end

end OAI.MathematicalPhysics.VacuumCollapse.NullInfinity.Radiation.Frames.Mobius
