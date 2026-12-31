module

import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzTopology
import OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Echo.Optic.Optic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthMarkAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseCalc
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseFacts
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzSlice
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Price

/-!
# The periodic screen frame of slow modes
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Echo.Optic

set_option autoImplicit false

open Set Filter Topology Real
open StableAttractors.Cyl
open StableAttractors.Ray
open scoped StableAttractors.Accelerate StableAttractors.FastAdditive

open StableAttractors
open scoped StableAttractors.Price

variable (o : Optic)

/-- Periodic screen basis from the positions of the slow modes.
These spatial vectors represent screen vectors using coordinate time slices. -/
def B (t : ℝ) (i : Fin 2) := (o.m.slow i t).1

def mix (t : ℝ) (u : X 2) := ∑ i, u i • o.B t i

def block (t : ℝ) : Mat 2 := fun j i => o.B t i j.succ

def coords (t : ℝ) (v : X 3) := (o.block t).inv.mv (X.tail v)

theorem B_transverse (t : ℝ) (i : Fin 2) : (o.z t).2 ⬝ᵥ o.B t i = 0 :=
  o.mark.taut_slow o.dom t i

theorem block_det (t : ℝ) : (o.block t).det ≠ 0 := by
  apply ne_of_gt
  rw [Mat.det, Matrix.det_fin_two]
  simp only [Mat.toMatrix_apply, block, B]
  price [o.mark.slope 0 1 (by decide) t, o.mark.slope 1 0 (by decide) t]

theorem tail_mix (t : ℝ) (u : X 2) : X.tail (o.mix t u) = (o.block t).mv u := by
  funext j
  simp [mix, X.tail, Mat.mv, block, mul_comm]

theorem mix_coords (t : ℝ) {v : X 3} (hv : (o.z t).2 ⬝ᵥ v = 0) :
    o.mix t (o.coords t v) = v := by
  have htail : X.tail (o.mix t (o.coords t v)) = X.tail v := by
    rw [tail_mix, coords, Mat.mv_inv_mv (o.block_det t)]
  have he : (o.z t).2 ⬝ᵥ o.mix t (o.coords t v) = (o.z t).2 ⬝ᵥ v := by
    simp [hv, mix, dotProduct_smul, B_transverse]
  rw [X.dot_tail, htail, X.dot_tail] at he
  exact X.ext_tail (mul_left_cancel₀ (o.mark.neg t).ne (add_right_cancel he)) htail

theorem mix_zero (t : ℝ) (u : X 2) : o.mix t u = 0 ↔ u = 0 := by
  constructor
  · intro h
    rw [← Mat.inv_mv_mv (o.block_det t) u, ← tail_mix, h]
    simp
  · rintro rfl
    simp [mix]

theorem diff_B (i : Fin 2) : Differentiable ℝ (o.B · i) :=
  fun t => (o.mark.deriv_slow i t).differentiableAt.fst

theorem diff_coords {v : ℝ → X 3} {t : ℝ} (hv : DifferentiableAt ℝ v t) :
    DifferentiableAt ℝ (fun s => o.coords s (v s)) t := by
  have hb : DifferentiableAt ℝ o.block t := by
    unfold block
    exact differentiableAt_pi.mpr fun j =>
      differentiableAt_pi.mpr fun i => differentiableAt_pi.mp (o.diff_B i t) _
  have hi := ((Mat.smoothAt_inv (o.block_det t)).differentiableAt (by decide)).comp t hb
  have ht : DifferentiableAt ℝ (fun s => X.tail (v s)) t :=
    differentiableAt_pi.mpr fun i => differentiableAt_pi.mp hv _
  exact (Mat.smooth_mv.differentiable (by decide) _).comp t (hi.prodMk ht)

def R (a : ℝ) : X 3 →ₗ[ℝ] X 2 where
  toFun p i := exp (o.b i * a) * (p ⬝ᵥ o.B a i)
  map_add' _ _ := by funext; simp [add_dotProduct, mul_add]
  map_smul' _ _ := by funext; simp [smul_dotProduct, mul_left_comm]

theorem R_zero (a : ℝ) (p : X 3) :
    o.R a p = 0 ↔ ∃ r : ℝ, p = r • (o.ray a).2 := by
  let z := (o.z a).2
  change _ ↔ ∃ r : ℝ, p = r • exp (-o.κ * a) • z
  constructor
  · intro h
    have hB i : p ⬝ᵥ o.B a i = 0 :=
      (mul_eq_zero.mp (congrFun h i)).resolve_left (exp_ne_zero _)
    let c := (z ⬝ᵥ p) / (z ⬝ᵥ z)
    let v := p - c • z
    have ne : z ⬝ᵥ z ≠ 0 := dotProduct_self_eq_zero.not.mpr (o.mark.ne a)
    have hz : z ⬝ᵥ v = 0 := by
      rw [dotProduct_sub, dotProduct_smul, smul_eq_mul, div_mul_cancel₀ _ ne, sub_self]
    have hp : p ⬝ᵥ v = 0 := by
      rw [← o.mix_coords a hz]
      simp [mix, dotProduct_smul, hB]
    refine ⟨c / exp (-o.κ * a), ?_⟩
    rw [smul_smul, div_mul_cancel₀ _ (exp_ne_zero _)]
    apply sub_eq_zero.mp
    apply dotProduct_self_eq_zero.mp
    rw [sub_dotProduct, smul_dotProduct, hp, hz, smul_zero, sub_self]
  · rintro ⟨r, rfl⟩
    funext i
    change _ * (_ ⬝ᵥ o.B a i) = 0
    rw [smul_dotProduct, smul_dotProduct, B_transverse, smul_zero, smul_zero, mul_zero]

/-- Time-normalized Gram form as an operator. -/
def gram (t : ℝ) (u : X 2) : X 2 := fun i =>
  (o.pulse t)⁻¹ * (o.g (o.x t)).slice.bil (o.B t i) (o.mix t u)

theorem mix_smul (t r : ℝ) (u : X 2) : o.mix t (r • u) = r • o.mix t u := by
  simp [mix, smul_smul]

theorem gram_smul (t r : ℝ) (u : X 2) : o.gram t (r • u) = r • o.gram t u := by
  funext
  simp [gram, mix_smul, mul_left_comm]

theorem gram_zero (t : ℝ) : o.gram t 0 = 0 := by
  simpa only [zero_smul] using o.gram_smul t 0 0

theorem gram_dot (t : ℝ) (v u : X 2) :
    v ⬝ᵥ o.gram t u = (o.pulse t)⁻¹ * (o.g (o.x t)).slice.bil (o.mix t v) (o.mix t u) := by
  rw [mix]
  simp [gram, dotProduct, Fin.sum_univ_two, Mat.bil_add_left, mul_add, mul_left_comm]

theorem gram_pos (t : ℝ) {u : X 2} (hu : u ≠ 0) : 0 < u ⬝ᵥ o.gram t u := by
  rw [gram_dot]
  exact mul_pos (inv_pos.mpr (o.pulse_pos t))
    ((o.good t).temporal.slice_posDef.pos _ ((o.mix_zero t u).not.mpr hu))

theorem periodic_gram : Function.Periodic o.gram o.L := by
  intro t
  have hb : o.B (t + o.L) = o.B t := by
    funext i
    rw [B, o.mark.periodic_slow i t, B]
  have hm : o.g (o.x (t + o.L)) = _ := o.periodic_metric t
  funext u i
  rw [gram, gram, mix, mix, hb, o.periodic_pulse t, hm]
  rfl

theorem continuous_gram : Continuous (fun p : ℝ × X 2 => o.gram p.1 p.2) := by
  have hb (i) : Continuous (fun p : ℝ × X 2 => o.B p.1 i) :=
    (o.diff_B i).continuous.comp continuous_fst
  have hm : Continuous (fun p : ℝ × X 2 => o.mix p.1 p.2) := by
    unfold mix
    exact continuous_finsetSum _ (fun i _ => (continuous_apply i |>.comp continuous_snd).smul (hb i))
  have hs : Continuous (fun p : ℝ × X 2 => (o.g (o.x p.1)).slice) :=
    continuous_pi fun i => continuous_pi fun j =>
      (continuous_apply j.succ).comp
        ((continuous_apply i.succ).comp (o.continuous_metric.comp continuous_fst))
  exact continuous_pi fun i =>
    ((o.continuous_pulse.inv₀ (fun t => (o.pulse_pos t).ne')).comp continuous_fst).mul
      (Mat.smooth_bil.continuous.comp (hs.prodMk ((hb i).prodMk hm)))

end OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Echo.Optic
