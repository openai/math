module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Keyway.KeywayTxn

/-!
# Lustre of a dyad

Real frame normalized by a Gram very close to identity; elementary
valuation bounds, including the price of polarized stencil coefficients.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Keyway

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Dict
open scoped Matrix

variable [Zoom]

open Gen

structure Lustre (Γ G E : M2 K) : Prop where
  inv : Γ * G = 1
  pol : E * Eᵀ = G
  close : High 0 (G - 1)

namespace Lustre

variable {Γ G E : M2 K} (h : Lustre Γ G E)
include h

theorem upper : Price 0 G := by simpa only [sub_add_cancel] using h.close.price.add Price.one

theorem diag (j) : Low 0 (G j j) := by
  have e : High 0 (G j j - 1) := by simpa using (h.close.apply j).apply j
  simpa only [add_sub_cancel] using ExactPrice.one.low.add e

theorem off : High 0 (G 0 1) := by simpa using (h.close.apply 0).apply 1

theorem det : ExactPrice 0 G.det := by
  refine ⟨by simpa using h.upper.detZ, ?_⟩
  rw [Matrix.det_fin_two]
  simpa only [zero_add] using ((h.diag 0).mul (h.diag 1)).sub (h.off.mul_price (h.upper 1 0))

theorem lower : Price 0 Γ := by
  rw [← Matrix.inv_eq_left_inv h.inv]
  simpa using h.upper.matrix_invZ h.det.low

theorem basis : Price 0 E := by
  intro i j
  have e : G i i = E i 0 * E i 0 + E i 1 * E i 1 := by
    rw [← h.pol]
    exact Fin.sum_univ_two (fun j => E i j * E i j)
  refine ((h.upper i i).add Price.one).of_abs_le ?_
  rw [e]
  refine le_trans (abs_le.mpr ?_) (le_abs_self _)
  have z : E i j * E i j ≤ E i 0 * E i 0 + E i 1 * E i 1 := by
    fin_cases j
    · exact le_add_of_nonneg_right (mul_self_nonneg _)
    · exact le_add_of_nonneg_left (mul_self_nonneg _)
  constructor <;> linarith [sq_nonneg (E i j),sq_nonneg (E i j + 1),sq_nonneg (E i j - 1)]

variable {d : V2 K} (p : Price 0 d)
include p

theorem stretch_price : Price 0 (Gen.stretch G d) := by
  have u : Price 0 (G *ᵥ d) := by simpa using h.upper.mulVec p
  exact Price.sum (s := Finset.univ) fun j _ => by simpa using (p j).mul (u j)

variable (e : Low 0 (d 0))
include e

theorem stretch : ExactPrice 0 (Gen.stretch G d) := by
  refine ⟨h.stretch_price p,?_⟩
  have i : Low 0 (d ⬝ᵥ d) := by
    rw [dotProduct,Fin.sum_univ_two]
    have l : Low 0 (d 0 * d 0) := by simpa using e.mul e
    exact l.of_abs_le (by
      rw [abs_of_nonneg (mul_self_nonneg _)]
      exact (le_add_of_nonneg_right (mul_self_nonneg _)).trans (le_abs_self _))
  rw [← add_sub_cancel (d ⬝ᵥ d) (Gen.stretch G d)]
  apply i.add
  rw [Gen.stretch, ← dotProduct_sub]
  rw [show G *ᵥ d - d = (G - 1) *ᵥ d by rw [Matrix.sub_mulVec, Matrix.one_mulVec]]
  apply High.sum
  intro j _
  have s : High 0 (((G-1) *ᵥ d) j) := by
    change High 0 (∑ k, (G-1) j k * d k)
    apply High.sum
    intro k _
    simpa only [zero_add] using ((h.close.apply j).apply k).mul_price (p k)
  simpa using (p j).mul_high s

theorem lens {yaw : ℝ} (hy : 0 < yaw) {a} (pa : Price 0 a) :
    Synth.Lens 0 yaw Γ G E a d where
  inverse := h.inv
  frame := h.pol
  ne := (h.stretch p e).low.ne_zero
  nonneg := le_rfl
  gap := by simpa using hy
  gamma := by simpa using h.lower
  upper := by simpa using h.upper
  basis := by simpa using h.basis
  base := by simpa using pa
  dir := by simpa using p
  inv_stretch := (h.stretch p e).low.inv

theorem turn : Price 0 (Gen.turn G E d) := by
  have r : Price 0 (Gen.rot E d) := by
    have t : Price 0 Eᵀ := fun i j => h.basis _ _
    have v : Price 0 (Eᵀ *ᵥ d) := by simpa using t.mulVec p
    intro i j
    fin_cases i <;> fin_cases j
    · exact v 0
    · exact (v 1).neg
    · exact v 1
    · exact v 0
  simpa [Gen.turn] using (h.stretch p e).low.inv.smul (r.mul r)

variable {σ : Type} [Fintype σ]

theorem spin (k : Word σ) : Price 0 (Synth.spin G E d k) := by
  simpa [Synth.spin] using Price.prod (s := Finset.univ) (fun i _ => h.turn p e (k i) 0)

theorem physical (u w) (k : Word σ) : Price 0 (Synth.physical u w G E d k) := by
  unfold Synth.physical
  exact (((Price.real _).mul (h.stretch p e).low.inv).mul (h.spin p e k)).mono (by simp)

theorem optical [DecidableEq σ] (I u w r) (k : Word σ) :
    Price 0 (Synth.optical I u w r G E d k) := by
  unfold Synth.optical
  exact (((Price.real _).mul (h.stretch_price p)).mul (h.spin p e k)).mono (by simp)

end Lustre

variable [Request] [Design] [Forecast] [Pen.Press] [Head.Flute]

open Geo Head

namespace Screen

variable {i : Issue}

abbrev perch (x : Screen i) := x.skin.perch x.h

theorem Bright.lustre [Camera] [Heads] {x : Screen i} (h : x.Bright) {z}
    (hz : z ∈ x.s.D) :
    Lustre (x.perch.lower (x.p.a z)) (x.b.gInv x.h (x.p.a z)) (x.perch.frame (x.p.a z)) where
  inv := by
    have b := (h.good.ready hz).inv
    rw [h.pass.lower,h.pass.upper, ← Matrix.map_mul] at b
    apply Matrix.ext
    intro i j
    apply (algebraMap K KC).injective
    rw [Matrix.one_apply, apply_ite (algebraMap K KC), map_one,map_zero, ← Matrix.one_apply]
    exact congrFun (congrFun b i) j
  pol := rfl
  close := (h.well.screen _ _ (h.lit hz)).high (by eprice [i.y.pos])

end Screen

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Keyway
