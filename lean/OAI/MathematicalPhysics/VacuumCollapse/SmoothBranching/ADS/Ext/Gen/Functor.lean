module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Gen.Core

/-!
# Naturality of plane response rows

Covectors, polarization bases and response rows map along field
extensions. In particular calibration against real rows only need be
done in the real domain: one can map results through complexification.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Gen.Functor

set_option autoImplicit false

public section

open SW.Rosen
open scoped Matrix

variable {R S σ : Type} [Field R] [Field S]
variable (φ : R →+* S)
variable (Γ G E : M2 R)

theorem map_vec (x : R) (y : V2 R) (z : R) :
    φ ∘ vec x y z = vec (φ x) (φ ∘ y) (φ z) := by
  funext i
  fin_cases i <;> rfl

private theorem map_zeroV : φ ∘ (0 : V2 R) = 0 :=
  funext fun _ => map_zero φ

theorem map_metric : (metric Γ).map φ = metric (Γ.map φ) := by
  refine Matrix.ext fun i =>
    congrFun (show φ ∘ metric Γ i = metric (Γ.map φ) i from ?_)
  fin_cases i
  · simpa only [map_zero, map_zeroV, map_neg, map_one] using! map_vec φ 0 0 (-1)
  · simpa only [map_zero] using! map_vec φ 0 (Γ 0) 0
  · simpa only [map_zero] using! map_vec φ 0 (Γ 1) 0
  · simpa only [map_zero, map_zeroV, map_neg, map_one] using! map_vec φ (-1) 0 0

theorem map_gauge (z : R) : φ ∘ gauge z = gauge (φ z) := by
  rw [gauge, map_vec, map_zeroV, map_zero]
  rfl

private theorem map_vec2 (x : V2 R) :
    φ ∘ (Γ *ᵥ x) = Γ.map φ *ᵥ φ ∘ x :=
  funext (φ.map_mulVec Γ x)

theorem map_stretch (x : V2 R) :
    φ (stretch Γ x) = stretch (Γ.map φ) (φ ∘ x) := by
  rw [stretch, φ.map_dotProduct, map_vec2]
  rfl

theorem map_co (x : V2 R) (i) :
    φ ∘ co Γ E x i = co (Γ.map φ) (E.map φ) (φ ∘ x) i := by
  simp only [co, map_vec, map_zero, map_vec2, φ.map_dotProduct]
  rfl

theorem map_pols (c : Fin 2 → SW.Vec R) (j) :
    (SW.pols c j).map φ = SW.pols (fun i => φ ∘ c i) j := by
  ext i k
  unfold SW.pols
  split
  · simp only [Matrix.map_apply, Matrix.sub_apply, Matrix.vecMulVec_apply, map_sub, map_mul,
      Function.comp_apply]
  · simp only [EE.sym, Matrix.map_apply, Matrix.of_apply, map_add, map_mul, Function.comp_apply]

variable (t : σ → V2 R)

theorem map_pol (x : V2 R) (j) :
    (pol Γ E x j).map φ = pol (Γ.map φ) (E.map φ) (φ ∘ x) j := by
  simp only [pol, map_pols, map_co]

theorem map_basis (k) (i) :
    (basis Γ E t k i).map φ = basis (Γ.map φ) (E.map φ) (fun i => φ ∘ t i) k i :=
  map_pol φ Γ E (t i) (k i)

variable [CharZero R] [CharZero S]

theorem map_omega (x : V2 R) :
    φ (SW.Rosen.omega G x) = SW.Rosen.omega (G.map φ) (φ ∘ x) := by
  simp only [SW.Rosen.omega, map_mul, EE.map_half, φ.map_dotProduct, map_vec2]

theorem map_mom (x : V2 R) (c) :
    φ ∘ mom G x c = mom (G.map φ) (φ ∘ x) (φ c) := by
  have h (v : SW.Vec R) : φ ∘ (c • v) = φ c • (φ ∘ v) :=
    funext fun i => map_mul φ c (v i)
  simp only [mom, h, map_vec, map_one, map_omega]

variable (w : σ → R)

theorem map_momenta (i) :
    φ ∘ momenta G t w i = momenta (G.map φ) (fun i => φ ∘ t i) (φ ∘ w) i :=
  map_mom φ G (t i) (w i)

variable (L : Finset σ)

theorem map :
    Tree.Map φ L (metric Γ) (metric (Γ.map φ))
      (momenta G t w) (momenta (G.map φ) (fun i => φ ∘ t i) (φ ∘ w)) :=
  ⟨map_metric φ Γ, fun i _ => map_momenta φ G t w i⟩

variable [Finite σ] [Tree.Theory]

theorem map_row (k) :
    φ (row Γ G E t w L k) = row (Γ.map φ) (G.map φ) (E.map φ)
      (fun i => φ ∘ t i) (φ ∘ w) L k :=
  (map φ Γ G t w L).amp (fun i _ => map_basis φ Γ E t k i)

theorem map_opticRow (k) (hc : 2 ≤ L.card) :
    φ (opticRow Γ G E t w L k) = opticRow (Γ.map φ) (G.map φ) (E.map φ)
      (fun i => φ ∘ t i) (φ ∘ w) L k :=
  (map φ Γ G t w L).optic (fun i _ => map_basis φ Γ E t k i)
    (show φ ∘ gauge 1 = gauge 1 by rw [map_gauge, map_one]) hc

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Gen.Functor
