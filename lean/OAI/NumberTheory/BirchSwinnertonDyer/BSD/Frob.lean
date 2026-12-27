module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.LocalGalois
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FPlace.Fiber
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CyclicInertia
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CommonEulerDefs
public import Mathlib.LinearAlgebra.Charpoly.ToMatrix

/-!
# The characteristic polynomial of Frobenius at a finite place

We use the fixed prolongation and Frobenius lift of `OAI.NumberTheory.BirchSwinnertonDyer.BSD.LocalGalois`.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD

variable {K : Type} [Field K] [NumberField K] [Places K]

/-- Geometric (if `geo = true`) or arithmetic (if `geo = false`) Frobenius. -/
def FPlace.frob (v : FPlace K) (geo : Bool) : Subgroup.normalizer (v.inertia : Set (GalAbs K)) :=
  let a : Subgroup.normalizer (v.inertia : Set (GalAbs K)) := ⟨v.arithFrob, v.arithFrob_mem_normalizer⟩
  if geo then a⁻¹ else a

@[simp] theorem FPlace.frob_true (v : FPlace K) :
    (v.frob true : GalAbs K) = v.arithFrob⁻¹ := rfl

@[simp] theorem FPlace.frob_false (v : FPlace K) :
    (v.frob false : GalAbs K) = v.arithFrob := rfl

namespace Common

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V]
  (geo : Bool) (ρ : Representation k (GalAbs K) V) (v : FPlace K)

/-- Frobenius acting on the inertia invariants. -/
def frobOp : Module.End k (inertiaSpace ρ v.inertia) :=
  inertiaRep ρ _ (v.frob geo)

@[simp] theorem frobOp_apply (x : inertiaSpace ρ v.inertia) :
    (frobOp geo ρ v x : V) = ρ (v.frob geo) x := rfl

open scoped Classical in
/-- Characteristic polynomial of Frobenius on the inertia invariants.
Set to `1` when that space is infinite dimensional. -/
def frobPoly : Polynomial k :=
  if _ : FiniteDimensional k (inertiaSpace ρ v.inertia)
  then (frobOp geo ρ v).charpoly else 1

variable [FiniteDimensional k V]

theorem frobPoly_eq : frobPoly geo ρ v = (frobOp geo ρ v).charpoly :=
  by rw [frobPoly, _root_.dite_eq_left (by infer_instance)]

theorem frobPoly_monic : (frobPoly geo ρ v).Monic := by
  rw [frobPoly_eq]
  exact LinearMap.charpoly_monic _

theorem frobPoly_natDegree_le :
    (frobPoly geo ρ v).natDegree ≤ Module.finrank k V := by
  rw [frobPoly_eq, LinearMap.charpoly_natDegree]
  exact Submodule.finrank_le _

theorem frobPoly_unramified (h : v.inertia ≤ ρ.ker) :
    frobPoly geo ρ v = (ρ (v.frob geo)).charpoly := by
  let e : inertiaSpace ρ v.inertia ≃ₗ[k] V :=
    { (inertiaSpace ρ v.inertia).subtype with
      invFun := fun x => ⟨x, fun g => DFunLike.congr_fun (h g.2) x⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have he : ρ (v.frob geo) = e.conj (frobOp geo ρ v) := by ext; rfl
  rw [frobPoly_eq, he, LinearEquiv.charpoly_conj]

end Common
end BSD

namespace BSD.Common.Euler

variable {K : Type} [Field K] [NumberField K] [Places K]

instance : Base (FPlace K) where
  q := FPlace.q
  one_lt := FPlace.one_lt_q
  summable {x} hx := by
    rw [← (Equiv.sigmaFiberEquiv (FPlace.below ℚ)).summable_iff]
    rw [summable_sigma_of_nonneg (by intro; unfold Function.comp; positivity)]
    refine ⟨fun _ => (hasSum_fintype _).summable, ?_⟩
    change Summable (fun v : FPlace ℚ =>
      ∑' w : {w : FPlace K // w.below ℚ = v}, (w.val.q : ℝ) ^ (-x))
    have h : Summable (fun v : FPlace ℚ => (v.q : ℝ) ^ (-x)) :=
      Base.summable (ι := Nat.Primes) hx
    refine Summable.of_nonneg_of_le (fun v => tsum_nonneg (by intro; positivity)) ?_
      (h.mul_left (Module.finrank ℚ K : ℝ))
    intro v
    rw [tsum_fintype]
    apply le_trans _ (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (v.card_fiber_le K)) (by positivity))
    rw [← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
    exact Finset.sum_le_sum (fun w _ => Real.rpow_le_rpow_of_nonpos
      (Nat.cast_pos.mpr v.q_pos)
      (Nat.cast_le.mpr (by simpa [w.prop] using w.val.q_below_le ℚ)) (by linarith))

theorem q_fPlace (v : FPlace K) : q v = v.q := rfl

end BSD.Common.Euler

end OAI.NumberTheory.BirchSwinnertonDyer
