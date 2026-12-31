module

public import OAI.LinearAlgebra.Langlands.PointedCone.ConeInterior
public import Mathlib.Topology.Algebra.Module.Basic
public import Mathlib.Topology.Algebra.Ring.Real

/-!
# Algebraic interior on finite-dimensional slices
-/

@[expose] public section

namespace OAI.LinearAlgebra.Langlands.PointedCone
open scoped _root_.PointedCone
open Langlands
open Filter Topology
variable {X : Type*} [AddCommGroup X] [Module ℝ X] {C : PointedCone ℝ X} {x : X}

lemma eventually_algInterior (hx : x ∈ C.algInterior) (y : X) :
    ∀ᶠ t : ℝ in 𝓝 (0:ℝ), x + t • y ∈ C.algInterior := by
  have pos (z : X) : ∀ᶠ t : ℝ in 𝓝 (0:ℝ), 0 < t → x + t • z ∈ C.algInterior := by
    obtain ⟨r,hr,h⟩ := hx z
    filter_upwards [gt_mem_nhds (inv_pos.mpr hr)] with t ht ht'
    have e := absorb_strict hx h ((lt_inv_comm₀ ht' hr).mp ht)
    simpa [smul_add,ht'.ne'] using C.algInterior.smul_mem ht' e
  have neg : Tendsto Neg.neg (𝓝 (0:ℝ)) (𝓝 0) := by simpa using continuous_neg.tendsto (0:ℝ)
  filter_upwards [pos y,neg.eventually (pos (-y))] with t p q
  rcases lt_trichotomy 0 t with h | h | h
  · exact p h
  · simpa [←h]
  · simpa using q (neg_pos.mpr h)


lemma open_algInterior {ι : Type*} [Finite ι] (f : (ι → ℝ) →ₗ[ℝ] X) :
    IsOpen {v | f v ∈ C.algInterior} := by
  classical
  let := Fintype.ofFinite ι
  rw [isOpen_iff_mem_nhds]
  intro x hx
  let u := (Fintype.card ι : ℝ)+1
  have hu : 0 < u := by unfold u; exact add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) zero_lt_one
  let a := u⁻¹ • f x
  have ha : a ∈ C.algInterior := C.algInterior.smul_mem (inv_pos.mpr hu) hx
  have step (i : ι) : ∀ᶠ y in 𝓝 x, a + f (Pi.single i ((y-x) i)) ∈ C := by
    have t : Tendsto (fun y => (y-x) i) (𝓝 x) (𝓝 0) := by
      have c : Continuous (fun y => (y - x) i) := by fun_prop
      simpa using c.tendsto x
    filter_upwards [t.eventually (eventually_algInterior ha (f (Pi.single i 1)))] with y h
    apply mem_of_mem_algInterior
    have e (c : ℝ) : c • (Pi.single i 1 : ι → ℝ) = Pi.single i c := by
      ext j; by_cases h : j = i <;> simp [h]
    simpa only [← map_smul, e] using h
  filter_upwards [eventually_all.mpr step] with y h
  have r := add_mem_algInterior ha (C.sum_mem (t := Finset.univ) (fun i _ => h i))
  rw [Finset.sum_add_distrib, ← map_sum, ← add_assoc] at r

  have h1 : a + ∑ _i : ι, a = f x := by
    have e : u • a = f x := smul_inv_smul₀ hu.ne' _
    simpa [u,Nat.cast_smul_eq_nsmul,add_smul,add_comm] using e
  have h2 : ∑ i : ι, Pi.single i ((y-x) i) = y-x := by
    ext; simp [Finset.sum_apply, Pi.single_apply]
  rwa [h1,h2,map_sub,add_sub_cancel] at r

end OAI.LinearAlgebra.Langlands.PointedCone

