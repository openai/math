module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Pin.Cell.Kernel

/-!
# Weights for a pencil
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open BSD.Common AlgebraicGeometry CategoryTheory Limits

namespace BSD.P6.Spray.Pin

open BSD.Plate Filter Topology
open scoped Analytic

variable {k : Type} [Field k] {X Y Z B : QP k} {v : k →+* ℂ}

namespace Cell
open AlgebraicGeometry Sch QP

variable {S : Type} [CommRing S] {a : k →+* S} {j : Y ⟶ ga k}

variable {ι : Type} [Fintype ι]

lemma exists_dual_func (f : ι → Y.space.Func) (d : Module.Dual k (ι → k)) :
    ∃ g, ∀ x : Y.space.pt (.id k),
      Y.space.eval x g = d (fun i => Y.space.eval x (f i)) := by
  classical
  refine ⟨∑ i, f i * algebraMap k _ (d (Pi.single i 1)), fun x => ?_⟩
  simp only [map_sum,map_mul,eval_algebraMap,RingHom.id_apply]
  conv_rhs => rw [← Finset.univ_sum_single (fun i => Y.space.eval x (f i)), map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← smul_eq_mul, ← map_smul]
  congr 1; ext j; by_cases i = j <;> simp [*,eq_comm]

lemma slot_decompose [Y.space.Aff] (H : (Y.space.prod Y.space).Func) :
    ∃ (ι : Type) (_ : Fintype ι) (l r : ι → Y.space.Func),
      ∀ z, slot z H = ∑ i, l i * algebraMap k _ (Y.space.eval z (r i)) := by
  let e := prodFuncEquiv Y.space Y.space
  obtain ⟨S,hS⟩ := TensorProduct.exists_finset (e H)
  refine ⟨S, inferInstance, fun i => i.val.1, fun i => i.val.2, fun z => ?_⟩
  rw [← e.symm_apply_apply H,hS,map_sum,map_sum,← Finset.sum_attach]

  refine Finset.sum_congr rfl fun i _ => ?_
  rw [prodFuncEquiv_symm_tmul]
  apply func_ext
  intro _ _ a x
  simp
  rw [← Y.space.eval_map_apply a (g := a) (f := RingHom.id k) rfl]
  rfl


structure Weights (D : Kernel j) (n : ℕ) where
  F : Finset (Y.space.pt (.id k))
  w : Y.space.pt (.id k) → k
  ne : ∀ z ∈ F, w z ≠ 0
  res : ∀ z ∈ F, D.residue z ≠ 0
  moment : ∀ m < n, ∑ z ∈ F, slot z D.H * algebraMap k _ (w z * val j z ^ m) = 0

namespace Weights

variable {n : ℕ} {D : Kernel j} (W : Weights D n)

def Vanish (g : Y.space.Func) := ∀ z ∈ W.F, Y.space.eval z g = 0

def denom (g : Y.space.Func) :=
  ∑ z ∈ W.F, algebraMap k _ (W.w z) * D.q z g

lemma cross {g h} (hg : W.Vanish g) (hh : W.Vanish h) :
    g * W.denom h = h * W.denom g := by
  simp only [denom,Finset.mul_sum]
  refine Finset.sum_congr rfl fun z hz => ?_
  have e := D.cross z g h
  rw [subAt_self z _ (hg z hz), subAt_self z _ (hh z hz)] at e
  rw [mul_left_comm,e,mul_left_comm]


variable [Y.space.Aff]

lemma denom_derivative {g} (hg : W.Vanish g) {z} (hz : z ∈ W.F) (t : Y.space.Tangent z) :
    Y.space.eval z (W.denom g) * dval j z t =
      W.w z * D.residue z * Y.space.deval z g t := by
  simp only [denom, map_sum,map_mul,eval_algebraMap,RingHom.id_apply]
  rw [Finset.sum_eq_single_of_mem z hz, mul_assoc, D.derivative, mul_assoc]
  intro x hx ne
  rw [D.off z x (Ne.symm ne) g (hg z hz) (hg x hx), mul_zero]

lemma exists_denom_ne (hy : Y.Dim 1) {z} (hz : z ∈ W.F) :
    ∃ g, W.Vanish g ∧ Y.space.eval z (W.denom g) ≠ 0 := by
  obtain ⟨g,hg,t,ht⟩ := separate_derivative hy z W.F
  refine ⟨g,hg,fun h => mul_ne_zero (mul_ne_zero (W.ne z hz) (W.res z hz)) ht ?_⟩
  rw [← W.denom_derivative hg hz, h, zero_mul]

lemma pair (hy : Y.Dim 1) [IsDomain S] (x : Y.space.pt a) :
    ∃ g, W.Vanish g ∧ (Y.space.eval x g ≠ 0 ∨ Y.space.eval x (W.denom g) ≠ 0) := by
  by_cases ne : ∀ z ∈ W.F, x ≠ Y.space.map a rfl z
  · obtain ⟨g,hg,h⟩ := separate_finite x W.F ne
    exact ⟨g,hg,.inl h⟩
  push Not at ne
  obtain ⟨z,hz,rfl⟩ := ne
  obtain ⟨g,hg,h⟩ := W.exists_denom_ne hy hz
  exact ⟨g,hg,.inr (by simpa)⟩

end Weights
end Cell
end BSD.P6.Spray.Pin

end OAI.NumberTheory.BirchSwinnertonDyer
