module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.LaurentJets.MerAlgebra
public import OAI.AlgebraicGeometry.FunctionFieldBSD.Gerbes.PiTensor

/-!
# Meromorphic tensors
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Panel

open _root_.AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence Surf BFlag

variable {k : Type} [Field k] [IsAlgClosed k] {d : ℕ} (P : Panel k d) {n : ℕ}


open Scheme Jet MatrixApprox

variable [ExpansionLaw]

section

variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

lemma mer_tensor {E : (P.D n).TB I} {F : (P.D n).TB J} {u v}
    (hu : u ∈ P.mer E) (hv : v ∈ P.mer F) : tVec u v ∈ P.mer (E.tensor F) := by
  obtain ⟨a,r,hr,er⟩ := P.mem_mer_iff.mp hu
  obtain ⟨b,s,hs,es⟩ := P.mem_mer_iff.mp hv
  have h := hr.tensor hs
  rw [TB.tensor_twist, ← pow_add, ← Nat.mul_add] at h
  refine P.mem_mer_iff.mpr ⟨_, _, h, fun i ↦ ?_⟩
  rw [tVec_apply, tVec_apply, map_mul, er, es, pow_add]
  exact mul_mul_mul_comm ..

end

lemma mer_tprod {A : Type} [Fintype A] [DecidableEq A]
    {I : A → Type} [∀ a, Fintype (I a)] [∀ a, DecidableEq (I a)]
    {E : ∀ a, (P.D n).TB (I a)} {v : ∀ a, I a → Jet k (Mark d) n}
    (h : ∀ a, v a ∈ P.mer (E a)) : piKVec v ∈ P.mer (TB.tprod E) := by
  choose m r hr er using fun a ↦ P.mem_mer_iff.mp (h a)
  have e := TB.reg_tprod hr
  rw [TB.tprod_twist, Finset.prod_pow_eq_pow_sum, ← Finset.mul_sum] at e
  refine P.mem_mer_iff.mpr ⟨_, _, e, fun i ↦ ?_⟩
  simp only [piKVec_apply, map_prod, er, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]

end OAI.AlgebraicGeometry.FunctionFieldBSD.Panel
