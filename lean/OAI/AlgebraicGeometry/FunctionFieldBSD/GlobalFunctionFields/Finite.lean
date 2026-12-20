module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.GlobalFunctionFields.Facts
import OAI.AlgebraicGeometry.FunctionFieldBSD.GlobalFunctionFields.Cover
import Mathlib.FieldTheory.Finite.GaloisField

/-! # Places of degree in a given range -/

@[expose] public section
noncomputable section
open _root_.AlgebraicGeometry

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Base

variable {B : Base}

lemma _root_.OAI.AlgebraicGeometry.FunctionFieldBSD.finite_abs_hom
    {k l : Type} [Field k] [Field l] [Finite k] [Finite l]
    (p : ℕ) [Fact p.Prime] [CharP k p] [CharP l p] {m n : ℕ}
    (hk : Nat.card k = p ^ m) (hl : Nat.card l = p ^ n) :
    (Nonempty (k →+* l) ↔ m ∣ n) ∧ (m ∣ n → Nat.card (k →+* l) = m) := by
  let := ZMod.algebra k p
  let := ZMod.algebra l p
  have h (K : Type) [Field K] [Finite K] [Algebra (ZMod p) K]
      (d : ℕ) (e : Nat.card K = p ^ d) : d = Module.finrank (ZMod p) K := by
    have : Module.Finite (ZMod p) K := Module.Finite.of_finite
    apply (pow_right_strictMono₀ (Fact.out : p.Prime).one_lt).injective
    beta_reduce
    rw [← e]
    simpa [Nat.card_eq_fintype_card,ZMod.card] using
      (Module.natCard_eq_pow_finrank (K := ZMod p) (V := K))
  let equiv : (k →+* l) ≃ (k →ₐ[ZMod p] l) := {
    toFun f := ⟨f, fun r => DFunLike.congr_fun
      (Subsingleton.elim (f.comp (algebraMap (ZMod p) k)) (algebraMap (ZMod p) l)) r⟩
    invFun := AlgHom.toRingHom
    left_inv _ := rfl
    right_inv _ := rfl
  }
  rw [equiv.nonempty_congr, Nat.card_congr equiv, h k m hk, h l n hl]
  exact ⟨FiniteField.nonempty_algHom_iff_finrank_dvd,
    FiniteField.natCard_algHom_of_finrank_dvd⟩


lemma finite_V_le (B : Base) (n : ℕ) : {v : B.V | v.deg ≤ n}.Finite := by
  let L := GaloisField B.p n.factorial
  have := B.finite_pt L
  have hL : Nat.card L = B.p ^ n.factorial :=
    GaloisField.card _ _ (Nat.factorial_ne_zero _)
  refine ((Set.finite_range (fun a : B.X.pt L => a.support)).preimage
    (show Function.Injective V.x from fun _ _ => V.ext).injOn).subset ?_
  intro v hv
  obtain ⟨f⟩ := (finite_abs_hom B.p (k := v.k) v.q_eq hL).1.mpr
    (Nat.dvd_factorial v.deg_pos hv)
  exact ⟨v.pt.map f, (v.pt.support_map f).trans v.support_pt⟩

lemma high_V (B : Base) (U : B.X.Opens) (h : (U : Set B.X).Nonempty) (n : ℕ) :
    ∃ v : B.V, v.x ∈ U ∧ n < v.deg := by
  let z := ⋃ v ∈ {v : B.V | v.deg ≤ n}, ({v.x} : Set B.X)
  have hg : genericPoint B.X ∈ (U : Set B.X) \ z := by
    refine ⟨((genericPoint_spec B.X).mem_open_set_iff U.isOpen).mpr (by rwa [Set.univ_inter]), ?_⟩
    rw [Set.mem_iUnion₂]
    rintro ⟨v,-,hv⟩
    exact (B.closed_iff _).mp v.closed (Eq.symm hv)
  have hz : IsClosed z := (B.finite_V_le n).isClosed_biUnion fun v _ => v.closed
  obtain ⟨x,⟨hx,hz⟩,hc⟩ := nonempty_inter_closedPoints ⟨_,hg⟩ (U.isOpen.sdiff hz).isLocallyClosed
  refine ⟨⟨x,hc⟩,hx,?_⟩
  exact lt_of_not_ge fun h => hz (Set.mem_iUnion₂.mpr ⟨⟨x,hc⟩,h,rfl⟩)

end OAI.AlgebraicGeometry.FunctionFieldBSD.Base
