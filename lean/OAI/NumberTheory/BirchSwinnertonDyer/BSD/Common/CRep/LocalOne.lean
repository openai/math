module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.PTBounds
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.LocalEuler
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.ArchSign
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FieldProduct
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.ByPlace

/-! # Aggregate local term: combining local Euler identities via the product formula. -/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep
open _root_.CategoryTheory CategoryTheory Function

/-! ## The aggregate local term -/

section
variable {K : Type} [Field K] [NumberField K] [Places K]
    {S : Finset Nat.Primes} {n : ℕ}

lemma place_formula [NeZero n] (v : Place K)
    (M : CRep ℤ (GalAbs v.Completion)) [Finite M] [DiscreteTopology M]
    (k : KilledBy n M) :
    (Nat.card (M.H 1) : ℝ) * ‖(Nat.card M : v.Completion)‖ ^ v.localDegree =
      Nat.card (M.H 0) * Nat.card ((M.cartier (muRep v.Completion n)).H 0) := by
  cases v with
  | finite v =>
    have h := (eulerLocal v.p (F := v.Completion) M)
    rw [card_H_local_two M k] at h
    exact (mul_comm _ _).trans h.symm
  | infinite v =>
    have hn : ‖(Nat.card M : v.Completion)‖ = Nat.card M := by
      rw [← v.norm_complexCompletion, map_natCast, Complex.norm_natCast]
    change ‖(Nat.card M : (Place.infinite v).Completion)‖ = _ at hn
    rw [hn]
    exact_mod_cast card_H_one_arch v M k

private lemma prod_norm [Fintype (SPlace K S)] (h : SupportedOn S n) :
    ∏ v : SPlace K S, ‖(n : v.val.Completion)‖ ^ v.val.localDegree = 1 := by
  let f (v : Place K) := ‖(n : v.Completion)‖ ^ v.localDegree
  have hp : finprod f = 1 := by
    simpa [f] using Place.product_formula (show (n : K) ≠ 0 by exact_mod_cast h.ne_zero)
  rw [← hp, ← finprod_eq_prod_of_fintype, finprod_set_coe_eq_finprod_mem (f := f),
    finprod_mem_def]
  apply finprod_congr
  intro v
  by_cases hv : v ∈ Splaces K S
  · exact Set.mulIndicator_of_mem hv _
  rw [Set.mulIndicator_of_notMem hv]
  cases v with
  | infinite v => exact absurd trivial hv
  | finite v =>
    change 1 = ‖(n : v.Completion)‖ ^ _
    rw [norm_nat_one v (mt (h _) hv),one_pow]

variable (M : CRep ℤ (GalS K S)) [Finite M] [DiscreteTopology M]
    (r : Ref K) (hn : SupportedOn S n) (k : KilledBy n M)
include k

private lemma loc_formula (v : Place K) :
    (Nat.card ((M.loc r v).H 1) : ℝ) * ‖(Nat.card M : v.Completion)‖ ^ v.localDegree =
      Nat.card ((M.loc r v).H 0) * Nat.card (((M.cartier (muS K n hn)).loc r v).H 0) := by
  have : NeZero n := ⟨hn.ne_zero⟩
  let e : (M.cartier (muS K n hn)).loc r v ≅ (M.loc r v).cartier (muRep v.Completion n) :=
    M.resCartier (muS K n hn) (GalS.loc S r v) ≪≫
      (M.loc r v).cartierPushIso (asIso (muS.atPlace K n hn r v))
  have hc : Nat.card (((M.cartier (muS K n hn)).loc r v).H 0) = _ :=
    Nat.card_congr ((HFunctor ℤ _ 0).mapIso e).toLinearEquiv.toEquiv
  rw [hc]
  exact place_formula v _ k

lemma card_localH_one :
    Nat.card (M.localH r 1) = Nat.card (M.localH r 0) *
      Nat.card ((M.cartier (muS K n hn)).localH r 0) := by
  let := Fintype.ofFinite (SPlace K S)
  have h := Finset.prod_congr (s₁ := Finset.univ) rfl
    (fun (v : SPlace K S) _ => loc_formula M r hn k v)
  rw [Finset.prod_mul_distrib,prod_norm (k.admissible hn).supported,mul_one,
    Finset.prod_mul_distrib] at h
  rw [Nat.card_congr (M.localHEquiv r 1).toEquiv, Nat.card_congr (M.localHEquiv r 0).toEquiv,
    Nat.card_congr ((M.cartier _).localHEquiv r 0).toEquiv, Nat.card_pi, Nat.card_pi, Nat.card_pi]
  exact_mod_cast h

end

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep
