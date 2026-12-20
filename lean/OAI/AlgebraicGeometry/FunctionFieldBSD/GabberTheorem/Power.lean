module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.GabberTheorem.Fusion

/-!
# Cyclic families via tensor powers

Given an ordinary bundle E whose nth tensor power is free, the
tensor powers E^j yield a cyclic family with the fusion property,
after padding to uniform rank with trivial factors.
-/

@[expose] public noncomputable section

open _root_.AlgebraicGeometry Scheme TB Matrix
namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Gabber
variable {X : Scheme.{0}}
variable {i j : Type} [Fintype i] [DecidableEq i] [Fintype j] [DecidableEq j]

lemma attain {A : X.TB i} {g : X.Gerb} (h : A.Charge g)
    (m : ℕ) (card : Fintype.card j = Fintype.card i ^ m) :
    ∃ B : X.TB j, mo B = mo A ^ m ∧ B.Charge (g^m) := by
  induction m generalizing j with
  | zero =>
    rw [pow_zero] at card
    refine ⟨1,?_,by rw [pow_zero]; exact neutral_one⟩
    rw [pow_zero]
    exact free_congr (Fintype.equivOfCardEq (card.trans Fintype.card_unit.symm))
  | succ m ih =>
    let k := Fin (Fintype.card i ^ m)
    obtain ⟨B,e,t⟩ := ih (j := k) (Fintype.card_fin _)
    let u : k × i ≃ j := Fintype.equivOfCardEq (by simp [k,card,pow_succ])
    refine ⟨(B.tensor A).reindex u, by rw [mo_reindex,mo_tensor,e,pow_succ],?_⟩
    rw [pow_succ]
    exact (t.tensor h).reindex _

lemma free_pow (m : ℕ) (card : Fintype.card j = Fintype.card i ^ m) :
    free X j = free X i ^ m := by
  induction m generalizing j with
  | zero =>
    rw [pow_zero] at *
    exact free_congr (Fintype.equivOfCardEq (card.trans Fintype.card_unit.symm))
  | succ m ih =>
    let k := Fin (Fintype.card i ^ m)
    let e : j ≃ k × i := Fintype.equivOfCardEq (by simp [k,card,pow_succ])
    rw [free_congr e, free_prod, pow_succ, ih (j := k) (Fintype.card_fin _)]

lemma attain_normalized {A : X.TB i} (h : A.Neutral) {m n : ℕ}
    (le : m ≤ n) (card : Fintype.card j = Fintype.card i ^ n) :
    ∃ B : X.TB j, B.Neutral ∧ mo B = free X i ^ (n-m) * mo A ^ m := by
  let k := Fin (Fintype.card i ^ m)
  let p := Fin (Fintype.card i ^ (n-m))
  obtain ⟨B,e,t⟩ := attain (j := k) h m (Fintype.card_fin _)
  rw [one_pow] at t
  let u : p × k ≃ j := Fintype.equivOfCardEq (by
    simp [p,k,card, ←pow_add, Nat.sub_add_cancel le])
  refine ⟨(B.copies p).reindex u,(Charge.copies t p).reindex _,?_⟩
  rw [mo_reindex, mo_copies, e, free_pow (j := p) _ (Fintype.card_fin _)]

def HasFactors (X : Scheme.{0}) :=
  ∀ {i : Type} [Fintype i] [DecidableEq i] {A : X.TB i}, A.Neutral →
    ∀ P : PrimeSpectrum Γ(X,⊤), ∃ r ∉ P.asIdeal,
      Factor A (1 : X.TB i) (X.gammaR0 r)

lemma power_multiple (hx : HasFactors X) [Nonempty i] {A : X.TB i} (h : A.Neutral)
    {n : ℕ} (hn : 1 < n) (hnth : mo A ^ n = free X i ^ n) :
    ∃ (p : Type) (_ : Fintype p) (_ : DecidableEq p) (_ : Nonempty p),
      (A.copies p).Isomorphic (1 : X.TB (p × i)) := by
  have : NeZero n := ⟨by omega⟩
  let k := Fin (Fintype.card i ^ n)
  have ck : Fintype.card k = Fintype.card i ^ n := Fintype.card_fin _
  have : Nonempty k := Fintype.card_pos_iff.mp (ck.symm ▸ pow_pos Fintype.card_pos _)
  choose B neutral e using fun a : ZMod n => attain_normalized h a.val_lt.le ck
  have fusion : Fusion B := by
    constructor
    · simp [e,free_pow n ck]
    intro a b
    rw [e,e,e,free_pow n ck,mul_mul_mul_comm, ← pow_add, ← pow_add,
        ← mul_assoc, ← pow_add]
    have := a.val_lt
    have := b.val_lt
    rcases lt_or_ge (a.val+b.val) n with lt|ge
    · rw [ZMod.val_add,Nat.mod_eq_of_lt lt,
        show n-a.val+(n-b.val)=n+(n-(a.val+b.val)) by omega]
    · have s : n+(a+b).val=a.val+b.val := by rw [ZMod.val_add_of_le ge]; omega
      rw [← s,pow_add (mo A),hnth, ← mul_assoc, ← pow_add,
        show n-a.val+(n-b.val)+n=n+(n-(a+b).val) by omega]
  obtain ⟨p,_,_,_,f⟩ := fusion.multiple fun P d => hx (neutral d) P
  replace f := f 1
  have v : (1 : ZMod n).val = 1 := by simpa using ZMod.val_natCast_of_lt hn
  rw [e,v,pow_one,free_pow n ck] at f
  let t := Fin (Fintype.card i ^ (n-1))
  have ct : Fintype.card t = Fintype.card i ^ (n-1) := Fintype.card_fin _
  have : Nonempty t := Fintype.card_pos_iff.mp (ct.symm ▸ pow_pos Fintype.card_pos _)
  refine ⟨p × t,inferInstance,inferInstance,inferInstance,mo_eq.mp ?_⟩
  change _ = free _ _
  rw [mo_copies,free_prod,free_prod,free_pow _ ct,mul_assoc,f,
      free_prod,mul_assoc,free_pow _ ct, ← pow_succ,Nat.sub_add_cancel hn.le]

end OAI.AlgebraicGeometry.FunctionFieldBSD.Gabber
