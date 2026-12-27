module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Quintic.P8Symphony

set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Quintic

open Abelian Conductor P8
open P8.Law (five)

variable {c : Case} (law : Law.Quintic c.F c.P c.y)

lemma obstruct_contact (obs : Obstruction c) (C : Completions ℚ) :
    c.hub.IsContact C c.P c.y c.y obstructionValue := by
  obtain ⟨_, _, h⟩ := obs
  obtain ⟨-, _, ir, _, ip, _, _, _, _, _, _, lift, tau, e, -⟩ := h C
  exact ⟨_, ir, _, ip, _, _, ⟨_, _, ⟨_, lift⟩, rfl⟩, ⟨_, _, tau, rfl⟩, e⟩

lemma order_obstructionValue : addOrderOf obstructionValue = 5 := by
  simpa [obstructionValue, neg_div] using
    (AddCircle.addOrderOf_div_of_gcd_eq_one (p := (1:ℚ)) (m := 1) (n := 5)
      (by decide) (by decide))

lemma five_pp : Norm.PrimePower five 5 := ⟨1, rfl⟩

include law in
lemma match_play (hubs : HubOk) (win)
    (W : Norm.Tower five c.F c.P c.y win) (q) (hq : q ∈ Norm.eligible five 5) :
    q ∈ win ↔ Law.Minimal c.F five q := by
  obtain ⟨χ⟩ := (W.fields 5 five_pp (by decide) q hq).2.2.2
  obtain ⟨H⟩ := (hubs _ c.av _ 5 χ.κ).1
  obtain ⟨i⟩ := W.padic
  have hz := Complex.isPrimitiveRoot_exp 5 (by decide)
  have T := (W.tables 5 five_pp (by decide) q hq χ H).tests (by decide)
  rw [T.test 5 (by decide) (by decide) _ hz i,
    ← law.theta_test q ((show 5 ∣ 2*5 by decide).trans hq.1) χ _ hz i]
  norm_num [five, Norm.e]
  rw [Nat.totient_prime (by decide)]

lemma valuation : padicValRat five.val (2^4 * 5^3 * 11^2) = 3 := by
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  change padicValRat 5 ((↑(2:ℕ))^4 * (↑(5:ℕ))^3 * (↑(11:ℕ))^2) = 3
  rw [padicValRat.mul (by positivity) (by positivity), padicValRat.mul (by positivity)
    (by positivity), padicValRat.pow, padicValRat.pow, padicValRat.pow, padicValRat.self
    (by decide), padicValRat.of_nat, padicValRat.of_nat, padicValNat.eq_zero_of_not_dvd
    (by decide), padicValNat.eq_zero_of_not_dvd (by decide)]
  norm_num

include law in
lemma miss (examples : Packet.Examples c.F) (q : Nat.Primes) (h : q.val = 191 ∨ q.val = 241) :
    ¬ Law.Minimal c.F five q := by
  intro m
  have hq : q ∈ Law.eligible c.F five := by
    rw [law.all]
    change 5 ∣ q.val - 1
    rcases h with h|h <;> rw [h] <;> decide
  obtain ⟨χ, -, -⟩ := law.general.oriented q hq
  obtain ⟨v, V⟩ := law.general.values q hq χ
  obtain ⟨ne, e⟩ := V.minimum.mpr m
  rcases h with h|h
  · apply ne
    exact_mod_cast V.rational.symm.trans ((examples.vanishing q h).2 χ).2.1
  · have : v = 2^4 * 5^3 * 11^2 := by
      exact_mod_cast V.rational.symm.trans ((examples.three q h).2 χ).2.1
    rw [this, valuation, law.rank] at e
    contradiction

include law in
public lemma scenes (hubs : HubOk) (completions : Nonempty (Completions ℚ))
    (hq : eleven ∈ Norm.eligible five 5)
    (obs : Obstruction c)
    (examples : Packet.Examples c.F)
    (norm : Norm.Result c.F c.P c.y) : Scenes c := by
  refine ⟨match_play law hubs, ⟨hq, ?_⟩, miss law examples⟩
  obtain ⟨C⟩ := completions
  obtain ⟨win, W⟩ := norm.law five
  have T := (W.tables 5 five_pp (by decide) _ hq c.χ c.hub).tests (by decide)
  rw [← match_play law hubs win W eleven hq, T.contact _ _ (obstruct_contact obs C)]
  exact order_obstructionValue

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Quintic
