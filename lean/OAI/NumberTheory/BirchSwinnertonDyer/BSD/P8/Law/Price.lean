module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Law.Big
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV.Input
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.P8.Law.StatementsP8LawTheorem
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.P8.Law.BSDP8LawArithmetic
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Conductor.Character.Basic
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Conductor.Character.Conjugacy
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.PRNorm
import OAI.NumberTheory.BirchSwinnertonDyer.Independence
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.RelativeFinite

/-!
# Reading valuations from the prices
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Law

open Common BSDSpec BSDSpec.Abelian BSDSpec.P8.Law BSDSpec.Conductor
open _root_.CategoryTheory CategoryTheory Filter _root_.Function Function Set


variable {A : AV ℚ} {P : Biext A.toGS A.toGS} {p : Nat.Primes}

theorem Ground.values (h : Ground P p) (pr : A.Prices) (q) (hq : q ∈ eligible A.spec p)
    (χ : Character q p.val) :
    ∃ v, ValuationLaw A.spec p χ v := by
  let := Places.canonical (K q p.val)
  let X := A.bc (algebraMap ℚ (K q p.val))
  let c := h.cruise hq
  obtain ⟨v,hv,hsha⟩ : ∃ v : ℚ, χ.V A.spec = v ∧
      (v ≠ 0 → padicValRat p.val v = (A.rank : ℤ) + padicValNat p.val (Nat.card X.Sha)) := by
    by_cases hv : χ.V A.spec = 0
    · exact ⟨0, by rw [hv,Rat.cast_zero], fun hh => absurd rfl hh⟩
    obtain ⟨v,he,e⟩ := pr.layer p χ c.good c.iso h.tame (h.noP hq) hv
    rw [(NoP.iff_ord p).mp h.sha, Nat.cast_zero, add_zero] at e
    exact ⟨v,he,fun _ => e⟩
  have hn : v ≠ 0 ↔ X.rank = A.rank := by
    rw [← pr.ne p χ c.good, hv, Rat.cast_ne_zero]
  have hm : Minimal A.spec p q ↔ v ≠ 0 ∧ padicValNat p.val (Nat.card X.Sha) = 0 := by
    rw [hn, ← NoP.iff_ord]
    exact h.stable hq
  refine ⟨v,pr.sound χ c.good,hv,?_,?_,?_,?_,?_⟩
  · change v = 0 ↔ A.rank < X.rank
    rw [← not_iff_not, ← Ne, hn, not_lt]
    exact ⟨Eq.le, fun hle => hle.antisymm (A.rank_le_bottom _)⟩
  · intro h0
    change _ = _ + (padicValNat p.val X.spec.shaOrder : ℤ)
    rw [X.spec_shaOrder]
    exact hsha h0
  · rw [hm]
    apply and_congr_right
    intro h0
    change _ = (A.rank : ℤ) ↔ _
    rw [hsha h0, add_eq_left, Nat.cast_eq_zero]
  · intro hf h0
    have hp : p.val ≠ 2 := by have := h.odd; rintro e; rw [e] at this; contradiction
    obtain ⟨k,hk⟩ := c.square hp (K q p.val)
    change padicValNat _ (Nat.card X.Sha) = _ at hk
    rw [hm, and_iff_right h0, hk] at hf
    change (A.rank : ℤ) + 2 ≤ _
    rw [hsha h0, hk]
    omega
  · intro hd
    rw [A.spec_dim] at hd
    obtain ⟨f,hf⟩ := χ.rational_theta A hd c.good
    have hpoly (z : ℂ) (hz : IsPrimitiveRoot z p.val) :=
      hf z hz.pow_eq_one (hz.ne_one p.prop.one_lt)
    refine ⟨⟨f, fun z hz => (hpoly z hz).symm⟩, nonempty_padicAlgCl p,
      fun z hz i => ?_⟩
    rw [← Nat.totient_prime p.prop]
    exact norm_pow_totient p (prime_power_self p) ⟨f,hpoly⟩
      ((χ.prod_theta A p.prop.one_lt hd).trans hv) i hz

theorem conclusions (A : AV ℚ) (pr : A.Prices) (p : Nat.Primes)
    (P : BiLine A.spec A.spec) (hy : Hypotheses A.spec p P) : Conclusions A.spec p P := by
  obtain ⟨P,rfl⟩ := Biext.spec_surjective P
  obtain ⟨-,h,-⟩ := hypotheses_spec.mp hy
  have ar := arithmetic _ _ _ hy
  refine ⟨ar, h.values pr, conditional_compl ar.density, fun q hq hm χ => ?_⟩
  obtain ⟨v,hv⟩ := h.values pr q hq χ
  apply (χ.V_ne_iff A).mp
  rw [hv.rational]
  exact_mod_cast (hv.minimum.mpr hm).1

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Law
