module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Portability.Away
public import OAI.NumberTheory.Langlands.OC.BaseAPI
import OAI.NumberTheory.Langlands.SectorAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Grouping
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Coprime
import OAI.NumberTheory.Langlands.OC.RealizationRank

/-!
# Portable: inputs from ordinary coordinates

P1.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Portability


open Filter

/-- All ordinary places at the same time. -/
def designated (B : Base) : Set B.R.Place := {w | ∃ F v, B.place F v = w}


theorem designated_escapes (B : Base) [B.Regular] : Escapes (designated B) := by
  let p := Infinite.natEmbedding Nat.Primes
  refine ⟨fun n => B.prime (p n), fun _ _ h => B.coprime_prime (p.injective.ne h),
    fun _ => B.weight_prime _, ?_⟩
  rintro _ ⟨F,v,rfl⟩
  let i (n) := Place.finite (botPrime (p n))
  have hi : Function.Injective i :=
    fun _ _ h => p.injective (botPrime_injective (Place.finite.inj h))
  have he : ∀ᶠ n in atTop, v.restrict (LField.incl bot_le) ≠ i n := by
    rw [← Nat.cofinite_eq_atTop]
    exact hi.tendsto_cofinite.eventually ((eventually_cofinite_ne _).mono fun _ => Ne.symm)
  filter_upwards [he] with n hn
  apply Place.Coprime.symm
  intro a b c d
  have under := Base.Regular.under (B := B) bot_le v
  have h := Base.Regular.coprime (B := B) ⊥ hn
  exact h.reduce (under.isLocal ((B.place F v).isLocal_window a b)) c d

theorem ordinary_sizes {B : Base} (h : B.Ordinary) : Sizes B.R := by
  obtain ⟨s,⟨r⟩⟩ := h
  exact (r.full.good ⊥).neutral_all_ranks

theorem ordinary' [OC.BaseAPI] {B : Base} (h : B.Ordinary) :
    Sizes B.R ∧ Escapes (designated B) := by
  have := OC.BaseAPI.regular h
  exact ⟨ordinary_sizes h,designated_escapes B⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Portability
