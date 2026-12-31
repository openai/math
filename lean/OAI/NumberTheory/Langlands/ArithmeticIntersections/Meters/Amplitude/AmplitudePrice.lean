module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Amplitude

/-!
# Active meter rebate including side symbol
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

namespace Amplitude

open Set Real Filter MeasureTheory Measurements Beam Cuts Epoch Lineup
open scoped Topology


variable {rawFog : UFrame ℕ} [RawFree rawFog]
variable {p : ℕ} [Fact p.Prime] {X D : Type} [Finite X] [Finite D]
variable {N : Type} [Nontrivial N] [VerticalSystem] [TestAPI] [Pricing] [Nonempty X]
variable (b : Beam p X D) (e : Epoch p N)
local notation "basic" => log (Nat.card X)
local notation "side" => log (Nat.card D)

omit [VerticalSystem] [TestAPI] [Pricing] in
private lemma level (t : Timber) {c} (hc : 0 ≤ c) :
    t.fee (fun _ => c) (fun _ => c) 0 = log t.M*c := by
  rw [t.base (Line.Valid.const ⟨hc,le_rfl⟩),Line.cost,setIntegral_const,
    smul_eq_mul, volume_real_Ioc_of_le t.order,t.len]

lemma price {x : Mode} (hx : x.Ok) (s) :
    (b.clip e x s).val.price.toReal =
      cost b.t.a b.t.b basic side b.weight (b.t.crest.σ s) x := by
  have h := b.price e hx hx s 0
  rw [both_zero_self] at h
  obtain ⟨_,hi⟩ := b.t.bar hx.1 hx.2.1
  rw [h, EReal.toReal_coe, level _ hx.1,level _ (hx.1.trans hx.2.2),b.t.base (hi s),
    compact _ _ _ _ (hi s).continuous]
  · simp [Timber.profile, Timber.L, cost]
  · intro u hu
    rw [Timber.profile, Timber.L,
      latch_eq_zero _ b.t.pos (b.t.pos.trans b.t.lt) hu, mul_zero,add_zero]

end Amplitude
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
