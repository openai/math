module
import all OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff.Promotion
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff.Promotion
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff.Voucher

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory
namespace BSD.P4.Coeff

variable {A B C : Coeff} {i : A ⟶ B} {p : B ⟶ C}

lemma vouch_iff : Vouch i p ↔ Nonempty (Coupon i p) := by
  rfl

lemma Coupon.vouch (v : Coupon i p) : Vouch i p :=
  vouch_iff.mpr ⟨v⟩

lemma Vouch.gauss (h : Vouch i p) : Vouch i.gauss p.gauss :=
  vouch_iff.mpr ((vouch_iff.mp h).map Coupon.gauss)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff
