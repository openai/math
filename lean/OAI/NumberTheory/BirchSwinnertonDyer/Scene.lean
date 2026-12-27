module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Wheel.Local
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Wheel.Res
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Conductor.Core
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.KFloor
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.KillDefs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Kills


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Function

open BSD Common P8
open BSDSpec Conductor

namespace BSDSpec.Conductor.Character

variable {q : Nat.Primes} {n m : ℕ} [NeZero n] [NeZero m] (χ : Character q n) (E : AV ℚ)

/-- Restriction of scalars with this character. -/
def wheel : Wheel E n := Wheel.res E χ.κ (Wheel.basisEmb _)

lemma res_cyclo (i : K q n →ₐ[ℚ] AlgebraicClosure ℚ) :
    (Wheel.res E χ.κ i).Cyclo χ :=
  fun σ => χ.κ_eq_abs i σ _ (GalAbs.quotient_apply i σ)

lemma wheel_cyclo : (χ.wheel E).Cyclo χ := χ.res_cyclo E _

/-- A step to a lower layer. -/
def layer (h : m ∣ n) : (χ.wheel E).Step ((χ.lower h).wheel E) :=
  .ofLower h (fun σ => by
    rw [Wheel.χm,Wheel.χm,χ.wheel_cyclo E σ,(χ.lower h).wheel_cyclo E σ]; rfl)

variable {E} (P : Biext E.toGS E.toGS)

def contact : E.pts ℚ → E.pts ℚ → QModZ :=
  (χ.wheel E).contact P


def Perfect : Prop :=
  ∀ y, E.localizeShort n q (Modn.mk n y) = 0 →
    (∀ z, E.localizeShort n q (Modn.mk n z) = 0 → χ.contact P y z = 0) →
    Modn.mk n y = 0

def Run : Prop :=
  Surjective (E.localizeShort n q) ∧ χ.Perfect P

lemma contact_symm (hs : P.flip.linear = P.linear) (y z : E.pts ℚ) :
    χ.contact P y z = χ.contact P z y :=
  (χ.wheel E).contact_symm P hs y z

lemma nsmul_contact (y z : E.pts ℚ) : n • χ.contact P y z = 0 :=
  (χ.wheel E).nsmul_contact P y z

omit [NeZero n]
include χ

lemma small (h : n ≠ 1) : n < q.val - 1 := by
  have hn := χ.pos
  have hq := χ.lt
  have hf : ¬ Injective χ := by
    intro he
    have e : (-1 : (ZMod q.val)ˣ) = 1 := he (by simp)
    have e' : (-1 : ZMod q.val) = 1 := congrArg Units.val e
    have e'' : ((2:ℕ) : ZMod q.val) = 0 := by
      rw [Nat.cast_ofNat, ← one_add_one_eq_two]
      exact neg_eq_iff_add_eq_zero.mp e'
    have := Nat.le_of_dvd (by decide : 0 < 2) ((ZMod.natCast_eq_zero_iff ..).mp e'')
    omega
  refine lt_of_le_of_ne (Nat.le_of_dvd (by omega) χ.dvd) fun h => hf ?_
  have := χ.neZero
  apply (Fintype.bijective_iff_surjective_and_card χ).mpr ?_ |>.injective
  exact ⟨χ.surjective, by rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
    Nat.card_units,Nat.card_zmod,Nat.card_zmod,h]⟩

end BSDSpec.Conductor.Character


lemma BSD.Common.AV.ComponentUnit.tame {E : AV ℚ} {p : Nat.Primes} {n : ℕ}
    (hc : E.ComponentUnit p.val) (hn : ∃ a, n = p.val ^ a)
    (v : FPlace ℚ) : n.Coprime (E.tamagawa v) := by
  obtain ⟨a,rfl⟩ := hn
  exact (p.prop.coprime_iff_not_dvd.mpr (hc.not_dvd_tamagawa p.prop v)).pow_left _

namespace BSD.P8.Wheel.Cyclo

variable {q p : Nat.Primes} {n m : ℕ} [NeZero n] [NeZero m]
    {E : AV ℚ} {χ : Character q n} {W : Wheel E n} {V : Wheel E m}
    (hw : W.Cyclo χ)
    (hn : ∃ a, n = p.val ^ a) (hc : E.ComponentUnit p.val)

include hw hn hc

lemma off (L : W.Step V) (v : Place ℚ) (hne : v ≠ .finite (ratPlace q)) :
    Surjective (L.tr.onPts v.Completion) := by
  cases v with
  | infinite w =>
    rw [show w = ratInf from Subsingleton.elim ..]
    exact L.tr_split hw.split
  | finite r =>
    change Nat.Primes at r
    have : r ≠ q := by rintro rfl; exact hne rfl
    refine L.tr_unram (hw.unram this) (hc.tame hn _) ?_
    obtain ⟨a,rfl⟩ := hn
    cases a with
    | zero => exact .inr (pow_zero _)
    | succ a => exact .inl ((isPrimePow_nat_iff _).mpr ⟨_,_,p.prop,Nat.succ_pos _,rfl⟩)


lemma relation (hg : E.GoodAt (ratPlace q)) (y : E.pts ℚ) :
    W.absolute.IsLocal y ↔ E.localizeShort n q (Modn.mk n y) = 0 := by
  change _ ↔ Modn.mk n (E.extend ℚ ℚ_[q] y) = 0
  rw [Modn.mk_eq_zero, ← W.aug_total hw.total hg (Nat.not_dvd_of_pos_of_lt χ.pos χ.lt)]
  constructor
  · exact fun e => e (.finite (ratPlace q))
  · intro h v
    by_cases he : v = .finite (ratPlace q)
    · subst v; exact h
    · exact hw.off hn hc W.absolute v he _

end BSD.P8.Wheel.Cyclo

lemma BSDSpec.Conductor.Character.isLocal_iff {q p : Nat.Primes} {n : ℕ} [NeZero n]
    {E : AV ℚ} (χ : Character q n) (hn : ∃ a, n = p.val ^ a)
    (hc : E.ComponentUnit p.val) (hg : E.GoodAt (ratPlace q)) (y : E.pts ℚ) :
    (χ.wheel E).absolute.IsLocal y ↔ E.localizeShort n q (Modn.mk n y) = 0 :=
  (χ.wheel_cyclo E).relation hn hc hg y

end OAI.NumberTheory.BirchSwinnertonDyer
