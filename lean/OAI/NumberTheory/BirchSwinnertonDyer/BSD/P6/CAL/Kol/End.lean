module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Star.Family
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.SelmerSha
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.CAL.Kol.Loom.Packets
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Biext.Local
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.CrossPolar
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Star.Height
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Star.Local
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Star.Reduction
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.CAL.X.Product

/-! # Odd Sha conclusion -/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.CAL.Kol
open Common _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Star
private lemma reciprocity (X : EC ℚ) (p : Nat.Primes) : Reciprocity X p := by
  obtain ⟨_,h⟩ := X.exists_seal
  intro z c w
  exact h.dual.one_place p.val w (CRep.H1.mk z) (CRep.H1.mk c)

private lemma shape (p : Nat.Primes) (hp : 2 < p.val) (d : ℕ) [NeZero d]
    (hd : d = 1 ∨ d = 7) :
    Nonempty (Shape (E d) p) :=
  ⟨starShape d hd (bijective_two d p.val (p.prop.odd_of_ne_two hp.ne')).2⟩

private lemma seed_ok (p : Nat.Primes) : ¬∃ y, p.val • y = G := by
  rintro ⟨y,hy⟩
  have h := G_primitive y p.val (by rw [natCast_zsmul,hy,sub_self]; exact zero_mem _)
  have := p.prop.two_le
  omega

private lemma clean₁ : Clean (E 1) := by
  intro r h _
  rw [Star.tamagawa squarefree_one, _root_.ite_eq_right (by simpa using r.property.ne_one), _root_.ite_eq_right h]

private lemma clean₇ : Clean (E 7) := by
  intro r h g
  have n : ¬r.val ∣ 7 := fun w => g (Subtype.ext
    ((Nat.prime_dvd_prime_iff_eq r.property (by decide)).mp w))
  rw [Star.tamagawa (show Nat.Prime 7 by decide).squarefree, _root_.ite_eq_right n, _root_.ite_eq_right h]

public lemma odd_impl (p : Nat.Primes) (hp : 2 < p.val) :
    (∀ c : (E 1).Sha, p.val • c = 0 → c = 0) ∧
    (∀ c : (E 7).Sha, p.val • c = 0 → c = 0) := by
  obtain ⟨L⟩ := loom X.productRule
  obtain ⟨a⟩ := shape p hp 1 (.inl rfl)
  obtain ⟨b⟩ := shape p hp 7 (.inr rfl)
  exact packet_descent hp (L.network hp (seed_ok p)) a b clean₁ clean₇
    (reciprocity _ p) (reciprocity _ p)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.CAL.Kol
