module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV.LiftProfile.Reads
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.LiftFile

import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Calendar
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.LiftFile.WorkshopInternal

public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common

open BSDSpec.Conductor

variable {A : AV ℚ} (P : Biext A.toGS A.toGS)
    {p : Nat.Primes} {n : ℕ} [NeZero n]
    (hn : ∃ a, n = p.val ^ a)
    (hd : P.IsDuality)
    (hs : P.flip.linear = P.linear)
    (ht : ∀ x : A.pts ℚ, p.val • x = 0 → x = 0)
    (hc : A.ComponentUnit p.val)

open LiftFile

include hn hd ht in
private lemma shows {r} {C : LiftFile A.toGS r} {y : Fin r → A.pts ℚ}
    (hy : IsMWBasis y) {m : ℤ} (hm : m ≡ 1 [ZMOD n]) (hC : C.Covers P y m) :
    C.Displays n P := by
  obtain ⟨rfl,h⟩ := hC
  refine ⟨hd,?_,m,hm,rfl,h⟩
  have step (a : ℕ) (x : A.pts ℚ) : p.val ^ a • x = 0 → x = 0 := by
    induction a with
    | zero => simp
    | succ a ih =>
      rw [pow_succ',mul_smul]
      exact fun e => ih (ht _ e)
  have := A.mordellWeil ℚ
  obtain ⟨a,rfl⟩ := hn
  obtain ⟨b,hb⟩ := hy.exists_basis_modn (step a)
  exact FrameGrid.Seat.bijective_row_of_basis _ b hb

include hn hd hs ht hc

/-- A single displacement profile reading all the good primes. -/
theorem AV.exists_liftProfile :
    ∃ t : A.LiftProfile P n, ∀ q hq, A.GoodAt (ratPlace q) → t.Reads q hq := by
  obtain ⟨a,e⟩ := hn
  obtain ⟨m,hm,h⟩ := hc.exists_modEq p.prop a
  rw [← Nat.cast_pow,← e] at hm
  obtain ⟨y,hy⟩ := A.exists_isMWBasis
  obtain ⟨C,hC,-,hg⟩ := workshop ((P.isAdjoint_id_iff _).mpr hs.symm) h y
  have D := shows P ⟨a,e⟩ hd ht hy hm hC
  exact ⟨D.profile,fun q hq g => D.reads ⟨a,e⟩ hc (hg _ g) hq⟩

omit hs ht hc in
-- hs retained for API stability; the symmetry already in C suffices here.
/-- The generating test, for an arbitrary symmetric bounded lift chart. -/
theorem LiftFile.pass_iff : (hs : P.flip.linear = P.linear) →
    (ht : ∀ x : A.pts ℚ, p.val • x = 0 → x = 0) → (hc : A.ComponentUnit p.val) →
    ∀ {r} {C : LiftFile A.toGS r} {y : Fin r → A.pts ℚ}, (hy : IsMWBasis y) →
    ∀ {m : ℤ}, (hm : m ≡ 1 [ZMOD n]) → (hC : C.Covers P y m) →
    (q : Nat.Primes) → (hq : 2*n ∣ q.val - 1) → (hg : C.Good q) → (χ : Character q n) →
    (C.Pass q n ↔ χ.Run P) := by
  intro _ ht hc r C y hy m hm hC q hq hg χ
  have D := shows P hn hd ht hy hm hC
  exact (D.pass hg (wind_tame χ.dvd) (wind_cyc χ.dvd)).trans ((D.reads hn hc hg hq).wins χ)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
