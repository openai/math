module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.PinIce
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Sheet.Gate


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Opposite BSD.Common

open scoped NNReal

namespace BSD.P4.Primary

/-- A coefficient of `exp c` paying the inverse fee. -/
@[no_expose] noncomputable def reserve (_A : Primary) (_p : Nat.Primes) (_n : ℕ) : ℝ≥0 := by
  exact P3.Raw.Cabin.bank _A _p _n

/-- Inverse fee of portal. -/
def credit (A : Primary) (c : ℝ) (p : Nat.Primes) (n : ℕ) : Wide.Fee (Place ℚ) :=
  Wide.Fee.shift (Finsupp.single (.finite (ratPlace p)) (Real.exp c * A.reserve p n))

end BSD.P4.Primary

namespace BSD.P3.Raw.Sheet
open P4

variable {C : Context} (D : Sheet C)

/-- Raw-to-inserted integral inclusion (étale coordinates), on valid stars. -/
@[no_expose] noncomputable def portal (a : Spokes) (A : Primary) (c : ℝ) (p : Nat.Primes) (n : ℕ) :
    D.wide a (A.obj.floe p n) ⟶ D.deck a A c p n := by
  exact D.gate a A c p n

variable {a : Spokes}

lemma portal_fits (h : Valid C a) (A c p n) :
    (D.portal a A c p n).Fits 1 := by
  exact D.gate_fits h A c p n

lemma isIso_portal (h : Valid C a) (A c p n) :
    IsIso (D.portal a A c p n) := by
  exact D.isIso_gate h A c p n

lemma portal_inv_fits (h : Valid C a) (A c p n) :
    letI := D.isIso_portal h A c p n
    (inv (D.portal a A c p n)).Fits (A.credit c p n) := by
  exact D.gate_inv_fits h A c p n

@[reassoc] lemma portal_melt (h : Valid C a) (A : Primary) (c p)
    {n m : ℕ} (u : op n ⟶ op m) :
    D.portal a A c p n ≫ D.deckMelt a A c p u =
      D.coeff a (A.obj.thaw p u) ≫ D.portal a A c p m := by
  exact D.gate_melt h A c p u

@[reassoc] lemma portal_map (h : Valid C a) {A B : Primary}
    (f : A.obj ⟶ B.obj) (c p n) :
    D.portal a A c p n ≫ D.deckMap (A := A) (B := B) a f c p n =
      D.coeff a (f.floe p n) ≫ D.portal a B c p n := by
  exact D.gate_map h (A := A) (B := B) f c p n

variable {D} {E : Sheet C} {b : Spokes} {c d : ℝ}

/-- Restriction at fixed root. -/
@[reassoc] lemma portal_res
    (h : Pass D E a b) (r : a.root = b.root) (w : c ≤ d) (A p n) :
    D.portal a A c p n ≫ D.deckRes E a b A c d p n =
      D.shift E a b (A.obj.floe p n) ≫ E.portal b A d p n := by
  exact gate_res h r w A p n

variable (D) in
@[reassoc] lemma portal_rise (h : Valid C a) (w : c ≤ d) (A p n) :
    D.portal a A c p n ≫ D.deckRes D a a A c d p n =
      D.portal a A d p n := by
  rw [portal_res (Pass.refl D h) rfl w, D.shift_refl h, Category.id_comp]

end BSD.P3.Raw.Sheet

end OAI.NumberTheory.BirchSwinnertonDyer
