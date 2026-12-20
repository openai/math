module
public import OAI.NumberTheory.BSD.C02.Tape.Radix
public import OAI.NumberTheory.HeckeWeil.EN.Value

/-!
# Interface: reading columns of digits
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C02

open HeckeWeil.Ent

class ReadAPI : Prop where
  quasi_read {s} (X : Coord s) (N N' : Modulus) :
    Quasi (X.read N N')
  onto_row_radix {s} (X : Coord s) {N : Modulus} (M : Modulus)
      (p : Nat.Primes) {t : ℝ} (ht : t < N.w) :
    Onto (Value.row (X.read N M) ((Tbl.radix X ℤ p t).dmap M))
  width_read {s} (X : Coord s) {N N' : Modulus} (p : Nat.Primes) (h : N.w ≤ N'.w) :
    ∃ f : Value (X.lab N) (X.lab N'), Quasi f ∧ ∀ M : Modulus,
      Tiny (X.read N' M ∘ₑ f -
        (Tbl.radix X ℤ p (N'.w - N.w)).dmap M ∘ₑ X.read N M)

end OAI.NumberTheory.BSD.C02
