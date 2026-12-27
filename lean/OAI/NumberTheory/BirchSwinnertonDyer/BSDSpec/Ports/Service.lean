module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports.Machine
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports.Potential
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports.Pantry

/-!
# Potentials of geometric inputs

When S is guarded and the input is an entry, the machine provides the
pair (paired complex), also the pair masked by the projector; one
forms the potential of the latter as a series of log determinants.

For convenience in stating results that only concern sufficiently
large S, define functions giving the potential with irrelevant fallback
values in unsupported cases.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports
open Abelian

open Classical in
/-- The primary potential of the projected summand, when defined.
Unhalved, and before restoring Euler factors. -/
def Machine.potential (X : Machine) (A : X.M.Primary) (b : Tx A.obj A.obj)
    (S : Finset Nat.Primes) : ℂ → ℝ :=
  if h : Guard S ∧ X.M.entry S A ∧ stack b b = b then
    ((X.plant S h.1).mask ⟨A, h.2.1⟩ b h.2.2).potential
  else 0

namespace Pantry
variable (X : Machine) (P : Pantry X.M)

open Classical in
/-- The primary potential for a projected geometric input. -/
def primary (A : Points ℚ) (b : A.Coeff) (S : Finset Nat.Primes) : ℂ → ℝ :=
  if h : P.valid A ∧ IsIdempotentElem b then
    X.potential (P.input A h.1) (P.action A h.1 b) S
  else 0

/-- The primary potential for the Bloch extension with projector lifted. -/
abbrev marked (A : Points ℚ) (ha : A.IsAV) (b : A.Coeff) (S : Finset Nat.Primes) :
    ℂ → ℝ :=
  P.primary X (P.bloch A ha) (P.lift A ha b) S

/-- The masked pair for the primary potential in its domain. -/
abbrev order (S : Finset Nat.Primes) (hs : Guard S) (A : Points ℚ)
    (h : P.valid A) (he : P.ready S A h)
    (b : A.Coeff) (hb : IsIdempotentElem b) : Pair X.D :=
  (X.plant S hs).mask (P.tag S A h he) (P.action A h b) (P.idempotent _ _ _ hb)

/-- The masked pair for the marked potential in its domain. -/
abbrev orderBloch (S : Finset Nat.Primes) (hs : Guard S) (A : Points ℚ) (ha : A.IsAV)
    (he : P.ready S _ (P.bloch_valid A ha))
    (b : A.Coeff) (hb : IsIdempotentElem b) : Pair X.D :=
  P.order X S hs (P.bloch A ha) (P.bloch_valid A ha) he
    (P.lift A ha b) (hb.map (P.lift A ha))

lemma primary_order (S : Finset Nat.Primes) (hs : Guard S) (A : Points ℚ)
    (h : P.valid A) (he : P.ready S A h)
    (b : A.Coeff) (hb : IsIdempotentElem b) :
    P.primary X A b S = (P.order X S hs A h he b hb).potential := by
  rw [primary, _root_.dite_eq_left ⟨h,hb⟩, Machine.potential, _root_.dite_eq_left ⟨hs,he,P.idempotent _ _ _ hb⟩]

lemma marked_orderBloch (S : Finset Nat.Primes) (hs : Guard S) (A : Points ℚ)
    (ha : A.IsAV) (he : P.ready S _ (P.bloch_valid A ha))
    (b : A.Coeff) (hb : IsIdempotentElem b) :
    P.marked X A ha b S = (P.orderBloch X S hs A ha he b hb).potential :=
  P.primary_order X S hs _ (P.bloch_valid A ha) he _ (hb.map (P.lift A ha))

end Pantry
end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports
