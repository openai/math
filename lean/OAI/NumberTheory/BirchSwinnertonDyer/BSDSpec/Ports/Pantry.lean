module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.StatementsAbelianProjective
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports.Menu

/-!
# Geometric inputs

Data interface. For required meaning of these choices (Betti
comparison, Bloch extensions), see `Foundation` and `Pantry.Moorings`.

* `valid`: the geometric objects supported as inputs. Includes
  abelian varieties, Gm, and a chosen Bloch extension for each variety.
  In fact all split semi-abelian varieties (`Foundation.valid`).
* `input`: the primary coefficient object for H₁.
* `action`: action of the complexified endomorphism algebra on that
  coefficient object, again taking endomorphisms with complex coefficients.
* `lift`: action lifted from the variety to the Bloch extension.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports
open Abelian

/-- Multiplicative group over ℚ. -/
@[instance_reducible]
def gm : Points ℚ where
  pt {S} _ _ := Additive Sˣ
  group _ := inferInstance
  map i _ := (Units.map i.toMonoidHom).toAdditive

structure Pantry (M : Menu) where
  valid : Points ℚ → Prop
  input (A : Points ℚ) (h : valid A) : M.Primary
  action (A : Points ℚ) (h : valid A) :
    A.Coeff →ₗ[ℂ] Tx (input A h).obj (input A h).obj
  action_one (A : Points ℚ) (h : valid A) : action A h 1 = eye _
  action_mul (A : Points ℚ) (h : valid A) (b c : A.Coeff) :
    action A h (b*c) = stack (action A h b) (action A h c)
  bloch (A : Points ℚ) (ha : A.IsAV) : Points ℚ
  lift (A : Points ℚ) (ha : A.IsAV) : A.Coeff →ₐ[ℂ] (bloch A ha).Coeff
  av {A : Points ℚ} : A.IsAV → valid A
  bloch_valid (A : Points ℚ) (ha : A.IsAV) : valid (bloch A ha)
  gm_valid : valid gm
  gm_entry (S : Finset Nat.Primes) : M.entry S (input gm gm_valid)

namespace Pantry
variable {M : Menu} (P : Pantry M)

/-- When the geometric input is an entry at S. -/
abbrev ready (S : Finset Nat.Primes) (A : Points ℚ) (h : P.valid A) : Prop :=
  M.entry S (P.input A h)

abbrev tag (S : Finset Nat.Primes) (A : Points ℚ) (h : P.valid A) (he : P.ready S A h) :
    M.Entries S :=
  ⟨P.input A h, he⟩

lemma idempotent (A : Points ℚ) (h : P.valid A) (b : A.Coeff)
    (hb : IsIdempotentElem b) :
    stack (P.action A h b) (P.action A h b) = P.action A h b := by
  rw [← P.action_mul, hb]

end Pantry
end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports
