module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Shtuka
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-!
# Arithmetic shtukas at p

Definition `def:shtuka`, plugging in the index type and Frobenius from
the manuscript. The actual definition is `Shtuka`
(parametrized).
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open _root_.OAI.NumberTheory.Langlands.Witt AG LatticeModifications

variable (F : Type) [Field F]
variable (p : ℕ) [Fact p.Prime] {n : ℕ}

local notation "k" => AlgebraicClosure (ZMod p)

abbrev ReturnEmb := {f : F →+* Laurent p k // Function.Injective f}

def returnPerm : Equiv.Perm (ReturnEmb F p) :=
  let e := Laurent.congr (p := p) (pfrobEquiv k p)
  { toFun := fun f => ⟨e.toRingHom.comp f.1, e.injective.comp f.2⟩
    invFun := fun f => ⟨e.symm.toRingHom.comp f.1, e.symm.injective.comp f.2⟩
    left_inv := fun _ => Subtype.ext (RingHom.ext fun _ => e.symm_apply_apply _)
    right_inv := fun _ => Subtype.ext (RingHom.ext fun _ => e.apply_symm_apply _) }

/-- Arithmetic shtukas with the given steps. For `F` a number field and `p`
unramified there (these conditions are needed in applications, not the
definition itself). -/
abbrev ArithmeticShtuka (w : List (Step n (ReturnEmb F p))) :=
  Shtuka p k (returnPerm F p) w

end OAI.NumberTheory.Langlands.ArithmeticShtukas
