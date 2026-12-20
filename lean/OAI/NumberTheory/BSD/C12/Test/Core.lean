module
public import OAI.NumberTheory.BSD.C06.Lex.Width
public import OAI.NumberTheory.BSD.C12.Test.Rotate

/-!
# Quaternionic probes: data

See `Defs.lean` for the axioms of a good probe system.
-/

@[expose] public section
noncomputable section

open OAI.NumberTheory.ShaFiniteness Stage
open OAI.NumberTheory.RankCircuits.EC

namespace OAI.NumberTheory.BSD
open EP

/-- One pencil module per test label. -/
structure Probes (E : Geo) (C : Stage) where
  one (t : Test) : LexMod (widthChart E t.scope) C

namespace Probes

variable {E : Geo} {C D : Stage}

/-- Push each probe. -/
@[implicit_reducible]
def push (P : Probes E C) (F : AddFun C D) [F.LExact] : Probes E D :=
  ⟨fun t => (P.one t).push F⟩

/-- Termwise link. -/
abbrev Link (F : AddFun C D) [F.LExact] (P : Probes E C) (Q : Probes E D) :=
  ∀ t : Test, LexMod.Link F (P.one t) (Q.one t)

def pushLink (P : Probes E C) (F : AddFun C D) [F.LExact] : P.Link F (P.push F) :=
  fun _ => LexMod.Iso.refl _

/-- Rotate labels. A new test label refers to the old test at the
inversely rotated label. -/
@[implicit_reducible]
def rotate (P : Probes E C) (q : UQuat) : Probes E C :=
  ⟨fun t => P.one (t.rotate q⁻¹)⟩

@[ext] theorem ext {P Q : Probes E C} (h : ∀ t, P.one t = Q.one t) : P = Q := by
  cases P; cases Q; exact congrArg Probes.mk (funext h)

theorem one_congr (P : Probes E C) {t u} (e : t = u) : HEq (P.one t) (P.one u) := by
  subst u; exact HEq.rfl

theorem rotate_one (P : Probes E C) : P.rotate 1 = P :=
  ext fun t => eq_of_heq (P.one_congr (by simp : t.rotate (1:UQuat)⁻¹ = t))

theorem rotate_mul (P : Probes E C) (q r : UQuat) :
    P.rotate (q*r) = (P.rotate r).rotate q :=
  ext fun t => eq_of_heq (P.one_congr (by
    rw [mul_inv_rev, Test.rotate_mul] :
    t.rotate (q*r)⁻¹ = (t.rotate q⁻¹).rotate r⁻¹))

instance : Inhabited (Probes E C) := ⟨⟨fun _ => 0⟩⟩

end Probes
end OAI.NumberTheory.BSD
