module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Laurent.Plaza
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Laurent.Survey

/-!
# Scalar sections: data

One `Spell` per positive rectangle. For characterization, see Merlin.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Laurent
set_option autoImplicit false
open CategoryTheory

variable {S : Finset Nat.Primes} {W : World S}

instance : Preorder (Mode W) where
  le m n := m = .glob ∨ m = n
  le_refl _ := Or.inr rfl
  le_trans _ _ _ h k := h.elim Or.inl (fun e => e.symm ▸ k)

lemma Mode.toLaur (v : W.V) :
    (Mode.glob : Mode W) ≤ .laur v := Or.inl rfl

/-- Stars admissible in the given mode. -/
abbrev Windmill (m : Mode W) (I : Finset ℝ) :=
  { a : Shape I // m.Ok a }

/-- Scalar sections with restrictions and label actions,
in the Ind-Pro setting. -/
structure Spell (P : Plaza) (W : World S) (I : Finset ℝ) (T : Ab ⥤ P.Δ) where
  V (m : Mode W) (a : Windmill m I) (B : FiniteAb) : P.IP
  move {m n : Mode W} {a : Windmill m I} {b : Windmill n I}
      (e : m ≤ n) (h : a.val ≤ b.val) (B : FiniteAb) :
    V m a B ⟶ V n b B
  tap (m a) (B : FiniteAb) : P.inside.obj (T.obj B.obj) ⟶ V m a B
  /-- Only use at `m.Label a.val.face f`; unconstrained otherwise. -/
  act (m a) (B C : FiniteAb) (f : Paint → (B.obj ⟶ C.obj)) :
    V m a B ⟶ V m a C

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Laurent
