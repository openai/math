module

public import OAI.NumberTheory.Langlands.WireSys.Emb.Emb
public import OAI.NumberTheory.Langlands.WireSys.Storage

/-! One-axis recovery datum. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Spool

open scoped Ac
open Filter WireSys

variable {C : Ac} [Tensor C] {S R : WireSys C}
variable {J G : Type} [DecidableEq J] {X : C}
variable (l : Filter G) (r : G → S.Emb S)

/-- Recovery with a finite storage bank and one focus cut moving with the
fast axis. Crucially, all choices of bank and focus independent of the
other motions; this enables recursive recovery. -/
def Dial (x : (J → G) → S.pred X) : Prop :=
  ∀ (j : J) (ε : ℝ), 0 < ε →
    ∃ (A W : C) (q : Mor W A) (n : ℕ) (b : Fin n → G) (p : Fin n → S.pred A)
      (d : S.pred A),
    0 < S.mass W ∧
    ∀ (s : J → G), ∀ᶠ a in l,
      dist (S.pick q (r a d) (S.bin p (fun k => x (Function.update s j (b k)))))
        (S.ten.lcyl W (x (Function.update s j a))) ≤ ε * S.mass W

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Spool
