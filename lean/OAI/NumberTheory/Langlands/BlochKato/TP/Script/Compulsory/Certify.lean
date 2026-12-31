module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Compulsory.Almost
public import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Compulsory.Certificate
public import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Trim
public import OAI.ArithmeticGeometry.Langlands.Script.Scalar.ULScalarBase
public import OAI.NumberTheory.Langlands.ULPlan.Columns
import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Compulsory.CertificateTrim
import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Compulsory.Exactify

/-!
# Certifying via measured ultralimit
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Script

open ArithmeticGeometry.Langlands.Script Generic Filter
open scoped Ac

namespace Compulsory

variable {I : Type} {C : I → Ac.{0}} [∀ i, Abel (C i)] [∀ i, Measured (C i)]
variable {U : UFrame I}
variable [∀ i, Scalar (C i)]
variable {P : Type} [AddSemigroup P] {L : Type} {ar : L → Type} [∀ l, Finite (ar l)]

variable [Serre.Available.{0}] (Q : ULPlan U C) (wt : ∀ i, Q.weight i = (len (C i)).en)
variable (X : Q.cat) (w : ∀ i, P → Sb (X.rep i)) (g : ∀ i, Pal ar (X.rep i))
variable (W : P → Sb X) (G : Pal ar X)
variable (sols : ∀ (j : Job ar P) u,
  Q.columns X (fun i => j.R.sol (g i) (w i ∘ shift j u)) =
    j.R.sol G (W ∘ shift j u))
include wt sols

theorem positive_of_nonzero (pad : ℕ → P) (j : Job ar P)
    (h : ∀ n, output W G j (pad n) ≠ ⊥) :
    Positive U (fun i => ⟨_, w i⟩) g pad j := by
  intro n
  specialize h n
  rw [output, ← sols, columns_proj] at h
  exact positive Q wt X _ h

theorem certify (hw : ∀ p, Q.sub X (fun i => w i p) = W p)
    (valid : L → Prop) (pad : ℕ → P) (ht : Trim W pad)
    (ha : Almost U valid pad (fun i => ⟨_, w i⟩) g) :
    Certificate valid pad W G := by
  obtain ⟨M, hM, hm⟩ := ha
  let m j x := Q.map X X (fun i => M i j x)
  refine ⟨{f | ∃ j x, m j x = f}, ?_, ?_⟩
  · rintro _ ⟨j, x, rfl⟩ _ ⟨k, y, rfl⟩
    change m k y ≫ₐ m j x = m j x ≫ₐ m k y
    dsimp only [m]
    rw [← Q.map_seq, ← Q.map_seq]
    exact congrArg (Q.map X X) (funext fun i => (hM i j k x y).eq)
  · intro j fits nz
    specialize hm j fits (positive_of_nonzero Q wt X w g W G sols pad j nz)
    refine ⟨m j, fun x => ⟨j, x, rfl⟩, ?_, ?_⟩
    · exact monic Q wt X _ (fun ε hε => (hm ε hε).1)
    intro u
    rw [Mor.sends_iff_push]
    refine trim_solutions pad W ht G j u _ (fun n => ?_)
    rw [← Mor.sends_iff_push, ← sols, ← hw]
    exact sends_lift Q wt X (fun i => M i j) _ _ (fun ε hε => (hm ε hε).2 u n)

end Compulsory

end OAI.NumberTheory.Langlands.BlochKato.TP.Script
