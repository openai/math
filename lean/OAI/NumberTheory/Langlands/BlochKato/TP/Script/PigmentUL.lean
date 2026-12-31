module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Pigment.PigmentTests
public import OAI.ArithmeticGeometry.Langlands.Script.PalColumn.PalColumnUL
public import OAI.NumberTheory.Langlands.ULPlan.ConsoleTransfer

/-!
# Elliptic column laws under ultralimits
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Script

open scoped Ac

open ArithmeticGeometry.Langlands.Script ED
open scoped Scalar

variable {V : Type}
open Filter ULPlan

variable {I : Type} {U : UFrame I} {C : I → Ac.{0}} [∀ i, Abel (C i)]
  [Serre.Available.{0}]
variable (P : ULPlan U C)

variable (X : P.cat)

theorem Lens.sub_shadow (l : Lens V) (p : ∀ i, Sb (copies l.Index (X.rep i))) :
    P.sub X (fun i => l.shadow (p i)) = l.shadow (P.columns X p) := by
  rw [← P.unitConsole_take]
  unfold shadow
  rw [Console.take_sup]
  exact congrArg₂ (· ⊔ ·)
    ((Console.sends_proj (fun _ => P.unitConsole X) _).push p)
    ((Console.sends_proj (fun _ => P.unitConsole X) _).push p)

namespace Pigment

abbrev limitOf (γ : ∀ i, Pigment V (X.rep i)) : Pigment V X :=
  fun l => P.columns X (fun i => γ i l)

variable [∀ i, Scalar (C i)] [Scalar P.Seq] [Scalar P.cat]

theorem follows_limitOf (hq : Scalar.Pres P.q) (he : ∀ i, Scalar.Pres (P.eval i))
    (γ : ∀ i, Pigment V (X.rep i)) :
    Follows U.f γ (limitOf P X γ) := by
  intro J _ A B h
  have k := (P.rowConsole J X).take_mono_ae h
  change P.columns X _ ≤ P.columns X _ at k
  simpa only [A.columns P hq he X γ (fun _ _ => ⊤),
    B.columns P hq he X γ (fun _ _ => ⊤), P.sub_top] using k

end Pigment
end OAI.NumberTheory.Langlands.BlochKato.TP.Script
