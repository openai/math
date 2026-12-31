module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Compulsory.Certificate
public import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Trim

/-!
# Trim for certificates
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Script

open ArithmeticGeometry.Langlands.Script Generic
open scoped Ac

namespace Compulsory

variable {P : Type} [AddSemigroup P] {L : Type} {ar : L → Type} [∀ l, Finite (ar l)]
variable {C : Ac.{0}} [Abel C] [Scalar C] {Y : C}

/-- Solutions at every padded support yield an unpadded one. -/
theorem trim_solutions (pad : ℕ → P) (w : P → Sb Y) (h : Trim w pad)
    (g : Pal ar Y) (j : Job ar P) (u : P) (s : Sb (Vec (Fin j.n) Y))
    (hs : ∀ n, s ≤ j.R.sol g (w ∘ shift j (u + pad n))) :
    s ≤ j.R.sol g (w ∘ shift j u) := by
  intro y hy
  refine j.R.mem_sol.mpr ⟨fun x => ?_, (j.R.mem_sol.mp (hs 0 hy)).2⟩
  have hx : (proj Y x).push s ≤ w (u + j.p x) := by
    apply h
    rintro n _ ⟨z, hz, rfl⟩
    exact (j.R.mem_sol.mp (hs n hz)).1 x
  exact hx ⟨y, hy, rfl⟩

end Compulsory

end OAI.NumberTheory.Langlands.BlochKato.TP.Script
