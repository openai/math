module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Valise.ExtensionCore
import OAI.NumberTheory.Langlands.TensorSbBasic

/-!
# Loop helpers
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Valise

open Arith Set Filter Topology Cardinal
open scoped Ac

namespace Loop

variable {R : Arith} {κ} (l : Loop R κ)
variable {A : R.Bundle} {X Y x y}

theorem mono (hx : l.link A X x) (hy : l.link A Y y) (le : ∀ n, X n ≤ Y n) :
    ∀ᶠ i in l.F, x i ≤ y i := by
  have e : (fun n => gap (X n) (Y n)) = (fun _ => 0) :=
    funext fun n => gap_eq_zero.mpr (le n)
  exact (l.gap_eq hx hy (e.symm ▸ tendsto_const_nhds)).mono fun _ h => gap_eq_zero.mp h

theorem eq (hx : l.link A X x) (hy : l.link A Y y) (eq : ∀ n, X n = Y n) :
    ∀ᶠ i in l.F, x i = y i := by
  filter_upwards [l.mono hx hy (fun n => (eq n).le), l.mono hy hx (fun n => (eq n).ge)]
    with i h k using le_antisymm h k

theorem left (C) (hx : l.link A X x) :
    l.link (Bundle.tensor C A)
      (fun n => (tLeft C.gen).sub (X n)) (fun i => (tLeft C.gen).sub (x i)) := by
  simpa only [Sb.top_tensor] using l.tensor (l.const C ⊤) hx

end Loop

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Valise
