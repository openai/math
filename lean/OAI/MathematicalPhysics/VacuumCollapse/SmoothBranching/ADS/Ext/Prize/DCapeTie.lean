module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Prize.RSiloPrize
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.FareWallet

/-!
# Agreement of equations to specified accuracy

Common currency for erasing needles (ADS dann, on omitting expensive leaves).
Two effective systems agree to this price here: both the vacuum density
and the spatial Hamiltonian. Thus accuracy achieved (with whatever plate
target in the optical problem) carries over.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Prize

set_option autoImplicit false

@[expose] public section

open ZoomCalc

variable [Zoom]

structure Tie (q : ℝ) (x : Fin 4 → K) (a b : Prize K KC) : Prop where
  E : Price q (a.E x - b.E x)
  graph (ξ : Fin 3 → K) : ExactPrice 0 ξ → Price q (a.graph (x, ξ) - b.graph (x, ξ))

variable {q : ℝ} {x : Fin 4 → K} {a b c : Prize K KC}

theorem Tie.mono (h : Tie q x a b) {p : ℝ} (h' : p ≤ q) : Tie p x a b :=
  ⟨h.E.mono h', fun ξ hξ => (h.graph ξ hξ).mono h'⟩

theorem Tie.symm (h : Tie q x a b) : Tie q x b a :=
  ⟨h.E.sub_symm, fun ξ hξ => (h.graph ξ hξ).sub_symm⟩

theorem Tie.trans (h : Tie q x a b) (h' : Tie q x b c) : Tie q x a c :=
  ⟨h.E.sub_trans h'.E, fun ξ hξ => (h.graph ξ hξ).sub_trans (h'.graph ξ hξ)⟩

theorem Tie.unit (h : Tie q x a b) {ξ : Fin 3 → K} (hξ : ξ ⬝ᵥ ξ = 1) :
    Price q (a.graph (x, ξ) - b.graph (x, ξ)) :=
  h.graph ξ (D.Purse.band hξ x)

theorem Fits.tie {h : Hall K} {μ : K} {p : Plate K}
    (ha : a.Fits h μ q p x) (ht : Tie q x a b) :
    b.Fits h μ q p x :=
  ha.change_prize (fun i j => ht.symm.E.entry i j) (fun _ u _ => ht.symm.unit u)

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Prize
