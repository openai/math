module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Snake.Play
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Snake.Lace
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Assoc
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Expo

/-!
# Exterior compatibility

1. Associativity of joined stacks (at high sections).
2. Wires via joined stacks, all sections.

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits BSD.SharedCat
open scoped Cut ZeroObject

namespace BSD.P4.Snake

open Filter
open P2 _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound P6 P6.Motion
open Log (Budget)

variable {C : Context} {T : Theme} {I J : Type}
variable {v : I → ℝ} {u : J → ℝ}
variable {o : Voice} {s t : Finset ℝ} {x y : ℝ} {e : Edge ℝ}

variable {d : Duet} {σ σ' : State T (d.left.axes T)}
variable {τ τ' : State T (d.right.axes T)} {υ υ' : State T (d.out.axes T)}

namespace Perf.Orchestra
variable {X : Perf C T v u} (M : X.Orchestra)

set_option maxHeartbeats 30000

variable {i a : ℝ} (hi : i ∈ T.B) (ha : a ∈ T.A) (hx : x ∈ T.L)

lemma assoc_join_high :
    ∀ᶠ t in (X.W .b).rays.high ×ˢ ((X.W .a).rays.high ×ˢ (X.W .l).rays.high),
    (M.join (.ba hi ha)).AssocAt (M.join (.al ha hx) : _) (M.join (.bal hi ha hx) : _)
      (M.join (.bal' hi ha hx) : _) M.σ.day t.1 t.2.1 t.2.2 := by
  exact M.assoc_join_high_impl hi ha hx


lemma play_edgeL
    (j : d.Join σ τ υ) (j' : d.Join σ' τ υ')
    (r : Run e σ σ') (t : Run e υ υ') :
    (M.edgeL j r.live).Rel (M.edgeL j' r.live)
      ((M.player d.left).play r) (Sat.id _) ((M.player d.out).play t) := by
  exact M.play_edgeL_impl j j' r t

lemma play_edgeR
    (j : d.Join σ τ υ) (j' : d.Join σ τ' υ')
    (r : Run e τ τ') (t : Run e υ υ') :
    (M.edgeR j r.live).Rel (M.edgeR j' r.live)
      (Sat.id _) ((M.player d.right).play r) ((M.player d.out).play t) := by
  exact M.play_edgeR_impl j j' r t

end Perf.Orchestra
end BSD.P4.Snake

end OAI.NumberTheory.BirchSwinnertonDyer
