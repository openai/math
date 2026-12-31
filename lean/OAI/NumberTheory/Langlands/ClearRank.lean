module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Degree
public import OAI.NumberTheory.Langlands.RankSub
import Mathlib.Topology.Semicontinuity.Basic

/-! # Clear cut sublattice -/

public section

namespace OAI.NumberTheory.Langlands

theorem Degree.isRankSub_zero {L : Type*} [Lattice L] [BoundedOrder L] [Ranked L]
    (D : Degree L) (h : ∀ x, D x ≤ 0) (ht : D ⊤ = 0) :
    IsRankSub {x | D x = 0} where
  bot_mem := D.bot
  top_mem := ht
  sup_mem {x y} hx hy :=
    (h _).antisymm (by
      have p := D.supermod x y
      rw [show D x = _ from hx, show D y = _ from hy, add_zero] at p
      exact p.trans (add_le_of_nonpos_right (h _)))
  inf_mem {x y} hx hy :=
    (h _).antisymm (by
      have p := D.supermod x y
      rw [show D x = _ from hx, show D y = _ from hy, add_zero] at p
      exact p.trans (add_le_of_nonpos_left (h _)))
  closed := by
    let := Ranked.metricSpace L
    have : {x | D x = 0} = {x | 0 ≤ D x} :=
      Set.ext fun x => ⟨fun h' => (show 0 ≤ D x from (show D x = 0 from h').ge),
        fun h' => (h x).antisymm h'⟩
    rw [this]
    exact D.upperSemicontinuous.isClosed_preimage _

namespace ArithmeticIntersections.Arith.Bundle

variable {R : Arith} [Coherent R] {A : R.Bundle}

theorem Neutral.isRankSub_clear (h : A.Neutral) :
    IsRankSub {X : A.Cut | A.Clear X} := by
  apply A.degree.isRankSub_zero h.nonpos
  change A.d ⊤ = 0
  apply (h.nonpos _).antisymm
  simpa [h.deg] using A.deg_le_d_top

end ArithmeticIntersections.Arith.Bundle

end OAI.NumberTheory.Langlands
