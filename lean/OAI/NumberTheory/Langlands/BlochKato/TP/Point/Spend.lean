module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Point.Compact

/-! Convenience lemmas for pointwise ENNReal cost estimates. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP

namespace Point

open Set
open scoped ENNReal

variable (E : Point) {c d : ℝ≥0∞} {P Q R : E.M → Prop}

theorem payMono (h : E.cost {m | P m} ≤ c) (f : ∀ m, P m → Q m) :
    E.cost {m | Q m} ≤ c :=
  le_trans (E.valid.anti f) h

theorem payFree (h : ∀ m, P m) : E.cost {m | P m} ≤ c :=
  E.payMono (P := fun _ => True) (by simp [E.valid.univ]) fun m _ => h m

theorem payBind (h : E.cost {m | P m} ≤ c)
    (k : ∀ m, P m → E.cost {n | Q (n * m)} ≤ d) :
    E.cost {m | Q m} ≤ c + d := by
  refine le_trans (E.valid.anti inter_subset_right) <|
    (E.valid.trans _ _).trans (add_le_add h ?_)
  exact iSup₂_le k

theorem payBoth (h : E.cost {m | P m} ≤ c) (k : E.cost {m | Q m} ≤ d)
    (f : ∀ m, P m → Q m → R m) :
    E.cost {m | R m} ≤ c + d := by
  refine le_trans (E.valid.anti ?_) <| (E.cost_inter _ _).trans (add_le_add h k)
  exact fun m t => f m t.1 t.2

end Point

end OAI.NumberTheory.Langlands.BlochKato.TP
