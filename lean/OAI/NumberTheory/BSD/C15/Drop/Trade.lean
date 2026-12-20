module
public import OAI.NumberTheory.BSD.C15.Mixed.Slot
import OAI.NumberTheory.RankCircuits.Cash

/-!
# Trade parameters

Pairs x,y of marker and auxiliary axes. Widths $w_i$ are being decreased
to $v_i$. The difference test uses depth $e$.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.Mixed

structure Trade (X : Case) where
  x : Pair
  y : Pair
  c : ℚ
  v₁ : ℚ
  v₂ : ℚ
  w₁ : ℚ
  w₂ : ℚ
  e : ℚ
  hx : x.Valid
  hy : y.Valid
  apart : x.Apart y
  label : label X x.u = label X y.u
  hv₁ : 0 < v₁
  hv₂ : 0 < v₂
  gap₁ : v₁ < w₁
  gap₂ : v₂ < w₂
  he : 0 < e
  thin : e / (w₁ - v₁) + e / (w₂ - v₂) < 1

namespace Trade
variable {X : Case} (T : Trade X)

theorem hw₁ : 0 < T.w₁ := T.hv₁.trans T.gap₁

theorem hw₂ : 0 < T.w₂ := T.hv₂.trans T.gap₂

theorem add_lt₁ : T.v₁ + T.e < T.w₁ := by
  cash only [T.gap₁, T.gap₂, T.he, T.thin]

theorem add_lt₂ : T.v₂ + T.e < T.w₂ := by
  cash only [T.gap₁, T.gap₂, T.he, T.thin]

end Trade
end OAI.NumberTheory.BSD.Mixed
