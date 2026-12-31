module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Win
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.WinAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.LocalFerry

/-!
# Closure of local aggregation laws
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed

theorem locAPI [Agg.API] [HaveSpecWin] [WindowAPI] : Agg.LocAPI where
  laws A _ _ r a b h hab := Agg.Laws.localLaws h (Agg.API.laws A h) {
    top k := (WindowAPI.laws r k a b).top
    bot k := (WindowAPI.laws r k a b).bot
    inf k := (WindowAPI.laws r k a b).inf
    sup k := (WindowAPI.laws r k a b).sup
    len k := (WindowAPI.laws r k a b).len
  } hab

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed
