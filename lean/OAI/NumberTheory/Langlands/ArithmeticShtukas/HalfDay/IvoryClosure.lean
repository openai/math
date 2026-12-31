module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.HalfDay
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.UV.Ivory
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Regional.Amber
import OAI.NumberTheory.Langlands.LatticeModifications.Day.BureauDay
import OAI.NumberTheory.Langlands.ArithmeticShtukas.HalfDay.Lantern
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cabaret.GActivation
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cabaret.CareerClosure
import OAI.NumberTheory.Langlands.LatticeModifications.AlmanacClosure
import OAI.NumberTheory.Langlands.ArithmeticShtukas.UV.Crew.Porcelain

/-!
# Ivory Era law
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.HalfDay

open _root_.Filter LatticeModifications
open scoped AG.Concrete Concrete

theorem ivory [Zenith] :
    ∀ᶠ t in season, Regional.AmberLaw t.W t.d → UV.Ivory t.W t.d := by
  filter_upwards [tendsto_day.eventually Day.bureau, yearReady, Cabaret.club]
    with t bureau year club amber
  apply UV.Crew.ivory
  exact {
    big := t.big
    secant := inferInstance
    bureau := bureau
    songs := ⟨fun sub x y => Cabaret.CardG.sings (Cabaret.stroll t) sub x y⟩
    house := club.house
    treaty := club.treaty
    year := year
    vera q hq := (t.day.almanac _ (t.g.strong q.p hq) q.eval _).2
    seat room := amber.rseated room
    r room book := let h := amber.rvenue room book; ⟨h.backs,h.patron⟩
    g room book := let h := amber.gvenue room book; ⟨h.backs,h.patron⟩
  }

end OAI.NumberTheory.Langlands.ArithmeticShtukas.HalfDay
