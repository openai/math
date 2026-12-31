module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Join.Path
import OAI.NumberTheory.Langlands.BlochKato.TP.Join.Walk
import OAI.NumberTheory.Langlands.BlochKato.TP.Join.Supply
import OAI.NumberTheory.Langlands.BlochKato.TP.Twist.Closure

public section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Join

open Script ArithmeticGeometry.Langlands.Script

theorem pathAPI [Serre.Available.{0}] : PathAPI := by
  intro P α _ _ _ _ _ b R hr I U C hreg hall y snd cache Y hmeet hlen peel tr μ _ _
  obtain ⟨A,k,v,avail⟩ := cache
  let pool : Twist.Pool A := {
    ok := fun C g => Stock R b k Y C g
    drop := fun h => Stock.drop h
    ul := Stock.ul hr }
  have reg : R (StageCat.rank U C).cat := hr U (fun i => (C i).cat) hreg
  have enough : pool.Supply μ := fun n => ⟨StageCat.rank U C,
    supply v snd reg hall (avail _) Y hmeet hlen peel⟩
  obtain ⟨D,g,hstock,rect,⟨ink⟩⟩ := Twist.dialAPI pool μ enough
  exact Stock.union (show Stock R b k Y D g from hstock) hr v tr rect ink

end OAI.NumberTheory.Langlands.BlochKato.TP.Join
