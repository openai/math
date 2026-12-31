module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ExtensionBasic
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Strong
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TokenRange
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Full
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.StrongCuts
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Map.Strong.StrongSlope
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Faithful
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.SatDegree
import OAI.NumberTheory.Langlands.AFBasic

/-!
# Preservation rules in shadowed diagrams

For both legs, on both coherent and generic categories. These are
the consequences of the maps used to interpret `mixed:richness`,
item 1; we don't formalize a syntax logic.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed

namespace Rich
open Arith
open scoped Ac

variable {R S : Arith} [Coherent R] [Coherent S]

structure Carries (m : Map R S) : Prop where
  eqn (s : Token.Side) {X Y : s.cat R} (f g : Mor X Y) :
    (s.functor m).map f = (s.functor m).map g ↔ f = g
  exact_pair (s : Token.Side) {X Y Z : s.cat R} (f : Mor X Y) (g : Mor Y Z) :
    ExactA ((s.functor m).map f) ((s.functor m).map g) ↔ ExactA f g
  bundle (X : R.C) : IsBundle (m.c X) ↔ IsBundle X
  rational (A : R.Bundle) (V : A.Cut) :
    (m.bundle A).Rational (m.g.sub V) ↔ A.Rational V
  /-- Total diagram, in positive primitive form with variables and equations
  grouped (e.g. biproducts with biproduct projections). -/
  pp {X Y Z : R.G} (law : Mor X Y) (π : Mor X Z) :
    S.rank ((m.g.map π).push (m.g.map law).ker).obj = R.rank (π.push law.ker).obj
  slope (A : R.Bundle) : (m.bundle A).slope = A.slope

theorem carries {m : Map R S} (h : m.Strong) : Carries m where
  eqn s := by
    cases s
    · exact fun _ _ => ⟨fun e => m.faithfulC e, congrArg _⟩
    · exact fun _ _ => ⟨fun e => m.faithfulG e, congrArg _⟩
  exact_pair s := by
    cases s
    · exact fun _ _ => ⟨m.faithfulC.of_map_exact, m.exactC.map_exact⟩
    · exact fun _ _ => ⟨m.faithfulG.of_map_exact, m.exactG.map_exact⟩
  bundle X := ⟨fun _ => m.isBundle_of_c X, fun _ => m.isBundle⟩
  rational A V := by rw [← Bundle.d_ne_bot, ← Bundle.d_ne_bot, h.d]
  pp law π := by rw [← m.exactG.sub_ker, ← m.exactG.sub_push, m.rank_g_sub]
  slope := h.slope

end Rich

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed
