module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Elim.Transmit
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Elim.VineSide
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Elim.VineJoin
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Elim.VineLimit
import OAI.NumberTheory.Langlands.WireSys.RankHom

/-!
# Transmission through elimination
-/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Elim

open scoped Ac

variable {O : Arith} {I : O.B → Type} {x y : Run I}

public theorem Reach.mirrors {h : Hub O} {H} {s : Tile.Sheet h.F I H}
    (r : Reach x h @s) (A : O.B) : Mirrors r A := by
  induction r with
  | start => exact Mirrors.start
  | annex _ B ih => exact ih.annex B
  | back _ f mf hr ih => exact ih.back f mf hr
  | send _ f ef hk ih => exact ih.send f ef hk
  | merge _ _ ih jh => exact ih.merge jh
  | limit L hs ht ih => exact Mirrors.limit L hs ht ih

namespace Exit

variable {k : Hub O} (t : Exit y k) (r : x.To y) {A : O.B}

private noncomputable abbrev embed :
    RankHom (Sb (k.F A)) (Sb (y.gen ⊗ₒ y.F A)) :=
  t.e.rankHom A

private theorem represents {z : x.Score A} {w : k.Bare A}
    (h : Leads x k t.seed z w) :
    ∃ u : Vine x A, u.Safe ∧ u.src = z ∧ u.read r = (embed t).mapScore2 w := by
  induction h with
  | @echo z w h hz =>
    choose i h1 h2 using h
    let a : Leaf x A := ⟨z,i,h1,hz⟩
    refine ⟨.atom a, .atom a, rfl, Score2.ext (funext fun b => ?_)⟩
    rw [Vine.read, a.ge_read]
    change y.seed (i b) = t.e (w.ge b)
    rw [h2, t.eq]
  | add _ _ hf ih jh =>
    obtain ⟨u,hu,rfl,eu⟩ := ih
    obtain ⟨v,hv,rfl,ev⟩ := jh
    refine ⟨.add u v, .add hu hv hf, rfl, ?_⟩
    rw [Vine.read, eu, ev]
    exact Score2.toScore_injective ((embed t).mapScore_add ..).symm

include r in
public theorem transmits : Transmits x k t.seed where
  toSolves := t.solves r
  unique {A} _ _ _ h h' := by
    obtain ⟨u,hu,eu,ru⟩ := represents t r h
    obtain ⟨v,hv,ev,rv⟩ := represents t r h'
    have eq := (r.mirrors A).eq hu hv (eu.trans ev.symm)
    rw [ru,rv] at eq
    exact Score2.ext (funext fun b => (embed t).injective zero_lt_one
      (congrArg (fun z : y.Score A => z.ge b) eq))

end Exit
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Elim
