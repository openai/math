module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Found
public import OAI.NumberTheory.Langlands.Serre.Quo.QLinear
import OAI.NumberTheory.Langlands.Under
import OAI.NumberTheory.Langlands.ULPlan.Complete
import OAI.NumberTheory.Langlands.SbFactor
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.SizeMore

/-!
# Generic limit from Serre category
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open CategoryTheory.Langlands

open scoped Ac Topology
open Filter (Tendsto)

variable {I : Type} {U : UFrame I} {R : I → Arith}


open ALim
open Cardinal

variable [Serre.Available.{0}]

private theorem small (κ) (hi : ℵ₀ ≤ κ) (h : ∀ i, (R i).SizeLE κ) :
    (plan U R).cat.SizeLE (κ ^ #I) where
  obj := by
    refine le_trans (mk_le_of_injective (f := fun X => ((plan U R).repr X).val) ?_)
      (smallPi fun i => (h i).g.obj)
    intro X Y e
    exact congrArg (plan U R).q (Subtype.ext e)
  mor X Y :=
    (mk_le_of_injective Mor.graph_injective).trans <|
    (mk_le_of_surjective ((plan U R).sub_surjective _)).trans <|
      smallPi fun i => smallSb hi (h i).g _

theorem Found.exists_found (U : UFrame I) (R : I → Arith) [U.CI] :
    Nonempty (Found U R) := by
  let P := plan U R
  let g : Gen := {
    G := P.cat
    exact_leftG := tLeft_exact
    rank := len P.cat
    rank_exact := fun _ _ _ _ _ h => (len _).add h
    rank_pos := fun _ h => lt_of_le_of_ne ((len _).nonneg _) (fun e => h (Measured.faithful _ e.symm))
    rank_unit := len_tUnit _
    rank_tensor := len_tObj
  }
  exact ⟨{
    gen := g
    complete := inferInstanceAs (LengthComplete P.cat)
    q := P.qT
    exact := P.q_exact
    rank := fun X => U.ranked_transfers _ (P.q X)
    eso := fun X => ⟨P.repr X, ⟨.refl _⟩⟩
    cuts := fun X => P.sub_surjective (P.q X)
    size := small
  }⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
