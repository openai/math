module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Hedge.Bond
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Hedge.Picard
public import OAI.NumberTheory.Langlands.Stabilizers
public import OAI.NumberTheory.Langlands.Evaluators
public import OAI.NumberTheory.Langlands.Subtotal
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Reversal.Reflects.ReversalEval

/-!
# Agreement on motion-theoretic data
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Hedge

open ArithmeticIntersections Arith FundamentalCurve

variable {B E : Base} [B.Valid] [E.Valid]
variable {F : Type} [Field F] [NumberField F] (ι : ClosureHom ℚ F)

section
variable (T : Tower B)

abbrev maxLevel := subtotal T.K
abbrev stabilizer (p) (e : MotionEval T.K p) := e.stab

variable [HaveStabilizers] [T.Valid]

abbrev census := fins T.K
-- Explicit ι to avoid binder order ambiguity.
abbrev placements (j : ClosureHom ℚ F) := frobs T.K j
abbrev GoodPic (j : ClosureHom ℚ F) := IsPicardMap (K := T.K) (ι := j)

end

section
variable (T : Tower B)

theorem maxLevel_rule {S} {H : Subgroup T.K} [H.Normal] (hc : IsClosed (H : Set T.K))
    (h : ∀ p ∉ S, ∀ e x, (1,x) ∈ stabilizer T p e → x ∈ H) :
    maxLevel T S ≤ H :=
  subtotal_le hc h

theorem maxLevel_closed {S} : IsClosed (maxLevel T S : Set T.K) := subtotal_closed

theorem maxLevel_mem {S : Finset Nat.Primes} (p : Nat.Primes) (hp : p ∉ S) (e) (x) :
    (1,x) ∈ stabilizer T p e → x ∈ maxLevel T S :=
  mem_subtotal hp e

variable [HaveStabilizers] [T.Valid]

theorem census_placements : placements T ι = float ι (census T) := frobs_eq ι

theorem census_goodPic : GoodPic T ι = Serves ι (census T) :=
  funext fun f => propext (isPicardMap_iff ι f)

theorem goodPic_unique [PrimeDistribution T.K] {f g}
    (hf : GoodPic T ι f) (hg : GoodPic T ι g) : f = g :=
  IsPicardMap.unique hf hg

end

variable (T : Tower B) (ξ : Back T E)

theorem maxLevel_match {r : Reversal B.R E.R} (h : B.Dual E r) [EvalSimplex]
    (m : ∀ {p e f}, (h.prime p).Matches e f →
      stabilizer T p e = stabilizer (turn T ξ) p f) :
    maxLevel T = maxLevel (turn T ξ) := by
  funext S; apply le_antisymm
  · refine maxLevel_rule T (maxLevel_closed (turn T ξ) (S := S)) ?_
    intro p hp e x
    rw [m ((h.prime p).matches_eval e)]
    exact maxLevel_mem (turn T ξ) p hp _ x
  · refine maxLevel_rule (turn T ξ) (maxLevel_closed T (S := S)) ?_
    intro p hp f x
    rw [← m ((h.prime p).symm.matches_eval f).symm]
    exact maxLevel_mem T p hp _ x

variable [HaveStabilizers] [T.Valid] [(turn T ξ).Valid]

theorem placements_match (m : census T = census (turn T ξ)) :
    placements T ι = placements (turn T ξ) ι := by
  rw [census_placements, census_placements, m]

theorem goodPic_match (m : census T = census (turn T ξ)) :
    GoodPic T ι = GoodPic (turn T ξ) ι := by
  rw [census_goodPic, census_goodPic, m]

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Hedge
