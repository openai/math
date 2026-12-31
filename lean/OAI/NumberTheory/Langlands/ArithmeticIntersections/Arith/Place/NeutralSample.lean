module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormalF
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval.LocalEvalLength
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.NeutralCat
public import OAI.NumberTheory.Langlands.LocalGeneric
public import OAI.NumberTheory.Langlands.AF.LocalExact
public import OAI.NumberTheory.Langlands.AF.Scales
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.LocalCoreInst
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.WindowRat

/-!
# Sampling neutrals

Send the neutral category into formal bundles after a local exact functor
(e.g. a realization of an evaluation). The induced functor to the local
generic category scales with factor one.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place

variable {R : Arith} (v : R.Place) [v.Central]

theorem strictShort_formal {X Y Z : R.C} [IsBundle X] [IsBundle Y] [IsBundle Z]
    {f : Mor X Y} {g : Mor Y Z} (h : ShortExactA f g) :
    StrictShort (v.formalMap f) (v.formalMap g) := by
  intro d
  have k := v.short_reduce (-d) 0 h
  exact ⟨k.monic, k.exact, k.epic⟩

variable {C : Ac.{0}} [Abel C] [TauDepth C]
  {F : AF v.Tors C} (h : F.LocalExact)

abbrev nSample : AF R.N (FB C) :=
  R.nIncl.seq (v.formalF.seq h.fb)

theorem nSample_strict {X Y Z : R.N} {f : Mor X Y} {g : Mor Y Z}
    (k : ShortExactA f g) :
    StrictShort ((v.nSample h).map f) ((v.nSample h).map g) :=
  h.strictShort (v.strictShort_formal (R.exact_nObj k))

variable [Measured C]

theorem nSample_len (e : v.Eval) (k : ∀ X, Langlands.len C (F X) = e.length X) (A : R.N) (d : ℝ) :
    Langlands.len C (win d (v.nSample h A)) = max d 0 * Langlands.len R.N A := by
  change Langlands.len C (F (v.tailT d (R.nObj A))) = _
  rw [k, v.eval_tailT]
  exact congrArg (max d 0 * ·) (R.rank_iso (R.nGenericIso.app A))

variable [LengthComplete C] [GenericSeed.{0}]

abbrev nSampleGen : AF R.N (FG C) :=
  (v.nSample h).seq (Langlands.gen C)

theorem exact_nSampleGen : (v.nSampleGen h).Exact :=
  fun _ _ _ _ _ k => (v.nSample_strict h k).gen

theorem nSampleGen_scales (e : v.Eval) (k : ∀ X, Langlands.len C (F X) = e.length X) :
    (v.nSampleGen h).Scales 1 := by
  refine ⟨v.exact_nSampleGen h, fun X => ?_, zero_le_one⟩
  change Langlands.len _ (Langlands.gen C (v.nSample h X)) = _
  rw [len_gen, v.nSample_len h e k, max_eq_left zero_le_one]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place
