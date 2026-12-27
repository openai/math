module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.ScalarStamp
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Emit

import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.TestBench


public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits
namespace BSD.P3.Raw.Sheet
open Stars P4 Formal

variable {C : Context} (D : Sheet C)

lemma testsVC (n M) (c : Child) :
    Subdivision (D.systemVC n M c) ∧
    AcyclicShrink (D.systemVC n M c) ∧
    PlumpTest (D.systemVC n M c) D.width := by
  exact testBenchV D n M c

lemma testsYC (S M) (c : Child) :
    Subdivision (D.systemYC S M c) ∧
    AcyclicShrink (D.systemYC S M c) ∧
    PlumpTest (D.systemYC S M c) D.width := by
  exact testBenchY D S M c

variable {n : Node} (a : Wheel C n)

lemma act_maps {M N : FAb} {f : Paint → (M ⟶ N)}
    (hf : n.Label a.val.face f) :
    (D.tag a M).Maps (D.tag a N) ((incl C).map (D.act a f)) := by
  exact actTest D a hf

lemma tap_factors (M : FAb) :
    ∃ t, t ≫ (D.tag a M).ba = (incl C).map (D.tap a M) := by
  exact tapTest D a M

end BSD.P3.Raw.Sheet

end OAI.NumberTheory.BirchSwinnertonDyer
