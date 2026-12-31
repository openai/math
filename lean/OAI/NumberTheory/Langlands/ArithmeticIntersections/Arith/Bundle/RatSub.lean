module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.RatAbel

/-!
# Rational cuts are the subobjects in the rational category
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle
open scoped Ac

variable {R : Arith} (A : R.Bundle)

local notation "G" => R.ratClass.gen

theorem rational_ratSub (X : Sb A.inRat) : A.Rational ((G).sub X) := by
  obtain ⟨D,i,j,h,hi⟩ := rat_iff_roof.mp (rat_arrow X.incl)
  change A.Rational ((G).map X.incl).range
  unfold Roof at h
  erw [← (((X.obj : R.Bundle).mapIn_epic _).mpr hi).range_seq, h, mapIn_range]
  exact ⟨_,rfl⟩

theorem rational_iff_ratSub (p : A.Cut) :
    A.Rational p ↔ ∃ X : Sb A.inRat, (G).sub X = p := by
  refine ⟨?_, fun ⟨_,e⟩ => e ▸ rational_ratSub _ _⟩
  rintro ⟨U,rfl⟩
  refine ⟨(A.rat_mapIn U.incl).arrow.range, ?_⟩
  rw [rat_exact.sub_range]
  change (A.mapIn U.incl).range = _
  rw [mapIn_range,Sb.range_incl]

/-- Rational cuts in the interval represented by A are exactly cuts rational upon
taking preimage in the presenting interval of B. For A a direct sum, this applies
to graphs and identifies rational arrows between intervals with RatCat arrows. -/
theorem rational_interval_iff {B : R.Bundle} {D : R.RatCat}
    {i : Mor D B.inRat} {q : Mor D A.inRat} (hi : i.Monic) (hq : q.Epic) (p : A.Cut) :
    A.Rational p ↔ B.Rational (((G).map i).push (((G).map q).pull p)) := by
  erw [rational_iff_ratSub,rational_iff_ratSub]
  constructor
  · rintro ⟨X,rfl⟩
    exact ⟨i.push (q.pull X), by rw [rat_exact.sub_push,rat_exact.sub_pull]⟩
  · rintro ⟨X,e⟩
    exact ⟨q.push (i.pull X), by
      erw [rat_exact.sub_push,rat_exact.sub_pull,e,
        (rat_exact.map_monic hi).pull_push, (rat_exact.map_epic hq).push_pull]⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle
