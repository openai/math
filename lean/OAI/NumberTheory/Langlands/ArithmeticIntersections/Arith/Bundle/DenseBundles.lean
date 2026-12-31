module

public import OAI.NumberTheory.Langlands.WireSys.ArithModel.Resolution.Realizes
import OAI.NumberTheory.Langlands.LengthRanked

/-! # Rational density under presentations -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle

variable {R : Arith} {A B : R.Bundle}

theorem dense_of_monic (h : Dense {p | B.Rational p})
    {f : Mor A.obj B.obj} (hf : f.Monic) :
    Dense {p | A.Rational p} := by
  have he := (A.monic_map_iff B f).mpr hf
  have hs : Function.Surjective (A.map B f).pull := fun _ => ⟨_, he.pull_push _⟩
  refine (hs.denseRange.dense_image (A.map B f).continuous_pull h).mono ?_
  rintro _ ⟨p, hp : B.Rational _, rfl⟩
  exact hp.pull A f

theorem dense_of_epic (h : Dense {p | B.Rational p})
    {f : Mor B.obj A.obj} (hf : f.Epic) :
    Dense {p | A.Rational p} := by
  have he := B.epic_map A hf
  have hs : Function.Surjective (B.map A f).push := fun _ => ⟨_, he.push_pull _⟩
  refine (hs.denseRange.dense_image (B.map A f).continuous_push h).mono ?_
  rintro _ ⟨p, hp : B.Rational _, rfl⟩
  exact hp.push A f

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle
