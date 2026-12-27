module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Patch.TestsBasic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Patch.Problem.Present

/-!
# Linear presentation by finite testing

Under the formal properties in `Testable` and the
Greenberg–Wiles-type cardinality identity, our pair of linear
problems can be displayed, **at any finite coefficients**, by a
matrix with prescribed column-row excess and by its transpose.
If in addition all solutions are controlled by finite ones as
specified in `Rises`, these presentations work at arbitrary coefficients.
-/
public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Patch.Problem

variable {R U V : Type} [CommRing R] [TopologicalSpace R] [Tight R]
    {P : Problem R U} {Q : Problem R V} {d : ℕ}

theorem Counts.exists_screen_finite (c : P.Counts Q d) (hP : P.Testable) (hQ : Q.Testable) :
    ∃ S : Screen R U, S.Size d ∧ S.RealizesFinite P := by
  exact c.screen_impl hP hQ

theorem Counts.transpose_finite (c : P.Counts Q d) (hQ : Q.Testable)
    {S : Screen R U} (hz : S.Size d) (h : S.RealizesFinite P) :
    ∃ G hG, (S.transpose G hG).RealizesFinite Q := by
  exact c.transpose_impl hQ hz h

theorem Counts.exists_screen (c : P.Counts Q d) (hP : P.Testable) (hQ : Q.Testable)
    (r : P.Rises) : ∃ S : Screen R U, S.Size d ∧ S.Realizes P :=
  let ⟨S, hz, h⟩ := c.exists_screen_finite hP hQ
  ⟨S, hz, h.realizes r⟩

theorem Counts.transpose (c : P.Counts Q d) (hQ : Q.Testable) (r : Q.Rises)
    {S : Screen R U} (hz : S.Size d) (h : S.Realizes P) :
    ∃ G hG, (S.transpose G hG).Realizes Q :=
  let ⟨G, hG, t⟩ := c.transpose_finite hQ hz h.finite
  ⟨G, hG, t.realizes r⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Patch.Problem
