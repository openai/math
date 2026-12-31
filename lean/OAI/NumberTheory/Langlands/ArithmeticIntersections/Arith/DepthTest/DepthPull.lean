module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.DepthTest
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.IsogenyMap

/-!
# Pullback of depth test
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac


namespace DepthTest

variable {R S : Arith} (d : S.DepthTest) (J : AddMap R S)

def pull : R.DepthTest where
  holds A B f r := d.holds (J.bundle A) (J.bundle B) (J.g.map f) r

@[simp] theorem pull_holds (A B f r) :
    (d.pull J).holds A B f r ↔ d.holds (J.bundle A) (J.bundle B) (J.g.map f) r := .rfl
@[simp] theorem pull_lower (u r) :
    (d.pull J).Lower u r ↔ d.Lower (J.isogeny u) r := by
  unfold Lower
  rw [J.isogeny_hom]; rfl
@[simp] theorem pull_upper (u r) :
    (d.pull J).Upper u r ↔ d.Upper (J.isogeny u) r := by
  unfold Upper
  rw [J.isogeny_inv]; rfl

theorem Basic.pull {d : S.DepthTest} (h : d.Basic) : (d.pull J).Basic where
  mono hu le := h.mono hu le
  integral := by
    rintro A B f ⟨g, rfl⟩
    exact h.integral ⟨_, J.fiber_eq' ..⟩
  seq hf hg := by rw [pull_holds, AF.map_seq]; exact h.seq hf hg

end DepthTest
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
