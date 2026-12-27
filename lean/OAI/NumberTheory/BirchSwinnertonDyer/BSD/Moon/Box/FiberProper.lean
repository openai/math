module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.RulerCore
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.DerivedBaseChange
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.BoxPrimary
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.FiberBaseChange

/-! # Proper base change for the ruler -/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box

open CategoryTheory

variable {p : Nat.Primes} {X Y V W : Land}
  {a : W ⟶ Y} {b : V ⟶ X} {f : Y ⟶ X} {g : W ⟶ V} {A : Box Y}

/-- Derived direct image along a relative projective line
commutes with arbitrary base change, for complexes with
primary cohomology at a prime invertible on the base. -/
theorem bc_isP (v : X.Inv p) (hf : IsP f) (sq : PB a g f b) (hA : Primary p A) :
    BC sq.w A := by
  exact bc_on_points sq (hf.bc sq).ft (fun _ _ _ _ q =>
    ⟨bc_ruler_ac (v.pull b) (hf.bc sq) q (hA.pull a),
      bc_ruler_ac v hf (q.paste_horiz sq) hA⟩)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box
