module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Pics

import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CT.Impl

@[expose] public noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CT

open CategoryTheory


open GS.Var

/-- Cohomological existence core for duality. Some geometric
translate makes the indicated twist fail "multiplicative without sections". -/
theorem translate
    {K : Type} [Field K] (A : AV K) (M L : LineBundle A.space)
    (very : L.IsVeryAmpleClosed)
    (pos : ∃ N : ℕ, Nontrivial (M * L^N).Section)
    (absurdity : ∀ (n : ℕ), 0 < n → ∀ {F : Type} [Field F] (i : K →+* F),
      let G := A.toGS.bc i
      ∀ y : G.Var (Sch.trivial F),
        let π : G.space ⟶ Sch.trivial F := ⟨fun _ _ => .unit, fun _ _ _ => rfl⟩
        let N := (M * (L^n)⁻¹).bc i *
          ((L^n).bc i).pull (gen G - precomp π y).mor
        G.Primitive N.cl ∧ Subsingleton N.Section) :
    False := by
  exact translate_impl A M L very pos absurdity

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CT
