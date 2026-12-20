module
public import OAI.NumberTheory.BSD.C03.Slope.Conv

/-!
Two-strike call drop bound, specialized to cuts in a tensor product.
-/

@[expose] public section
set_option autoImplicit false

open OAI.NumberTheory.HeckeWeil.AR
namespace OAI.NumberTheory.BSD
namespace C09.Pivot

class BoxAPI : Prop where
  callOn_tens_clear
      {A : AC} [A.Tensor] [A.Ambient] {B C : A.Bundle}
      {x : B.Cut} {y : C.Cut}
      (hx : B.Good x) (hy : C.Clear y) (t : ℝ) :
    (B ⊗ᵦ C).D.callOn (x ⊗ₛ y) t =
      B.D.callOn x t * len y
  callBetween_tens_clear
      {A : AC} [A.Tensor] [A.Ambient] {B C : A.Bundle}
      {x : B.Cut} {y : C.Cut}
      (hx : B.Good x) (hy : C.Clear y) (t : ℝ) :
    (B ⊗ᵦ C).D.callBetween (x ⊗ₛ y) (x ⊗ₛ ⊤) t =
      B.D.callOn x t * (total C.Cut - len y)
  callOn_meet_tens_le
      {A : AC} [A.Tensor] [A.Ambient] {B C : A.Bundle}
      {x : B.Cut} {y : C.Cut} {U : (B ⊗ᵦ C).Cut}
      (hx : B.Good x) (hy : C.Clear y) (hU : U ≤ x ⊗ₛ ⊤)
      {s t : ℝ} (hst : s ≤ t) :
    let V := U ⊓ (⊤ ⊗ₛ y)
    (B ⊗ᵦ C).D.callOn U s - (B ⊗ᵦ C).D.callOn V s ≤
      B.D.callOn x t * (total C.Cut - len y) + (t - s) * (len U - len V)

end C09.Pivot

namespace AC.Bundle

export C09.Pivot.BoxAPI (callOn_tens_clear callBetween_tens_clear callOn_meet_tens_le)

end AC.Bundle
end OAI.NumberTheory.BSD
