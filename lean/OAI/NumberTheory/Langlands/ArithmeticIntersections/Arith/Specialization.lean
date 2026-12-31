module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place

/-!
# Specialization at a place

`Specialization.Good` represents condition (1) in Definition `amb:ambient` (Paper 1).

* The arrow condition includes monotonicity. Together with the length condition
  it ensures compatibility with specialization on rational cuts: apply to inclusion
  of the saturated subbundle. It also implies compatibility with direct sums and
  rational intervals, by the same trick.
* The two subdivision conditions are expressed with stars, i.e., preimages of
  specialized cuts inside the upper endpoint of the window.
* `star_tensor'` says that the tensor product of two stars for windows of width h
  is contained in the star of the tensor cut (width h). We use an integral arrow
  lifting the identity between appropriate tensor/shift bundles; it exists
  uniquely and is an isomorphism.
  This condition ensures compatibility with tensoring by a bundle and with shifts:
  specialize to the case where one cut is top; the tensor inclusion then gives
  equality by length (degree).
  Given these compatibilities, `star_tensor'` is equivalent to the flagproduct
  identity of the manuscript. "⇐": apply flagproduct to two-level flags and look in
  the top window. "⇒": write the lattice of each flag as the sum of stars in windows
  of sufficiently large common width, and check inclusion termwise, then count
  degrees.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization

open scoped Ac

variable {R : Arith} {v : R.Place} (s : Specialization v)

/-- Preimage of specialized cut in upper endpoint shift. -/
def star (a b : ℝ) (A : R.Bundle) (X : A.Cut) : Sb (v.shift b A.obj) :=
  (v.proj a b A.obj).pull (s.sp a b A X)

/-- Condition (1) of `amb:ambient`. -/
class Good : Prop where
  len_sp' (a b : ℝ) (A : R.Bundle) (X : A.Cut) :
    v.len (s.sp a b A X).obj = width a b * R.rank X.obj
  push_sp_le' (a b : ℝ) (A B : R.Bundle) {X : A.Cut} {Y : B.Cut}
    (f : Mor A.obj B.obj) (h : (A.map B f).push X ≤ Y) :
    ((v.reduce a b).map f).push (s.sp a b A X) ≤ s.sp a b B Y
  pull_star' {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) (A : R.Bundle) (X : A.Cut) :
    (v.trans b c A.obj).pull (s.star a c A X) = s.star a b A X
  star_sup_range' {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) (A : R.Bundle) (X : A.Cut) :
    s.star a c A X ⊔ (v.trans b c A.obj).range = s.star b c A X
  star_tensor' (b d : ℝ) {h : ℝ} (hh : 0 ≤ h) (A B : R.Bundle) (X : A.Cut) (Y : B.Cut)
    (i : Mor ((v.shift b A.obj) ⊗ₒ (v.shift d B.obj)) (v.shift (b + d) (A.obj ⊗ₒ B.obj)))
    (hi : ((A.shift v b).tensor (B.shift v d)).map ((A.tensor B).shift v (b + d)) i = aid _) :
    i.push ((s.star (b - h) b A X).incl ⊗ₐ (s.star (d - h) d B Y).incl).range ≤
      s.star (b + d - h) (b + d) (A.tensor B) (X.incl ⊗ₐ Y.incl).range

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization
