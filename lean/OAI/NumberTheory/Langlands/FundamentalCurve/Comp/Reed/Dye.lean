module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Thrift
public import OAI.NumberTheory.Langlands.Shutter.Facets

/-! A system of emitter cells. -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Reed
open ArithmeticIntersections Arith Shutter

variable {B : Base} {L : ℝ} [Coherent B.R]
  [∀ v : B.R.Place, v.canSpec.Good]

def Wide (t : Reed B L) (I : Box L) (w) := I.age ≤ w ∧ t.mass I ≤ w

structure Dye (t : Reed B L) (ι : Type) where
  shade (I w) : Facets (t.S I w).gen ι
  weight : ι → ℝ
  encounter : ι → ι → Prop

namespace Dye
variable {t : Reed B L} {ι : Type} (d : Dye t ι)

abbrev cell (I w i) := (d.shade I w).part i

structure Rules : Prop where
  share (I w i) : rk (d.cell I w i) = (t.S I w).rank * d.weight i
  low (i) : Thrifty t.Wide t.S (fun I w => d.cell I w i)
  motion {p} (I) {u w} (i) : p ∈ t.split → 0 ≤ u → u ≤ w →
    ((t.slot I).gen p u w).push (d.cell I w i) ≤ d.cell I u i
  sub {I K w} (i) : K ≤ I → 0 ≤ w →
    (t.resG I K w).push (d.cell K w i) ≤ d.cell I w i
  stays {p} (I w x y) : p ∈ t.split → 5 ≤ p.val →
    (d.shade I w).Persists ((B.prime p).canSpec.spMono x y _)
  floats {p j I K} (w) {x y} (i) : p ∈ t.split → 5 ≤ p.val → Cross p j I K x y →
    ∃ l, d.encounter i l ∧
      (t.cross p I K w x y).push (B.P.sp p x y _ (d.cell K w i)) ≤
        B.P.sp p x y _ (d.cell I w l)

end OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Reed.Dye
