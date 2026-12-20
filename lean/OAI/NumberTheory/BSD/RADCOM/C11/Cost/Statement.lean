module
public import OAI.NumberTheory.BSD.RADCOM.C11.Score.Defs
public import OAI.NumberTheory.BSD.RADCOM.C05.EI.Defs

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C11

open Energy MeasureTheory OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness

section C11Part
variable {B : Blocks} {v : Dims B}

/-- One-sided mixed energy inequality at a fixed probe pair,
with Euler cross-value `e` (hypothesis for cost inequality). -/
def CrossBound {L : Type*} [RankLat L] (d : Deg L (Form v)) (p q : Probe v) (e : ℝ) :
    Prop :=
  ∀ {ι : Type} [Fintype ι] {f : ι → F L}, (∀ i, d.FinReg (f i)) →
    ∀ {a b z : ι → ℝ}, Coeff a b z →
      let A : Side v ι := (p.sq, a)
      let D : Side v ι := (q.sq, b)
      let Z : Side v ι := (p.xy q, z)
      ((e + d.adjust 0 f A D Z (p.k q) : ℝ) : EReal) ≤ (d.side f (A+D)).energy

variable {C : Sheet} [C.Length] [C.Complete] {X : C.Ob}
variable {α : Type} [MeasurableSpace α]

structure CostCert (L : Label X.End α) (d : Deg C.Cut (Form v))
    (p q : Probe v) (l r b : α → ℝ) : Prop where
  base : (d.comap (Subtype.val : Set.Iic X.full → C.Cut)).EBase
  host {U} : d.Reg U → U ≤ X.full
  ml : Measurable l
  mr : Measurable r
  mb : Measurable b
  sl : MemLp l 2 L.law
  sr : MemLp r 2 L.law
  sb : MemLp b 2 L.law
  left {E} (hE : MeasurableSet E) :
    (d.test p.sq).deg (L.cut E) = ∫ x in E, l x ∂L.law
  right {E} (hE : MeasurableSet E) :
    (d.test q.sq).deg (L.cut E) = ∫ x in E, r x ∂L.law
  cross {E} (hE : MeasurableSet E) :
    (d.test (p.xy q)).deg (L.cut E) = ∫ x in E, b x ∂L.law
  scored : L.Scored (d.test (p.sq + q.sq)) (l + r)

end C11Part

/-- Recovery of the quadratic cost from scores via mixed charges. -/
class CostBound : Prop where
  bound {B : Blocks} {v : Dims B}
      {C : Sheet} [C.Ab] [C.Length] [C.Complete] {X : C.Ob}
      {α : Type} [MeasurableSpace α] {L : Label X.End α}
      {d : Deg C.Cut (Form v)} {p q : Probe v} {l r b : α → ℝ}
      (scores : CostCert L d p q l r b) {e : ℝ}
      (cb : CrossBound
        (d.comap (Subtype.val : Set.Iic X.full → C.Cut)) p q e) :
      e ≤ ∫ x, l x * r x - p.k q * b x ^ 2 ∂L.law

end OAI.NumberTheory.BSD.RADCOM.C11
