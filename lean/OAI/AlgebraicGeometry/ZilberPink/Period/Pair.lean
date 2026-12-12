module

public import OAI.AlgebraicGeometry.ZilberPink.Period.System
public import OAI.NumberTheory.Transcendence.GeometricPeriods.ProductSystems.Product
import OAI.NumberTheory.Transcendence.GeometricPeriods.ProductSystems.ProductExistence
import OAI.NumberTheory.Transcendence.GeometricPeriods.PeriodBase.Bases

/-!
# Product base and paired instruments

Reuses *Grothendieck–André and Mumford–Tate*'s `Camps` for products of
Hall bases (including universal covers).
-/

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Period

open OAI.NumberTheory.Transcendence
open Groups GeometricPeriods GeometricPeriods.ProductSystems PeriodBounds.MarkedSystems Matrix

@[expose] public section

variable (H K : Hall)

def two : Bool → Hall
  | false => H
  | true => K

structure ProductSystem where
  hall : Hall
  pass : ∀ a, Course hall (two H K a)
  spec : IsCamp pass

namespace ProductSystem

variable {H K} (d : ProductSystem H K)

def left : Pass d.hall H := (d.pass false).here
def right : Pass d.hall K := (d.pass true).here

def mark (x : H.Mark) (y : K.Mark) : d.hall.Mark :=
  d.spec.marks.homeomorph.symm fun
    | false => x
    | true => y

end ProductSystem
end

public def duo (H K : Hall) : ProductSystem H K :=
  Classical.choice (by
    let := Tin.of_prerequisites
    let := Camps.of_prerequisites
    obtain ⟨J,p,h⟩ := Camps.product (two H K)
    exact ⟨⟨J,p,h⟩⟩)

@[expose] public section

namespace AffineSystem

variable {i j k : FI} (A : AffineSystem i) (B : AffineSystem j)

/-- Paired instrument. The coordinates on the product use any index
relabeling `e`. (`k` is an implicit FI; if it won't infer use e.g.
`A.pair (k := .of ...) B e`.) -/
def pair (e : k ≃ (i ⊕ j)) : AffineSystem k where
  H := (duo A.H B.H).hall
  coord a := Sum.elim ((duo A.H B.H).left.ψ ∘ A.coord)
    ((duo A.H B.H).right.ψ ∘ B.coord) (e a)
  n := .of (A.n ⊕ B.n)
  V := (A.V.pull (duo A.H B.H).left).sum (B.V.pull (duo A.H B.H).right)
  weight := Sum.elim A.weight B.weight
  grade := Sum.elim A.grade B.grade
  ω a := Sum.elim
    (fun u => fromBlocks ((A.ω u).map (MvPolynomial.rename (e.symm ∘ Sum.inl))) 0 0 0)
    (fun u => fromBlocks 0 0 0 ((B.ω u).map (MvPolynomial.rename (e.symm ∘ Sum.inr))))
    (e a)
  patch := A.patch × B.patch
  U p := {x | x ∘ (e.symm ∘ Sum.inl) ∈ A.U p.1 ∧ x ∘ (e.symm ∘ Sum.inr) ∈ B.U p.2}
  lift p x := (duo A.H B.H).mark (A.lift p.1 (x ∘ (e.symm ∘ Sum.inl)))
    (B.lift p.2 (x ∘ (e.symm ∘ Sum.inr)))
  bud := max A.bud B.bud

end AffineSystem
end

end OAI.AlgebraicGeometry.ZilberPink.Period
