module

public import OAI.NumberTheory.BSD.RADCOM.C12.Calibration.Base
public import OAI.NumberTheory.BSD.RADCOM.C12.Calibration.Fine
public import OAI.NumberTheory.BSD.RADCOM.C03.Core

/-!
# Conditioning on fine events

* FineAction: what is needed from the splitting.
* Condition: unary, pair and rectangle conditional line actions.
  (Rectangle actions separately, for convenience when restricting
  products.) Good: their laws. In particular additivity for
  slope laws.
* ConditionThm: producing this data.

Witnesses added separately. The unary conditionals use standard
saturated subobjects with generic inclusion.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C12.CalBase
open scoped Quaternion
open Sheet Coh OAI.NumberTheory.HeckeWeil.AR

variable {D : Coh} {a : ℕ} {I : Type} [Fintype I] {Z : Type*}
  {s : Z → ℍ} {c : CalBase D a I Z}

abbrev FineLabel (c : CalBase D a I Z) := Label c.B.End c.S.Fine

structure FineAction (c : CalBase D a I Z) (L : c.FineLabel) : Prop where
  y : L.fst = c.Y
  coarse : (L.tensor L).map c.S.rough = c.coarse
  unary (ρ J) : (c.F ρ).Acts (L.proj J)
  pair (ρ τ E) : (c.G ρ τ).Compat (c.γ ρ τ) ((L.tensor L).proj E)

/-- A realized cut summand, with rank and degree accounting. -/
structure Block [D.C.Linear KB] {X : AG.Space KB} (G F : D.LineAction X)
    (U : D.G.Cut) : Prop where
  ex : G.Ex
  lin : G.Linear
  neutral : D.Neutral (G.obj 0)
  reg (l) : D.Reg (F.obj l) U
  rank (l) : D.r (G.obj l) = len U
  d (l) : D.d (G.obj l) = D.deg (F.obj l) U

structure Condition (c : CalBase D a I Z) where
  unary : Setting Z → Set c.S.Fine → D.LineAction c.X
  pair : Setting Z → Setting Z → Set (c.S.Fine × c.S.Fine) → D.LineAction c.P
  rect : Setting Z → Setting Z → Set c.S.Fine → Set c.S.Fine → D.LineAction c.P

structure Condition.Good [D.C.Linear KB] (d : c.Condition) (L : c.FineLabel) : Prop where
  unary (ρ J) : Block (d.unary ρ J) (c.F ρ) (L.cut J)
  pre (ρ J l) : (d.unary ρ J).obj l = D.pre ((c.F ρ).obj l) (L.cut J)
  map (ρ J) (l m : AG.Line c.X) {f} : f ∈ (m-l).sects →
    c.B.incl (L.cut J) ⊚ D.η.arr ((d.unary ρ J).map l m f) =
      D.η.arr ((c.F ρ).map l m f) ⊚ c.B.incl (L.cut J)
  full (ρ l) : D.slope ((d.unary ρ Set.univ).obj l) = D.slope ((c.F ρ).obj l)
  add (ρ) {J K} : MeasurableSet J → MeasurableSet K → Disjoint J K → ∀ l,
    D.slope ((d.unary ρ (J ∪ K)).obj l) =
      D.slope ((d.unary ρ J).obj l) + D.slope ((d.unary ρ K).obj l)
  pair (ρ τ E) : Block (d.pair ρ τ E) (c.G ρ τ) ((L.tensor L).cut E)
  add_pair (ρ τ) {E F} : MeasurableSet E → MeasurableSet F → Disjoint E F → ∀ l,
    D.slope ((d.pair ρ τ (E ∪ F)).obj l) =
      D.slope ((d.pair ρ τ E).obj l) + D.slope ((d.pair ρ τ F).obj l)
  rect (ρ τ) {J K} : MeasurableSet J → MeasurableSet K →
    Block (d.rect ρ τ J K) (c.G ρ τ) ((L.tensor L).cut (J ×ˢ K))
  product (ρ τ) {J K} : MeasurableSet J → MeasurableSet K →
    ∃ γ, (d.rect ρ τ J K).Product c.left c.right (d.unary ρ J) (d.unary τ K) γ

class ConditionThm : Prop where
  exists_condition {D : Coh} [D.Core] [D.C.Linear KB]
    {a : ℕ} {I : Type} [Fintype I] {Z : Type*} {s : Z → ℍ}
    {c : CalBase D a I Z} {L : c.FineLabel} :
    c.Good s → c.Linear → c.FineAction L → ∃ d : c.Condition, d.Good L

end OAI.NumberTheory.BSD.RADCOM.C12.CalBase
