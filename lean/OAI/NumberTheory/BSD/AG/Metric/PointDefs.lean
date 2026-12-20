module

public import OAI.NumberTheory.BSD.AG.Curve.Defs
public import OAI.NumberTheory.BSD.AG.Space.Spec
public import OAI.NumberTheory.ShaFiniteness.Green.Base

/-!
## Uniformizing the curve space: maps

Choose maps between `Pt` (uniformization used for arithmetic in
`RankCircuits`, `ShaFiniteness`) and points of the AG space `Curve`
with matching coordinates. Existence, uniqueness, compatibility
and the API are proved separately.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.AG.Curve

open RankCircuits RankCircuits.EC ShaFiniteness

variable (E : Geo)

/-- Map to Curve points with matching coordinates. -/
@[irreducible] def ofPt : Pt →+ Curve E (.of ℂ) :=
  Classical.epsilon fun f => ∀ P : Pt, P ≠ 0 →
    Z E (f P) = 1 ∧ X E (f P) = E.T.x P ∧ Y E (f P) = E.T.y P

/-- Inverse. -/
@[irreducible] def toPt : Curve E (.of ℂ) →+ Pt :=
  Classical.epsilon fun g => ∀ P, g (ofPt E P) = P

/-- Variant over a field of definition. -/
@[irreducible] def ofDefined (F : Amb) : Defined E F →+ Curve E (.of F) :=
  Classical.epsilon fun f => ∀ P : Defined E F,
    test (f P) F.val.toRingHom = ofPt E P

open Classical in
/-- Totalized variant over `F`. Use on points defined over `F`. -/
def ofPtAt (F : Amb) (P : Pt) : Curve E (.of F) :=
  if h : P ∈ Defined E F then ofDefined E F ⟨P,h⟩ else 0

lemma ofPtAt_def {E : Geo} {F : Amb} {P : Pt} (h : P ∈ Defined E F) :
    ofPtAt E F P = ofDefined E F ⟨P,h⟩ := dite_eq_left h

end OAI.NumberTheory.BSD.AG.Curve
