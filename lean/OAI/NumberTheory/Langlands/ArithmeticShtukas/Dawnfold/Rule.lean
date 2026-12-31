module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Dawnfold.Pontoon
public import OAI.NumberTheory.Langlands.LatticeModifications.Almanac.Tie
public import OAI.NumberTheory.Langlands.LatticeModifications.Almanac.Credentials

/-!
# Blade rule: contacts across a pontoon
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Dawnfold

open LatticeModifications Filter Anchor Almanac

variable [Serre.Available.{0}]
  [GenericKit.{0}] [VelocityKit.{0}]
  {B : Backdrop}

def SlotRule (o : Outpost B) : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {l : S.Scope o.p}
    {a : S.QuakeShape} {b : Banner l a}
    {I : Type} {U : UFrame I}
    {W V : I → WireSys B.N} {s : I → Shipment} {dc}
    {tie : ∀ i, (W i).Spec (V i)}
    (p : Pontoon (W := W) (o := o) (l := l) (a := a))
    (D : Almanac.Diary o b V s) (E : Almanac.Diary o b W s),
    a.Ordinary → b.Native → E.r = p.far →
    p.Raises U dc → 0 < dc →
    (∀ᶠ i in U.f, p.Floats i) →
    (∀ᶠ i in U.f, p.Docked tie D.r i) →
    Almanac.Across U (fun v => v.CI ∧ ∃ r : Route I, ∃ t t',
      D.P.Registered (D.during v) (r.reindex Sigma.fst) t ∧
      E.P.Registered (E.during v) (r.reindex Sigma.fst) t') →
    ∀ y : Dispatch S W s, D.Tied U (fun i => (tie i).sp (y i)) E U y

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Dawnfold
