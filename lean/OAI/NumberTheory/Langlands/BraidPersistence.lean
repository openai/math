module

public import OAI.NumberTheory.Langlands.Base.Compact
public import OAI.NumberTheory.Langlands.ContactIdeal
public import OAI.NumberTheory.Langlands.Valid
public import OAI.NumberTheory.Langlands.Base.Transport
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Strong
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.PrimeMotion.Motion
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.PrimeMotion.IsLevel
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormTransport
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormMap

/-!
# API: persistence of contact ideals and compact places

Bases valid, strong designation-preserving map, arbitrary Lie level.
No assumption on compatibility beyond preservation.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands

open ArithmeticIntersections Arith

/-- Image of an ideal. -/
def ArithmeticIntersections.Arith.TMap.ideal {R S : Arith} (f : TMap R S) (I : R.Ideal) : S.Ideal :=
  ⟨(f.form I.form).reframe f.tg.unit.symm, by
    refine le_trans (Form.reframe_mono (f.form_mono I.le_unit) _) ?_
    erw [f.form_unit, ← Form.reframe_trans,
      show f.tg.unit.trans f.tg.unit.symm = IsoA.refl _ from IsoA.ext (IsoA.hom_inv _),
      Form.reframe_refl]⟩

structure Base.KeepsContact (B B' : Base) (f : Map B.R B'.R)
    {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
    [IsCompactLie G] (m : PrimeMotion B.P G) : Prop where
  intensity : (m.extend f B'.P).intensity = m.intensity
  ideal {b} : InCone m.intensity b →
    f.ideal (m.contactIdeal b) = (m.extend f B'.P).contactIdeal b
  depth {v : B.R.Place} {w : B'.R.Place} (hv : f.place v = w) (e : w.Eval) {b} :
    InCone m.intensity b →
      m.contactDepth (f.eval v w e) b = (m.extend f B'.P).contactDepth e b

class FundamentalCurve.ContactPersistenceAPI : Prop where
  keepContact {B B' : Base} [B.Valid] [B'.Valid] {f : Map B.R B'.R}
      {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
      [IsCompactLie G] {m : PrimeMotion B.P G} :
    B.Preserves B' f → f.Strong → m.IsLevel → B.KeepsContact B' f m

class FundamentalCurve.CompactPersistenceAPI : Prop where
  keepCompact {B B' : Base} [B.Valid] [B'.Valid] {f : Map B.R B'.R} :
    B.Preserves B' f → f.Strong → ∀ i, f.place (B.compact i) = B'.compact i

namespace Base.Preserves

export FundamentalCurve.ContactPersistenceAPI (keepContact)
export FundamentalCurve.CompactPersistenceAPI (keepCompact)

end Base.Preserves

end OAI.NumberTheory.Langlands
