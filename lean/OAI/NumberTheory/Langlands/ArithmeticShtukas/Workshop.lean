module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Config
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Charge
public import OAI.NumberTheory.Langlands.Stabilizers

/-!
# Determinant constructions

Our predicate on triples will be explicit at a fixed configuration. Quantifying over
configurations gives the predicate needed for basic data.
-/

@[expose] public section

universe u

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

/-- A construction by the given parameters. -/
structure Workshop where
  makes {F : Type} [Field F] [NumberField F] (g : Config F)
    {B : Base} (T : _root_.OAI.NumberTheory.Langlands.FundamentalCurve.Tower B) :
    Basic F g.n g.b → Triple.{u} (ZF T.K g.ι) g.n → Prop

namespace Workshop

variable (w : Workshop.{u})

/-- Predicate on triples to be used for the determinant theorem. -/
def construction {B : Base} (T : _root_.OAI.NumberTheory.Langlands.FundamentalCurve.Tower B) : Construction.{u} T.K where
  makes {_} _ _ ι {n b} a t := ∃ d : Config.Data ι n b, w.makes d.config T a t

open SatakeEq

/-- Experiment input at a fixed configuration. -/
def WorksAt [_root_.OAI.NumberTheory.Langlands.FundamentalCurve.HaveStabilizers] {F : Type} [Field F] [NumberField F]
    (g : Config F) {B : Base} [B.Valid] (T : _root_.OAI.NumberTheory.Langlands.FundamentalCurve.Tower B) [T.Valid] : Prop :=
  ∀ a, ∃ t, w.makes g T a t ∧
    t.Experiments motionWeight (motionPlacements T.K g.ι) a.roots

end Workshop
end OAI.NumberTheory.Langlands.ArithmeticShtukas
