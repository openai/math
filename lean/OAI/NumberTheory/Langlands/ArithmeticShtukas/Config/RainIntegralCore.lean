module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Basic.Pond
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Config
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Lists.Mosaic
public import OAI.NumberTheory.Langlands.LatticeModifications.Mosaic.Insertion

/-!
# Global constant in pairing calculation

P5 use of `lem:offset-integral`.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands
namespace ArithmeticShtukas.Config

variable {F : Type} [Field F] [NumberField F] (g : Config F)

/-- Numerical factor from Y tears. -/
abbrev rainFactor : ℂ := (g.d.mosaic g.hn).selfScalar

/-- Coefficient of the normalized conjugate-pair correlation. -/
def crc (B : Basic F g.n g.b) (U : Set (Offset g.n F)) : ℂ :=
  g.rainFactor * B.coeff U

lemma crc_ne {B : Basic F g.n g.b} {U : Set (Offset g.n F)}
    (h : B.GoodPatch U) : g.crc B U ≠ 0 :=
  mul_ne_zero (Rat.cast_ne_zero.mpr (g.d.mosaic g.hn).selfScalar_ne) h.coeff_ne

end ArithmeticShtukas.Config

end OAI.NumberTheory.Langlands
