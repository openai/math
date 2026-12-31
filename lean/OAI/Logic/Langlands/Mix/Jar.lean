module

public import OAI.CategoryTheory.Langlands.WindowTensor
public import OAI.NumberTheory.Langlands.QLinear.QLinear

@[expose] public section

noncomputable section

namespace OAI.Logic.Langlands.Mix

open CategoryTheory.Langlands NumberTheory.Langlands

universe u

/-- Packages input typeclasses for working with local models (e.g., transverse).
Does not assume star tensor and comparison. -/
structure Jar where
  C : Ac.{u}
  [abel : Abel C]
  [tau : TauDepth C]
  [measured : Measured C]
  [core : LocalCore C]
  [complete : LengthComplete C]
  [linear : QLinear C]
  [sem : SemTensor C]
  [tail : TailTensor C]

attribute [instance] Jar.abel Jar.tau Jar.measured Jar.core Jar.complete Jar.linear Jar.sem Jar.tail

/-- The additional (optional) data of star tensor and comparison.
Can apply to a family of jars with star instances already in scope. -/
structure Jar.Prefix (a : Jar.{u}) where
  [star : StarTensor a.C]
  [window : WindowTensor a.C]

end OAI.Logic.Langlands.Mix
