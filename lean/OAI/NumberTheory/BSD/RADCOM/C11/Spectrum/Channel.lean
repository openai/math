module
public import Mathlib.NumberTheory.Zsqrtd.GaussianInt

@[expose] public section
namespace OAI.NumberTheory.BSD.RADCOM.C11

/-- Gaussian integer √(-1). -/
abbrev gi : GaussianInt := Zsqrtd.sqrtd

instance : Countable GaussianInt :=
  (show Function.Injective (fun x : GaussianInt => (x.re, x.im)) from
    fun _ _ h => Zsqrtd.ext (congrArg Prod.fst h) (congrArg Prod.snd h)).countable

/-- Channel, i.e. a family of Gaussian-integer coefficients, along which to pull theta. -/
abbrev Channel (ι : Type*) := ι → GaussianInt

end OAI.NumberTheory.BSD.RADCOM.C11
