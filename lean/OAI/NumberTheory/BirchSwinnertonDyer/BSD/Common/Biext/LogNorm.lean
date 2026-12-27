module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Biext.BiextPt
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.BddArrays
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common

namespace Biext

variable {F : Type} [NormedField F] {A B : GS F}

/--
Specification of the logarithm of the canonical norm on frames.
Scaling convention: log ‖a • x‖ = log |a| + log ‖x‖.
Both biextension laws preserve the norm.

We impose a boundedness condition selecting the usual canonical norm;
it also works over non-locally-compact fields:
a frame over the bounded-array ring should yield a bounded array of logs.
See the API for proof (for abelian varieties) of existence, uniqueness,
continuity.
-/
structure IsLogNorm (P : Biext A B) (v : (P.obj (.id F)).E → ℝ) : Prop where
  smul (a : Fˣ) (x) : v (a • x) = Real.log ‖(a : F)‖ + v x
  horiz {x y} : (P.obj (.id F)).snd x = (P.obj (.id F)).snd y →
    v ((P.obj (.id F)).h.add x y) = v x + v y
  vert {x y} : (P.obj (.id F)).fst x = (P.obj (.id F)).fst y →
    v ((P.obj (.id F)).v.add x y) = v x + v y
  bdd {ι : Type} (x : (P.obj (bddArrays.const ι F)).E) :
    ∃ c : ℝ, ∀ i : ι, |v (P.map (bddArrays.evalRingHom i) rfl x)| ≤ c

open Classical in
def logAtBase (P : Biext A B) : (P.obj (.id F)).E → ℝ :=
  if h : ∃ v, P.IsLogNorm v then h.choose else 0

variable {R : Type} [CommRing R] {G H : GS R}

/-- Canonical logarithmic norm on frames; used on abelian varieties. -/
def logNorm (P : Biext G H) (f : R →+* F) : (P.obj f).E → ℝ :=
  (P.bc f).logAtBase

@[simp] theorem logNorm_bc {S : Type} [CommRing S] (P : Biext G H) (i : R →+* S) (f : S →+* F)
    (x) : (P.bc i).logNorm f x = P.logNorm (f.comp i) x := rfl

end Biext
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
