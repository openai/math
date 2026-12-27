module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.DualDual
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Biext.LogNorm
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FieldBasic

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common

namespace Biext

variable {R : Type} [CommRing R] {G H : GS R}
variable {K : Type} [Field K] [NumberField K] [Places K]

/-- Local log norm of a global frame, multiplied by the local degree. -/
def localLog (P : Biext G H) (f : R →+* K) (v : Place K) (x : (P.obj f).E) : ℝ :=
  v.localDegree • P.logNorm ((algebraMap K v.Completion).comp f)
    (P.map (algebraMap K v.Completion) rfl x)

/-- Height from a biextension; used on abelian varieties. We choose any frame
and take the **negative** sum of its log norms at all places.
See the API for proof of finite support and independence. -/
def height (P : Biext G H) (f : R →+* K) (a : G.pt f) (b : H.pt f) : ℝ :=
  -(∑ᶠ v : Place K, P.localLog f v (P.pick a b))

@[simp] theorem height_bc {S : Type} [CommRing S] (P : Biext G H) (i : R →+* S) (f : S →+* K)
    (a b) : (P.bc i).height f a b = P.height (f.comp i) a b := rfl

end Biext

variable {K L : Type} [Field K] [Field L] [NumberField L] [Places L]

/-- The Néron–Tate height pairing on an abelian variety and its dual,
not divided by the field degree. -/
def AV.height (A : AV K) (f : K →+* L) : A.pt f → A.dual.pt f → ℝ :=
  A.poincare.height f

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
