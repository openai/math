module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Height
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Polarization

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common

open CategoryTheory

namespace Biext
variable {K L : Type} [Field K] [Field L] [NumberField L] [Places L]
  {A B : GS K}

/-- Collected properties of the global pairing (interface). -/
structure HeightFacts (P : Biext A B) (i : K →+* L) : Prop where
  finite (x : (P.obj i).E) : (Function.support (fun v => P.localLog i v x)).Finite
  eq (x : (P.obj i).E) :
    P.height i ((P.obj i).fst x) ((P.obj i).snd x) = -(∑ᶠ v, P.localLog i v x)
  add (x y z) : P.height i (x+y) z = P.height i x z + P.height i y z
  flip (x y) : P.flip.height i y x = P.height i x y
  adjoint {C D : GS K} [C.IsAV] [D.IsAV] {Q : Biext C D} {f : A ⟶ C} {g : D ⟶ B}
      (h : P.IsAdjoint Q f g) (x y) :
    Q.height i (f.app i x) y = P.height i x (g.app i y)
  map {M : Type} [Field M] [NumberField M] [Places M] [Algebra L M]
      {j : K →+* M} (e : (algebraMap L M).comp i = j) (x y) :
    P.height j (A.map _ e x) (B.map _ e y) = Module.finrank L M • P.height i x y
  northcott (f : A ⟶ B) (h : (P.diagonal f).IsAmpleClosed) (c : ℝ) :
    {x | P.height i x (f.app i x) ≤ c}.Finite

end Biext
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
