module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Biext.LogNormAPI
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Biext.LogNormExistsImpl

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common

open CategoryTheory

namespace Biext
variable {K : Type} [Field K] {F L : Type} [NormedField F] [NormedField L]
  {A B C D : GS K} [A.IsAV] [B.IsAV] [C.IsAV] [D.IsAV]

theorem logNorm_map (P : Biext A B) {f : K →+* F} {g : K →+* L}
    (i : F →+* L) (e : i.comp f = g) (hi : ∀ a, ‖i a‖ = ‖a‖) (x) :
    P.logNorm g (P.map i e x) = P.logNorm f x := by
  exact P.logNorm_map_impl i e hi x

theorem Adjoint.logNorm_eq {P : Biext A B} {Q : Biext C D} {f : A ⟶ C} {g : D ⟶ B}
    (u : P.Adjoint Q f g) {i : K →+* F} {x y} (e : (u.graph i).rel x y) :
    P.logNorm i x = Q.logNorm i y := by
  exact u.logNorm_eq_impl e

end Biext
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
