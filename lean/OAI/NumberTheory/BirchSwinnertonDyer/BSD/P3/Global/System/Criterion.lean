module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Global.Digits
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.QLength
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Global.Legacy
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Global.Series.Expanse


@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory CategoryTheory.Limits

namespace BSD.P3.Global

universe d v r u

open SharedCat Probe Probe.RAb Vol

variable {I : Type} [Uncountable I] {R : Type r} [Ring R] {σ : Supports I R}
variable {P : Probe.{u}} [P.Saturated]


theorem System.global_exact (S : System σ)
    (W : RObj R (QForm P)) (lat : Mono W.X.model.hom)
    (one : QForm.rank W.X = 1)
    (D : W.X.model.src.Part) (gen : D.span = ⊤)
    (generic : ∃ b, ∀ j, QForm.rank (S.hw W b j) = 0)
    (packing : S.Packing.{d,v} W QForm.rank QForm.entropy (digitTest W.X D))
    (path : S.PathCondition) :
    ∀ b j, IsZero (S.hw W b j) := by
  have routes := (S.paths path).routes (S.monic W)
  have cover (i : ℤ) : S.series.Covered.{d,v} W i := by
    rcases lt_or_ge i 0 with h | h
    · exact .inr (fun _ => h)
    · exact .inl (packing.packed gen h)
  exact S.series.global_exact W lat one generic S.positive cover routes

end BSD.P3.Global

end OAI.NumberTheory.BirchSwinnertonDyer
