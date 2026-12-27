module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Proxy.Slide.Check.Check
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Proxy.Slide.Check.Weave


public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Proxy.Slide.Check
open Masks Interp Interp.Propagation BSD.Common Filter

open scoped BSD.Common.Analytic
open CategoryTheory
variable {T : Tower} {S : DivTable T} {ι : Type} {U : ι → DivTable T} {Y : Sch ℚ}
  {u : T.O ⟶ Y.bc (algebraMap ℚ (AlgebraicClosure ℚ))}
  (P : Package S U u) (σ : Emb) {n : ℕ+}
  {i j : ι} {zi : (U i).Index n → ℂ} {zj : (U j).Index n → ℂ}
  {bad : Set (S.Index n)} {c : S.Index n → (P.back σ).scene.D → ℂ}

theorem moving (N M : ℕ) :
    let p := choose N M
    p.Valid P.K → Light p bad →
    Accurate p P σ bad c zi →
    Accurate p P σ bad c zj →
    ∀ {d cost : ℝ}, 1/p.r + 1/(1+p.η) + d/p.L < 1 → 16*p.η ≤ cost →
    ((U i).table S n p.w).Slides ((U j).table S n p.w) σ zi zj N d cost := by
  exact moving_impl P σ N M

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Proxy.Slide.Check
