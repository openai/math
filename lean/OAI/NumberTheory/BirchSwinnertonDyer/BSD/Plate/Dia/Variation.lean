module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.PathsSpec
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.VariationImpl

/-!
# Variation principle
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
open CategoryTheory

open Common TruncPath QP
open scoped Common.Analytic

variable {R k V : Type} [CommRing R] [Field k]


namespace Dia

variable (D : Dia (QP R))
variable (a : k →+* R) (ha : a.Smooth) [(spec a ha).AffCurve]
variable (b : V → k →+* Qbar)
variable (d : ℕ) (x y : (Sch.spec a).pt (.id k))
variable (t : ∀ v, D.Threaded (.spec a (arch (b v))))

theorem variation
    (hn : ∀ v, (t v).Index (specTip a b v x) (d+1)) :
    (D.cordFiber x.1 b).Pair (specPath a ha b d x y) (D.cordFiber y.1 b)
      (fun v => (t v).action d (specTip a b v x) (specTip a b v y)) := by
  exact D.impl_variation a ha b d x y t hn

/-- Transport in an algebraic family, unipotent of low enough index,
defines a morphism of cords as a linear function of the truncated path. -/
theorem variationN (n : ℤ)
    (hn : ∀ v, (t v).IndexN n (specTip a b v x) (d+1)) :
    (D.cordFiberN x.1 b n).Pair (specPath a ha b d x y) (D.cordFiberN y.1 b n)
      (fun v => (t v).actionN n d (specTip a b v x) (specTip a b v y)) := by
  exact D.impl_variationN a ha b d x y t n hn

end Dia
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
