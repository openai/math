module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Reference
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Canvas.SpectatorImpl

/-!
# Invariance under unused factors
-/

public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2

theorem reference_rename {ι κ : Type} [Finite ι] [Finite κ]
    {P : ι → Pencil} {Q : κ → Pencil} {a : ι → ℚ} {b : κ → ℚ}
    (f : ι → κ) (hf : Function.Injective f) (hP : ∀ i, P i = Q (f i))
    (ha : ∀ i, a i = b (f i))
    (hQ : ∀ j, (Q j).IsArith) (hb : ∀ j, 0 < b j)
    (u : Factorial) (w : ℝ) (e : Term (Marker P)) (t : ℝ) :
    reference u Q b w (e.rename (Marker.map f hP)) t = reference u P a w e t := by
  exact Canvas.reference_rename f hf hP ha hQ hb u w e t

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
