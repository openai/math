module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Close
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Feedback
import OAI.CategoryTheory.Langlands.TensorBiadditivity

/-!
# Independence of a connection from the presentation
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed

open scoped Ac NNReal
open Arith

namespace HasPrices

open CategoryTheory.Langlands

private theorem difference {C : Ac.{0}} [Tensor C] {X Y Z : C}
    {f : Mor (X ⊗ₒ Z) (Y ⊗ₒ Z)} {g g' : Mor X Y}
    (h : Feedback Z f g) (h' : Feedback Z f g') :
    Feedback Z 0 (g - g') := by
  have k : Feedback Z (-f) (-g') := by simpa [neg_tMap] using h'.pre (-aid _)
  simpa [sub_eq_add_neg] using h.add k

variable {R : Arith} [Coherent R] [SlopeTensor R] {N : Type}
    {W : Set R.Place} [∀ v : W, v.val.Central]

theorem feedback_gen (hp : HasPrices W N)
    {X Y Z : R.boundCat W} (hx : Bundle.BoundedSlopes X)
    (hy : Bundle.BoundedSlopes Y) (hz : Bundle.BoundedSlopes Z)
    {f : Mor (X ⊗ₒ Z) (Y ⊗ₒ Z)} {g g' : Mor X Y}
    (h : Feedback Z f g) (h' : Feedback Z f g') : g = g' := by
  obtain ⟨_, hl, _⟩ := hp 1 zero_lt_one
  exact sub_eq_zero.mp (System.feedback_gen_zero hl hx hy hz (difference h h'))

theorem feedback_loc [LocalSingAPI R] (hp : HasPrices W N) (v : W)
    {X Y Z : v.val.L} (hx : Bundle.BoundedSlopes X)
    (hy : Bundle.BoundedSlopes Y) (hz : Bundle.BoundedSlopes Z)
    {f : Mor (X ⊗ₒ Z) (Y ⊗ₒ Z)} {g g' : Mor X Y}
    (h : Feedback Z f g) (h' : Feedback Z f g') : g = g' := by
  obtain ⟨_, hl, hc⟩ := hp 1 zero_lt_one
  exact sub_eq_zero.mp (System.feedback_loc_zero hl hc v hx hy hz (difference h h'))

end HasPrices

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed
