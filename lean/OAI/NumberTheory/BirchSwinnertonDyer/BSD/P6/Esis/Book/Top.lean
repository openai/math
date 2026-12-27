module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Basic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing.Basic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Book.Concentration
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Scene.Pour

/-!
## Betti vanishing at and above twice Book dimension
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis

open Plate Sing

variable {D t : ℕ}

lemma Book.betti_zero {X : Type} [TopologicalSpace X] {B : Scene X}
    (b : Book D t B) {K : Type} [Field K] {a : Betti X K}
    {n : ℤ} (hn : 2*((t:ℤ)+1) ≤ n) (ha : (Betti X K).Deg n a) : a=0 :=
  Scene.top_zero_field b.cdim b.not_compact_component (by simpa) ha

lemma Book.betti_zero_finite {X : Type} [TopologicalSpace X] {B : Scene X}
    (b : Book D t B) {M : Type} [AddCommGroup M] [Finite M] {a : Betti X M}
    {n : ℤ} (hn : 2*((t:ℤ)+1) ≤ n) (ha : (Betti X M).Deg n a) : a=0 :=
  Scene.top_zero_finite b.cdim b.not_compact_component (by simpa) ha

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis
