module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.RMat.Raw
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.ProductImpl


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6

open CategoryTheory BSD.Bound BSD.P3.Vol

variable {C : Type*} [Category C] [Preadditive C] [CostCat C] [Linear ℝ C] {W : C}

variable [CostLinear ℝ C]

namespace RMat

variable {X Y Z U : RList}

lemma Decay.mul {a b : ℝ} {p : Z → Y → ℝ} {q : Y → X → ℝ}
    {r : Z → X → ℝ} {f : RMat W Y Z} {g : RMat W X Y}
    (hf : Decay a p f) (hg : Decay b q g)
    (hp : ∀ i j, band Y Z i j ≤ p i j)
    (hr : ∀ i j k, r i k ≤ p i j + q j k) :
    Decay (a + b) r (f * g) := by
  exact hf.mul_of_paid hg (fun _ _ => (pay_band ..).trans (hp ..)) hr

lemma Regular.summable {f : RMat W Y Z} {g : RMat W X Y}
    (hf : Regular f) (hg : Regular g) (i : Z) (k : X) :
    Summable (fun j => f i j * g j k) := by
  exact hf.decay.summable hg.decay pay_band i k

lemma Regular.summable3 {f : RMat W Z U} {g : RMat W Y Z} {h : RMat W X Y}
    (hf : Regular f) (hg : Regular g) (hh : Regular h) (i : U) (l : X) :
    Summable (fun p : Z × Y => f i p.1 * g p.1 p.2 * h p.2 l) := by
  exact hf.summable3_path hg hh i l

end RMat

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6
