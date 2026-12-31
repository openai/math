module

public import OAI.NumberTheory.Langlands.EN.Lift

/-!
# Dyadic mixability

Possibility to extend a Gaussian lift isometrically from the diagonal to
tuples of states (without requiring tensor roots as data). For applying
the search lower bound.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.EN.Lift

open ProbabilityTheory

variable {K : LabelKit} {V : Type} {n : V → ℝ} {C : Ac.{0}} [Tensor C] [Rows C]
  {W : World K V} {S : LMS.Stage C n} {F : SGFun K.groupoid (Row.core C)}
  (L : Lift W S F)

structure Mixer (A : Lab K) (r : ℕ) where
  mix : (Fin r → State W.gen A) → S.G (F.row A)
  diagonal (x : State W.gen A) : mix (fun _ => x) = L.gen.map x
  dist_mix_sq (x y) : dist (mix x) (mix y) ^ 2 = (∑ i, dist (x i) (y i) ^ 2) / r
  gaussian (x) : displacement 0 (mix x) = gaussianReal 0 (dist (mix x) 0 ^ 2).toNNReal

def Mixes : Prop := ∀ A (k : ℕ), Nonempty (L.Mixer A (2^k))

end OAI.NumberTheory.Langlands.EN.Lift
