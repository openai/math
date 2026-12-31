module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Scroll
public import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Slot
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Matrix

/-!
# Matrices cutting out jets on a slate

ABI for Display's site formula.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Torch

open Filter MPoly
open ArithmeticIntersections Toric Toric.Axis
variable {μ : Type} [Finite μ] {g : ℕ}

open First _root_.NumberField

def slotPoly (e : μ ≃ Fin g) {F : GField} {a : Vec g} {n : ℕ}
    (v : Slot a n → F) : MPoly.Poly μ :=
  scroll (slotIx e a n) (fun j => F.emb (v j))

def TayKernel (e : μ ≃ Fin g) {F : GField} {a : Vec g} {m : (frame g).Axes}
    (A : Mat F m (axes a)) (i : μ) (x : Option MPoly.K) (t : ℝ) : Prop :=
  ∃ k : ℕ → ℕ, Tendsto (fun n => (k n : ℝ) / n.factorial) U.f (nhds (max t 0)) ∧
    ∀ᶠ n in U.f, ∀ v : Slot a n → F,
      ((A n).map (algebraMap (𝓞 F) F)).mulVec v = 0 ↔
        snipAt i x (deg n (a (e i))) (k n) (slotPoly e v)

end OAI.NumberTheory.Langlands.BlochKato.TP.Torch
