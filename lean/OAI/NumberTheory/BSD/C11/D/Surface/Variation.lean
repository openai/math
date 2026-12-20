module

public import OAI.NumberTheory.BSD.Prob.Energy.Defs

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace OAI.NumberTheory.BSD.C11.D

open HeckeWeil.AR ShaFiniteness

/-- Variation inequality for a system of degrees. Uses regularity just for
the quantities appearing on the right, not yet joint section regularity.

`Dx` denotes the charged x-degree. In our setup this is of finite energy,
with closed hypograph; `Dx.probe` gives (a.e.) the optimizing cuts. -/
def HasVariation {X : Type*} {L : Type*} [AddCommGroup X] [RankLat L]
    (d : X → Degree L) (e : X → X → ℝ) : Prop :=
  ∀ (x y : X) {ι : Type} [Fintype ι] (r : ι → ℤ) (w : ι → ℝ),
    (∀ i, 0 ≤ w i) → ∀ S : ι → L,
    (∀ i, (d (y + r i • x)).reg (S i)) →
    ∀ Dx : Degree L, Dx.reg = (d x).reg →
    (∀ U, (d x).reg U → Dx.d U = (d x).d U + ∑ i, w i * len (U ⊓ S i)) →
    (d y).Regular Dx.probe ∧
      e x y + (∑ i, w i * (d (y + r i • x)).d (S i)) +
        (∑ i, ∑ j, w i * w j * ((r i : ℝ) - r j)^2 * len (S i ⊓ S j)) / 2 ≤
          (d y).spread Dx.probe +
            ∑ i, w i * (r i : ℝ)^2 * pair Dx.probe (indic (S i))

end OAI.NumberTheory.BSD.C11.D
