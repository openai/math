module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Fan.API
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Recovery.FP.Analytic.API

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Fan

open MeasureTheory Complex Filter Set FP
open scoped Real Topology

variable {α β : Type} [Code α] [Code β]

structure Bright (g : α → ℂ → ℂ) : Prop where
  diff (x) : Differentiable ℂ (g x)
  bound : ∃ b : α → ℕ, F b ∧ ∀ x z, |z.re| ≤ 1/2 → ‖g x z‖ ≤ Real.exp (b x)
  eval {γ : Type} [Code γ] {a : γ → α} {v : γ → ℝ} :
    F a → AR v → AC (fun y => g (a y) (I * v y))

def Fast (H : α → FilterOp) : Prop :=
  ∀ {γ : Type} [Code γ] {a : γ → α} {g : γ → ℂ → ℂ} {v : γ → ℝ},
    F a → Bright g → AR v → AC (fun y => H (a y) (g y) (I * v y))

theorem Bright.comp {g : α → ℂ → ℂ} {a : β → α} (hg : Bright g) (ha : F a) :
    Bright (fun y => g (a y)) where
  diff x := hg.diff _
  bound := by
    obtain ⟨_,hb,h⟩ := hg.bound
    exact ⟨_, hb.comp ha, fun x => h _⟩
  eval hb hv := hg.eval (ha.comp hb) hv

theorem Fast.comp {H : α → FilterOp} {a : β → α} (h : Fast H) (ha : F a) :
    Fast (fun y => H (a y)) :=
  fun hb hg hv => h (ha.comp hb) hg hv

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Fan
