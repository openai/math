module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Spinning
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Equation
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Jitter

/-!
# Weighted repetition
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open LatticeModifications Filter Topology

variable {F : Type} [Field F] [NumberField F]
variable {g : Config F} {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]
variable {I J : Type} {U : UFrame I} {V : UFrame J}

omit [Evaluators K]

lemma Spinning.repeats {X : Type*} {y : X → ℂ}
    {act : X → (g.d.High → TimeGroup K) → X}
    {acc : X → I → X} [U.CI]
    (h : Spinning g U y act acc) :
    IsRepeating
      (reading (weight (fun z => z.1.toAdd)) (fun x h => act x (g.start h)) y)
      U.ultra acc := by
  obtain ⟨spin, ext, sq⟩ := h
  let G := Fin g.n → ZF K g.ι
  let w (z : G) : ℝ := weight (fun u => u.1.toAdd) z
  have hw : Continuous w := by
    have eq : w = fun z => g.amp (g.highLag (g.start z)) :=
      funext fun z => (g.start_amp z).symm
    rw [eq]
    exact g.continuous_amp.comp (g.continuous_highLag.comp g.start.continuous)
  let l (a : I → G) : ℝ := limUnder U.f (fun i => w (a i))
  have eq (a z) (ha : Tendsto a U.f (𝓝 z)) : l a = w z :=
    ((hw.tendsto _).comp ha).limUnder_eq
  apply isRepeating_of_square U _ acc
    (fun x a => l a * y (spin x (g.start ∘ a)))
  · intro x z
    rw [eq _ z tendsto_const_nhds]
    change (w z : ℂ) * y (spin x (fun _ => g.start z)) = _
    rw [ext x _ (g.fixes_start z)]
    rfl

  · intro x C hc a b _ hb hab
    obtain ⟨z, _, hz⟩ : ∃ z ∈ C, Tendsto b U.f (𝓝 z) :=
      hc.ultrafilter_le_nhds' (U.ultra.map b)
        (show ∀ᶠ i in U.f, b i ∈ C from .of_forall hb)
    have hl : Tendsto (fun i => l (a i)) U.f (𝓝 (l b)) := by
      rw [eq b _ hz]
      exact ((hw.tendsto _).comp hz).congr fun i => (eq _ _ (hab i)).symm
    exact hl.ofReal.mul (sq x _ _ _
      (fun _ _ => g.fixes_start _)
      (fun i => (g.start.continuous.tendsto _).comp (hab i))
      ((g.start.continuous.tendsto _).comp hz))

end OAI.NumberTheory.Langlands.ArithmeticShtukas
