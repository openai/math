module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Y.Tally
public import OAI.NumberTheory.Langlands.BlochKato.TP.Point.Tidy

/-!
# Wall slot length charges on additive groups
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Y

variable {X : Type} [AddCommGroup X] {ι : Type} [Fintype ι]

/-- Length requirements for slot glue. F denotes wall-only kernels. -/
def Casting (E : Point) [Module E.R X] (W L : AddSubgroup X) (F : ι → AddSubgroup X)
    (V w s : ℝ) : Prop :=
  ∀ b : Booth E X ι, b.OK →
    b.W.toAddSubgroup = W → b.L.toAddSubgroup = L →
    (∀ i, (b.K i).toAddSubgroup = L ⊔ F i) → b.Count V w s

variable {E : Point} [Module E.R X] {W L : AddSubgroup X} {F : ι → AddSubgroup X}
  {V w s : ℝ} [Nonempty ι]

theorem Casting.wall {Δ : Type} {wall : Δ → ℝ → AddSubgroup X} {r : Slot.Rim}
    {v : ℝ} {ad : ℝ → Prop}
    (h : Slot.Marked E.dime W L wall r v ad)
    {η : ι → Δ} (inj : Function.Injective η)
    (wide : r.z = w) (wt : (Fintype.card ι : ℝ) * r.hz = 1) (cost : r.f * v = V)
    (hs : 0 ≤ s) (single : ad s) (all : s < w → ad (Fintype.card ι * s)) :
    Casting E W L (fun i => wall (η i) s) V w s := by
  rintro b ok rfl rfl
  exact fun ker => tally ok h inj wide wt cost ker hs single all

theorem Casting.use (h : Casting E W L F V w s) (lt : s < w)
    (w₀ : E.Tidy W) (l₀ : E.Tidy L) (f₀ : ∀ i, E.Tidy (F i))
    (le : L ≤ W) (fe : ∀ i, F i ≤ W) :
    (∀ v : ι → X, (∀ i, v i ∈ W) → ∃ x ∈ W, ∀ i, v i - x ∈ L ⊔ F i) ∧
    ∀ x : X, (∀ i, x ∈ L ⊔ F i) → E.Force (V * (w-s)) (fun g => g • x ∈ L) := by
  let b : Booth E X ι := ⟨w₀.compact.asSubmodule,l₀.compact.asSubmodule,
    fun i => (l₀.sup (f₀ i)).compact.asSubmodule⟩
  have ok : b.OK := by
    refine ⟨w₀.stone, ?_,w₀.compact,l₀.compact,
      fun i => (l₀.sup (f₀ i)).compact,fun i => ?_,fun i => ?_⟩
    · rw [E.length_submodule]
      exact w₀.finite
    · exact (le_sup_left : L ≤ L ⊔ F i)
    · exact (sup_le le (fe i))
  have hc := h b ok rfl rfl fun _ => rfl
  exact ⟨hc.reaches lt,fun _ => hc.force lt⟩

end OAI.NumberTheory.Langlands.BlochKato.TP.Y
