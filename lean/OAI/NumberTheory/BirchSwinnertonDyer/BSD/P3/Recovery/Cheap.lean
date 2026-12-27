module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Recovery.Pass
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Below
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.GuardControl
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Uniform
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Estimates
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pole.Pins

/-!
# Guard budget and propagation at a fixed place
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Recovery

open Stars P2 P4 Guard

variable {F : Level} {γ : F.G} {p q : Window} {v : Place ℚ}
variable {s t : ℝ}

lemma pass_of_cost (v : Place ℚ) (γ : F.G) (p : Window) (ht : 0 ≤ t)
    (h : ∀ u : Place F, u.below ℚ = v →
      cost F u (Rx.ofSeam (ink γ p)) (Rx.ofX (s • Pole.atBase v)) ≤ ENNReal.ofReal t) :
    Pass v γ p s t := by
  refine ⟨F, smul_nonneg ht (Pole.atBase_nonneg _), (Pole.isPin_atBase _).smul _,
    ⟨ink_atLevel,.zero _,.zero _⟩, ⟨.zero,(Pole.atLevel_atBase ..).smul _,.zero _⟩,
    (Pole.atLevel_atBase ..).smul _, ?_⟩
  intro u
  classical
  rw [Pole.down_smul,Pole.down_atBase]
  split
  next e => simpa using h u e
  next e =>
    rw [cost_zero_pin]
    · exact zero_le
    intro x _
    rw [Pole.down_smul,Pole.down_atBase,Place.below_smul,_root_.ite_eq_right e]
    simp

@[expose]
def Cheap (v : Place ℚ) (ε : ℝ) (γ : F.G) (p q : Window) : Prop :=
  apart (ink γ p) (ink γ q) ∧
    ∃ g : Place ℚ →₀ ℝ,
      Guards (Rx.ofSeam (ink γ p)) (Rx.ofSeam (ink γ q)) (Pole.uniform g) ∧
      (∀ z, 0 ≤ g z) ∧ g v ≤ ε

lemma cheap_of_cost {ε : ℝ} (hε : 0 ≤ ε) (ha : apart (ink γ p) (ink γ q))
    (h : ∀ w : Place F, w.below ℚ = v →
      cost F w (Rx.ofSeam (ink γ p)) (Rx.ofSeam (ink γ q)) ≤ ENNReal.ofReal ε) :
    Cheap v ε γ p q := by
  have hf := finiteCosts_apart (F := F) ink_nonneg ink_nonneg ha ink_compact ink_compact
  have l (p : Window) : (Rx.ofSeam (ink γ p)).AtLevel F :=
    ⟨ink_atLevel, .zero _, .zero _⟩
  exact ⟨ha,_,hf.guards_uniform (l p) (l q),leastUniformGuard_nonneg _ _ _,
    leastUniformGuard_le hε h⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Recovery
