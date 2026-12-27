module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.GuardDefs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.BasicImpl


public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open MeasureTheory Set Filter
open scoped ENNReal

namespace BSD.P2

open Guard

variable {F K : Level} {P Q P' Q' : Rx} {A B : Pole} {r : ℝ}

/-- Monotonicity in the two inputs. -/
lemma cost_mono : ∀ {w : Place F}, P ≤ P' → Q ≤ Q' →
    cost F w P Q ≤ cost F w P' Q' := by
  exact GuardImpl.cost_mono

lemma cost_comm : ∀ (F : Level) (w : Place F) (P Q : Rx), cost F w P Q = cost F w Q P := by
  exact GuardImpl.cost_comm

@[simp] lemma cost_zero : ∀ (F : Level) (w : Place F) (P : Rx), cost F w P 0 = 0 := by
  exact GuardImpl.cost_zero

@[simp] lemma cost_zero_left : ∀ (F : Level) (w : Place F) (P : Rx), cost F w 0 P = 0 := by
  exact GuardImpl.cost_zero_left

lemma cost_smul : 0 ≤ r → ∀ (F : Level) (w : Place F) (P Q : Rx),
    cost F w (r • P) (r • Q) = ENNReal.ofReal r * cost F w P Q := by
  exact GuardImpl.cost_smul

/-- Costs never increase under level extension. -/
lemma cost_raise : P.AtLevel F → Q.AtLevel F → ∀ (h : F ≤ K) (w : Place K),
    cost K w P Q ≤ cost F (Level.below h w) P Q := by
  exact GuardImpl.cost_raise

lemma GuardsAt.symm : GuardsAt F P Q A → GuardsAt F Q P A := by
  exact GuardImpl.GuardsAt.symm

lemma GuardsAt.mono : GuardsAt F P Q A → A ≤ B → B.IsPin → B.AtLevel F →
    GuardsAt F P Q B := by
  exact GuardImpl.GuardsAt.mono

lemma GuardsAt.weaken : GuardsAt F P Q A → P' ≤ P → Q' ≤ Q →
    P'.AtLevel F → Q'.AtLevel F → GuardsAt F P' Q' A := by
  exact GuardImpl.GuardsAt.weaken

lemma GuardsAt.raise : GuardsAt F P Q A → F ≤ K → GuardsAt K P Q A := by
  exact GuardImpl.GuardsAt.raise

lemma GuardsAt.inf : GuardsAt F P Q A → GuardsAt F P Q B → GuardsAt F P Q (A ⊓ B) := by
  exact GuardImpl.GuardsAt.inf

lemma GuardsAt.smul : GuardsAt F P Q A → 0 ≤ r → GuardsAt F (r • P) (r • Q) (r • A) := by
  exact GuardImpl.GuardsAt.smul

lemma Guards.eventually : Guards P Q A → ∀ᶠ F in atTop, GuardsAt F P Q A := by
  exact GuardImpl.Guards.eventually

lemma Guards.symm : Guards P Q A → Guards Q P A := by
  exact GuardImpl.Guards.symm

lemma Guards.mono : Guards P Q A → A ≤ B → B.IsPin → Guards P Q B := by
  exact GuardImpl.Guards.mono

lemma Guards.weaken : Guards P Q A → P' ≤ P → Q' ≤ Q → Guards P' Q' A := by
  exact GuardImpl.Guards.weaken

lemma Guards.inf : Guards P Q A → Guards P Q B → Guards P Q (A ⊓ B) := by
  exact GuardImpl.Guards.inf

lemma Guards.smul : Guards P Q A → 0 ≤ r → Guards (r • P) (r • Q) (r • A) := by
  exact GuardImpl.Guards.smul

@[simp] lemma Guards.zero : ∀ (P : Rx), Guards P 0 0 := by
  exact GuardImpl.Guards.zero

@[simp] lemma Guards.zero_left : ∀ (P : Rx), Guards 0 P 0 := by
  exact GuardImpl.Guards.zero_left

lemma GuardsAt.finiteCosts : GuardsAt F P Q A → FiniteCosts F P Q := by
  exact GuardImpl.GuardsAt.finiteCosts

lemma FiniteCosts.symm : FiniteCosts F P Q → FiniteCosts F Q P := by
  exact GuardImpl.FiniteCosts.symm

lemma FiniteCosts.weaken : FiniteCosts F P Q → P' ≤ P → Q' ≤ Q → FiniteCosts F P' Q' := by
  exact GuardImpl.FiniteCosts.weaken

lemma FiniteCosts.raise : FiniteCosts F P Q → P.AtLevel F → Q.AtLevel F →
    F ≤ K → FiniteCosts K P Q := by
  exact GuardImpl.FiniteCosts.raise

lemma leastGuard_nonneg : ∀ (F : Level) (P Q : Rx), 0 ≤ leastGuard F P Q := by
  exact GuardImpl.leastGuard_nonneg

@[simp] lemma leastGuard_pin : ∀ (F : Level) (P Q : Rx), (leastGuard F P Q).IsPin := by
  exact GuardImpl.leastGuard_pin

@[simp] lemma leastGuard_level : ∀ (F : Level) (P Q : Rx), (leastGuard F P Q).AtLevel F := by
  exact GuardImpl.leastGuard_level

lemma leastGuard_comm : ∀ (F : Level) (P Q : Rx),
    leastGuard F P Q = leastGuard F Q P := by
  exact GuardImpl.leastGuard_comm

lemma leastGuard_le : ∀ {w : Place F} {c : ℝ}, 0 ≤ c →
    cost F w P Q ≤ ENNReal.ofReal c → (leastGuard F P Q).down F w ≤ c := by
  exact GuardImpl.leastGuard_le

lemma leastGuard_zero : ∀ {w : Place F}, cost F w P Q = 0 →
    (leastGuard F P Q).down F w = 0 := by
  exact GuardImpl.leastGuard_zero

lemma FiniteCosts.down_leastGuard : FiniteCosts F P Q →
    ∀ w, (leastGuard F P Q).down F w = (cost F w P Q).toReal := by
  exact GuardImpl.FiniteCosts.down_leastGuard

lemma FiniteCosts.cost_eq : FiniteCosts F P Q →
    ∀ w, cost F w P Q = ENNReal.ofReal ((leastGuard F P Q).down F w) := by
  exact GuardImpl.FiniteCosts.cost_eq

lemma FiniteCosts.guardsAt : FiniteCosts F P Q → P.AtLevel F → Q.AtLevel F →
    GuardsAt F P Q (leastGuard F P Q) := by
  exact GuardImpl.FiniteCosts.guardsAt

lemma FiniteCosts.guards : FiniteCosts F P Q → P.AtLevel F → Q.AtLevel F →
    Guards P Q (leastGuard F P Q) := by
  exact GuardImpl.FiniteCosts.guards

lemma GuardsAt.least : GuardsAt F P Q A → leastGuard F P Q ≤ A := by
  exact GuardImpl.GuardsAt.least

end BSD.P2

end OAI.NumberTheory.BirchSwinnertonDyer
