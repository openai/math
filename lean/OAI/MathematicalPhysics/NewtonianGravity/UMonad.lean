module

public import OAI.MathematicalPhysics.NewtonianGravity.UCont
import OAI.MathematicalPhysics.NewtonianGravity.Trop.VectorRules.TropVector

/-!
# Germs and monads

For a nontrivial valuation the monad contains an internal ball. Thus
internal functions agreeing on the monad have the same germ.
Further, internal conditions holding on the monad hold throughout
some ball whose radius is a unit.
-/

public section

namespace OAI.MathematicalPhysics.NewtonianGravity

open Ul
open scoped Gauge

section
variable [World] {g : Gauge (Ul ℝ)} {E F : Type*}

theorem SmallGauge.monad_ball (hg : SmallGauge g) [NormedAddCommGroup E] (x : Ul E) :
    ∃ r > 0, ∀ y, un (y - x) < r → un (y - x) ≺⟦g⟧ 1 := by
  obtain ⟨ε, hε, hs⟩ := hg
  refine ⟨|ε|, abs_pos.mpr hε, fun y hy => (g.of_abs_le ?_).trans_lt hs⟩
  have hn : 0 ≤ un (y - x) := by
    transfer
    exact norm_nonneg _
  rw [abs_of_nonneg hn]
  exact hy.le

variable [NormedAddCommGroup E]
  {x : Ul E} {f f' : Ul E → Ul F}

theorem ueq_of_monad (hg : SmallGauge g) (hf : Internal f) (hf' : Internal f')
    (he : ∀ y, un (y - x) ≺⟦g⟧ 1 → f y = f' y) :
    ueq f f' x := by
  obtain ⟨r, hr, hm⟩ := hg.monad_ball x
  have hb : ∀ y, un (y - x) < r → f y = f' y := fun y hy => he y (hm y hy)
  obtain ⟨f, rfl⟩ := hf
  obtain ⟨f', rfl⟩ := hf'
  transfer [hr, hb]
  exact fun hp h => Metric.eventually_nhds_iff.mpr ⟨_, hp,
    fun _ hy => h _ (by rwa [← dist_eq_norm])⟩

variable [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem ud_eq_of_monad (hg : SmallGauge g) (hf : Internal f) (hf' : Internal f')
    (he : ∀ y, un (y - x) ≺⟦g⟧ 1 → f y = f' y)
    (v : Ul E) : ud f x v = ud f' x v :=
  ud_congr (ueq_of_monad hg hf hf' he) v

theorem uiterated_eq_of_monad (hg : SmallGauge g) (hf : Internal f) (hf' : Internal f')
    (he : ∀ y, un (y - x) ≺⟦g⟧ 1 → f y = f' y)
    (j : ℕ) : uiterated j f x = uiterated j f' x := by
  have h := ueq_of_monad hg hf hf' he
  obtain ⟨f, rfl⟩ := hf
  obtain ⟨f', rfl⟩ := hf'
  transfer [h]
  exact fun h => (h.iteratedFDeriv ℝ j).self_of_nhds

end

/-! ### Overspill -/

variable [World] {g : Gauge (Ul ℝ)}

omit [World] in
private theorem approximate_inf {P : ℝ → Prop} (hp : ∃ s > 0, ¬P s) {e : ℝ} (he : e ≠ 0) :
    ∃ t > 0, ¬P t ∧ ∀ s, 0 < s → ¬P s → t < s + |e| := by
  let S := {s | 0 < s ∧ ¬P s}
  have hlo : BddBelow S := ⟨0, fun _ h => h.1.le⟩
  obtain ⟨t, ht, ht'⟩ := exists_lt_of_csInf_lt (s := S) hp
    (lt_add_of_pos_right _ (abs_pos.mpr he))
  exact ⟨t, ht.1, ht.2, fun _ hs hs' => ht'.trans_le (by gcongr; exact csInf_le hlo ⟨hs, hs'⟩)⟩

theorem SmallGauge.overspill (hg : SmallGauge g) (P : Ul (ℝ → Prop))
    (h : ∀ s, 0 < s → s ≺⟦g⟧ 1 → P s) :
    ∃ r > 0, r ≍⟦g⟧ 1 ∧ ∀ s, 0 < s → s ≤ r → P s := by
  by_cases hp : ∃ s > 0, ¬P s
  swap
  · exact ⟨1, one_pos, by trop, fun s hs _ => by_contra fun h' => hp ⟨s, hs, h'⟩⟩
  obtain ⟨e, he, he'⟩ := hg
  obtain ⟨t, ht, hnt, hmin⟩ : ∃ t > 0, ¬P t ∧ ∀ s, 0 < s → ¬P s → t < s + |e| := by
    transfer [hp, he]
    exact fun h => approximate_inf h
  have ht' : ¬t ≺⟦g⟧ 1 := fun ht' => hnt (h t ht ht')
  refine ⟨min (t - |e|) 1, by trop [ht, ht', he'], by trop [ht, ht', he'], fun s hs hle => ?_⟩
  exact by_contra fun hns => not_lt_of_ge (le_sub_iff_add_le.mp (le_min_iff.mp hle).1)
    (hmin s hs hns)

theorem SmallGauge.overspill_ball {E : Type*} [NormedAddCommGroup E]
    (hg : SmallGauge g) (P : Ul (E → Prop)) {x : Ul E}
    (h : ∀ y, un (y - x) ≺⟦g⟧ 1 → P y) :
    ∃ r > 0, r ≍⟦g⟧ 1 ∧ ∀ y, un (y - x) < r → P y := by
  let B := pred fun r => ∀ y, un (y - x) < r → P y
  have hB (r) : (B r : Prop) ↔ ∀ y, un (y - x) < r → P y := by unfold B; transfer; rfl
  obtain ⟨r, hr, hr', hp⟩ := hg.overspill B fun r _ hr =>
    (hB r).mpr fun y hy => h y (by trop [hy, hr])
  exact ⟨r, hr, hr', (hB r).mp (hp r hr le_rfl)⟩

end OAI.MathematicalPhysics.NewtonianGravity
