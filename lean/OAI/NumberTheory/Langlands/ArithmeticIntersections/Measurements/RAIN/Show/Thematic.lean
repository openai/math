module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.RAIN.Focus
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.RAIN.Replica
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Total

/-!
# Rolling in the static offers
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.RAIN

open Oscillator OC Literal Vertical Filter

variable {p : ℕ} [Fact p.Prime] {N : Type} {L : Type}

open scoped NNRat
variable {c : LocalScene p N} {H T B : Type} [Finite L]

namespace Show

variable (sh : Show c L H T)

abbrev simple (s : T → ℝ) :=
  sh.base.stock ∪ ((Version.offer · s) '' sh.versions)

/-- A theme rolled in stock. -/
structure Rolled (Θ : Theme c (T → ℝ) L) : Prop where
  affine : Θ.Affine
  eqn (s : T → ℝ) :
    ∃ w, UsesStock (sh.simple s) w ∧ Θ.stamp s = roll w (sh.stamp s)

lemma variation {a} {s₀} (ha : a ∈ sh.simple s₀) :
    ∃ v : Version c L T, v.offer s₀ = a ∧ ∀ s, v.offer s ∈ sh.simple s := by
  rcases ha with ha|⟨v,h,rfl⟩
  · exact ⟨⟨_,_,_,.const _⟩,rfl, fun _ => .inl ha⟩
  · exact ⟨_,rfl, fun _ => .inr ⟨_,h,rfl⟩⟩

lemma theme_roll {s₀} {w} (hw : UsesStock (sh.simple s₀) w) :
    ∃ Θ, sh.Rolled Θ ∧ Θ.stamp s₀ = roll w (sh.stamp s₀) := by
  induction w using List.reverseRecOn with
  | nil =>
    exact ⟨⟨sh.static, sh.score, sh.format⟩,
      ⟨sh.scores, fun _ => ⟨[], by simp, rfl⟩⟩, rfl⟩
  | append_singleton w a ih =>
    obtain ⟨hw,ha⟩ := usesStock_append.mp hw
    obtain ⟨Θ,h,eq⟩ := ih hw
    obtain ⟨v,rfl,hv⟩ := sh.variation (ha a (by simp))
    let U : Theme c (T → ℝ) L := ⟨(v.offer s₀).token,
      fun s => (v.offer s).token.tag.score, fun s => (v.offer s).token.tag.ok⟩
    have aff : U.Affine := by
      intro t
      cases t
      · exact Scoring.const 0
      · exact v.scores
    refine ⟨U.pair Θ, ⟨fun t => (aff t.1).add (h.affine t.2), fun s => ?_⟩, ?_⟩
    · obtain ⟨l,k,e⟩ := h.eqn s
      refine ⟨l ++ [v.offer s], usesStock_append.mpr ⟨k,by simpa using hv s⟩, ?_⟩
      rw [roll_append, ← e]
      rfl
    · rw [roll_append, ← eq]
      rfl

end Show

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.RAIN
