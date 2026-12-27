module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.GateScore
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Deck
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Score.Round
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.TensorCut

/-! # Cylinder compatibility

Deck scores (general) vs simple scores. Tensor products and slides,
and rounding. Also some lemmas using gates on markers. -/

@[expose] public section
noncomputable section

universe u

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory CategoryTheory.MonoidalCategory
open BSD.SharedCat BSD.P2 BSD.P2.H BSD.FullSha

namespace BSD.P2

variable {A : Arith.{u}}

open scoped Score SimpleScore

namespace SimpleScore
variable {X Y : A.C} (f : SimpleScore (Cut X)) (g : SimpleScore (Cut Y))

@[simp] theorem toScore_cylL (Y : A.C) :
    (f.cylL Y).toScore = f.toScore.leftCy Y := rfl

@[simp] theorem toScore_cylR (Y : A.C) :
    (f.cylR Y).toScore = f.toScore.rightCy Y := rfl

@[simp] theorem toScore_slideIso (e : X ≅ Y) :
    (e ▶ₐ f).toScore = e ▶ₛ f.toScore := rfl

@[simp] theorem toScore_tensor :
    (f ⊠ₐ g).toScore = f.toScore ⊠ₛ g.toScore := by simp [tensor, Score.boxtimes]

@[simp] theorem hyaline_toScore : f.toScore.Hyaline ↔ f.Clear := Iff.rfl

end SimpleScore

namespace Score
section

variable {L M : Type*} [CompleteLattice L] [CompleteLattice M]

theorem round_map (f : Score L) (φ : L → M) (h : IsMap φ) (a b ε : ℝ) :
    (f.map φ h).round a b ε = (f.round a b ε).map φ ⟨h.mono, h.bot, h.top⟩ := by
  rcases le_or_gt ε 0 with h' | h'
  · simp [round_nonpos _ h']
  apply SimpleScore.ext; intro t
  simp only [SimpleScore.level_map, level_round_eq _ h', level_map]
  split_ifs
  · exact h.top.symm
  · rfl
  · exact h.bot.symm

theorem round_all (f : Score L) {P : L → Prop}
    (hb : P ⊥) (ht : P ⊤) (hf : ∀ t, P (f.level t)) (a b ε : ℝ) :
    (f.round a b ε).All P := by
  rcases le_or_gt ε 0 with h | h
  · rw [round_nonpos _ h]; exact SimpleScore.all_const hb ht _
  intro t
  rw [level_round_eq _ h]
  split_ifs
  · exact ht
  · exact hf _
  · exact hb
end

variable {X Y : A.C} (f : Score (Cut X))

@[simp] theorem round_leftCy (Y : A.C) (a b ε : ℝ) :
    (f.leftCy Y).round a b ε = (f.round a b ε).cylL Y := round_map ..

@[simp] theorem round_rightCy (Y : A.C) (a b ε : ℝ) :
    (f.rightCy Y).round a b ε = (f.round a b ε).cylR Y := round_map ..

@[simp] theorem round_slideIso (e : X ≅ Y) (a b ε : ℝ) :
    (e ▶ₛ f).round a b ε = e ▶ₐ f.round a b ε := round_map ..

theorem Hyaline.round [Neutral X] {f : Score (Cut X)} (hf : f.Hyaline) (a b ε : ℝ) :
    (f.round a b ε).Clear :=
  round_all f (clear_bot _) (clear_top _) hf a b ε

end Score
end BSD.P2

open scoped Score SimpleScore

namespace BSD.FullSha.Gate
variable {A : Arith.{u}} {V M X : A.C}

variable {u : Gate V M}

theorem fixes_round {p : Score (Cut V)} (h : u ▶ₛ p.leftCy M = p.leftCy M) (a b ε : ℝ) :
    u.Fixes (p.round a b ε) := by
  rw [fixes_iff, ← Score.round_leftCy, ← Score.round_slideIso, h]

end BSD.FullSha.Gate

end OAI.NumberTheory.BirchSwinnertonDyer
