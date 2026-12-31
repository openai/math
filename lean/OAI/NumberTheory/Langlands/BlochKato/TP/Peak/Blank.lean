module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Peak.Scene
public import OAI.NumberTheory.Langlands.Tensor.ScoresAPI
import OAI.NumberTheory.Langlands.Tensor.Tariff.Charge

/-! Gated copying. Empty scene calibration. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Peak

open Tensor Spec.SE Tap Classical

variable {ι Ω A R I J K : Type} [Ring A]

theorem Rates.gate [Algebra ℚ A] {x y : Ω} {p} (r : Rates x y p A)
    {F : Table Ω I} {G : Table Ω J} {f : I → A} {g : J → A}
    (P : J → Prop) (e : J → I)
    (loc : ∀ j k, G.fmt.eqAt x j k → (P j ↔ P k))
    (letter : ∀ z j k, G.fmt.eqAt z j k → F.fmt.eqAt z (e j) (e k))
    (yes : ∀ j, P j → G.s j = F.s (e j) ∧ g j = f (e j))
    (no : ∀ j, ¬P j → g j = 0) :
    r.cost G g ≤ r.cost F f := by
  refine r.free (R := Unit) {
    site := x
    menu j := if P j then {()} else ∅
    pick j _ := e j
    coeff _ := 1
    left _ := 1
    right _ := 1
    left_one _ _ := rfl
    right_one _ _ := rfl
    local_menu j k h := by simp only [loc j k h]
    local_pick j k _ _ _ _ z h _ := letter z j k h
    fee j a ha := by
      have : P j := by by_contra hn; simp [hn] at ha
      rw [(yes j this).1,add_zero]
    signal j := ?_
  }
  by_cases h : P j
  · simp [h,(yes j h).2]
  · simp [h,no j h]

variable [Algebra ℚ A]

namespace Market

open Analysis.Langlands

variable (w : Market ι A Ω)
  {S T : Scene ι A R} {f g : Signal A R} {t : Entry ι A R}

theorem empty [ScoreAPI] {τ} (h : w.p.Law τ) : w.P (R := R) ∅ = 0 := by
  let F := Table.single w.x (fun _ : Unit => 0)
  let u : Unit → ℚ := fun _ => 1
  have unit : w.rates.cost F (scalar A u) = 0 := by
    rw [w.rates.scalar_eq]
    change wExtend (w.p.score F.fmt (fun _ => 1) (fun _ => 0)) = 0
    rw [h.score.const, show F.fmt = .triv from Subsingleton.elim .., h.scalar]
    simp
  rw [w.blank.eq ⟨fun _ => False.elim, fun _ => False.elim⟩, ← unit]
  have score : (F.prod (w.row (R := R))).s ((),0) = F.s () := by
    change 0 + -w.rent * Finsupp.degree (0 : Mono R) = 0
    simp
  apply le_antisymm
  · apply w.rates.gate (fun j => j.2 = 0) (fun _ => ())
    · exact fun j k e => by rw [(Format.single_eqAt ..).mp e.2 rfl]
    · exact fun _ _ _ _ => Format.eqAt_refl ..
    · rintro ⟨_,k⟩ (hk : k = 0)
      subst k; exact ⟨score, by simp [scalar,u]⟩
    · intro j hj
      simp [AddMonoidAlgebra.one_def,Ne.symm hj]
  · exact w.rates.copy (fun _ => ((),0)) (fun _ _ _ _ => Format.eqAt_refl ..)
      (fun _ => score.ge) (fun _ => by simp [scalar,u])

end Market
end OAI.NumberTheory.Langlands.BlochKato.TP.Peak
