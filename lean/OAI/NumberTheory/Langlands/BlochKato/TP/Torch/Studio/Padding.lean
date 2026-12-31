module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.BTaylor
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Machine

/-!
# Padding a Taylor test to square layout
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Torch

namespace Studio

open ArithmeticIntersections Toric Toric.Axis First OrdFrame
open Filter Topology OrderDual MPoly _root_.NumberField

variable {g : ℕ} {μ : Type} [Finite μ]
open scoped Ac Matrix

variable {F : GField} {m l : (frame g).Axes}
variable (V W : (frame g).Width)
variable [∀ n, DecidableEq (m.ι n)]

set_option backward.isDefEq.respectTransparency.types false in
lemma padding (F : GField) (h : ∀ᶠ n in U.f, Nat.card (m.ι n) ≤ Nat.card (l.ι n)) :
    ∃ P : Mat F l m, Bound P 0 ∧ ∀ᶠ n in U.f, (P n)ᵀ * P n = 1 := by
  classical
  have hp (n) : ∃ P : Matrix (l.ι n) (m.ι n) (𝓞 F),
      (∀ i j, P i j = 0 ∨ P i j = 1) ∧
      (Nat.card (m.ι n) ≤ Nat.card (l.ι n) → Pᵀ * P = 1) := by
    by_cases e : Nat.card (m.ι n) ≤ Nat.card (l.ι n)
    · simp only [Nat.card_eq_fintype_card] at e
      obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le e
      refine ⟨fun i j => if i = f j then 1 else 0, fun _ _ => by beta_reduce; split <;> simp, fun _ => ?_⟩
      ext i j : 1
      simp [Matrix.mul_apply,Matrix.one_apply, eq_comm]
    · exact ⟨0,fun _ _ => .inl rfl,fun k => (e k).elim⟩
  choose P hP he using hp
  refine ⟨P, ?_, h.mono he⟩
  refine Bound.of_uniform (max (house (0 : F)) (house (1 : F))) (.of_forall fun n i j => ?_)
  rcases hP n i j with hh|hh
  · rw [hh]; exact le_max_left ..
  · rw [hh]; exact le_max_right ..

variable {Λ : PlaceTower} (M : Machine (frame g) Λ)

lemma padding_epic {P : Mat F l m} (hp : Bound P 0)
    (he : ∀ᶠ n in U.f, (P n)ᵀ * P n = 1) :
    (M.gen.map (First.row V V P)).Epic := by
  refine Mor.Epic.of_seq (f := M.gen.map (First.row V V (fun n => (P n)ᵀ))) ?_
  rw [← AF.map_seq, row_mul _ _ _ _ _ hp (add_zero _).le,
    row_congr V V (A' := 1) he, row_one, AF.map_aid,
    Mor.epic_iff_range, Mor.range_aid]

variable {e : μ ≃ Fin g} {a : Vec g} {i : μ} {x : Option K} {t : ℝ}

lemma padding_taylor {A : Mat F m (axes a)} (hk : TayKernel e A i x t)
    {P : Mat F l m} (he : ∀ᶠ n in U.f, (P n)ᵀ * P n = 1) :
    TayKernel e (fun n => P n * A n) i x t := by
  obtain ⟨k,hk,he'⟩ := hk
  refine ⟨k,hk,?_⟩
  filter_upwards [he,he'] with n hn he v
  rw [← he, Matrix.map_mul, ← Matrix.mulVec_mulVec]
  generalize Matrix.mulVec ((A n).map _) v = y
  refine ⟨fun h => ?_,by rintro rfl; simp⟩
  replace h := congrArg (((P n)ᵀ.map (algebraMap (𝓞 F) F)).mulVec) h
  rwa [Matrix.mulVec_mulVec, ← Matrix.map_mul, hn, Matrix.map_one, Matrix.one_mulVec,
    Matrix.mulVec_zero] at h
  all_goals simp

omit [∀ n, DecidableEq (m.ι n)] in
lemma padding_square (h : ∀ᶠ n in U.f, Nat.card (m.ι n) ≤ Nat.card (Slot a n))
    {A : Mat F m (axes a)} (hb : Bound A (V.w - W.w)) (hk : TayKernel e A i x t) :
    ∃ Q : Mat F (axes a) (axes a),
      Bound Q (V.w - W.w) ∧ TayKernel e Q i x t ∧
      (M.gen.map (First.row V W Q)).range = (M.gen.map (First.row V W A)).range := by
  classical
  obtain ⟨P,hp,he⟩ := padding (l := axes a) F h
  refine ⟨_,(hp.mul hb).mono (zero_add _).le, padding_taylor hk he, ?_⟩
  rw [← row_mul V V W P A hb (add_sub_cancel ..).le, AF.map_seq,
    (padding_epic V M hp he).range_seq]

end Studio
end OAI.NumberTheory.Langlands.BlochKato.TP.Torch
