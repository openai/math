module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Recovery.Beat
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pole.Pins

/-!
# Widen at endpoints
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Recovery

open Stars Raw P2 P4 _root_.CategoryTheory CategoryTheory Limits SharedCat FM

open scoped NNReal
variable {C : Context}

namespace Block

abbrev Menu (B : Block C) := B.J → ℝ≥0

variable (B : Block C) (D : Sheet C) (v : Place ℚ) (p : B.Menu)

def extra (x : ℝ) : ℝ≥0 :=
  if h : x ∈ B.J then p ⟨x,h⟩ else 0

lemma extra_mono : Monotone B.extra := by
  intro p q e i
  unfold extra; split
  · exact e _
  · exact le_rfl

lemma extra_val (i : B.J) : B.extra p i = p i := dite_eq_left i.prop

/-- Add menu-prescribed units of pole at v. -/
def widen : Sheet C :=
  let g i := D i + (B.extra p i:ℝ) • Pole.atBase v
  have support : {i | g i ≠ C.R.ref} ⊆ (B.J : Set ℝ) ∪ D.box.live := by
    intro i h
    by_cases hi : i ∈ B.J
    · exact .inl hi
    exact .inr (by simpa [g,extra,hi] using h)
  ⟨⟨g, (B.J.finite_toSet.union D.box.finite).subset support⟩,
    support.trans (Set.union_subset B.live D.live), by
      intro i
      change 0 < (D i + (B.extra p i:ℝ) • _).width
      rw [Pole.width_add,Pole.width_smul,Pole.width_atBase,mul_one]
      exact add_pos_of_pos_of_nonneg (D.pos i) (by positivity)⟩

lemma widen_apply (i : ℝ) : B.widen D v p i = D i + (B.extra p i:ℝ) • Pole.atBase v := rfl

lemma widen_at (i : B.J) : B.widen D v p i = D i + (p i:ℝ) • Pole.atBase v := by
  rw [widen_apply,extra_val]

lemma widen_out (i : ℝ) (h : i ∉ B.J) : B.widen D v p i = D i := by
  simp [widen_apply,extra,h]

lemma widen_zero : B.widen D v 0 = D :=
  Sheet.ext fun i => by simp [widen_apply,extra]

lemma widen_mono : Monotone (B.widen D v) :=
  fun _ _ e i => add_le_add_right
    (smul_le_smul_of_nonneg_right (NNReal.coe_le_coe.mpr (B.extra_mono e i)) (Pole.atBase_nonneg _)) _

lemma le_widen : D ≤ B.widen D v p :=
  (B.widen_zero D v).symm.trans_le (B.widen_mono D v (by exact bot_le))

lemma widen_pin (q : B.Menu) (i : ℝ) :
    (B.widen D v p i - B.widen D v q i).IsPin := by
  rw [widen_apply,widen_apply,add_sub_add_left_eq_sub, ← sub_smul]
  exact (Pole.isPin_atBase v).smul _

end Block

namespace Block.Menu

variable {B : Block C}

def pair (i j : B.J) (s : ℝ≥0) : B.Menu :=
  fun k => if k=i ∨ k=j then s else 0

lemma pair_self (i j : B.J) (s : ℝ≥0) : pair i j s i = s :=
  ite_eq_left (.inl rfl)

lemma pair_comm (i j : B.J) (s : ℝ≥0) : pair i j s = pair j i s :=
  funext fun _ => by simp [pair, or_comm]

lemma pair_mono (i j : B.J) : Monotone (pair i j) := by
  intro s t h k
  unfold pair; split
  · exact h
  · exact le_rfl

lemma pair_le (i j : B.J) (s : ℝ≥0) : pair i j s ≤ fun _ => s := by
  intro k
  unfold pair
  split
  · exact le_rfl
  · exact bot_le

end Block.Menu

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Recovery
