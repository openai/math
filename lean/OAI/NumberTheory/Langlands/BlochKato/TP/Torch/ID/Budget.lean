module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs

import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Window
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Twist
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.BundleMove
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Patch

/-!
# Reduction vanishing and budget

Used to control the blocks in Arch-ID.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Torch.ID

open ArithmeticIntersections Arith
open scoped Ac

variable {R : Arith} {A B : R.Bundle} {d : ℝ}


lemma vanishes (v : R.Place) (hd : 0 ≤ d) (f : Mor A.obj B.obj) :
    (v.reduce (-d) 0).map f = 0 ↔ A.Budget B (A.map B f) (-v.twist d) := by
  have eq : A.Budget B (A.map B f) (-v.twist d) ↔
      (A.shift v 0).Integral (B.shift v (-d)) (A.map B f) := by
    rw [← v.twist_neg,Bundle.budget_form_iff,← Bundle.integral_form,Bundle.form_shift,
      Bundle.form_shift,show v.path 0 = 0 from v.path_zero,zero_vadd]
    rfl
  rw [eq,← (v.proj_epic (-d) 0 A.obj).cancel,← v.proj_nat,Mor.seq_zero]
  have h := neg_nonpos.mpr hd
  let D := B.shift v (-d)
  have aux (g : Mor (A.shift v 0).obj D.obj) :
      g ≫ₐ v.trans (-d) 0 B.obj = (v.shift 0).map f ↔
      (A.shift v 0).map D g = A.map B f := by
    rw [← ((A.shift v 0).map_injective (B.shift v 0)).eq_iff,
      Bundle.map_seq _ (B.shift v (-d)), v.map_trans h, Mor.seq_aid,v.map_shift_map]
  constructor
  · intro e
    have s := v.proj_short h B.obj
    exact ⟨_, (aux _).mp (s.exact.lift_seq s.monic _ e)⟩
  · rintro ⟨g,e⟩
    rw [← (aux g).mpr e,Mor.seq_assoc,v.trans_proj,Mor.seq_zero]


private lemma cop {v w : R.Place} (hc : v.Coprime w)
    {f : Mor A.gen B.gen} {D : R.Twist} {a b : ℝ}
    (hv : A.Budget B f (D + v.twist a)) (hw : A.Budget B f (D + w.twist b)) :
    A.Budget B f D := by
  apply Bundle.budget_form_iff.mpr
  have aux (v : R.Place) (a : ℝ) (h : A.Budget B f (D + v.twist a)) :
      ∃ s, (A.form.shift v s).Integral (D.form +ᵥ B.form) f := by
    rw [add_comm,Bundle.budget_form_iff,Twist.form_add,add_vadd] at h
    change A.form.Integral ((D.form +ᵥ B.form).shift v a) f at h
    have t := h.shift v (le_refl (-a))
    exact ⟨-a, by simpa [Form.shift_shift] using t⟩
  exact Form.Integral.of_coprime hc (aux v _ hv) (aux w _ hw)


lemma vanishes_many {ι : Type*} {v : ι → R.Place} {d : ι → ℝ}
    (hc : Pairwise fun i j => (v i).Coprime (v j))
    (f : Mor A.obj B.obj)
    (s : Finset ι) (hd : ∀ i ∈ s, 0 ≤ d i)
    (van : ∀ i ∈ s, ((v i).reduce (-d i) 0).map f = 0) :
    A.Budget B (A.map B f) (-(∑ i ∈ s, (v i).twist (d i))) := by
  classical
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases lt_trichotomy s.card 1 with h|h|h
    · rw [Finset.card_eq_zero.mp (show s.card = 0 by omega),Finset.sum_empty,neg_zero,Bundle.budget_zero]
      exact ⟨_,rfl⟩
    · obtain ⟨i,rfl⟩ := Finset.card_eq_one.mp h
      rw [Finset.sum_singleton,← vanishes _ (hd i (by simp)) f]
      exact van i (by simp)
    · obtain ⟨i,hi,j,hj,ne⟩ := Finset.one_lt_card.mp h
      have sub (i) (hi : i ∈ s) :
          A.Budget B (A.map B f) (-(∑ j ∈ s, (v j).twist (d j)) + (v i).twist (d i)) := by
        rw [← Finset.add_sum_erase _ _ hi,neg_add_rev,neg_add_cancel_right]
        exact ih _ (Finset.erase_ssubset hi) (fun i h => hd i (Finset.mem_of_mem_erase h))
          (fun i h => van i (Finset.mem_of_mem_erase h))
      exact cop (hc ne) (sub i hi) (sub j hj)

/-- Factor on reduction via a wide target. -/
lemma approx_factor {ι : Type*} {A B : ι → R.Bundle} {Z : R.Bundle}
    (u : R.Place) (hd : 0 ≤ d)
    (a : ∀ j i, Mor (A i).obj (B j).obj)
    {H : R.Twist} (h : H.Away u)
    {lo : ∀ i, Mor (A i).gen Z.gen} {hi : ∀ j, Mor Z.gen (B j).gen}
    (low : ∀ i, (A i).Integral Z (lo i))
    (high : ∀ j, Z.Budget (B j) (hi j) H)
    (err : ∀ j i, (A i).Budget (B j) ((A i).map (B j) (a j i) - lo i ≫ₐ hi j)
      (-u.twist d + H)) :
    ∃ l : ∀ i, Mor (u.reduce (-d) 0 (A i).obj) (u.reduce (-d) 0 Z.obj),
    ∃ r : ∀ j, Mor (u.reduce (-d) 0 Z.obj) (u.reduce (-d) 0 (B j).obj),
    ∀ j i, (u.reduce (-d) 0).map (a j i) = l i ≫ₐ r j := by
  choose l e using low
  let F := u.reduce (-d) 0
  let r j := (high j).lift
  let t j := (h.iso (B j) (-d) 0).iso
  refine ⟨fun i => F.map (l i), fun j => F.map (r j) ≫ₐ (t j).inv, fun j i => ?_⟩
  let v := a j i ≫ₐ (B j).grow h.nonneg - l i ≫ₐ r j

  have van : (u.reduce (-d) 0).map v = 0 := by
    apply (vanishes (A := A i) (B := (B j).twist H) _ hd v).mpr
    unfold v r
    rw [Bundle.budget_twist_right, Bundle.map_sub, Bundle.map_seq _ (B j),
      Bundle.map_seq _ Z, e, Bundle.map_grow, Mor.seq_aid,(high j).map_lift]
    exact err j i
  unfold v at van
  rw [AF.map_sub, sub_eq_zero, AF.map_seq, AF.map_seq] at van
  change F.map _ ≫ₐ (t j).hom = _ at van
  change F.map _ = _
  rw [← Mor.seq_assoc,← van]
  simp

private lemma charge (D S : R.Twist) :
    R.unit.Budget (R.unit.twist D) (aid _) (-S) ↔ S ≤ D := by
  rw [Bundle.budget_twist_right,Bundle.budget_form_iff]
  change Form.Integral 0 ((-S+D).form + 0) (aid _) ↔ _
  rw [add_zero,← Form.le_iff]
  change 0 ≤ -S + D ↔ _
  rw [add_comm,← sub_eq_add_neg,sub_nonneg]

lemma sum_le {ι : Type*} {v : ι → R.Place} {d : ι → ℝ}
    (hc : Pairwise fun i j => (v i).Coprime (v j))
    (s : Finset ι) (hd : ∀ i ∈ s, 0 ≤ d i)
    {D : R.Twist} (hD : 0 ≤ D)
    (h : ∀ i ∈ s, (v i).twist (d i) ≤ D) :
    ∑ i ∈ s, (v i).twist (d i) ≤ D := by
  rw [← charge,← R.unit.map_grow hD]
  apply vanishes_many hc _ _ hd
  intro i hi
  rw [vanishes _ (hd i hi) (A := R.unit) (B := R.unit.twist D),Bundle.map_grow,charge]
  exact h i hi

end OAI.NumberTheory.Langlands.BlochKato.TP.Torch.ID
