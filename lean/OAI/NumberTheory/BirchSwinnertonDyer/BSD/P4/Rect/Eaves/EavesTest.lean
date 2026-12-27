module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Eaves.Eaves
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Primary.FlagFrame

/-!

# Separation by prototype rows

In each grade summand, columns of lower pole weight project to zero.
Test against a flag-adapted dual frame, descending on grade.

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Eaves
open _root_.CategoryTheory CategoryTheory Log Stem

variable {C : Context} {S : Stem C} {P : Pool C} {s : Set ℝ} {p : Nat.Primes} {Y : Primary}
variable {A : Raw (C.R.F p)} {f : A ⟶ (S.prototype P Y).toFinite p}

lemma term (a : S.Alive s) (i : Index Y)
    (ih : ∀ j : Index Y, (i : ℕ) < j → f ≫ (S.bladeF P Y p j).inv = 0) (u)
    (hf : f ≫ S.row P Y p i u = 0) :
    f ≫ (S.bladeF P Y p i).map (Knot.waist _ _) (𝟙 _) ((P.jetD Y p).row u) = 0 := by
  rw [row,listen,Preadditive.comp_sum,Finset.sum_eq_single i,a.down_id (pos i),
    Proj.Hom.toFinite,CategoryTheory.Functor.map_id] at hf
  · exact hf
  · intro j _ n
    rcases lt_or_gt_of_ne (show (j : ℕ) ≠ i from fun e => n (Subtype.ext e)) with l|l
    · rw [down_lt l,Proj.Hom.toFinite,Functor.map_zero,Knot.map_zero₁,Limits.comp_zero]
    · rw [Knot.map, ← Category.assoc,ih j l, Limits.zero_comp]
  · simp

lemma part (z : FreshZone P s) (a : S.Alive s) (i : Index Y)
    (ih : ∀ j : Index Y, (i : ℕ) < j → f ≫ (S.bladeF P Y p j).inv = 0)
    (hf : ∀ u, Y.Silent p ((i : ℕ)-1) u → f ≫ S.row P Y p i u = 0) :
    f ≫ (S.bladeF P Y p i).inv = 0 := by
  have d := blades z a p Y
  suffices h : f ≫ (S.bladeF P Y p i).inv ≫ (S.bladeF P Y p i).hom = 0 by
    rw [← d.inv_absorb, ← d.self, ← Category.assoc (S.bladeF P Y p i).inv,
      ← Category.assoc,h,Limits.zero_comp]
  obtain ⟨ι,hι,b,hb⟩ := Y.flag_basis p
  rw [← d.map_id, ← (P.jetD Y p).total b, Knot.map_sum₂,Preadditive.comp_sum]
  refine Finset.sum_eq_zero (fun j _ => ?_)
  obtain ⟨m,_,mem,silent⟩ := hb j
  rcases lt_or_ge m (i:ℕ) with l|l
  · rw [d.enter _ _ (d.left i).id,Category.assoc,P.chip_col Y l p _ mem,
      Limits.comp_zero,Knot.map_zero₂,Limits.comp_zero]
  have t := (Pool.simple_unit_finite C p).tight ((S.q i).toFinite p)
  rw [show 𝟙 _ = 𝟙 ((S.q i).toFinite p) ≫ 𝟙 _ from (Category.id_comp _).symm,
    ← t.map_comp _ _ d.cross (d.left i) (d.left i).id ((P.jetD_over Y p).col _),
    ← Category.assoc, term a i ih _ (hf _ ((silent (lt_of_lt_of_le (pos i) l)).down
      (Nat.sub_le_sub_right l 1))), Limits.zero_comp]

lemma test (z : FreshZone P s) (a : S.Alive s)
    (hf : ∀ k, 0 < k → k ≤ Y.height → ∀ u, Y.Silent p (k-1) u →
      f ≫ S.row P Y p k u = 0) : f = 0 := by
  have aux (i : Index Y) : f ≫ (S.bladeF P Y p i).inv = 0 := by
    induction i using (measure (fun i : Index Y => Y.height - i)).wf.induction with
    | h i ih =>
      refine part z a i (fun j l => ih j ?_) (hf i (pos i) (high i))
      change Y.height - j < Y.height - i
      have := high j
      omega
  rw [← Category.comp_id f, ← (blades z a p Y).total,Preadditive.comp_sum]
  exact Finset.sum_eq_zero (fun i _ => by rw [← Category.assoc,aux,Limits.zero_comp])

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Eaves
