module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Locality
public import OAI.NumberTheory.Langlands.AbelLength
public import OAI.NumberTheory.Langlands.FullSub.TensorFullSub

/-!
# Local torsion category

`v.Tors : Ac` is the category of local torsion at v, with `v.forget`
the inclusion into the arithmetic category.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place

open scoped Ac

variable {R : Arith} (v : Place R)

/-- Local torsion full subcategory. -/
@[instance_reducible] def torsSub : FullSub R.C where
  mem := v.IsLocal
  zero := v.isLocal_zero
  add := IsLocal.bip

instance : v.torsSub.Stable :=
  v.torsSub.stable_of_chosen
    (fun f hx _ => IsLocal.of_monic hx f.ker.incl_monic)
    (fun f _ hy => IsLocal.of_epic hy f.range.proj_epic)

instance : v.torsSub.MulClosed where
  mul hx _ := IsLocal.tensor_right hx _

/-- Local torsion category. -/
abbrev Tors : Ac := v.torsSub.cat

/-- Forgetful functor from local torsion. -/
abbrev forget : AF v.Tors R.C := v.torsSub.incl

theorem forget_local (X : v.Tors) : v.IsLocal (v.forget X) :=
  v.torsSub.incl_mem X

instance (X : v.Tors) : IsTorsion (v.forget X) :=
  (v.forget_local X).isTorsion

theorem len_isZero {X : R.C} (hx : IsZeroA X) : v.len X = 0 := by
  have ses : ShortExactA (aid X) (aid X) :=
    ⟨(IsoA.refl _).hom_monic,
      fun x => ⟨fun _ => ⟨x, by simp⟩, fun _ => hx.all_eq_zero _⟩,
      (IsoA.refl _).hom_epic⟩
  have h := R.deg_exact ses
  have hz : R.deg X = 0 := add_left_cancel (h.symm.trans (add_zero _).symm)
  rw [len, hz, zero_div]

theorem len_forget_pos (X : v.Tors) (hx : ¬ IsZeroA X) : 0 < v.len (v.forget X) :=
  div_pos (R.deg_pos' _ IsTorsion.zero hx) v.weight_pos

instance : Measured v.Tors where
  len := {
    toFun := fun X => v.len (v.forget X)
    zero := v.len_isZero (IsZeroA.zero _)
    add := fun h => by
      simp only [len]
      rw [R.deg_exact (v.torsSub.incl_exact h), add_div]
    nonneg := fun X => by
      by_cases hx : IsZeroA X
      · exact (v.len_isZero hx).ge
      · exact (v.len_forget_pos X hx).le
  }
  faithful := fun X h => by
    by_contra hx
    exact (v.len_forget_pos X hx).ne' h

theorem len_forget (X : v.Tors) : v.len (v.forget X) = Langlands.len v.Tors X := rfl

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place
