module

public import OAI.NumberTheory.Langlands.ArrowSys.ArrowBasic
public import OAI.NumberTheory.Langlands.ArrowSys.Grading

/-!
# Length gradings

An additive grading transfers by translation under isomorphisms.
If strictly increasing it implies Beck interchange. This is useful
to verify hypotheses of predicate representation from an entropy
geometry or from a local metric system.
-/

@[expose] public section
namespace OAI.NumberTheory.Langlands.ArrowSys

open scoped Ac

variable {C : Ac} {P : C → Type _} [∀ X, PartialOrder (P X)]
variable (A : ArrowSys P) {X Y Z : C}

/-! ### The two ways of grading on a triple -/

theorem fst_fst (p : P (bip (bip X Y) Z)) :
    A.fst (A.fst p) = A.fst (A.tr (bip.assoc X Y Z) p) := by
  refine eq_of_forall_ge_iff fun x => ?_
  rw [fst_le, fst_le, A.arr_fst, tr_arr]
  simp [bip.assoc]

theorem ker_ker (p : P (bip (bip X Y) Z)) :
    A.ker p = A.ker (A.ker (A.tr (bip.assoc X Y Z) p)) := by
  refine eq_of_forall_le_iff fun z => ?_
  rw [le_ker, le_ker, A.arr_ker, arr_tr]
  have e : (bip.inr ≫ₐ bip.inr) ≫ₐ (bip.assoc X Y Z).inv = bip.inr := by
    apply bip.ext_in
    · apply bip.ext_in <;> simp [bip.assoc]
    · simp [bip.assoc]
  rw [e]

theorem fst_ker_le (p : P (bip (bip X Y) Z)) :
    A.fst (A.ker (A.tr (bip.assoc X Y Z) p)) ≤ A.ker (A.fst p) := by
  rw [fst_le, A.arr_ker]
  have h := A.arr_fiber (A.tr (bip.assoc X Y Z) p)
  rw [arr_tr] at h
  have e : (bip.inr ≫ₐ (bip.assoc X Y Z).inv) ≫ₐ bip.fst = bip.fst ≫ₐ bip.inr := by
    apply bip.ext_in <;> simp [bip.assoc]
  simpa only [e] using A.arr_seq h (A.arr_proj p)

namespace Grading
variable {A} {R : Type*} [AddCommGroup R] {d : ∀ X, P X → R}
variable (g : A.Grading d)
include g

theorem pair (x : P X) (y : P Y) :
    d _ (A.pair x y) = d X x + d Y y := by
  rw [g.split, fst_pair, ker_pair]

theorem shear (p : P (bip X Y)) (f : Mor X Y) :
    d _ (A.tr (bip.shear f) p) = d _ p := by
  rw [g.split, fst_tr_shear, ker_tr_shear, ← g.split]

theorem addImage_restrict (x : P X) (f : Mor X Y) (y : P Y) :
    d Y (A.addImage x f y) + d X (A.restrict x f y) = d X x + d Y y := by
  rw [addImage, restrict, ← g.split, tr_trans, g.swap, g.shear, g.pair]

theorem tr_offset (e : IsoA X Y) (x x' : P X) :
    d Y (A.tr e x) - d X x = d Y (A.tr e x') - d X x' := by
  have key (x y : P X) (h : y ≤ x) :
      d Y (A.tr e x) - d X x = d Y (A.tr e y) - d X y := by
    have h₁ : A.addImage x e.hom (A.tr e y) = A.tr e x := by
      refine eq_of_forall_ge_iff fun z => ?_
      rw [addImage_le, ← tr_le]
      exact and_iff_left_of_imp (le_trans ((A.tr_le_tr ..).mpr h))
    have h₂ : A.restrict x e.hom (A.tr e y) = y := by
      refine eq_of_forall_le_iff fun z => ?_
      rw [le_restrict, ← tr_le, tr_le_tr]
      exact and_iff_right_of_imp (fun k => k.trans h)
    have k := g.addImage_restrict x e.hom (A.tr e y)
    rw [h₁, h₂, add_comm (d X x)] at k
    exact sub_eq_sub_iff_add_eq_add.mpr k
  obtain ⟨h, k⟩ := (A.addImage_id_le x x' _).mp le_rfl
  exact (key _ _ h).symm.trans (key _ _ k)

theorem beck_of_separates (sep : ∀ X, ∀ x y : P X, x ≤ y → d X x = d X y → x = y) :
    A.Beck := by
  intro X Y Z p
  symm
  apply sep _ _ _ (A.fst_ker_le p)
  have e := g.assoc p
  rw [g.split p, g.split (A.fst p), A.fst_fst p, A.ker_ker p,
    add_assoc, g.split, add_right_inj, g.split, add_left_inj] at e
  exact e

theorem beck [Preorder R] (strict : ∀ X, StrictMono (d X)) :
    A.Beck :=
  g.beck_of_separates fun X _ _ h e => h.eq_or_lt.resolve_right (fun k => (strict X k).ne e)

end Grading
end OAI.NumberTheory.Langlands.ArrowSys
