module

public import OAI.NumberTheory.BSD.C04.Stab.MeetGap
import OAI.NumberTheory.BSD.C04.Stab.Choose
import OAI.NumberTheory.BSD.C04.Face.Singleton

/-!
# Wall intersection

Two distinct walls: image of the first pulls back by the second. Indeed
on one column this is ray exactness. For independent columns we cut by
the first and use monicity of the second on that desk.

Passing to products uses `range_sum_of_pairwise`, also useful on desks.
-/

public section

open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.ShaFiniteness.Stage OAI.NumberTheory.ShaFiniteness.Stage.Obj

namespace OAI.NumberTheory.BSD

open scoped GOp

namespace WallAct

variable {ι R I : Type*} [AddCommGroup I] {C : Stage} {X : I → C.Obj}

section

variable [AddCommMonoid R] [Preorder R] [IsOrderedAddMonoid R]
    {w : WallPos ι R →+ I} (D : WallAct w X)

/-- Pairwise exact pullback of images makes the product image the meet. -/
theorem range_sum_of_pairwise {J : Type*} (s : Finset J) (p : J → WallPos ι R)
    (h : (s : Set J).Pairwise fun a b =>
      ∀ ⦃i j⦄, i + w (p a) = j →
        ((D (p a)).run i j).comap ((D (p b)).range j) = (D (p b)).range i) (j) :
    (D (∑ a ∈ s, p a)).range j = s.inf fun a => (D (p a)).range j := by
  classical
  induction s using Finset.induction_on generalizing j with
  | empty =>
    rw [Finset.sum_empty, D.zero, Finset.inf_empty]
    exact GOp.epi_iff.mp GOp.iso_one.2 j
  | @insert a s ha ih =>
    let i := j - w (p a)
    have e : i + (D (p a)).deg = j := by rw [D.deg]; exact sub_add_cancel ..
    have pull : ((D (p a)).run i j).comap (s.inf fun b => (D (p b)).range j) =
        s.inf fun b => (D (p b)).range i := by
      refine eq_of_forall_le_iff fun U => ?_
      rw [← Hom.gc, Finset.le_inf_iff, Finset.le_inf_iff]
      refine forall_congr' fun b => forall_congr' fun hb => ?_
      rw [Hom.gc, h (Finset.mem_insert_self ..) (Finset.mem_insert_of_mem hb)
        (fun e => ha (e ▸ hb)) (sub_add_cancel ..)]
    rw [Finset.sum_insert ha, Finset.inf_insert, D.add, GOp.mul_eq_comp,
      GOp.range_comp _ _ e, ih (h.mono (Finset.subset_insert ..)) i,
      ← pull, Hom.map_comap, ← GOp.range_eq _ e]

end

variable [AddCommGroup R] [LinearOrder R] [IsOrderedAddMonoid R]
    {w : WallPos ι R →+ I} (D : WallAct w X)

private theorem single_coeff_le (p : WallPos ι R) (a) :
    WallPos.single a (WallPos.coeff a p) ≤ p := by
  classical
  intro b
  rw [WallPos.single_val, Finsupp.single_apply]
  split
  · subst b; exact le_rfl
  · exact p.prop b

theorem range_sup_of_pullback
    (anti : ∀ j, Antitone (fun p => (D p).range j))
    (h : ∀ ⦃a b⦄, a ≠ b → ∀ s t ⦃i j⦄, i + (D.single a s).deg = j →
      ((D.single a s).run i j).comap ((D.single b t).range j) = (D.single b t).range i)
    (p q : WallPos ι R) (j) :
    (D (p ⊔ q)).range j = (D p).range j ⊓ (D q).range j := by
  refine le_antisymm (le_inf (anti j le_sup_left) (anti j le_sup_right)) ?_
  rw [← WallPos.sum_single (p ⊔ q), D.range_sum_of_pairwise]
  · refine Finset.le_inf fun a _ => ?_
    rcases le_total (q.val a) (p.val a) with he|he
    · rw [show WallPos.coeff a (p ⊔ q) = WallPos.coeff a p from Subtype.ext (sup_eq_left.mpr he)]
      exact inf_le_left.trans (anti j (single_coeff_le p a))
    · rw [show WallPos.coeff a (p ⊔ q) = WallPos.coeff a q from Subtype.ext (sup_eq_right.mpr he)]
      exact inf_le_right.trans (anti j (single_coeff_le q a))
  · intro a _ b _ hn i j e
    exact h hn _ _ (by rwa [deg_single])

end WallAct

theorem WallSys.comap_single {ι R : Type} [Finite ι] [Field R] [LinearOrder R]
    [StarRing R] [TrivialStar R] [StarOrderedRing R] [Algebra R ℝ]
    {C : Stage} [C.Strict] {c : ℝ} (W : WallSys ι R C c)
    {a b : Wall ι} (hne : a ≠ b) (s t) {A B} (e : A + (W.D.single a s).deg = B) :
    ((W.D.single a s).run A B).comap ((W.D.single b t).range B) =
      (W.D.single b t).range A := by
  by_cases h : a.col.Parallel b.col
  · exact (W.lex ⟨h,hne⟩ s t).comap_range e
  rcases t.prop.eq_or_lt with ht|ht
  · rw [show t = 0 from Subtype.ext ht.symm, WallAct.single_zero,
      GOp.epi_iff.mp GOp.iso_one.2 B, GOp.epi_iff.mp GOp.iso_one.2 A, Hom.comap_top]
  let E := W.stab ((⊥ : Face ι R).add b t.val)
  rw [← E.ker_enter_single ht, ← E.ker_enter_single ht]
  rw [WallAct.deg_single] at e
  exact E.comap_ker_enter _ (E.mono_single ((Face.free_bot_add b ht a).mpr h) s) e

theorem wallMeetFill : WallMeetGap where
  meet W p q A :=
    W.D.range_sup_of_pullback W.D.range_antitone (fun _ _ h s t _ _ e => W.comap_single h s t e) p q A

end OAI.NumberTheory.BSD
