module
import OAI.NumberTheory.BSD.RADCOM.Cat.ImageAdd
import Mathlib.Algebra.Polynomial.Roots
public import OAI.NumberTheory.BSD.RADCOM.Cat.HomExtra
public import OAI.NumberTheory.BSD.RADCOM.Cat.Length.Basic
public import OAI.NumberTheory.BSD.RADCOM.EC.AG.Primitive

/-!
# Actor algebras have free frames

Assume a small commutative ring acts on a finite-rank object and
reflects units; also it contains uncountably many scalars. Then
every primitive polynomial takes a unit value (indeed all but
countably many scalar inputs do).

We argue directly on the kernels of polynomial values. Any
family of commuting operators with all (d+1)-fold kernel meets
trivial has only countably many nontrivial kernels. Indeed kernels
meeting pairwise trivially are independent against the finite join
of others, by commutation and rank; then induct on d.
-/

public section
set_option autoImplicit false
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C11
open Sheet OAI.NumberTheory.HeckeWeil.AR

namespace Kernel

variable {C : Sheet} [C.Length] [C.Ranked] {W : C.Ob} {U : C.Cut}

private theorem surj_iff (f : W.End) (hu : U ≤ W.full) (h : f.arr.map U ≤ U) :
    f.arr.map U = U ↔ U ⊓ f.arr.ker = ⊥ := by
  have r : len (f.arr.map U) = len U - len (U ⊓ f.arr.ker) :=
    Arr.len_map (by simpa using hu)
  constructor
  · intro he
    rw [he] at r
    exact Cut.len_eq_zero.mp (by linarith)
  · intro he
    rw [Cut.len_eq_zero.mpr he, sub_zero] at r
    by_contra g
    exact (Ranked.strict (h.lt_of_ne g)).ne r

variable {I : Type*} (a : I → W.End)

omit [C.Length] [C.Ranked] in
private theorem stable (comm : ∀ i j, Commute (a i) (a j))
    (stable : ∀ i, (a i).arr.map U ≤ U) (i j : I) :
    (a i).arr.map (U ⊓ (a j).arr.ker) ≤ U ⊓ (a j).arr.ker := by
  refine le_inf (((a i).arr.map_mono inf_le_left).trans (stable i)) ?_
  apply (Arr.map_eq_bot_iff _).mp
  · rw [← Arr.map_comp, ← Ob.Hom.arr_mul, (comm j i).eq, Ob.Hom.arr_mul, Arr.map_comp,
      (Arr.map_eq_bot_iff (inf_le_right.trans (a j).arr.ker_le_full)).mpr inf_le_right,
      Arr.map_bot]
  · simpa using (a i).arr.map_le_full (U ⊓ (a j).arr.ker)

private theorem step (V : I → C.Cut) (h : ∀ i, V i ≤ W.full)
    (stable : ∀ i j, (a i).arr.map (V j) ≤ V j)
    (kill : ∀ i, V i ≤ (a i).arr.ker)
    (cnt : ∀ j, {i | V j ⊓ (a i).arr.ker ≠ ⊥}.Countable) :
    {i | V i ≠ ⊥}.Countable := by
  classical
  suffices H : ∀ ε : ℝ, 0 < ε → {i | ε < len (V i)}.Countable by
    refine (Set.countable_iUnion (fun n : ℕ => H (1 / (n+1)) (by positivity))).mono ?_
    intro i hi
    obtain ⟨n,hn⟩ := exists_nat_one_div_lt
      ((Cut.len_nonneg (V i)).lt_of_ne (Ne.symm (mt Cut.len_eq_zero.mp hi)))
    exact Set.mem_iUnion.mpr ⟨n,hn⟩
  intro ε hε
  let s := Set.range (fun F : Finset I => len (F.sup V))
  have hb : BddAbove s := by
    refine ⟨len W.full, ?_⟩
    rintro _ ⟨F,rfl⟩
    exact len_mono (Finset.sup_le fun i _ => h i)
  obtain ⟨_,⟨F,rfl⟩,hF⟩ := exists_lt_of_lt_csSup (Set.range_nonempty _)
    (sub_lt_self (sSup s) hε)
  refine ((F.finite_toSet.countable).biUnion (fun j _ => cnt j)).mono ?_
  intro i (hi : ε < _)
  by_contra ho
  have eq : (a i).arr.map (F.sup V) = F.sup V := by
    rw [Arr.map_finset_sup]
    refine Finset.sup_congr rfl (fun j hj => (surj_iff _ (h j) (stable i j)).mpr ?_)
    by_contra ne
    exact ho (Set.mem_biUnion hj ne)
  have disj : Disjoint (V i) (F.sup V) := by
    rw [disjoint_comm]
    exact (disjoint_iff.mpr ((surj_iff _ (Finset.sup_le fun j _ => h j) eq.le).mp eq)
      ).mono_right (kill i)
  have hk : len ((insert i F).sup V) ≤ sSup s := le_csSup hb ⟨_,rfl⟩
  rw [Finset.sup_insert, Cut.len_sup disj] at hk
  linarith

/-- Bounded kernel overlap implies countable singular locus. -/
theorem countable_nonunits (comm : ∀ i j, Commute (a i) (a j)) (d : ℕ)
    (overlap : ∀ F : Finset I, d < F.card → ∀ U, U ≤ W.full →
      (∀ i ∈ F, U ≤ (a i).arr.ker) → U = ⊥) :
    {i | ¬ IsUnit (a i)}.Countable := by
  classical
  suffices H : ∀ n (F : Finset I), d < F.card + n → ∀ U, U ≤ W.full →
      (∀ i ∈ F, U ≤ (a i).arr.ker) → (∀ i, (a i).arr.map U ≤ U) →
      {i | U ⊓ (a i).arr.ker ≠ ⊥}.Countable by
    refine (H (d+1) ∅ (by simp) W.full le_rfl (by simp)
      (fun i => by simpa using (a i).arr.map_le_full W.full)).mono ?_
    intro i hi
    change ¬ W.full ⊓ _ = _
    rw [inf_eq_right.mpr (show (a i).arr.ker ≤ W.full from by
      simpa using (a i).arr.ker_le_full)]
    intro hh
    exact hi ((a i).isUnit_iff_iso.mpr (Arr.Mono.iso_of_le hh (by simp)))
  intro n
  induction n with
  | zero =>
    intro F h U hu hk _
    simp [overlap F (by omega) U hu hk]
  | succ n ih =>
    intro F h U hu hk hs
    let V := fun i => if i ∈ F then ⊥ else U ⊓ (a i).arr.ker
    have sub (j) : V j ≤ U := by unfold V; split <;> simp
    have kill (j) : V j ≤ (a j).arr.ker := by unfold V; split <;> simp
    have stab (i j) : (a i).arr.map (V j) ≤ V j := by
      unfold V
      split
      · exact ((a i).arr.map_bot).le
      · exact stable a comm hs i j
    have cnt : {i | V i ≠ ⊥}.Countable := by
      refine step a V (fun j => (sub j).trans hu) stab kill ?_
      intro j
      by_cases hj : j ∈ F
      · simp [V,hj]
      refine ih (insert j F) ?_ (V j) ((sub j).trans hu) ?_ (fun i => stab i j)
      · rw [Finset.card_insert_of_notMem hj]; omega
      · intro i hi
        rcases Finset.mem_insert.mp hi with rfl|g
        · exact kill _
        · exact (sub j).trans (hk i g)
    refine (F.finite_toSet.countable.union cnt).mono ?_
    intro i hi
    by_cases hh : i ∈ F
    · exact Or.inl hh
    · exact Or.inr (show V i ≠ ⊥ from by simpa [V,hh])

end Kernel

namespace ActorRing

variable {K A : Type*} [Field K] [CommRing A]
variable {C : Sheet} {W : C.Ob} (f : A →+* W.End) (ι : K →+* A)

private def ann (U : C.Cut) : Ideal A where
  carrier := {x | (f x).arr.map U = ⊥}
  add_mem' := by
    simp only [Set.mem_ofPred_eq]
    intro x y hx hy
    rw [map_add, Ob.Hom.arr_add]
    exact le_bot_iff.mp ((Arr.map_add_le ..).trans (by simp [hx, hy]))
  zero_mem' := by simp
  smul_mem' := by
    simp only [Set.mem_ofPred_eq]
    intro x y hy
    rw [smul_eq_mul, map_mul, Ob.Hom.arr_mul, Arr.map_comp, hy, Arr.map_bot]

variable [C.Length] [C.Ranked]

theorem primitive_countable (reflect : ∀ a, IsUnit (f a) → IsUnit a)
    (p : Polynomial A) (h : Ideal.span (Set.range p.coeff) = ⊤) :
    {t | ¬ IsUnit (p.eval (ι t))}.Countable := by
  refine (Kernel.countable_nonunits (fun t => f (p.eval (ι t)))
    (fun _ _ => (Commute.all _ _).map f) p.natDegree ?_).mono (fun _ ht => mt (reflect _) ht)
  intro F hF U hu kill
  suffices ht : ann f U = ⊤ by
    have e : (f 1).arr.map U = ⊥ := show 1 ∈ ann f U from ht.symm ▸ Submodule.mem_top
    simpa [Ob.map_id, inf_eq_left.mpr hu] using e
  by_contra g
  obtain ⟨M,m,hM⟩ := Ideal.exists_le_maximal _ g
  let q := Ideal.Quotient.mk M
  have hz : p.map q = 0 := by
    refine Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero _
      ((q.comp ι).injective.comp (Subtype.val_injective (p := fun t => t ∈ F))) ?_ ?_
    · intro t
      change (p.map q).eval (q (ι t.val)) = 0
      rw [Polynomial.eval_map_apply]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr
        (hM ((Arr.map_eq_bot_iff (by simpa using hu)).mpr (kill _ t.property)))
    · exact Polynomial.natDegree_map_le.trans_lt (by simpa using hF)
  apply m.ne_top
  rw [eq_top_iff, ← h, Ideal.span_le]
  rintro _ ⟨n,rfl⟩
  exact Ideal.Quotient.eq_zero_iff_mem.mp
    (show q (p.coeff n) = 0 by rw [← Polynomial.coeff_map, hz, Polynomial.coeff_zero])

variable [Uncountable K]
include ι

theorem primitive_nonzero (reflect : ∀ a, IsUnit (f a) → IsUnit a)
    (p : Polynomial A) (h : Ideal.span (Set.range p.coeff) = ⊤) :
    ∃ t, t ≠ 0 ∧ IsUnit (p.eval (ι t)) := by
  by_contra! g
  exact Set.not_countable_univ
    (((primitive_countable f ι reflect p h).insert 0).mono
      (fun t _ => or_iff_not_imp_left.mpr (g t)))

theorem units_sub (reflect : ∀ a, IsUnit (f a) → IsUnit a) (a : A) :
    ∃ u v : Aˣ, a = u - (v : A) := by
  let p := Polynomial.X + Polynomial.C a
  obtain ⟨t,ht,h⟩ := primitive_nonzero f ι reflect p
    ((Ideal.eq_top_iff_one _).mpr (Ideal.subset_span ⟨1, by simp [p]⟩))
  refine ⟨h.unit, ((isUnit_iff_ne_zero.mpr ht).map ι).unit, ?_⟩
  simp [p]

end ActorRing

namespace ActorRing

open AG

theorem ff {C : Sheet} [C.Length] [C.Ranked] {W : C.Ob}
    (k : Type) [Field k] [Infinite k] {A : Type} [CommRing A] [Algebra k A]
    {K : Type*} [Field K] [Uncountable K]
    (f : A →+* W.End) (ι : K →+* A) (reflect : ∀ a, IsUnit (f a) → IsUnit a) :
    (Spec k A).FF := by
  refine Spec.ff_of_primitive k ?_
  intro p h
  obtain ⟨t,-,g⟩ := primitive_nonzero f ι reflect p h
  exact ⟨_,g⟩

end ActorRing
end OAI.NumberTheory.BSD.RADCOM.C11
