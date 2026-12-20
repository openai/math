module
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Assembly over finite subsets

Universal property of Finset with disjoint union: a disjointly-graded
commutative monoid accepts an assembly extending prescribed singletons.
Used to construct compatible families of arrows and cuts on Weaves.
-/

open Finset
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.WeaveAux

/-- Multiplication over disjoint unions, in raw style. -/
public structure Assembly (ι α : Type*) [DecidableEq ι] where
  good : Finset ι → α → Prop
  unit : α
  mul : Finset ι → Finset ι → α → α → α
  unit_good : good ∅ unit
  mul_good {s t x y} :
    Disjoint s t → good s x → good t y → good (s ∪ t) (mul s t x y)
  unit_mul {s x} : good s x → mul ∅ s unit x = x
  comm {s t x y} :
    Disjoint s t → good s x → good t y → mul s t x y = mul t s y x
  assoc {s t u x y z} :
    Disjoint s t → Disjoint s u → Disjoint t u →
    good s x → good t y → good u z →
    mul (s ∪ t) u (mul s t x y) z = mul s (t ∪ u) x (mul t u y z)

namespace Assembly
variable {ι α : Type*} [DecidableEq ι] (A : Assembly ι α)

/-- bad for overlapping grade. -/
inductive Packed (A : Assembly ι α)
| bad
| pack (s : Finset ι) (x : α) (h : A.good s x)

open Packed
open scoped Classical

instance : One A.Packed := ⟨pack _ _ A.unit_good⟩

instance : Mul A.Packed where
  mul
    | pack s _ hs, pack t _ ht =>
      if h : Disjoint s t then pack _ _ (A.mul_good h hs ht) else bad
    | _, _ => bad

lemma pack_mul_pack {s t x y} (hs : A.good s x) (ht : A.good t y) :
    pack _ _ hs * pack _ _ ht =
      if h : Disjoint s t then pack _ _ (A.mul_good h hs ht) else bad := rfl

lemma mul_bad (x : A.Packed) : x * bad = bad := by cases x <;> rfl
lemma bad_mul (x : A.Packed) : bad * x = bad := by cases x <;> rfl

lemma total_comm (x y : A.Packed) : x * y = y * x := by
  cases x <;> cases y <;> try rfl
  rename_i s x hx t y hy
  by_cases h : Disjoint s t
  · simp only [pack_mul_pack, dite_eq_left h, dite_eq_left h.symm, Packed.pack.injEq]
    exact ⟨union_comm _ _, A.comm h hx hy⟩
  · rw [pack_mul_pack, dite_eq_right h, pack_mul_pack, dite_eq_right (disjoint_comm.not.mp h)]

lemma total_unit_mul (x : A.Packed) : 1 * x = x := by
  cases x
  · rfl
  case pack s x hx =>
    change pack _ _ A.unit_good * _ = _
    simp only [pack_mul_pack, disjoint_empty_left, ↓reduceDIte, Packed.pack.injEq]
    exact ⟨empty_union _, A.unit_mul hx⟩

instance : CommMonoid A.Packed where
  mul_comm := A.total_comm
  one_mul := A.total_unit_mul
  mul_one x := (A.total_comm x 1).trans (A.total_unit_mul x)
  mul_assoc x y z := by
    cases x <;> try simp only [bad_mul]
    cases y <;> try simp only [mul_bad,bad_mul]
    cases z <;> try simp only [mul_bad]
    rename_i s x hx t y hy u z hz
    by_cases h : Disjoint s t <;> by_cases k : Disjoint t u
    · by_cases l : Disjoint s u
      · rw [pack_mul_pack, dite_eq_left h,
            pack_mul_pack, dite_eq_left (disjoint_union_left.mpr ⟨l,k⟩),
            pack_mul_pack, dite_eq_left k,
            pack_mul_pack, dite_eq_left (disjoint_union_right.mpr ⟨h,l⟩), Packed.pack.injEq]
        exact ⟨union_assoc .., A.assoc h l k hx hy hz⟩
      · simp [pack_mul_pack,h,k,l]
    · simp [pack_mul_pack,h,k,mul_bad]
    · simp [pack_mul_pack,h,k,bad_mul]
    · simp [pack_mul_pack,h,k,mul_bad,bad_mul]

/-- Assemble a compatible family extending singleton values. -/
public theorem assemble (f : ι → α) (hf : ∀ i, A.good {i} (f i)) :
    ∃ F : Finset ι → α, (∀ s, A.good s (F s)) ∧
      F ∅ = A.unit ∧
      (∀ i, F {i} = f i) ∧
      (∀ {s t}, Disjoint s t → F (s ∪ t) = A.mul s t (F s) (F t)) := by
  have ex (s : Finset ι) :
      ∃ x, ∃ h : A.good s x, ∏ i ∈ s, pack _ _ (hf i) = pack s x h := by
    induction s using Finset.induction_on with
    | empty => exact ⟨_, A.unit_good, prod_empty⟩
    | @insert i s hi ih =>
      obtain ⟨x,h,e⟩ := ih
      let d := disjoint_singleton_left.mpr hi
      rw [prod_insert hi, e, pack_mul_pack, dite_eq_left d, ← singleton_union]
      exact ⟨_, A.mul_good d (hf i) h, rfl⟩
  choose F h p using ex
  refine ⟨F, h, ?_, ?_, ?_⟩
  · have e := (p ∅).symm.trans prod_empty
    exact (Packed.pack.inj e).2
  · intro i
    exact (Packed.pack.inj ((p {i}).symm.trans (prod_singleton _ _))).2
  · intro s t d
    have e := p (s ∪ t)
    rw [prod_union d, p s, p t, pack_mul_pack, dite_eq_left d] at e
    exact (Packed.pack.inj e.symm).2

end Assembly
end OAI.NumberTheory.BSD.RADCOM.WeaveAux
