module

public import OAI.AlgebraicTopology.SimplexHomotopy.FaceRelations
public import Mathlib.Tactic.IntervalCases

namespace OAI

@[expose] public section
/-!
The simplex boundary relation defines a group operation using three consecutive faces.
Compatibility on four faces gives associativity.
-/
namespace AlgebraicTopology.SimplexHomotopy
open Function Set
noncomputable section
variable {Y : Type} {k : ℕ}

namespace ShellRelation
variable (p : ShellRelation Y k)
lemma missing_unique {f g} {i} (l : i<k) (e : p.R f) (u : p.R g)
    (b : ∀ j<k, i ≠ j → f j = g j) : f i = g i := by
 have w := p.fill f i l; apply w.unique; rw [Function.update_eq_self]; exact e; apply (p.congr _).1 u; intro j t; by_cases v : i = j; subst j; simp; rw [Function.update_of_ne (Ne.symm v)]; exact (b j t v).symm
lemma insertBlock_congr (x y : ℕ → Y) {o n} (f g : ℕ → Y)
    (F : ∀ i<k,¬ InBlock o n i → x i = y i) (G : ∀ i<n, f i = g i) : p.R (insertBlock x o n f) ↔ p.R
    (insertBlock y o n g) := p.congr (fun i t => by by_cases l : InBlock o n i; rw [into_e l, into_e l, G (i-o) (by obtain ⟨i, j⟩ := l; omega)]; rw [insertBlock_of_notMem l, insertBlock_of_notMem l, F i t l])
lemma into_o {o m} (v f g : ℕ → Y) (l : ∀ i<m, f i = g i) : p.R (insertBlock v o m f) ↔ p.R
    (insertBlock v o m g) := insertBlock_congr p v v f g (fun _ _ _ => rfl) l
-- three-block operation at every legal offset. no assumption other beyond k.
variable (o : ℕ) (h : o+3 ≤ k)
def tripleValues (x y z : Y) (i : ℕ) : Y := if i = 0 then x else if i = 1 then y else z
lemma trio_pick (x y z : Y) (v : ℕ → Y) : insertBlock v o 3
    (tripleValues x y z) o = x ∧ insertBlock v o 3 (tripleValues x y z)
    (o+1) = y ∧ insertBlock v o 3 (tripleValues x y z) (o+2) = z := by
 refine ⟨into_d v _ (o:=o) (i:=0) (by decide),?_,?_⟩ <;> erw [into_d] <;> (first | rfl | decide) -- type equality rfl issue
abbrev tripleBlock (x y z : Y) := insertBlock p.zero o 3 (tripleValues x y z)
def TripleRelation (x y z) := p.R (p.tripleBlock o x y z)
-- rewrite
lemma update_middle {x y z : Y} (y' : Y) : Function.update (p.tripleBlock o x y z)
    (o+1) y'= p.tripleBlock o x y' z := by
 funext i; by_cases w : i = o+1; subst i; rw [Function.update_self]; exact (trio_pick o x y' z p.zero).2.1.symm; by_cases f : InBlock o 3 i; swap; simp only [tripleBlock, Function.update_of_ne w, insertBlock_of_notMem f]; rw [Function.update_of_ne w]; obtain ⟨k, l⟩ := f; have u : i = o ∨ i = o+2 := by omega
 rcases u with t|t; subst i; exact (trio_pick o x y z p.zero).1.trans (trio_pick o x y' z p.zero).1.symm; subst i; exact (trio_pick o x y z p.zero).2.2.trans (trio_pick o x y' z p.zero).2.2.symm
lemma update_first {x y z : Y} (x' : Y) : Function.update
    (p.tripleBlock o x y z) o x'= p.tripleBlock o x' y z := by
 funext i; by_cases w : i = o; subst i; rw [Function.update_self]; exact (trio_pick o x' y z p.zero).1.symm; rw [Function.update_of_ne w]; by_cases t : InBlock o 3 i; swap; simp only [tripleBlock, insertBlock_of_notMem t]; obtain ⟨a, b⟩ := t; have h : i = o+1 ∨ i = o+2 := by omega
 rcases h with z'|z'; subst i; exact (trio_pick o x y z p.zero).2.1.trans (trio_pick o x' y z p.zero).2.1.symm; subst i; exact (trio_pick o x y z p.zero).2.2.trans (trio_pick o x' y z p.zero).2.2.symm
include h
lemma exists_unique_middle (x z : Y) : ∃! y, TripleRelation p o x y z := by
 have l:= p.fill (p.tripleBlock o x p.z z) (o+1) (by omega); simpa only [update_middle p o,TripleRelation] using l -- binder inside ExistsUnique, simp

def sum (x z : Y) : Y := (exists_unique_middle p o h x z).exists.choose
lemma sum_s (x z : Y) : TripleRelation p o x (p.sum o h x z) z :=
    (exists_unique_middle p o h x z).exists.choose_spec
lemma triple_iff_sum_eq (x y z : Y) : TripleRelation p o x y z ↔ sum p o h x z = y :=
    ⟨fun l => (exists_unique_middle p o h x z).unique (sum_s ..) l, fun t => t ▸ sum_s ..⟩
lemma neg_exists (x : Y) : ∃ y, sum p o h y x = p.z := by
 obtain ⟨y, l⟩ := (p.fill (p.tripleBlock o p.z p.z x) o (by omega)).exists; rw [update_first p o] at l; exact ⟨y, (triple_iff_sum_eq p o h _ _ _).1 l⟩
lemma u_left (x : Y) : sum p o h p.z x = x := by
 apply (triple_iff_sum_eq p o h p.z x x).mp; apply (p.congr _).1 (p.adjacent_equal (o+1) (by omega) x); intro i t; unfold tripleBlock insertBlock tripleValues zero; split_ifs <;> (try rfl) <;> unfold InBlock at * <;> omega
lemma u_right (x : Y) : sum p o h x p.z = x := by
 apply (triple_iff_sum_eq p o h x x p.z).1; apply (p.congr _).1 (p.adjacent_equal o (by omega) x); intro i t; unfold tripleBlock insertBlock tripleValues zero; split_ifs <;> (try rfl) <;> unfold InBlock at * <;> omega
section
-- square of 4 vertices. χ chooses consecutive two with same context on edges to outside; others stand alone. any missing one follows.
def fourFaceArray (a b c d e f : Y) : ℕ → ℕ → Y
| 0, 1|1, 0 => a
| 0, 2|2, 0 => b
| 0, 3|3, 0 => c
| 1, 2|2, 1 => d
| 1, 3|3, 1 => e
| 2, 3|3, 2 => f
| _, _ => p.z
-- encode four readings in one!
def FourFaceRelation (v : ℕ → Y) (q : ℕ) (a b c d e f : Y) (j : ℕ) : Prop :=
    p.R (insertBlock (if InBlock q 2 j then v else p.zero) o 3 (if j = 0 then tripleValues a b c else if j = 1 then tripleValues a d e else if j = 2 then tripleValues b d f else tripleValues c e f))
lemma fourFace_missing (v : ℕ → Y) (q : ℕ) (t : q<3) (a b c d e f : Y) (i) (l : i ≤ 3)
    (w : ∀ j ≤ 3, i ≠ j → FourFaceRelation p o v q a b c d e f j) :
    FourFaceRelation p o v q a b c d e f i := by
 let b' := fourFaceArray p a b c d e f; have sym' {i j} (p : i ≤ 3) (q : j ≤ 3) : b' i j = b' j i := by interval_cases i <;> interval_cases j <;> rfl
 have eqv (i) (t : i≤3): p.R (insertedRow p b' v 3 q o i)↔ FourFaceRelation p o v q a b c d e f i:= p.into_o _ _ _ (fun j h=> by interval_cases i <;> interval_cases j <;> rfl -- rfl
 )
 exact (eqv i l).1 (p.relation_insert_adjacent b' v 3 q o (fun i a j b => sym' a b) h t i l (fun j t k => (eqv j t).2 (w j t k)))
lemma sum_assoc (x y z : Y) : p.sum o h (p.sum o h x y) z = p.sum o h x (p.sum o h y z) := by
 let v := p.sum o h y z; let u := p.sum o h x y; let g := p.sum o h u z; have Q : FourFaceRelation p o p.zero 0 x u y g v z 1 := by
   apply fourFace_missing p o h p.zero 0 (by decide) _ _ _ _ _ _ 1 (by decide); intro j t p'; interval_cases j <;> (try contradiction); exact sum_s p o h x y; exact sum_s p o h u z; exact sum_s p o h y z
 exact ((triple_iff_sum_eq p o h x g v).1 Q).symm
end

abbrev addGroup : AddGroup Y where
 zero := p.z
 add := p.sum o h
 zero_add := p.u_left o h
 add_zero := p.u_right o h
 add_assoc := sum_assoc p o h
 neg y := (neg_exists p o h y).choose
 neg_add_cancel y := (neg_exists p o h y).choose_spec
 nsmul := @nsmulRec Y ⟨p.z⟩ ⟨p.sum o h⟩
 zsmul := @zsmulRec Y ⟨p.z⟩ ⟨p.sum o h⟩ ⟨fun y => (p.neg_exists o h y).choose⟩ (@nsmulRec Y ⟨p.z⟩ ⟨p.sum o h⟩)
end ShellRelation
end
end AlgebraicTopology.SimplexHomotopy

end

end OAI
