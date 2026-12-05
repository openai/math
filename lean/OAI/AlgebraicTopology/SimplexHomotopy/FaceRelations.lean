module

public import Mathlib.GroupTheory.GroupAction.Defs
public import Mathlib.Analysis.Convex.StdSimplex
public import Mathlib.GroupTheory.FreeGroup.Basic

/-! A face relation with unique horn fillers gives compatible relations on a simplex boundary. -/

namespace OAI

@[expose] public section
/-!
# Alternating-sum shell law

For the topological application (HE of simply connected closed smooth homology sphere), we need a
small part of Hurewicz argument. Develop a purely algebraic way of obtaining the boundary law
on the first not-yet-known-to-vanish sphere-map classes, then show it in genuine singular chain
geometries in another file. Following thoughts of Kan horn proof but using `Face` classes with
honest relative topological homotopy.

`ShellRelation Y k` for a *fixed k*, entries at `0,1,..,k-1`. The assumptions on the filling relation
must be proved (not typeclass inference). Missing one index can be filled uniquely. A complete
graph on k+1 vertices with a label in Y at each edge and each vertex relation reads all other
vertices in natural order skipping self (so exactly the simplicial high horn). Axiom-like
requirement: any such graph with all rows except one filling, that last row automatically fills. No
$k$ assumed yet. Also filling for degenerate prescriptions, which have 2 adjacent common values
and all others zero.

Derive operation at **every** block of 3 consecutive entries, gives group law. For k≥4 the group
law is commutative, and filling $\implies$ alternating sum equals zero in that group. We use this
to make deduction about existence of rel-bd nullhomotopy from homological equality in later files
(not general statement relating to Mathlib's cube homotopy groups).
-/
namespace AlgebraicTopology.SimplexHomotopy
open Function Set
noncomputable section
variable {Y : Type}

def deleteDiagonal (F : ℕ → ℕ → Y) (i : ℕ) := fun j : ℕ => if j < i then F i j else F i (j+1)
-- fill blocks using slot range
abbrev InBlock (o m i : ℕ) := o ≤ i ∧ i<o+m
def insertBlock (v : ℕ → Y) (o m : ℕ) (r : ℕ → Y) (i : ℕ) : Y :=
    if InBlock o m i then r (i-o) else v i
lemma into_d (v : ℕ → Y) {o m : ℕ} (x : ℕ → Y) {i : ℕ} (h : i<m) : insertBlock v o m x
    (o+i) = x i := by have k : InBlock o m (o+i) := ⟨by omega, by omega⟩; simp [insertBlock, k]
lemma insertBlock_of_notMem {v : ℕ → Y} {o m : ℕ} {x : ℕ → Y} {i} (w : ¬ InBlock o m i) :
    insertBlock v o m x i = v i := by rw [insertBlock, ite_eq_right w]
lemma into_e {v : ℕ → Y} {o m : ℕ} {x : ℕ → Y} {i} (w : InBlock o m i) :
    insertBlock v o m x i = x (i-o) := ite_eq_left w
structure ShellRelation (Y : Type) (k : ℕ) where
 z : Y
 R : (ℕ → Y) → Prop
 congr {x y} (r : ∀ i<k, x i = y i) : R x ↔ R y
 fill (x) (v : ℕ) (h : v<k) : ∃! y : Y, R (Function.update x v y)
 zero_relation : R (fun _ => z)
 adjacent_equal (i : ℕ) (k : i+2 ≤ k) (f : Y) : R (insertBlock (fun _ => z) i 2 (fun _ => f))
 shell_condition (f : ℕ → ℕ → Y) (u : ∀ i,∀ j, i ≤ k → j ≤ k → f i j = f j i) (i : ℕ) (b : i ≤ k) (h : ∀ j ≤ k, i ≠ j → R (deleteDiagonal f j)) : R (deleteDiagonal f i)
namespace ShellRelation
variable {k : ℕ} (p : ShellRelation Y k)
def zero (_ : ℕ) := p.z
-- useful block with only two adjacent rows having common context
section Block
variable (b : ℕ → ℕ → Y) (v : ℕ → Y) (m h o : ℕ)
-- m+1 rows; h,h+1 to be large rows. `part` puts whole offset matrix in, Outside are all
-- connected only to h,h+1 and both entries same context. Need neighbor receding.
def partialArray (i j : ℕ) : Y := if InBlock o (m+1) i then
    if InBlock o (m+1) j then b (i-o) (j-o) else if InBlock (o+h) 2 i then v (if j< i then j else j-1) else p.z
    else if InBlock o (m+1) j then if InBlock (o+h) 2 j then v (if i< j then i else i-1) else p.z else p.z
local notation "Y₀" => partialArray p b v m h o
lemma symmetric_partialArray (u : ∀ i ≤ m, ∀ j ≤ m, b i j = b j i) i j : Y₀ i j = Y₀ j i := by
 unfold partialArray; split_ifs <;> (try rfl); apply u <;> unfold InBlock at * <;> omega
-- inside rows reading equals stuffing whole
def insertedRow (i : ℕ) := insertBlock (if InBlock h 2 i then v else p.zero) o m (deleteDiagonal b i)
lemma into_b (i j : ℕ) (t : i ≤ m) : deleteDiagonal Y₀ (o+i) j = insertedRow p b v m h o i j := by
 let l := partialArray p b v m h o; have k : InBlock o (m+1) (o+i) := ⟨by omega, by omega⟩; have K : InBlock (o+h) 2 (o+i) ↔ InBlock h 2 i := by unfold InBlock; omega
 by_cases w : InBlock o m j
 · unfold insertedRow; rw [into_e w]; unfold deleteDiagonal partialArray; obtain ⟨w, z⟩ := w; split_ifs <;> (unfold InBlock at *; try omega) <;> congr 1 <;> omega
 by_cases t : j<o+i <;> unfold deleteDiagonal insertedRow <;> rw [insertBlock_of_notMem w];
 · rw [ite_eq_left t, partialArray, ite_eq_left k, ite_eq_right (by unfold InBlock at *; omega)]; split_ifs <;> (try rfl) <;> tauto
 rw [ite_eq_right t, partialArray, ite_eq_left k, ite_eq_right (by unfold InBlock at *; omega)]; split_ifs <;> (try rfl) <;> (unfold InBlock at *; omega)
def updatedIndex (i : ℕ) := if i<o then o+h-1 else o+h
def adjacentRow (i : ℕ) := insertBlock p.zero (updatedIndex h o i) 2 (fun _=>v (if i<o then i else i-1))
lemma off_b (i j : ℕ) (w : h<m) (t : ¬ InBlock o (m+1) i) :
    deleteDiagonal Y₀ i j = adjacentRow p v h o i j := by
 unfold deleteDiagonal partialArray adjacentRow updatedIndex insertBlock; split_ifs <;> (try rfl) <;> unfold InBlock at * <;> omega

lemma relation_insert_adjacent (u : ∀ i ≤ m,∀ j ≤ m, b i j = b j i) (q : o+m ≤ k) (w : h<m) (i)
    (t : i ≤ m) (D : ∀ j ≤ m, i ≠ j → p.R (insertedRow p b v m h o j)) : p.R
    (insertedRow p b v m h o i) := by
 apply (p.congr (fun j _ => into_b p b v m h o i j t)).1; apply p.shell_condition Y₀ (fun i j _ _ => symmetric_partialArray p b v m h o u i j) _ (by omega); intro x k e; by_cases r : InBlock o (m+1) x
 · obtain ⟨s, t⟩ := r; have a : x-o ≤ m := by omega
   have l := D (x-o) a (by omega); apply p.congr (x := deleteDiagonal Y₀ x) _ |>.2 l; intro j k; convert into_b p b v m h o (x-o) j a using 2; omega
 apply (p.congr (fun j _ => off_b p b v m h o x j w r)).2; apply p.adjacent_equal; unfold updatedIndex InBlock at *; split_ifs <;> omega
-- abbreviated when all outside block zero
lemma relation_zeroBlock (u : ∀ i ≤ m,∀ j ≤ m, b i j = b j i) (q : o+m ≤ k) (w : 0<m) (i)
    (t : i ≤ m) (h : ∀ j ≤ m, i ≠ j → p.R (insertBlock p.zero o m (deleteDiagonal b j))) : p.R
    (insertBlock p.zero o m (deleteDiagonal b i)) := by
 have F (j) : insertedRow p b p.zero m 0 o j = insertBlock p.zero o m (deleteDiagonal b j) := by simp only [insertedRow, ite_self]
 apply (p.congr (fun q t => congrFun (F i) q)).1; exact relation_insert_adjacent p b p.zero m 0 o u q w i t (fun j t k => F j ▸ h j t k)
end Block
end ShellRelation
end
end AlgebraicTopology.SimplexHomotopy

end

end OAI
