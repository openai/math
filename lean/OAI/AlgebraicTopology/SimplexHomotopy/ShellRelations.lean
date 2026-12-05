module

public import OAI.AlgebraicTopology.SimplexHomotopy.Classes

namespace OAI

@[expose] public section
/-!
In degrees at least two, based homotopy classes of simplices form an abelian group. The
classes of the faces of a filling have alternating sum zero.
-/
namespace AlgebraicTopology.SimplexHomotopy.BasedSimplex
open Function Set Filter Topology TopologicalSpace SingularChains SingularChains.Chains Faces
open scoped unitInterval
noncomputable section
variable {X : Type} [TopologicalSpace X] {x : X} (n : ℕ)
local notation "Y" => HomotopyClass x n
local notation "W" => Fin (n+2)
local notation "K" => Fin (n+3)
namespace Block
variable {n}
lemma compatible_faces (f : ℕ → ℕ → Y) (i : K) (j : W) : deleteDiagonal f i.val j.val = f i.val
    (i.succAbove j).val := by
 cases lt_or_ge j.val i.val with
 | inl h => rw [deleteDiagonal, ite_eq_left h, Fin.succAbove_of_castSucc_lt _ _ h]; rfl
 | inr h => rw [deleteDiagonal, ite_eq_right h.not_gt, Fin.succAbove_of_le_castSucc _ _ h]; rfl
lemma lower_common_index (F : K → K → BasedSimplex x n) (i j : W) (h : i ≤ j ) : F i.castSucc
    (i.castSucc.succAbove j) = F i.castSucc j.succ := by rw [Fin.succAbove_of_le_castSucc _ _ h]
lemma upper_common_index (F : K → K → BasedSimplex x n) (i j : W) (h : i ≤ j ) : F j.succ
    (j.succ.succAbove i) = F j.succ i.castSucc := by rw [Fin.succAbove_of_castSucc_lt _ _ (Fin.castSucc_lt_succ_iff.mpr h)]
-- finish missing edge slot of missing row: for given i,j, $j' = i.succAbove j` has $σ_j'` known, extract correct facet via commutation. Need formulas for i order vs j. Express with castSucc.Any.
lemma missing_face_extends (f : K → K → BasedSimplex x n) (F : ∀ i j, f i j = f j i) (i : K)
    (t : C(DomainSimplex (n+2), X)) (k : ∀ a ≠ i, ExtendsToSimplex fun j => f a (a.succAbove j))
 (g : ∀ a ≠ i,∀ j : W, (t.comp (facet a)).comp (facet j) = (f a (a.succAbove j)).act) : ExtendsToSimplex (fun j : W => f i (i.succAbove j)) := by
 refine ⟨t.comp (facet i), fun j =>?_⟩; rcases lt_or_ge j.val i.val with l|l
 · obtain ⟨i, rfl⟩ := Fin.eq_succ_of_ne_zero (i := i) (by intro f; rw [f] at l; simp at l); have a : j ≤ i := by rw [Fin.val_succ] at l; omega
   rw [ContinuousMap.comp_assoc, ← facet_facet a, ← ContinuousMap.comp_assoc, g j.castSucc (ne_of_lt (Fin.castSucc_lt_succ_iff.mpr a)) i]; exact congrArg BasedSimplex.act ((lower_common_index f j i a).trans ((F _ _).trans (upper_common_index f _ _ a).symm))
 obtain ⟨i, rfl⟩ := Fin.eq_castSucc_of_ne_last (x := i) (by intro f; rw [f] at l; simp at l; omega); have a : i ≤ j := l; rw [ContinuousMap.comp_assoc, facet_facet a,← ContinuousMap.comp_assoc, g j.succ (ne_of_gt (Fin.castSucc_lt_succ_iff.mpr a)) i]; exact congrArg BasedSimplex.act ((upper_common_index f i j a).trans ((F _ _).trans (lower_common_index f i j a).symm))
lemma fill_missing_row (f : ℕ → ℕ → Y) (H : ∀ i j, i ≤ n+2 → j ≤ n+2 → f i j = f j i) (i : ℕ)
    (h : i ≤ n+2) (k : ∀ j ≤ n+2, i ≠ j → FillableClasses x (n := n) (deleteDiagonal f j ∘ Fin.val)) : FillableClasses x (n := n) (deleteDiagonal f i ∘ Fin.val) := by
 choose c w using (Quotient.exists_rep (s:=BasedSimplex.homotopySetoid x n)) -- c : ?? implicit function? inspect
 let F (a b : K) := c (f a.val b.val); let L := (⟨i, by omega⟩ : K); let g (i : K) (j : W) : BasedSimplex x n := F i (i.succAbove j); have u (i : K) : FillableClasses x (deleteDiagonal f i.val ∘ Fin.val) ↔ ExtendsToSimplex (g i) := fillable_iff_extends (g i) fun j => (show _ = f i.val (i.succAbove j).val from w _).trans (compatible_faces f i j).symm
 have M (i j : K) : F i j = F j i := congrArg c (H _ _ (Nat.le_of_lt_succ i.isLt) (Nat.le_of_lt_succ j.isLt)); have p (j : K) (t : j ≠ L) : ExtendsToSimplex (g j) := (u j).1 (k j (Nat.le_of_lt_succ j.isLt) (fun e => t (Fin.ext e.symm)))
 -- choose filler cells (even for missing row initially arbitrary constant). avoid dependent j issues
 classical
 let : Nonempty (SingularSimplex X (n+1)) := ⟨ContinuousMap.const _ x⟩
 choose! a b using (fun (j : K) (v : j ≠ L) => (p j v : ∃ t : SingularSimplex X (n+1),∀ i, t.comp (facet i) = (g j i).act)); obtain ⟨v, q⟩ := Faces.exists_horn_filler (n := n+1) L a (by
   intro i j h u' y t e; apply agree_on_intersection (V := {L}ᶜ) (f := a) _ i j y h u' _ e; intro i j h f g; rw [b i.castSucc f j, b j.succ g i]; exact congrArg BasedSimplex.act ((lower_common_index F i j h).trans ((M _ _).trans (upper_common_index F i j h).symm)))
 apply (u L).2; apply missing_face_extends F M L v p; intro a t i; rw [q a t]; exact b a t i
end Block
variable (x)
def shellRelation : ShellRelation Y (n+2) where
 z := toClass (constant x n)
 R f := FillableClasses x (f ∘ Fin.val)
 congr r := by rename_i f g; rw [show (f ∘ Fin.val : W → Y) = g ∘ Fin.val from funext fun i => r _ i.isLt]
 adjacent_equal i k f := by
   obtain ⟨f, rfl⟩ := Quotient.exists_rep f; let a : Fin (n+1) := ⟨i, by omega⟩; let F (x': W) := if x'= a.castSucc ∨ x'= a.succ then f else constant x n
   apply (fillable_iff_extends F _).2 (Degeneracy.extends_adjacent_pair a f); intro j; unfold F; have u : j = a.castSucc ∨ j = a.succ ↔ InBlock i 2 j.val := by simp only [InBlock, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ, a]; omega
   simp only [u, Function.comp_apply]; unfold insertBlock; split_ifs <;> rfl
 zero_relation := ⟨fun i => constant .., fun i => rfl, ⟨ContinuousMap.const _ x, fun i => rfl⟩⟩
 fill f i l := by
   have e (t) : (update f i t ∘ (Fin.val (n := n+2))) = Function.update (f ∘ Fin.val) ⟨i, l⟩ t := funext (fun j => by by_cases v : j.val = i; rw [show j =⟨i, l⟩ from Fin.ext v]; simp; simp [Function.update_of_ne (show j ≠ ⟨i, l⟩ from fun t => v (congrArg Fin.val t)), Function.update_of_ne v]); simpa only [e] using exists_unique_filler x (k := f ∘ Fin.val) (i := ⟨i, l⟩)
 shell_condition f u := Block.fill_missing_row f u

lemma alternating_sum_classes (h : 2 ≤ n) (f : W → BasedSimplex x n) (g : ExtendsToSimplex f) :
    letI := (shellRelation x n).addCommGroup (by omega); ∑ i, (-1 : ℤ)^i.val • (f i).toClass = 0 := by
 let := (shellRelation x n).addCommGroup (by omega); let a (i : ℕ) := if p : i<n+2 then (f ⟨i, p⟩).toClass else 0; have k : (shellRelation x n).R a := (fillable_iff_extends f (f := a ∘ Fin.val) (fun i => by change _ = a i.val; simp [a, i.isLt])).2 g; have p := (shellRelation x n).alternating_sum_zero (by omega) a k; rw [← Fin.sum_univ_eq_sum_range] at p; simpa [a] using p
end
end AlgebraicTopology.SimplexHomotopy.BasedSimplex

end

end OAI
