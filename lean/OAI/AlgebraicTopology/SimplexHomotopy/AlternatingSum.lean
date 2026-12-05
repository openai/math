module

public import OAI.AlgebraicTopology.SimplexHomotopy.Commutativity

namespace OAI

@[expose] public section
/-!
# Shell identity with alternating sum, no noncomm gap
-/
namespace AlgebraicTopology.SimplexHomotopy.ShellRelation
open Function Set Filter Finset
noncomputable section
variable {Y : Type} {k : ℕ} (p : ShellRelation Y k) (v : 4 ≤ k)
local notation "E" => addCommGroup p v
lemma sum_eq_add (a : ℕ) (w : a+3 ≤ k) (x y : Y) : letI := E; p.sum a w x y = x+y := by
 let := E; induction a generalizing x y with
 | zero => rfl
 | succ n ih => rw [← p.sum_eq_next_reversed n (by omega) w y x, ih _ y x, add_comm]
lemma translate_adjacent (m) (w : m+2 ≤ k) (f : ℕ → Y) (x y s : Y) :
    letI := E; p.R (insertBlock f m 2 (pairValues x y)) ↔ p.R (insertBlock f m 2 (pairValues (s+x) (s+y))) := by
 let := E; by_cases h : m+3 ≤ k; rw [← sum_eq_add p v m h s x,← sum_eq_add p v m h s y]; exact p.left_translation_iff m h f x y s
 obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (n := m) (by omega); exact (show p.R _ ↔ p.R (insertBlock f _ _ (pairValues (x+s) (y+s))) by rw [← sum_eq_add p v m (by omega) x s, ← sum_eq_add p v m (by omega) y s]; exact p.right_translation_iff m _ f x y s) |>.trans (by rw [add_comm x s, add_comm y s])

section
variable {X : Type*} [AddCommGroup X]
end
include v
-- standard alternation, statement using range (Allow Fin adapters)
theorem alternating_sum_zero (f : ℕ → Y) (q : p.R f) :
    letI := E; ∑ i ∈ Finset.range k, (-1 : ℤ) ^ i • f i = 0 := by
 let := E; let F (f : ℕ → Y) := ∑ i ∈ Finset.range k, (-1 : ℤ) ^ i • f i; suffices u : ∀ i : ℕ, i<k → ∃ g : ℕ → Y, (∀ j < i, g j = 0) ∧ p.R g ∧ F f = F g by
   obtain ⟨g, w, r, t⟩ := u (k-1) (by omega); have Q : g (k-1) = 0 := p.missing_unique (i := k-1) (by omega) r p.zero_relation (fun x h e => w x (by omega)); change F f = _; rw [t]; apply Finset.sum_eq_zero; intro x h; rw [show g x = 0 from by rw [Finset.mem_range] at h; by_cases v : x<k-1; exact w _ v; rw [show x = k-1 by omega, Q], smul_zero]
 intro i h; induction i with
 | zero => exact ⟨f, by simp, q, rfl⟩
 | succ i ih =>
   obtain ⟨g, w, q, e⟩ := ih (by omega); let z := -(g i); let f' := insertBlock g i 2 (pairValues (z+g i) (z+g (i+1))); have A : f' i = 0 := (into_d g _ (i := 0) (o := i) (by decide)).trans (neg_add_cancel (g i)); have B : f' (i+1) = z+g (i+1) := into_d g _ (i := 1) (o := i) (by decide)
   have b : p.R f' := (translate_adjacent p v i (by omega) g _ _ _).1 (by apply (p.congr _).1 q; intro j k; unfold insertBlock pairValues; split_ifs <;> rename_i t <;> (try rfl) <;> (congr 1; unfold InBlock at *; omega))
   refine ⟨f',?_, b, e.trans ?_⟩; intro j h; by_cases v : j = i; subst j; exact A; change insertBlock .. = _ ; rw [insertBlock_of_notMem (by unfold InBlock; omega), w _ (by omega)]
   let G : Y := F g; let Z : ℕ → Y := fun k => if k = i ∨ k = i+1 then z else 0; have c : f'= g + Z := funext (fun x => by change f' x = g x+ Z x; by_cases u : x = i; subst x; rw [show Z i = z from ite_eq_left (Or.inl rfl), A, add_neg_cancel]; by_cases r : x = i+1; subst x; rw [B, show Z (i+1) = z from ite_eq_left (.inr rfl), add_comm]; rw [show Z x = 0 from ite_eq_right (fun h => h.elim u r), add_zero]; exact insertBlock_of_notMem (by unfold InBlock; omega)); have M : F (g + Z) = F g+F Z := by simp [F, Finset.sum_add_distrib, smul_add]
   rw [c, M]; symm; apply add_eq_left.mpr; unfold F; let d : Finset ℕ := {i, i+1}; rw [← Finset.sum_subset (s₁ := d)]; simp [d, Z, pow_succ]
   · intro j u; rw [Finset.mem_range]; simp [d] at u; omega
   · intro x l h; simp only [d, Finset.mem_insert, Finset.mem_singleton] at h; rw [show Z x = 0 from ite_eq_right h, smul_zero]
end
end AlgebraicTopology.SimplexHomotopy.ShellRelation

end

end OAI
