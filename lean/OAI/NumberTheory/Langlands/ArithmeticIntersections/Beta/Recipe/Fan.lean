module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Beta.Rotor

/-!
# Branching the fan

Terminal distances, and availability of directions.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Beta
open BLine Real Filter
open scoped BigOperators

variable {p : ℕ} [Fact p.Prime] {a : Params p}


namespace Recipe

variable {N : ℕ+} {e : Spark p} (b : Choices a e N) (g : Gap p)

private lemma eq_dist {x y z : C p} (h : dist x y < dist y z) :
    dist x z = dist y z := eval_of_lt_dist (x := pt x) h

namespace Choices

lemma norm (i) : ‖b.z i‖ = rad p i.1 := by
  rw [← dist_zero_right, eq_dist (y := target a e i.1 i.2.1), dist_zero_right, target_norm]
  rw [dist_zero_right, target_norm]
  exact (b.near i).trans_lt (cut_inner ..)

lemma heads {k : a.K} {u v : Tips a N} (ne : u.1 ≠ v.1) :
    dist (b.z (k,u)) (b.z (k,v)) =
      dist (target a e k u.1) (target a e k v.1) := by
  have hu := eq_dist ((b.near (k,u)).trans_lt (target_sep a e k ne))
  rw [dist_comm, eq_dist (y := target a e k v.1), dist_comm _ (b.z _), hu]
  rw [dist_comm _ (b.z (k,u)), hu]
  exact (b.near (k,v)).trans_lt (target_sep a e k ne)

lemma split {k : a.K} {u v : Tips a N} (ne : u ≠ v) :
    cut a k ≤ dist (b.z (k,u)) (b.z (k,v)) := by
  by_cases h : u.1 = v.1
  · rcases u with ⟨i,t⟩
    rcases v with ⟨j,s⟩
    obtain rfl : i = j := h
    exact (b.branch k i _ _ (by rintro rfl; contradiction)).ge
  rw [b.heads h]
  exact (target_sep a e k h).le

lemma tiny (i) : (d b g i).r < cut a i.1 :=
  mul_lt_of_lt_one_right (cut_pos ..) g.lt

lemma on_cut (k : a.K) (i : Heads a) (t s : Fin N) :
    -log ((d b g (k,i,t)).g (b.z (k,i,s))) =
    3 * (p:ℝ)^(L a) * w p k + (if t = s then -log g.r else 0) := by
  rw [← cut_loss]
  split
  · subst s
    change -log ((d b g _).g (d b g _).c) = _
    rw [Disk.g_c]
    change -log (cut a k * g.r) = _
    rw [log_mul (cut_pos ..).ne' g.pos.ne', neg_add]
  · rw [Disk.g_apply]
    change -log (max (dist (b.z _) _) _) = _
    rw [b.branch k i _ _ ‹_›, max_eq_left (b.tiny g (k,i,t)).le, add_zero]

lemma average_cut (k : a.K) (i : Heads a) (t : Fin N) (j : Heads a) :
    (𝔼 s, -log ((d b g (k,i,t)).g (b.z (k,j,s)))) =
    (w p k + (p:ℝ)^k.val * -log (e.gap i j)) +
      if i = j then
        (3 * (p:ℝ)^(L a) - 1) * w p k + (-log g.r)/(N:ℕ)
      else 0 := by
  split
  · subst j
    simp_rw [on_cut]
    rw [Finset.expect_add_distrib, Finset.expect_const Finset.univ_nonempty,
        Finset.expect_eq_sum_div_card]
    simp [Spark.gap]
    ring
  · rename_i ne
    rw [add_zero, ← (target_loss a e k ne).2,
      ← Finset.expect_const (Finset.univ_nonempty (α := Fin N)) (-log (dist _ _))]
    apply Finset.expect_congr rfl
    intro s _
    rw [Disk.g_apply]
    change -log (max (dist (b.z _) _) _) = _
    rw [b.heads (show (i,t).1 ≠ (j,s).1 from ne),
      max_eq_left ((b.tiny g (k,i,t)).trans (target_sep a e k ne)).le]

/-- Mass above one of this index's targets, from this index itself. -/
lemma at_tip (k : a.K) (u : Tips a N) :
    mass b k (d b g (k,u)).g =
      ((L a:ℝ) + 4 - ((p:ℝ)^L a)⁻¹) * w p k +
        (-log g.r)/(N:ℕ)/(p:ℝ)^L a - a.dval := by
  rcases u with ⟨i,t⟩
  rw [mass, ← Finset.univ_product_univ, Finset.expect_product]
  simp_rw [average_cut]
  rw [Finset.expect_add_distrib, Finset.expect_add_distrib,
    Finset.expect_const Finset.univ_nonempty, ← Finset.mul_expect, Spark.mean,
    Finset.expect_eq_sum_div_card, Finset.card_univ, Fintype.card_fin,
    Nat.cast_pow, Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ _), w]
  have ph := pow_pos (p_pos p) (L a)
  field_simp
  ring

end Choices

section
variable [IsAlgClosed (C p)]

lemma branches (x : Disk (C p)) (n : ℕ) :
    ∃ z : Fin n → C p, (∀ t, dist (z t) x.c = x.r) ∧
      ∀ t s, t ≠ s → dist (z t) (z s) = x.r := by
  classical
  induction n with
  | zero => exact ⟨0,fun t ↦ t.elim0, fun t ↦ t.elim0⟩
  | succ n ih =>
    obtain ⟨z,h,pair⟩ := ih
    obtain ⟨a,ha,u⟩ := x.free_center (Finset.univ.image z)
    have eq (i) : dist a (z i) = x.r := by
      rw [u _ (by simp), Disk.g_apply, dist_comm, h, max_self]
    refine ⟨Fin.cons a z, ?_, ?_⟩
    · intro t
      cases t using Fin.cases
      · simpa using ha
      · simpa using h _
    intro t s
    cases t using Fin.cases <;> cases s using Fin.cases
    · simp
    · simp [eq]
    · rw [dist_comm]; simp [eq]
    · simpa using pair _ _

lemma choices (a : Params p) (e : Spark p) (N : ℕ+) :
    Nonempty (Choices a e N) := by
  choose z h pair using fun (k : a.K) (i : Heads a) ↦
    branches ⟨target a e k i, cut a k, cut_pos .., cut_value ..⟩ N
  exact ⟨⟨fun i ↦ z i.1 i.2.1 i.2.2, fun _ ↦ (h _ _ _).le, pair⟩⟩

end

end Recipe
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Beta
