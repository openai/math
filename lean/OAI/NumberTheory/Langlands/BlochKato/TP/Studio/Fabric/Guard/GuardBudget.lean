module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Guard budgeting

Guard a pair of sums by peeling summands. After paying for a pair, one pays
at worst the larger residual cost for the two branches. Thus the cost adds
along a worst-case monotone path, not the whole rectangle.
-/

public section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric

variable {R D : Type} [Ring R] [AddCommGroup D] [PartialOrder D]
  [IsOrderedAddMonoid D]
  {F : Fabric R D} {a b c g : D}

namespace Guard

private lemma increase {s : Set D} (h : F.Guard s g) {g' : D} (he : g ≤ g') :
    F.Guard s g' :=
  ⟨h.nonneg.trans he, fun d => (h.le d).trans (F.den_mono s (by gcongr))⟩

private lemma diamond {v h : D}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hv : 0 ≤ v)
    (step : F.Guard {c,v} g)
    (left : F.Guard {a,b+v} h)
    (right : F.Guard {a+c,b} h) :
    F.Guard {a+c,b+v} (g+h) := by
  refine ⟨add_nonneg step.nonneg left.nonneg, fun d => ?_⟩
  refine (step.le d).trans ?_
  rw [F.den_insert hc, F.den_singleton hv, F.den_insert (add_nonneg ha hc),
    F.den_singleton (add_nonneg hb hv)]
  refine sup_le ?_ ?_
  · refine (left.le _).trans ?_
    rw [F.den_insert ha, F.den_singleton (add_nonneg hb hv),
      sub_add_eq_add_sub, add_assoc d, sub_right_comm _ c a, ← sub_add_eq_sub_sub]
    exact sup_le_sup le_rfl (F.mono (sub_le_sub_right (sub_le_self _ hc) _))
  · refine (right.le _).trans ?_
    rw [F.den_insert (add_nonneg ha hc), F.den_singleton hb,
      sub_add_eq_add_sub, add_assoc d, sub_right_comm _ v b, ← sub_add_eq_sub_sub _ b]
    exact sup_le_sup (F.mono (sub_le_sub_right (sub_le_self _ hv) _)) le_rfl

theorem budget {ι : Type*} {s : Finset ι} {v h : ι → D}
    (hc : 0 ≤ c) (hv : ∀ i ∈ s, 0 ≤ v i)
    (step : ∀ i ∈ s, F.Guard {c,v i} (h i))
    (hg : 0 ≤ g) (hg' : ∀ i ∈ s, h i ≤ g)
    (n : ℕ) :
    F.Guard {n • c, ∑ i ∈ s, v i} (n • g + ∑ i ∈ s, h i) := by
  classical
  induction s using Finset.induction_on generalizing n with
  | empty =>
    simp only [Finset.sum_empty, add_zero]
    exact (F.guard_mem (by simp) le_rfl).increase (nsmul_nonneg hg n)
  | @insert i s hi ih =>
    obtain ⟨hi₁,hv⟩ := (Finset.forall_mem_insert ..).mp hv
    obtain ⟨hi₂,step⟩ := (Finset.forall_mem_insert ..).mp step
    obtain ⟨hi₃,hg'⟩ := (Finset.forall_mem_insert ..).mp hg'
    specialize ih hv step hg'
    rw [Finset.sum_insert hi, Finset.sum_insert hi, add_comm (v i), ← add_assoc]
    induction n with
    | zero =>
      simp only [zero_smul, zero_add]
      exact (F.guard_mem (by simp) le_rfl).increase
        (add_nonneg hi₂.nonneg (Finset.sum_nonneg fun j hj => (step j hj).nonneg))
    | succ n ihn =>
      specialize ih (n+1)
      rw [succ_nsmul c] at ih
      rw [succ_nsmul c, add_comm ((n+1) • g) (h i), add_assoc]
      refine diamond (nsmul_nonneg hc n) (Finset.sum_nonneg hv) hc hi₁ hi₂
        (ihn.increase ?_) ih
      rw [succ_nsmul g]
      gcongr

end Guard
end OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric
