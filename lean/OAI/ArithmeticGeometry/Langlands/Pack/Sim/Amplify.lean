module

public import OAI.ArithmeticGeometry.Langlands.Pack.Sim.Cube
public import OAI.ArithmeticGeometry.Langlands.Pack.Ground

/-!
# Separation amplification

By random copy slopes, amplify separation in a bounded number of tests
simultaneously. For each test we beat the volume bound on integer
vectors, because every potential failure inhibits at most one choice
in a suitable coordinate.
-/

@[expose] public section
noncomputable section
namespace OAI.ArithmeticGeometry.Langlands.Pack.Sim

open Finset Real

private theorem few {I : Type} [Fintype I] [DecidableEq I] (N : I → ℕ)
    (s : Finset ((i : I) → Fin (N i))) (i : I)
    (thin : ∀ a ∈ s, ∀ b ∈ s, (∀ j ≠ i, a j = b j) → a i = b i) :
    s.card * N i ≤ Fintype.card ((i : I) → Fin (N i)) := by
  classical
  let f : s × Fin (N i) → (j : I) → Fin (N j) :=
    fun p ↦ Function.update p.1.val i p.2
  have inj : Function.Injective f := by
    rintro ⟨a,x⟩ ⟨b,y⟩ e
    have off (j : I) (hj : j ≠ i) : a.val j = b.val j := by
      simpa [f,hj] using congrFun e j
    refine Prod.ext (Subtype.ext (funext fun j ↦ ?_)) (by simpa [f] using congrFun e i)
    by_cases hj : j = i
    · subst j; exact thin _ a.property _ b.property off
    · exact off j hj
  simpa using Fintype.card_le_of_injective _ inj

private theorem union_few {T I : Type} [DecidableEq T]
    (Q : Finset I) (qp : 0 < Q.card) (s : I → Finset T) (m : ℕ)
    (h : ∀ i ∈ Q, (s i).card * (4 * Q.card) ≤ m) :
    4 * (Q.biUnion s).card ≤ m := by
  apply le_of_mul_le_mul_right _ qp
  calc
    4 * _ * Q.card ≤ 4 * (∑ i ∈ Q, (s i).card) * Q.card := by
      gcongr
      exact card_biUnion_le
    _ = ∑ i ∈ Q, (s i).card * (4 * Q.card) := by rw [← sum_mul]; ring
    _ ≤ ∑ _i ∈ Q, m := sum_le_sum h
    _ = _ := by simp [mul_comm]

private theorem avoid_three {I T : Type} [Fintype I] [Fintype T] [Nonempty T]
    (hc : Fintype.card I < 4) (s : I → Finset T)
    (h : ∀ i, 4 * (s i).card ≤ Fintype.card T) :
    ∃ a, ∀ i, a ∉ s i := by
  classical
  by_contra! hn
  have e : (univ : Finset T) ⊆ univ.biUnion s := by
    intro a _
    simpa using hn a
  have count : Fintype.card T ≤ ∑ i, (s i).card :=
    card_univ (α := T) ▸ (card_le_card e).trans card_biUnion_le
  have t : 4 * Fintype.card T ≤ Fintype.card I * Fintype.card T := by
    apply (Nat.mul_le_mul_left 4 count).trans
    rw [mul_sum]
    simpa using sum_le_sum (s := univ) (fun i _ ↦ h i)
  exact not_le_of_gt hc (le_of_mul_le_mul_right t Fintype.card_pos)

/-- One test vector-list and coefficient log-width. -/
structure Check (K : Type) where
  X : Type
  [ft : Fintype X]
  x : X → K
  w : ℝ
  pos : 0 ≤ w

attribute [instance] Check.ft

namespace Check

variable {K B : Type}

def count (c : Check K) (B : Type) [Fintype B] : ℕ :=
  4 * (cube (c.X × B) c.w).card

variable [Fintype B]

theorem count_pos (c : Check K) : 0 < c.count B :=
  Nat.mul_pos (by decide) (card_pos.mpr ⟨0,mem_cube.mpr Narrow.zero⟩)

def cost (c : Check K) (B : Type) [Fintype B] (D r : ℝ) :=
  Fintype.card c.X * Fintype.card B * (c.w+2) + D + r + (8 : ℝ)

private theorem room (c : Check K) (D r : ℝ) :
    (2 * exp (-c.cost B D r)) * c.count B ≤ exp (-r) * exp (-D) := by
  let t := (Fintype.card c.X : ℝ) * Fintype.card B * (c.w+2)
  have n : (c.count B : ℝ) ≤ 4 * exp t := by
    unfold count
    push_cast
    gcongr
    simpa [t] using card_cube_upper (X := c.X × B) c.pos
  calc
    _ ≤ (2 * exp (-c.cost B D r)) * (4 * exp t) := by gcongr
    _ = (8 * exp (-c.cost B D r)) * exp t := by ring
    _ ≤ (exp 8 * exp (-c.cost B D r)) * exp t := by
      gcongr; linarith [add_one_le_exp 8]
    _ = _ := by
      simp only [← exp_add]
      congr 1
      unfold cost t; ring

variable [NormedField K]

private theorem split_dot (c : Check K) (u : B → K) (v : c.X × B → ℤ) :
    dot (many u c.x) v = ∑ j, u j * dot c.x (fun i ↦ v (i,j)) := by
  simp only [dot_eq,Fintype.sum_prod_type,mul_sum,many]
  rw [sum_comm]
  congr! 2 with j _ i _
  exact mul_left_comm _ _ _

private theorem separate (c : Check K) {D r : ℝ} (girth : Girth c.x c.w D)
    {v : c.X × B → ℤ} (hv : Narrow v c.w) (j : B)
    (nz : (fun i ↦ v (i,j)) ≠ 0) {u w : B → K}
    (bu : ‖dot (many u c.x) v‖ < exp (-c.cost B D r))
    (bw : ‖dot (many w c.x) v‖ < exp (-c.cost B D r))
    (off : ∀ k ≠ j, u k = w k) :
    ‖u j - w j‖ * c.count B < exp (-r) := by
  have h := lt_of_le_of_lt (norm_sub_le ..) (add_lt_add bu bw)
  rw [split_dot,split_dot, ← sum_sub_distrib, sum_eq_single_of_mem j (mem_univ _)
    (fun k _ ne ↦ by rw [off k ne,sub_self]), ← sub_mul,norm_mul, ← two_mul] at h
  have pos : (0 : ℝ) < c.count B := by exact_mod_cast c.count_pos
  have col := girth _ (fun i ↦ hv _) nz
  suffices ‖u j - w j‖ * c.count B * exp (-D) < exp (-r) * exp (-D)
    from (mul_lt_mul_iff_left₀ (exp_pos _)).mp this
  apply lt_of_lt_of_le _ (room (B := B) c D r)
  rw [mul_right_comm]
  exact mul_lt_mul_of_pos_right
    (lt_of_le_of_lt (mul_le_mul_of_nonneg_left col (norm_nonneg _)) h) pos
end Check

/-- Amplify girths simultaneously. -/
theorem amplify {K I : Type} [NormedField K] [Ground K] [Fintype I]
    (B : Type) [Fintype B] [Nonempty B] (card : Fintype.card I < 4)
    (c : I → Check K) {D r : ℝ} (girth : ∀ i, Girth (c i).x (c i).w D)
    (a : K) (ha : exp (-r) ≤ ‖a‖) :
    ∃ u : B → K, (∀ j, ‖u j‖ ≤ 3*‖a‖) ∧
      ∀ i, Girth (many u (c i).x) (c i).w ((c i).cost B D r) := by
  classical
  let N (z : I × B) := (c z.1).count B
  let T := (z : I × B) → Fin (N z)
  have : Nonempty T := ⟨fun _ ↦ ⟨0, Check.count_pos _⟩⟩
  choose f norm sep using fun i ↦ mesh K ((c i).count B) (Check.count_pos _)
  let u (t : T) (j) := a * ∑ i, f i (t (i,j))
  let bad i v := univ.filter fun t : T ↦
    v ≠ 0 ∧ ‖dot (many (u t) (c i).x) v‖ < exp (-(c i).cost B D r)
  let s i := (cube _ (c i).w).biUnion (bad i)
  suffices h : ∀ i, 4 * (s i).card ≤ Fintype.card T by
    obtain ⟨t,ht⟩ := avoid_three card s h
    refine ⟨u t,fun j ↦ ?_,?_⟩
    · rw [mul_comm]
      unfold u
      rw [norm_mul]
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      apply (norm_sum_le_of_le _ (fun i _ ↦ norm i _)).trans
      simpa using (show (Fintype.card I : ℝ) ≤ 3 from by exact_mod_cast Nat.le_of_lt_succ card)
    · intro i v hv ne
      by_contra! h
      exact ht i (mem_biUnion.mpr ⟨v,mem_cube.mpr hv,mem_filter.mpr ⟨mem_univ _,ne,h⟩⟩)
  intro i
  apply union_few _ (card_pos.mpr ⟨0,mem_cube.mpr Narrow.zero⟩)
  intro v hv
  by_cases nv : v = 0
  · simp [bad,nv]
  obtain ⟨⟨k,j⟩,hn⟩ := Function.ne_iff.mp nv
  apply few N (bad i v) (i,j)
  intro t ht t' ht' off
  have off' (l) (ne : l ≠ j) : u t l = u t' l := by
    unfold u
    congr 1
    apply sum_congr rfl
    intro k _
    rw [off (k,l) (by simp [ne])]
  have low := (c i).separate (girth i) (mem_cube.mp hv) j
    (fun e ↦ hn (congrFun e k))
    (mem_filter.mp ht).2.2 (mem_filter.mp ht').2.2 off'
  by_contra ne
  apply not_le_of_gt low
  unfold u
  rw [← mul_sub, ← sum_sub_distrib, sum_eq_single_of_mem i (mem_univ _)
    (fun k _ h ↦ by rw [off (k,j) (by simp [h]),sub_self]), norm_mul,mul_assoc,
    ← dist_eq_norm]
  exact ha.trans (le_mul_of_one_le_right (norm_nonneg _) (sep _ _ _ ne))

end OAI.ArithmeticGeometry.Langlands.Pack.Sim
