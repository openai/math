module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Bunch
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Switch

/-!
# Costs at the leaves and root

Star bills for using the inertia axioms. All in leaf units,
including both the seam and its allowance pair's orientation.
-/

@[expose] public section
noncomputable section
open scoped Classical

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CMP

open Studio

/-- Spread costs on individual leaves and add the flipped-side
costs on the root. -/
def pluck (i : ℕ) (J : Finset ℕ) (a b : ℕ → ℝ) : ℕ →₀ ℝ :=
  ∑ j ∈ J, (Finsupp.single j (a j) + Finsupp.single i (b j))

variable {i j : ℕ} {J : Finset ℕ}

lemma pluck_root (hi : i ∉ J) (a b) : pluck i J a b i = ∑ j ∈ J, b j := by
  simp [pluck,Finsupp.single_apply,Finset.sum_add_distrib,hi]

lemma pluck_other (ne : i ≠ j) (a b) : pluck i J a b j = if j ∈ J then a j else 0 := by
  simp [pluck,Finsupp.single_apply,ne]

@[simp] lemma pluck_zero (i J) : pluck i J 0 0 = 0 := by simp [pluck]

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
  [MeasurableSpace K] [BorelSpace K]

section
variable (P : Packets K) (b : ℕ → ℝ)

lemma shift_tack (i x) :
    (P.bed b).shift (tack K i x) = Finsupp.single i (Pin.width x) := by simp [tack_eq]


lemma shift_drip (i d) :
    (P.bed b).shift (drip K i d) = Finsupp.single i (charge d) := by
  change (P.bed b).shift (tack K i (jet d)) = _
  rw [shift_tack,jet_width]

lemma shift_pricks (hi : i ∉ J) (p : ℕ → Seam K) :
    (P.bed b).shift (pricks i J p) =
      pluck i J (fun j => (p j).mass) (fun j => (turn (p j)).mass) := by
  rw [pricks,map_sum]
  exact Finset.sum_congr rfl fun _ hj =>
    (P.bed b).shift_seam (ne_of_mem_of_not_mem hj hi) _

lemma star_root (hi : i ∉ J) (p : ℕ → Seam K) d :
    (P.bed b).w (-drip K i d - pricks i J p) i =
      b i - charge d - ∑ j ∈ J, (turn (p j)).mass := by
  simp [Bed.w_sub, shift_pricks P b hi, pluck_root hi]
  simp [Bed.w,shift_drip,sub_eq_add_neg]

lemma star_other (hi : i ∉ J) (p : ℕ → Seam K) d (ne : i ≠ j) :
    (P.bed b).w (-drip K i d - pricks i J p) j =
      b j - (if j ∈ J then (p j).mass else 0) := by
  rw [Bed.w_sub,shift_pricks P b hi,pluck_other ne]
  simp [Bed.w,shift_drip,ne]

end


/-- Bills on star edges. -/
def twigBill (i j : ℕ) (a b : ℝ) : Bills ℝ :=
  if h : j < i then Finsupp.single ⟨j,i,h⟩ (a,b)
  else if h : i < j then Finsupp.single ⟨i,j,h⟩ (b,a)
  else 0

def starBill (i : ℕ) (J : Finset ℕ) (a b : ℕ → ℝ) : Bills ℝ :=
  ∑ j ∈ J, twigBill i j (a j) (b j)

lemma total_twigBill (ne : j ≠ i) (a b) :
    Bills.total (twigBill i j a b) = Finsupp.single j a + Finsupp.single i b := by
  rcases lt_or_gt_of_ne ne with h|h
  · simp [twigBill,h]
  · simp [twigBill,h,h.not_gt,add_comm]

lemma total_starBill (hi : i ∉ J) (a b) :
    Bills.total (starBill i J a b) = pluck i J a b := by
  rw [starBill,map_sum]
  exact Finset.sum_congr rfl fun _ hj => total_twigBill (ne_of_mem_of_not_mem hj hi) _ _

lemma due_starBill (P : Packets K) b (hi : i ∉ J) (a c j) :
    (P.bed b).due (starBill i J a c) j = pluck i J a c j := by rw [P.bed_due,total_starBill hi]

@[simp] lemma starBill_zero (i J) : starBill i J 0 0 = 0 := by
  refine Finset.sum_eq_zero (fun _ _ => ?_)
  unfold twigBill
  split_ifs <;> simp


private def Twig (r : Pair) (i j : ℕ) :=
  (j = r.i ∧ i = r.j) ∨ (i = r.i ∧ j = r.j)

private lemma not_twig {r} (ne : j ≠ i) (h : ¬ Twig r i j)
    (p : Seam K) (a b) :
    (seam j i p : Paint K).2 r = 0 ∧ twigBill i j a b r = 0 := by
  rcases lt_or_gt_of_ne ne with l|l
  · have hr : (⟨j,i,l⟩ : Pair) ≠ r := by rintro rfl; exact h (.inl ⟨rfl,rfl⟩)
    simp [seam_of_lt l, twigBill,l,hr]
  · have hr : (⟨i,j,l⟩ : Pair) ≠ r := by rintro rfl; exact h (.inr ⟨rfl,rfl⟩)
    simp [seam_of_gt l, twigBill,l.not_gt,l,hr]

variable (P : Packets K) (b : ℕ → ℝ)
variable (hi : i ∉ J) (p : ℕ → Seam K)

include hi

/-- Payment condition, even restricting to a subset of axes.
Only the seam component of the twist matters. -/
lemma pays_star {U : Set ℕ} (a c : ℕ → ℝ)
    (an : ∀ j ∈ J, 0 ≤ a j) (cn : ∀ j ∈ J, 0 ≤ c j)
    (h : i ∈ U → ∀ j ∈ J, j ∈ U → P.Allows (p j) (a j) (c j)) :
    (P.bed b).Pays U (-(pricks i J p).2) (starBill i J a c) := by
  refine ⟨?_, ?_⟩
  · refine Finset.sum_nonneg (fun j hj => ?_)
    unfold twigBill
    split_ifs

    · exact Finsupp.single_nonneg.mpr ⟨an j hj, cn j hj⟩
    · exact Finsupp.single_nonneg.mpr ⟨cn j hj, an j hj⟩
    · exact le_rfl
  intro r hr
  have z k (hk : k ∈ J) := fun (nr : ¬ Twig r i k) =>
    not_twig (ne_of_mem_of_not_mem hk hi) nr (p k) (a k) (c k)
  simp only [Finsupp.neg_apply,pricks,starBill,Prod.snd_sum,Finsupp.finsetSum_apply]
  by_cases hh : ∃ j ∈ J, Twig r i j
  · obtain ⟨j,hj,t⟩ := hh
    have n k (ne : k ≠ j) : ¬ Twig r i k := by unfold Twig at *; grind
    rw [Finset.sum_eq_single_of_mem j hj (fun k hk ne => (z k hk (n k ne)).1),
      Finset.sum_eq_single_of_mem j hj (fun k hk ne => (z k hk (n k ne)).2)]
    rcases t with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · simp [seam_of_lt r.lt, twigBill,r.lt]; exact (h hr.2 _ hj hr.1).neg
    · simp [seam_of_gt r.lt, twigBill,r.lt.not_gt,r.lt]; exact (h hr.1 _ hj hr.2).flip.neg
  · push Not at hh
    rw [Finset.sum_eq_zero (fun k hk => (z k hk (hh k hk)).1),
      Finset.sum_eq_zero (fun k hk => (z k hk (hh k hk)).2), neg_zero]
    exact P.allows_zero


lemma pays_zero_star {U : Set ℕ}
    (h : i ∈ U → ∀ j ∈ J, j ∉ U) :
    (P.bed b).Pays U (-(pricks i J p).2) 0 := by
  rw [← starBill_zero i J]
  exact pays_star P b hi p 0 0 (fun _ _ => le_rfl) (fun _ _ => le_rfl)
    (fun m j hj u => (h m j hj u).elim)

lemma cold_pair {d : Paint K} (hd : d.2 = -(pricks i J p).2)
    (hj : j ∈ J) {A C} (h : P.Allows (p j) A C)
    (root : (P.bed b).w d i ≤ -C) (leaf : (P.bed b).w d j ≤ -A) :
    (P.bed b).Cold {i,j} d := by
  let v (x : ℝ) (k : ℕ) := if k = j then x else 0
  have n (x) (hx : 0 ≤ x) : ∀ k ∈ J, 0 ≤ v x k := fun _ _ => ite_nonneg hx le_rfl
  refine ⟨starBill i J (v A) (v C), ?_, ?_⟩
  · rw [hd]
    apply pays_star P b hi p _ _ (n _ h.nonneg) (n _ h.flip.nonneg)
    intro _ k hk u
    have : k = j := by grind
    simpa [v,this]
  · intro k hk
    rw [due_starBill P b hi]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hk
    rcases hk with rfl|rfl
    · simpa [pluck_root hi,v,hj]
    · simpa [pluck_other (ne_of_mem_of_not_mem hj hi).symm,v,hj]

end OAI.NumberTheory.Langlands.BlochKato.TP.CMP
