module

public import OAI.NumberTheory.BSD.RADCOM.C09.Volume.Budget
public import OAI.NumberTheory.BSD.RADCOM.C09.Energy.Packet

/-!
# Forward centering error and width fee on wave packets
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C09

namespace Edges

variable {ι κ : Type}

/-- Sum of incoming masses. -/
def fee (B : Edges ι Packet) (i : ι) := ∑ᶠ j, (B j i).mass

lemma fee_eq [Fintype ι] (B : Edges ι Packet) (i : ι) :
    B.fee i = ∑ j, (B j i).mass := finsum_eq_sum_of_fintype _

lemma fee_eq_comass [Fintype ι] (B : Edges ι Packet) (i : ι) :
    B.fee i = ∑ j, (B i j).comass := by
  simp only [fee_eq, ← Packet.mass_star, flip]

@[simp] lemma fee_zero : (0 : Edges ι Packet).fee = 0 := by
  funext; simp [fee]

lemma fee_nonneg [Finite ι] (B : Edges ι Packet) (i : ι) : 0 ≤ B.fee i := by
  let := Fintype.ofFinite ι
  exact fee_eq B i ▸ Finset.sum_nonneg (fun _ _ => Packet.mass_nonneg _)

@[simp] lemma fee_add [Finite ι] (B B' : Edges ι Packet) :
    (B+B').fee = B.fee + B'.fee := by
  let := Fintype.ofFinite ι
  funext
  simp [fee_eq, Finset.sum_add_distrib]

lemma fee_reindex [Finite ι] [Finite κ] (B : Edges ι Packet) (f : κ ≃ ι) :
    (B.submatrix f).fee = B.fee ∘ f := by
  let := Fintype.ofFinite ι
  let := Fintype.ofFinite κ
  funext i
  simp only [Function.comp_apply, fee_eq]
  exact f.sum_comp fun j => (B j (f i)).mass

lemma fee_erase [Finite ι] (B : Edges ι Packet) (x : ι) (i : {j // j ≠ x}) :
    (B.erase x).fee i = B.fee i - (B x i).mass := by
  classical
  let := Fintype.ofFinite ι
  rw [eq_sub_iff_add_eq, fee_eq, fee_eq]
  exact sum_verase x (fun j => (B j i).mass)

lemma fee_block_inl [Finite ι] [Fintype κ] (B : Edges ι Packet) (C : Edges κ Packet)
    (g : ι → κ → Packet) (i : ι) :
    (B.block C g).fee (.inl i) = B.fee i + ∑ j, (g i j).comass := by
  let := Fintype.ofFinite ι
  simp [fee_eq, Fintype.sum_sum_type]

lemma fee_block_inr [Fintype ι] [Finite κ] (B : Edges ι Packet) (C : Edges κ Packet)
    (g : ι → κ → Packet) (j : κ) :
    (B.block C g).fee (.inr j) = C.fee j + ∑ i, (g i j).mass := by
  let := Fintype.ofFinite κ
  simp [fee_eq, Fintype.sum_sum_type, add_comm]

@[simp] lemma fee_aug_inl [Finite ι] (B : Edges ι Packet) (p : ι → Packet) (i : ι) :
    (B.aug p).fee (.inl i) = B.fee i + (p i).comass := by
  simp [aug, fee_block_inl]

lemma fee_aug_inr [Fintype ι] (B : Edges ι Packet) (p : ι → Packet) (u : Unit) :
    (B.aug p).fee (.inr u) = ∑ i, (p i).mass := by
  simp [aug, fee_block_inr]

lemma fee_single [Finite ι] {i j : ι} (h : i ≠ j) (p : Packet) :
    (single i j p).fee = atOne i p.comass + atOne j p.mass := by
  classical
  let := Fintype.ofFinite ι
  funext a
  by_cases h₁ : a = i
  · subst a
    rw [Pi.add_apply, atOne_self, atOne_other h, add_zero, fee_eq,
      Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
    · simp [h]
    · intro x _ h'
      simp [single_apply, h, h']
  by_cases h₂ : a = j
  · subst a
    rw [Pi.add_apply, atOne_self, atOne_other h₁, zero_add, fee_eq,
      Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
    · simp [h]
    · intro x _ h'
      simp [single_apply, h, h', h₁]
  simp [fee_eq, single_apply, h, h₁, h₂]

/--
Forward centering error with a (possibly tied) vertex order `r`.
Used with finite vertex sets.
-/
def err (B : Edges ι Packet) (r : ι → ℕ) :=
  ∑ᶠ i, ∑ᶠ j, if r i ≤ r j then (B i j).δ + (B i j).comass else 0

lemma err_eq [Fintype ι] (B : Edges ι Packet) (r : ι → ℕ) :
    B.err r = ∑ i, ∑ j, if r i ≤ r j then (B i j).δ + (B i j).comass else 0 := by
  simp only [err, finsum_eq_sum_of_fintype]

@[simp] lemma err_zero (r : ι → ℕ) : (0 : Edges ι Packet).err r = 0 := by
  simp [err]

variable [Finite ι]

omit [Finite ι] in
private lemma term_nonneg (B : Edges ι Packet) (r : ι → ℕ) (i j : ι) :
    0 ≤ if r i ≤ r j then (B i j).δ + (B i j).comass else 0 :=
  ite_nonneg (add_nonneg (Packet.δ_nonneg _) (Packet.comass_nonneg _)) le_rfl

lemma err_nonneg (B : Edges ι Packet) (r : ι → ℕ) : 0 ≤ B.err r := by
  let := Fintype.ofFinite ι
  rw [err_eq]
  exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => term_nonneg _ _ i j

lemma le_err (B : Edges ι Packet) {r : ι → ℕ} {i j : ι} (h : r i ≤ r j) :
    (B i j).δ + (B i j).comass ≤ B.err r := by
  let := Fintype.ofFinite ι
  rw [err_eq]
  refine le_trans ?_ (Finset.single_le_sum (fun a _ => Finset.sum_nonneg
      fun b _ => term_nonneg _ _ a b) (Finset.mem_univ i))
  simpa only [ite_eq_left h] using Finset.single_le_sum (fun b _ => term_nonneg B r i b)
    (Finset.mem_univ j)

lemma comass_le_err (B : Edges ι Packet) {r : ι → ℕ} {i j : ι} (h : r i ≤ r j) :
    (B i j).comass ≤ B.err r :=
  (le_add_of_nonneg_left (Packet.δ_nonneg _)).trans (B.le_err h)

lemma delta_le_err (B : Edges ι Packet) (r : ι → ℕ) (i j : ι) :
    (B i j).δ ≤ B.err r := by
  rcases le_total (r i) (r j) with h|h
  · exact (le_add_of_nonneg_right (Packet.comass_nonneg _)).trans (B.le_err h)
  · rw [← flip, Packet.δ_star]
    exact (le_add_of_nonneg_right (Packet.comass_nonneg _)).trans (B.le_err h)

@[simp] lemma err_add (B C : Edges ι Packet) (r : ι → ℕ) :
    (B + C).err r = B.err r + C.err r := by
  let := Fintype.ofFinite ι
  simp only [err_eq, ← Finset.sum_add_distrib, add_apply, Packet.δ_add, Packet.comass_add]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  split
  · exact add_add_add_comm _ _ _ _
  · rw [add_zero]

open Filter
open scoped Topology

lemma tendsto_err_iff {α : Type*} (B : α → Edges ι Packet) (r : ι → ℕ) (l : Filter α) :
    Tendsto (fun n => (B n).err r) l (𝓝 0) ↔
    (∀ i j, Tendsto (fun n => (B n i j).δ) l (𝓝 0)) ∧
    (∀ i j, r i ≤ r j → Tendsto (fun n => (B n i j).comass) l (𝓝 0)) := by
  constructor
  · intro h
    exact ⟨fun i j => squeeze_zero (fun _ => Packet.δ_nonneg _) (fun _ => delta_le_err _ r i j) h,
      fun i j hij => squeeze_zero (fun _ => Packet.comass_nonneg _) (fun _ => comass_le_err _ hij) h⟩
  · let := Fintype.ofFinite ι
    rintro ⟨h₁,h₂⟩
    simp_rw [err_eq]
    have zero : (0 : ℝ) = ∑ _i : ι, ∑ _j : ι, (0 : ℝ) := by simp
    conv_rhs => rw [zero]
    refine tendsto_finsetSum _ ?_
    intro i _
    refine tendsto_finsetSum _ ?_
    intro j _
    by_cases h : r i ≤ r j
    · simpa only [h, ite_true, add_zero] using (h₁ i j).add (h₂ i j h)
    · simp [h, tendsto_const_nhds]

end Edges
end OAI.NumberTheory.BSD.RADCOM.C09
