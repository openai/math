module
public import OAI.NumberTheory.BSD.RADCOM.C04.FA.Ripe
import OAI.NumberTheory.BSD.RADCOM.C04.Budget.Basic

/-! # Passage of grants through sums and limits -/

public section

namespace OAI.NumberTheory.BSD.RADCOM.C04.FA.Grant
open Budget Filter
open scoped Topology

variable {I J : Type} [Fintype J] {rate deal : ℝ} {margin : I → ℝ}
  {ι : Type*} {m : ι → ℝ} {r b : ι → Term I J → ℝ}

lemma sum [Fintype ι] (h : ∀ i, Grant rate deal margin (m i) (r i) (b i)) :
    Grant rate deal margin (∑ i, m i) (fun t => ∑ i, r i t) (fun t => ∑ i, b i t) where
  toLaw := Law.sum _ (fun i _ => (h i).toLaw)
  nonneg t := Finset.sum_nonneg fun i _ => (h i).nonneg t
  top := by rw [Finset.sum_mul]; exact Finset.sum_le_sum fun i _ => (h i).top
  row j := by
    simp only [Finset.sum_mul, ← Finset.sum_sub_distrib]
    rw [defect_sum _ (fun i t => b i t - r i t * deal)]
    exact Finset.sum_le_sum fun i _ => (h i).row j

/-- Defect bound with deal term moved to RHS. -/
lemma defect_le {m₀} {r₀ b₀ : Term I J → ℝ}
    (h : Grant rate deal margin m₀ r₀ b₀) (j) :
    defect b₀ j ≤ m₀ * margin j + defect (fun t => r₀ t * deal) j := by
  rw [← sub_le_iff_le_add, defect, defect, sub_sub_sub_comm, ← Finset.sum_sub_distrib]
  exact h.row j

lemma ultralimit {U : Ultrafilter ι} {m₀} {r₀ : Term I J → ℝ}
    (h : ∀ᶠ i in U, Grant rate deal margin (m i) (r i) (b i))
    (hm : Tendsto m U (𝓝 m₀))
    (hr : ∀ t, Tendsto (r · t) U (𝓝 (r₀ t))) :
    ∃ b₀, Grant rate deal margin m₀ r₀ b₀ ∧
      ∀ t, Tendsto (b · t) U (𝓝 (b₀ t)) := by
  have ht : ∃ c, ∀ᶠ i in U, b i .top ≤ c :=
    (hm.mul_const rate).isBoundedUnder_le.mono_le (h.mono fun _ => Grant.top)
  have hd (j) : ∃ c, ∀ᶠ i in U, defect (b i) j ≤ c :=
    ((hm.mul_const (margin j)).add (tendsto_defect (fun t => (hr t).mul_const deal) j))
      |>.isBoundedUnder_le |>.mono_le (h.mono fun _ hi => hi.defect_le j)
  obtain ⟨b₀, hl, hb⟩ := Law.ultralimit (h.mono fun _ => Grant.toLaw)
    (h.mono fun _ => Grant.nonneg) ht hd
  refine ⟨b₀, ⟨hl, ?_, ?_, ?_⟩, hb⟩
  · exact fun t => ge_of_tendsto (hb t) (h.mono fun _ hi => hi.nonneg t)
  · exact le_of_tendsto_of_tendsto (hb _) (hm.mul_const rate) (h.mono fun _ => Grant.top)
  · exact fun j => le_of_tendsto_of_tendsto
      (tendsto_defect (fun t => (hb t).sub ((hr t).mul_const deal)) j)
      (hm.mul_const (margin j)) (h.mono fun _ hi => hi.row j)

end OAI.NumberTheory.BSD.RADCOM.C04.FA.Grant
