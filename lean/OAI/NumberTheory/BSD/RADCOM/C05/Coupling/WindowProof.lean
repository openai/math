module
public import OAI.NumberTheory.BSD.RADCOM.C05.Coupling.Window
import OAI.NumberTheory.BSD.RADCOM.HMat.Countable
import OAI.NumberTheory.BSD.RADCOM.C04.Wall.Domain
import Mathlib.Analysis.SpecificLimits.Basic

/-! Averaging windows in the additive group of grades. -/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C05.PairData

open Filter Topology
open scoped Classical

section

variable {G : Type} [AddCommGroup G] {I : Type} [Fintype I]

/-- Short chains backing up from an edge force sparsity of edges. -/
private theorem few_edges {F : Finset G} {x : G} (n : ℕ)
    (chain : ∀ y ∈ F, y + x ∉ F → ∀ k ≤ n, y - k • x ∈ F) :
    (F.filter (fun y => y + x ∉ F)).card * (n+1) ≤ F.card := by
  have lt {y z : G} {i j : ℕ} (hy : y + x ∉ F) (hz : z ∈ F) (hn : z+x ∉ F)
      (hj : j ≤ n) (e : y - i • x = z - j • x) : j ≤ i := by
    by_contra! h
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt h
    apply hy
    have : y + x = z - k • x := by
      rw [← sub_add_cancel y (i • x), e, add_smul, add_smul, one_smul]; abel
    rw [this]
    exact chain _ hz hn _ (by omega)
  rw [← Finset.card_range (n+1), ← Finset.card_product]
  refine Finset.card_le_card_of_injOn (fun p => p.1 - p.2 • x) ?_ ?_
  · rintro ⟨y,i⟩ h
    simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_filter,
      Finset.mem_range, Nat.lt_succ_iff] at h
    exact chain y h.1.1 h.1.2 i h.2
  · rintro ⟨y,i⟩ h ⟨z,j⟩ g e
    simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_filter,
      Finset.mem_range, Nat.lt_succ_iff] at h g
    obtain rfl := le_antisymm (lt h.1.2 g.1.1 g.1.2 g.2 e)
                              (lt g.1.2 h.1.1 h.1.2 h.2 e.symm)
    simpa using e

private def box (x : I → G) (n : ℕ) : Finset G :=
  Finset.univ.image fun c : I → Fin (n+1) => ∑ i, (c i).val • x i

private theorem box_ne (x : I → G) (n : ℕ) : (box x n).Nonempty :=
  Finset.univ_nonempty.image _

private theorem box_bound (x : I → G) (n : ℕ) (i : I) :
    ((box x n).filter (fun y => y + x i ∉ box x n)).card * (n+1) ≤ (box x n).card := by
  apply few_edges
  intro y hy h
  obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hy
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)] at h ⊢
  let z := ∑ j ∈ Finset.univ.erase i, (c j).val • x j
  have all (j : ℕ) (hj : j ≤ n) : z + j • x i ∈ box x n := by
    refine Finset.mem_image.mpr ⟨Function.update c i ⟨j, by omega⟩, Finset.mem_univ _, ?_⟩
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i), Function.update_self]
    apply congrArg (· + j • x i)
    apply Finset.sum_congr rfl
    intro k hk
    rw [Function.update_of_ne (Finset.mem_erase.mp hk).1]
  have e : (c i).val = n := by
    by_contra hn
    apply h
    simpa only [add_smul, one_smul, z, add_assoc] using all ((c i).val + 1) (by omega)
  intro k hk
  rw [e, add_sub_assoc, sub_eq_add_neg, ← sub_nsmul _ hk]
  exact all _ (Nat.sub_le ..)

end

variable (a : PairData)

public theorem windows :
    ∃ w : ℕ → a.Window,
      ∀ H, a.grade H → Tendsto (fun n => (w n).loss H) atTop (𝓝 0) := by
  have ct : Set.Countable {H | a.grade H} :=
    (HMat.countable_entriesIn qRat).mono fun _ h => h.2
  obtain ⟨f, hf⟩ := ct.exists_eq_range ⟨_,(a.frame.markClosed ∅).zero⟩
  have ok (n) : a.grade (f n) := show f n ∈ {H | a.grade H} from hf ▸ Set.mem_range_self _
  let w (n : ℕ) : a.Window := {
    F := box (fun i : Fin n => f i) n
    ne := box_ne ..
    valid := by
      intro H h
      obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp h
      exact (Kinds.Valid.sum fun _ _ => (a.mono_L.valid (ok _)).nsmul _).axes
  }
  refine ⟨w, fun H h => ?_⟩
  obtain ⟨k, rfl⟩ := (hf ▸ h : H ∈ Set.range f)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds tendsto_one_div_add_atTop_nhds_zero_nat ?_ ?_
  · exact .of_forall fun n => mul_nonneg (Nat.cast_nonneg _) (w n).pos.le
  · filter_upwards [eventually_gt_atTop k] with n hn
    rw [Window.loss, Window.scale, ← div_eq_mul_inv,
      div_le_div_iff₀ (by exact_mod_cast (w n).ne.card_pos) (by positivity), one_mul]
    exact_mod_cast box_bound (fun i : Fin n => f i) n ⟨k, hn⟩

end OAI.NumberTheory.BSD.RADCOM.C05.PairData
