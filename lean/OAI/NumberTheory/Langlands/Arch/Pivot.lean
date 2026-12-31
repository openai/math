module

public import OAI.NumberTheory.Langlands.IwasawaWeight
import OAI.NumberTheory.Langlands.MGL.BasicLemmas

/-!
# Pivot region

After a row permutation, upper Iwasawa coordinates can be taken with sorted
diagonal norms and bounded unipotent entries.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Arch.Pivot

open MGL

variable {n : ℕ} {K : Type} [NontriviallyNormedField K] [LocalFld K]

def score (g : MGL n K) (j : Fin n) : ℝ :=
  iwasawaExtend (fun a => ‖(a j).val‖) g

private lemma norm_congr (j) (a b : Fin n → Kˣ) (e : ∀ i, uvol (a i) = uvol (b i)) :
    ‖(a j).val‖ = ‖(b j).val‖ := by
  specialize e j
  rw [uvol_eq_modulus, uvol_eq_modulus, coe_modulus, coe_modulus] at e
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) (absDegree_pos K).ne').mp e

lemma continuous_score (j) : Continuous (fun g : MGL n K => score g j) :=
  continuous_iwasawaExtend _ (norm_congr j) (by fun_prop)

lemma score_eq (u : unip n K) (a) (k : maxK n K) (j) :
    score (u.val * diag a * k.val) j = ‖(a j).val‖ :=
  iwasawaExtend_apply _ (norm_congr j) u a k

omit [LocalFld K] in
/-- If w fixes indices > j, the j-th row of w*u in columns ≤ j
is unchanged by multiplying on left by another upper unipotent matrix. -/
private lemma row (v u : unip n K) (j : Fin n) (w : Equiv.Perm (Fin n))
    (hw : ∀ l > j, w⁻¹ l = l) {r} (hr : r ≤ j) :
    (v.val * (weyl K w * u.val)).val j r = u.val.val (w⁻¹ j) r := by
  rw [Units.val_mul, Matrix.mul_apply, Finset.sum_eq_single j]
  · rw [weyl_mul_apply, (mem_unip_iff.mp v.property).2, one_mul]
  · intro l _ ne
    rcases ne.lt_or_gt with h | h
    · rw [mem_borel.mp (mem_unip_iff.mp v.property).1 h, zero_mul]
    · rw [weyl_mul_apply, hw l h,
        mem_borel.mp (mem_unip_iff.mp u.property).1 (hr.trans_lt h), mul_zero]
  · simp

lemma entry_le (u : unip n K) (a : Fin n → Kˣ) (k : maxK n K)
    (j : Fin n) (w : Equiv.Perm (Fin n))
    (hw : ∀ l > j, w⁻¹ l = l) {r} (hr : r ≤ j) :
    ‖u.val.val (w⁻¹ j) r‖ * ‖(a r).val‖ ≤
      score (weyl K w * (u.val * diag a * k.val)) j := by
  obtain ⟨v, b, l, e⟩ := iwasawa (weyl K w * (u.val * diag a * k.val))
  have eq : (v⁻¹).val * (weyl K w * u.val) * diag a =
      diag b * (l * k⁻¹).val := by
    apply mul_right_cancel (b := k.val)
    rw [mul_assoc, mul_assoc, mul_assoc, ← mul_assoc u.val, e]
    simp [mul_assoc]
  rw [e, score_eq, ← norm_mul, ← row v⁻¹ u j w hw hr, ← mul_diag_apply, eq,
    diag_mul_apply, norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (norm_le_one_of_mem_maxK (l * k⁻¹).property j r)

def region (n : ℕ) (K : Type) [NontriviallyNormedField K] [LocalFld K] : Set (MGL n K) :=
  {g | ∀ i j, i < j → score (weyl K (Equiv.swap i j) * g) j ≤ score g j}

lemma closed_region : IsClosed (region n K) := by
  simp only [region, Set.ofPred_forall]
  exact isClosed_iInter fun _ => isClosed_iInter fun j => isClosed_iInter fun _ =>
    isClosed_le ((continuous_score j).comp (continuous_const.mul continuous_id))
      (continuous_score j)

private lemma fixes {i j : Fin n} (h : i < j) (l) (hl : l > j) : (Equiv.swap i j)⁻¹ l = l := by
  simpa using Equiv.swap_apply_of_ne_of_ne (h.trans hl).ne' hl.ne'

private lemma tail_eq {i j : Fin n} (h : i < j) (g : MGL n K) (l) (hl : l > j) :
    score (weyl K (Equiv.swap i j) * g) l = score g l := by
  have le (x : MGL n K) : score x l ≤ score (weyl K (Equiv.swap i j) * x) l := by
    obtain ⟨u, a, k, rfl⟩ := iwasawa x
    rw [score_eq]
    have t := entry_le u a k l (Equiv.swap i j) (fun m hm => fixes h m (hl.trans hm)) le_rfl
    rw [fixes h l hl, (mem_unip_iff.mp u.property).2, norm_one, one_mul] at t
    exact t
  refine le_antisymm ?_ (le _)
  exact (le _).trans_eq (by rw [← mul_assoc, ← map_mul]; simp)

lemma cover (g : MGL n K) : ∃ w, weyl K w * g ∈ region n K := by
  let f (w) : Lex ((Fin n)ᵒᵈ → ℝ) := toLex (score (weyl K w * g))
  obtain ⟨w, top⟩ := Finite.exists_max f
  refine ⟨w, fun i j h => ?_⟩
  by_contra! gt
  apply (top (Equiv.swap i j * w)).not_gt
  simp only [f, map_mul, mul_assoc]
  exact ⟨j, fun l hl => (tail_eq h _ l hl).symm, gt⟩

/-- Compact unipotent box. -/
def box (n : ℕ) (K : Type) [NontriviallyNormedField K] : Set (unip n K) :=
  (Blocks.ones n).unipotentHomeomorph ⁻¹' Metric.closedBall 0 1

lemma compact_box : IsCompact (box n K) :=
  (Blocks.ones n).unipotentHomeomorph.isClosedEmbedding.isCompact_preimage
    (isCompact_closedBall ..)

lemma pivot {u : unip n K} {a} {k : maxK n K}
    (p : u.val * diag a * k.val ∈ region n K) :
    u ∈ box n K ∧ Monotone (fun i => uvol (a i)) := by
  have h {i j r} (l : i < j) (le : r ≤ j) :
      ‖u.val.val i r‖ * ‖(a r).val‖ ≤ ‖(a j).val‖ := by
    have t := (entry_le u a k j _ (fixes l) le).trans (p i j l)
    simpa [score_eq] using t
  constructor
  · unfold box
    rw [Set.mem_preimage, Metric.mem_closedBall, dist_zero_right,
      pi_norm_le_iff_of_nonneg zero_le_one]
    intro z
    apply le_of_mul_le_mul_right _ (a z.val.2).norm_pos
    rw [one_mul]
    exact h ((Blocks.ones n).upper_lt z) le_rfl
  · intro i j l
    rcases l.eq_or_lt with rfl | lt
    · exact le_rfl
    dsimp only
    rw [uvol_eq_modulus, uvol_eq_modulus, coe_modulus, coe_modulus]
    apply pow_le_pow_left₀ (norm_nonneg _)
    have t := h lt lt.le
    rwa [(mem_unip_iff.mp u.property).2, norm_one, one_mul] at t

end OAI.NumberTheory.Langlands.Arch.Pivot
