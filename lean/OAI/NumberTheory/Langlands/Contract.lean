module

public import OAI.NumberTheory.Langlands.CongruenceBlocks
import OAI.NumberTheory.Langlands.ParabolicTop

/-!
# Contraction of compact subsets

Diagonal conjugation sends a compact subset of a unipotent radical into
arbitrarily deep congruence subgroups, for a large enough gap across blocks.
In particular radicals are ind-compact.
-/

public section

open Topology Filter

namespace OAI.NumberTheory.Langlands

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
  {n : ℕ} {ι : Type} [Fintype ι] [LinearOrder ι]

namespace MGL

/-- A compact subset with any given shape of possible nonzero entries. -/
lemma contract_compact {S : Set (MGL n K)} (hc : IsCompact S)
    (hd : ∀ g ∈ S, ‖(det g : K)‖ = 1)
    (p : Fin n → Fin n → Prop)
    (hs : ∀ g ∈ S, ∀ i j, (g.val - 1) i j ≠ 0 → p i j)
    (m : ℕ) :
    ∃ l : ℕ, ∀ a : Fin n → Kˣ,
      (∀ i j, p i j → ‖(a i : K)‖ ≤ ‖(uniformizer K : K)‖ ^ l * ‖(a j : K)‖) →
      ∀ g ∈ S, diag a * g * (diag a)⁻¹ ∈ congrK n K m := by
  let f (g : MGL n K) (i j : Fin n) := (g.val - 1) i j
  have hf : Continuous f :=
    continuous_pi fun _ ↦ continuous_pi fun _ ↦ by unfold f; fun_prop
  obtain ⟨C, hC⟩ := hc.exists_bound_of_continuousOn hf.continuousOn
  have h : Tendsto (fun l : ℕ ↦ ‖(uniformizer K : K)‖ ^ l * C) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _)
      (norm_uniformizer_lt_one K)).mul_const C
  obtain ⟨l, hl⟩ := (h.eventually (ge_mem_nhds
    (pow_pos (norm_pos_iff.mpr (uniformizer K).ne_zero) m))).exists
  refine ⟨l, fun a ha g hg ↦ diag_conj_mem_congrK (hd g hg) a (fun i j he ↦ ?_)⟩
  exact le_trans (mul_le_mul ((div_le_iff₀ (norm_pos_iff.mpr (a j).ne_zero)).mpr
    (ha i j (hs g hg i j he))) ((norm_le_pi_norm (f g i) j).trans
      ((norm_le_pi_norm (f g) i).trans (hC g hg))) (norm_nonneg _) (by positivity)) hl

lemma exists_compact_open_of_contract {U : Subgroup (MGL n K)}
    (hu : IsClosed (U : Set (MGL n K))) {S : Set U}
    {g : MGL n K} {m : ℕ}
    (h : ∀ u ∈ S, g * u.val * g⁻¹ ∈ congrK n K m) :
    ∃ H : Subgroup U, S ⊆ H ∧ IsCompact (H : Set U) ∧ IsOpen (H : Set U) := by
  let f := (MulAut.conj g).toMonoidHom.comp U.subtype
  have hf : IsClosedEmbedding f :=
    ((Homeomorph.mulLeft g).trans
      (Homeomorph.mulRight g⁻¹)).isClosedEmbedding.comp hu.isClosedEmbedding_subtypeVal
  exact ⟨(congrK n K m).comap f, fun u hu ↦ h u hu,
    hf.isCompact_preimage (isCompact_congrK ..), (isOpen_congrK ..).preimage hf.continuous⟩

lemma exists_gaps (l : ℕ) :
    ∃ a : ι → Kˣ, ∀ i j, i < j →
      ‖(a i : K)‖ ≤ ‖(uniformizer K : K)‖ ^ l * ‖(a j : K)‖ := by
  let e := (Fintype.orderIsoFinOfCardEq ιᵒᵈ rfl).symm
  refine ⟨fun i ↦ uniformizer K ^ (l * (e i).val), fun i j hij ↦ ?_⟩
  have he : (e j).val < (e i).val := e.strictMono hij
  rw [Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val, norm_pow, norm_pow, ← pow_add]
  exact pow_le_pow_of_le_one (norm_nonneg _) (norm_uniformizer_lt_one K).le
    (by simpa [add_mul, mul_add, add_comm] using Nat.mul_le_mul_left l he)

end MGL

namespace Blocks

open MGL

variable (s : Blocks n ι)

lemma contract_compact (m : ℕ) {S : Set (s.unipotent K)} (h : IsCompact S) :
    ∃ l : ℕ, ∀ a : Fin n → Kˣ,
      (∀ i j, s.idx i < s.idx j →
        ‖(a i : K)‖ ≤ ‖(uniformizer K : K)‖ ^ l * ‖(a j : K)‖) →
      ∀ u ∈ S, diag a * u.val * (diag a)⁻¹ ∈ congrK n K m := by
  refine Exists.imp ?_ (MGL.contract_compact (h.image continuous_subtype_val) ?_
    (fun i j ↦ s.idx i < s.idx j) ?_ m)
  · exact fun _ hl a ha u hu ↦ hl a ha _ ⟨u, hu, rfl⟩
  · rintro _ ⟨u, -, rfl⟩
    rw [s.det_of_mem_unipotent u.prop, Units.val_one, norm_one]
  · rintro _ ⟨u, -, rfl⟩ i j he
    refine lt_of_not_ge (fun hn ↦ he ?_)
    rw [Matrix.sub_apply, s.mem_unipotent.mp u.prop hn, sub_self]

lemma exists_compact_open {S : Set (s.unipotent K)} (h : IsCompact S) :
    ∃ H : Subgroup (s.unipotent K), S ⊆ H ∧ IsCompact H.carrier ∧ IsOpen H.carrier := by
  obtain ⟨l, hl⟩ := s.contract_compact 0 h
  obtain ⟨a, ha⟩ := exists_gaps (K := K) (ι := ι) l
  exact exists_compact_open_of_contract s.isClosed_unipotent
    (hl (fun i ↦ a (s.idx i)) (fun i j hij ↦ ha _ _ hij))

lemma contract_compact_lower (m : ℕ) {S : Set (s.lowerUnipotent K)} (h : IsCompact S) :
    ∃ l : ℕ, ∀ a : Fin n → Kˣ,
      (∀ i j, s.idx j < s.idx i →
        ‖(a i : K)‖ ≤ ‖(uniformizer K : K)‖ ^ l * ‖(a j : K)‖) →
      ∀ u ∈ S, diag a * u.val * (diag a)⁻¹ ∈ congrK n K m := by
  refine Exists.imp ?_ (MGL.contract_compact (h.image continuous_subtype_val) ?_
    (fun i j ↦ s.idx j < s.idx i) ?_ m)
  · exact fun _ hl a ha u hu ↦ hl a ha _ ⟨u, hu, rfl⟩
  · rintro _ ⟨u, -, rfl⟩
    have e : det u.val = det (transpose u.val) :=
      Units.ext (Matrix.det_transpose _).symm
    rw [e, s.det_of_mem_unipotent (s.mem_lowerUnipotent_iff_transpose.mp u.prop),
      Units.val_one, norm_one]
  · rintro _ ⟨u, -, rfl⟩ i j he
    refine lt_of_not_ge (fun hn ↦ he ?_)
    have hu := s.mem_unipotent.mp (s.mem_lowerUnipotent_iff_transpose.mp u.prop) hn
    simpa [sub_eq_zero, Matrix.one_apply, @eq_comm _ j i] using hu

lemma exists_compact_open_lower {S : Set (s.lowerUnipotent K)} (h : IsCompact S) :
    ∃ H : Subgroup (s.lowerUnipotent K), S ⊆ H ∧ IsCompact H.carrier ∧ IsOpen H.carrier := by
  obtain ⟨l, hl⟩ := s.contract_compact_lower 0 h
  obtain ⟨a, ha⟩ := exists_gaps (K := K) (ι := ιᵒᵈ) l
  exact exists_compact_open_of_contract s.isClosed_lowerUnipotent
    (hl (fun i ↦ a (s.idx i)) (fun i j hij ↦ ha _ _ hij))

end Blocks
end OAI.NumberTheory.Langlands
