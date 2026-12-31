module

public import OAI.AlgebraicGeometry.Langlands.Stability.Residue
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import OAI.AlgebraicGeometry.Langlands.Stability.Spectral
import Mathlib.RingTheory.Valuation.Integral

/-! Preservation of values or residues in an algebraic extension. -/

@[expose] public section
noncomputable section
namespace OAI.AlgebraicGeometry.Langlands.Stability

open IntermediateField Module

variable (K L : Type) [NormedField K] [NormedField L]

/-- No new value. -/
def SameValue : Prop := ∀ x : L, ∃ c : K, ‖x‖ = ‖c‖

/-- No new residue. -/
def SameRes [NormedAlgebra K L] : Prop :=
  ∀ x : L, ‖x‖ ≤ 1 → ∃ c : K, ‖x - algebraMap K L c‖ < 1

variable [IsUltrametricDist K] [IsUltrametricDist L]

open Polynomial IsLocalRing in
lemma algClosed_res [IsAlgClosed K] : IsAlgClosed (Res K) := by
  refine IsAlgClosed.of_exists_root _ fun f hf hi ↦ ?_
  let R := ballRing K
  obtain ⟨g, rfl, hd, hg⟩ := lifts_and_natDegree_eq_and_monic (f := residue R)
    ((lifts_iff_coeff_lifts _).mpr fun n ↦ residue_surjective _) hf
  have hn : (g.map (algebraMap R K)).natDegree ≠ 0 := by
    rw [hg.natDegree_map, hd]
    exact hi.natDegree_pos.ne'
  obtain ⟨x, hx⟩ := IsAlgClosed.eval_surjective hn 0
  have hint : IsIntegral R x := ⟨g, hg, by rwa [← eval_map]⟩
  let y : R := ⟨x, (Valuation.integer.integers (valNorm K)).mem_of_integral hint⟩
  have hy : g.eval y = 0 := by
    apply (show Function.Injective (algebraMap R K) from Subtype.val_injective)
    rw [← eval_map_apply, map_zero]
    exact hx
  exact ⟨residue R y, by rw [eval_map_apply, hy, map_zero]⟩

variable {K L} [NormedAlgebra K L]

lemma sameRes_iff :
    SameRes K L ↔ Function.Surjective (algebraMap (Res K) (Res L)) := by
  constructor
  · intro h a
    obtain ⟨x, hx⟩ := exists_lift a
    exact mem_bot.mp ((hx.mem_bot K).mpr (h x hx.le))
  · intro h x hx
    obtain ⟨a, ha⟩ := lifts_of_mem hx
    exact (ha.mem_bot K).mp (mem_bot.mpr (h a))

omit [IsUltrametricDist K] in
lemma Immediate.sameValue (h : Immediate K L) : SameValue K L := by
  intro x
  by_cases hx : x = 0
  · exact ⟨0, by simp [hx]⟩
  obtain ⟨c, hc⟩ := h x hx
  exact ⟨c, by simpa using (nclose hc).symm⟩

omit [IsUltrametricDist K] [IsUltrametricDist L] in
lemma Immediate.sameRes (h : Immediate K L) : SameRes K L := by
  intro x hx
  by_cases e : x = 0
  · exact ⟨0, by simp [e]⟩
  obtain ⟨c, hc⟩ := h x e
  exact ⟨c, hc.trans_le hx⟩

omit [IsUltrametricDist K] [IsUltrametricDist L] in
lemma SameRes.matching (h : SameRes K L) {x y : L} (hx : x ≠ 0) (he : ‖x‖ = ‖y‖) :
    ∃ c : K, ‖x - c • y‖ < ‖x‖ := by
  have hp := norm_pos_iff.mpr hx
  have hy : y ≠ 0 := norm_pos_iff.mp (he ▸ hp)
  obtain ⟨c, hc⟩ := h (x / y) (by rw [norm_div, ← he, div_self hp.ne'])
  refine ⟨c, ?_⟩
  rw [div_sub' hy, norm_div, ← he, div_lt_one hp, mul_comm] at hc
  exact (Algebra.smul_def c y).symm ▸ hc

omit [IsUltrametricDist K] [IsUltrametricDist L] in
lemma immediate (v : SameValue K L) (r : SameRes K L) : Immediate K L := by
  intro x hx
  obtain ⟨y, he⟩ := v x
  obtain ⟨c, hc⟩ := r.matching hx (y := algebraMap K L y) (by simpa)
  exact ⟨c * y, by simpa [Algebra.smul_def] using hc⟩

variable (L) {F : Type} [NontriviallyNormedField F] [IsUltrametricDist F]
  [NormedAlgebra K F] [NormedAlgebra F L] [IsScalarTower K F L]

omit [IsUltrametricDist K] [IsUltrametricDist F] [IsUltrametricDist L] in
lemma SameRes.up (h : SameRes K L) : SameRes F L := by
  intro x hx
  obtain ⟨c, hc⟩ := h x hx
  rw [IsScalarTower.algebraMap_apply K F L] at hc
  exact ⟨_, hc⟩

variable [FiniteDimensional F L] [IsAlgClosed K]

lemma SameRes.extend (h : SameRes K F) : SameRes K L := by
  have : Module.Finite (Res K) (Res F) :=
    Module.Finite.of_surjective (Algebra.linearMap (Res K) (Res F)) (sameRes_iff.mp h)
  have := finite_res F L
  have : Module.Finite (Res K) (Res L) := Module.Finite.trans (Res F) _
  have := algClosed_res K
  exact sameRes_iff.mpr IsAlgClosed.algebraMap_bijective_of_isIntegral.2

omit [IsUltrametricDist K] in
lemma value_root {r : ℝ} (hr : 0 ≤ r) {n : ℕ} (hn : 0 < n) {c : K} (hc : r ^ n = ‖c‖) :
    ∃ b : K, r = ‖b‖ := by
  obtain ⟨b, rfl⟩ := IsAlgClosed.exists_pow_nat_eq c hn
  exact ⟨b, (pow_left_inj₀ hr (norm_nonneg _) hn.ne').mp (by simpa using hc)⟩

variable [CompleteSpace F]

omit [IsUltrametricDist K] [IsUltrametricDist L] [NormedAlgebra K F]
  [NormedAlgebra K L] [IsScalarTower K F L] in
lemma SameValue.extend (h : SameValue K F) : SameValue K L := by
  intro x
  obtain ⟨y, hy⟩ := pow_value F L x
  obtain ⟨c, hc⟩ := h y
  exact value_root (norm_nonneg _) finrank_pos (hy.trans hc)

lemma Immediate.extend (h : Immediate K F) : Immediate K L :=
  immediate (h.sameValue.extend L) (h.sameRes.extend L)

end OAI.AlgebraicGeometry.Langlands.Stability
