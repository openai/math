module

public import OAI.NumberTheory.BSD.C02.Tape.Base
public import Mathlib.LinearAlgebra.Matrix.Rank

@[expose] public section

noncomputable section

open Module Matrix Filter Topology

namespace OAI.NumberTheory.BSD.C02.Coord

variable {s : Scale} (X : Coord s)

def outDim (P : ∀ n, (X n → ℂ) → Prop) : ℝ :=
  limUnder divF fun n =>
    ((Fintype.card (X n) : ℝ) - finrank ℂ (Submodule.span ℂ {x | P n x})) / s.M n

private lemma subspace_bd {n} (V : Submodule ℂ (X n → ℂ)) :
    (finrank ℂ V : ℝ) ≤ Fintype.card (X n) := by
  exact_mod_cast (show finrank ℂ V ≤ Fintype.card (X n) from
    (Submodule.finrank_le _).trans_eq (finrank_fintype_fun_eq_card ..))

lemma tendsto_outDim (P : ∀ n, (X n → ℂ) → Prop) :
    Tendsto (fun n =>
      ((Fintype.card (X n) : ℝ) - finrank ℂ (Submodule.span ℂ {x | P n x})) / s.M n)
      divF (𝓝 (X.outDim P)) := by
  apply tendsto_nhds_limUnder
  let u := divUF.map fun n =>
    ((Fintype.card (X n) : ℝ) - finrank ℂ (Submodule.span ℂ {x | P n x})) / s.M n
  have hu : Set.Icc 0 (X.mult + 1) ∈ u :=
    (X.tendsto_mult.eventually (ge_mem_nhds (lt_add_one _))).mono fun n hn =>
      ⟨div_nonneg (sub_nonneg.mpr (subspace_bd _ _)) (by positivity),
        (div_le_div_of_nonneg_right (sub_le_self _ (by positivity)) (by positivity)).trans hn⟩
  obtain ⟨x, -, hx⟩ := isCompact_Icc.ultrafilter_le_nhds u (le_principal_iff.mpr hu)
  exact ⟨x, hx⟩

lemma outDim_nonneg (P : ∀ n, (X n → ℂ) → Prop) : 0 ≤ X.outDim P :=
  ge_of_tendsto' (X.tendsto_outDim P) fun n =>
    div_nonneg (sub_nonneg.mpr (subspace_bd _ _)) (by positivity)

lemma outDim_le (P : ∀ n, (X n → ℂ) → Prop) : X.outDim P ≤ X.mult :=
  le_of_tendsto_of_tendsto' (X.tendsto_outDim P) X.tendsto_mult fun _ =>
    div_le_div_of_nonneg_right (sub_le_self _ (by positivity)) (by positivity)

variable {P Q : ∀ n, (X n → ℂ) → Prop}

lemma outDim_mono (h : ∀ᶠ n in divF, ∀ x, Q n x → P n x) : X.outDim P ≤ X.outDim Q :=
  le_of_tendsto_of_tendsto (X.tendsto_outDim P) (X.tendsto_outDim Q)
    (h.mono fun _ hn => div_le_div_of_nonneg_right
      (sub_le_sub_left (Nat.cast_le.mpr (Submodule.finrank_mono (Submodule.span_mono hn))) _)
      (by positivity))

lemma outDim_congr (h : ∀ᶠ n in divF, ∀ x, P n x ↔ Q n x) : X.outDim P = X.outDim Q :=
  (X.outDim_mono (h.mono fun _ hn x => (hn x).mpr)).antisymm
    (X.outDim_mono (h.mono fun _ hn x => (hn x).mp))

lemma tendsto_outDim_submodule (A : ∀ n, Submodule ℂ (X n → ℂ))
    (h : ∀ᶠ n in divF, ∀ x, P n x ↔ x ∈ A n) :
    Tendsto (fun n => ((Fintype.card (X n) : ℝ) - finrank ℂ (A n)) / s.M n) divF
      (𝓝 (X.outDim P)) := by
  refine (X.tendsto_outDim P).congr' (h.mono fun n hn => ?_)
  show _ / _ = _ / _
  have hs : Submodule.span ℂ {x | P n x} = A n := by
    rw [show {x | P n x} = (A n : Set _) from Set.ext hn, Submodule.span_eq]
  rw [hs]

@[simp] lemma outDim_true : X.outDim (fun _ _ => True) = 0 := by
  refine tendsto_nhds_unique (X.tendsto_outDim_submodule (fun _ => ⊤) (by simp)) ?_
  simp

@[simp] lemma outDim_zero : X.outDim (fun _ x => x = 0) = X.mult := by
  refine tendsto_nhds_unique (X.tendsto_outDim_submodule (fun _ => ⊥) (by simp)) ?_
  simpa using X.tendsto_mult

variable {ι : ℕ+ → Type*}

lemma tendsto_outDim_rank (A : ∀ n, Matrix (ι n) (X n) ℂ) :
    Tendsto (fun n => ((A n).rank : ℝ) / s.M n) divF
      (𝓝 (X.outDim fun n x => A n *ᵥ x = 0)) := by
  refine (X.tendsto_outDim_submodule (fun n => (A n).mulVecLin.ker)
    (.of_forall fun _ _ => Iff.rfl)).congr (fun n => ?_)
  rw [← finrank_fintype_fun_eq_card ℂ,
    ← (A n).mulVecLin.finrank_range_add_finrank_ker, Nat.cast_add, add_sub_cancel_right]
  rfl

lemma outDim_eq_rank (A : ∀ n, Matrix (ι n) (X n) ℂ) :
    X.outDim (fun n x => A n *ᵥ x = 0) =
      limUnder divF (fun n => ((A n).rank : ℝ) / s.M n) :=
  (X.tendsto_outDim_rank A).limUnder_eq.symm

end OAI.NumberTheory.BSD.C02.Coord
