module

public import OAI.NumberTheory.Langlands.ArchIndCell
public import OAI.NumberTheory.Langlands.MGL.Binary
public import OAI.NumberTheory.Langlands.HilbRepCore
public import OAI.Analysis.Langlands.PairedFourierCoordinates
import OAI.NumberTheory.Langlands.ArchGL.Mira.Cell
import OAI.NumberTheory.Langlands.ArchGL.Mira.Criterion
import OAI.NumberTheory.Langlands.ArchGL.Mira.Fourier
import OAI.NumberTheory.Langlands.MGL.BinaryTop

/-!
# Mirabolic model when inducing with a final line

In the open-cell model the column group acts by translations. Fourier analysis on the column
space and the irreducibility criterion apply.
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArchGL.Mira

open _root_.MeasureTheory MGL
open scoped Matrix

variable {n : ℕ} {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsArch K]

local notation "s" => Blocks.bin n 1 rfl
local notation "N" => Blocks.unipotent s K

private def col : (Fin n → K) ≃ₜ N where
  toFun x := ⟨column x, rad₂_mem_unipotent ..⟩
  invFun g := lastCol g.val
  left_inv := lastCol_column
  right_inv g := Subtype.ext (by
    change column _ = _
    rw [column, ← slice_eq_replicateCol, rad₂_slice _ g.property])
  continuous_toFun := continuous_column.subtype_mk _
  continuous_invFun := continuous_lastCol.comp continuous_subtype_val

variable [MeasurableSpace K] [BorelSpace K]
local notation "X" => Fin n → K

omit [IsArch K] in
private lemma col_haar (ν : Measure N) [ν.IsHaarMeasure] :
    (ν.map col.symm).IsAddHaarMeasure := by
  let e : (X) ≃ₜ N := col
  have h (a b) : e (a+b) = e a * e b := Subtype.ext (column_add ..)
  change (ν.map e.symm).IsAddHaarMeasure
  refine {
    map_add_left_eq_self := fun a => ?_
    lt_top_of_isCompact := fun {k} hk => by
      rw [Measure.map_apply e.symm.measurable hk.measurableSet]
      exact (e.symm.isCompact_preimage.mpr hk).measure_lt_top
    open_pos := fun k hk hn => by
      rw [Measure.map_apply e.symm.measurable hk.measurableSet]
      exact ((hk.preimage e.symm.continuous).measure_pos ν
        (hn.preimage e.symm.surjective)).ne' }
  have he : (a+·) ∘ e.symm = e.symm ∘ (e a * ·) := by
    ext g : 1
    apply e.injective
    simp [h]
  rw [Measure.map_map (measurable_const_add a) e.symm.measurable, he,
    ← Measure.map_map e.symm.measurable (measurable_const_mul _),
    map_mul_left_eq_self]

variable [NormedAlgebra ℝ K] [FiniteDimensional ℝ K]
local notation "H" => MGL n K

private def pull (b : H) : (X) ≃L[ℝ] (X) where
  toFun x := b⁻¹.val *ᵥ x
  invFun x := b.val *ᵥ x
  left_inv x := by simp [Matrix.mulVec_mulVec]
  right_inv x := by simp [Matrix.mulVec_mulVec]
  map_add' _ _ := Matrix.mulVec_add ..
  map_smul' _ _ := Matrix.mulVec_smul ..
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

variable [HasArchCell]
  {τ : HilbRep (∀ i, MGL ((Blocks.bin n 1 rfl).size i) K)}
  {σ : HilbRep (MGL n K)}
  (hu : τ.Unitary)
  (he : ∃ e : τ ≃ₗᵢ[ℂ] σ, ∀ b v, e (τ.ρ (pairEquiv n 1 rfl (b, 1)) v) = σ.ρ b (e v))

local notation "π" => Blocks.lowerInd s τ
local notation "D" => Blocks.lowerSpec s K

include hu he

private lemma column_model :
    ∃ μ : Measure (X), μ.IsAddHaarMeasure ∧
      ∃ T : π ≃ₗᵢ[ℂ] Lp σ 2 μ, ∀ b : H, ∃ d : ℝ, 0 < d ∧ ∀ a v, ∀ᵐ x ∂μ,
        T ((π).ρ (column a * embedUL (Nat.le_succ n) b) v) x =
          (d : ℂ) • σ.ρ b (T v (pull b (x+a))) := by
  obtain ⟨e, hb⟩ := he
  have hc := (s).cellProps K
  obtain ⟨ν, hν, hm⟩ := hc.measure
  let μ := ν.map col.symm
  have hμ : μ.IsAddHaarMeasure := col_haar ν
  have hmap : μ.map col = ν := by
    rw [Measure.map_map col.measurable col.symm.measurable]
    simp
  obtain ⟨T, hT⟩ := exists_cell_model μ hc hu col e (hmap.symm ▸ hm)
  refine ⟨μ, hμ, T, fun b => ?_⟩
  let l := pairEquiv n 1 rfl (b, 1)
  let p := (⟨(s).block l, (s).block_mem_lower l⟩ : (s).lower K)
  have hp : (D).proj p = l := (s).lowerProj_block l
  refine ⟨(D).half p, inv_pos.mpr (Real.sqrt_pos.mpr ((s).delta_pos ..)), fun a v => ?_⟩
  have hpx (x) : (col x).val * (column a * embedUL (Nat.le_succ n) b) =
      (D).emb p * (col (pull b (x+a))).val := by
    have e1 : (D).emb p = embedUL (Nat.le_succ n) b :=
      (embedUL_eq_block₂ _ _ (show n+1=n+1 from rfl)).symm
    rw [e1]
    change column x * _ = _ * column (b⁻¹.val *ᵥ (x+a))
    rw [embedUL_mul_column, Matrix.mulVec_mulVec, b.mul_inv, Matrix.one_mulVec,
        ← mul_assoc, column_add]
  induction v using ((D).compactModel τ).dense.induction_on with
  | hp =>
    exact closed_rel T (fun v => T ((π).ρ _ v)) T.continuous (by fun_prop)
      (ae_affine μ (pull b) a) (fun _ z => ((D).half p : ℂ) • σ.ρ b z) (by fun_prop)
  | ih f =>
    rw [← (D).encode_shift]
    filter_upwards [hT ((D).shift τ _ f), (ae_affine μ (pull b) a).eventually (hT f)] with x hx hy
    rw [hx, hy, (D).shift_apply, hpx, f.property.2, hp, map_smul]
    exact congrArg _ (hb _ _)

lemma frequency_model {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
    (B : (X) →ₗ[ℝ] F →ₗ[ℝ] ℝ) [B.IsPerfPair] (ν : Measure F) [ν.IsAddHaarMeasure] :
    ∃ T : π →ₗᵢ[ℂ] Lp σ 2 ν, ∀ (b : H) (C : F ≃L[ℝ] F),
      (∀ x y, B (b⁻¹.val *ᵥ x) (C y) = B x y) →
      ∃ d : ℝ, 0 < d ∧ ∀ a v, ∀ᵐ y ∂ν,
        T ((π).ρ (column a * embedUL (Nat.le_succ n) b) v) y =
          ((d : ℂ) * Real.fourierChar (-B a y)) • σ.ρ b (T v (C y)) := by
  obtain ⟨μ, _, T, hT⟩ := column_model hu he
  obtain ⟨S, hS⟩ := exists_fourier_affine μ ν σ B
  refine ⟨S.comp T.toLinearIsometry, fun b C hB => ?_⟩
  obtain ⟨c, hc, ht⟩ := hT b
  obtain ⟨d, hd, hs⟩ := hS (pull b) C hB
  refine ⟨c*d, mul_pos hc hd, fun a v => ?_⟩
  let g := column a * embedUL (Nat.le_succ n) b
  specialize hs a ((c : ℂ) • σ.ρ b) (fun f => T ((π).ρ g (T.symm f))) (by fun_prop)
    (fun f => by
      obtain ⟨f, rfl⟩ := T.surjective f
      rw [T.symm_apply_apply]; exact ht _ _) (T v)
  rw [T.symm_apply_apply] at hs
  simp only [Complex.ofReal_mul, mul_assoc]
  filter_upwards [hs] with y hy
  rw [smul_apply, smul_comm, smul_smul] at hy
  exact hy

private def push (b : H) : (X) ≃L[ℝ] (X) where
  toFun y := y ᵥ* b.val
  invFun y := y ᵥ* b⁻¹.val
  left_inv y := by simp [Matrix.vecMul_vecMul]
  right_inv y := by simp [Matrix.vecMul_vecMul]
  map_add' _ _ := Matrix.add_vecMul ..
  map_smul' _ _ := Matrix.smul_vecMul ..
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

omit hu he [HasArchCell] [LocalFld K] [IsArch K] [MeasurableSpace K] [BorelSpace K] in
private lemma exists_row_pairing :
    ∃ B : (X) →ₗ[ℝ] (X) →ₗ[ℝ] ℝ, B.IsPerfPair ∧
      ∀ (b : H) x y, B (b⁻¹.val *ᵥ x) (push b y) = B x y := by
  obtain ⟨ℓ, hℓ⟩ := Module.Projective.exists_dual_eq_one ℝ (one_ne_zero (α := K))
  let B : (X) →ₗ[ℝ] (X) →ₗ[ℝ] ℝ := LinearMap.mk₂ ℝ (fun x y => ℓ (y ⬝ᵥ x))
    (by intros; rw [dotProduct_add, map_add])
    (by intros; rw [dotProduct_smul, map_smul])
    (by intros; rw [add_dotProduct, map_add])
    (by intros; rw [smul_dotProduct, map_smul])
  refine ⟨B, ?_, ?_⟩
  · have hi : Function.Injective B := by
      apply (injective_iff_map_eq_zero B).mpr
      intro x hx
      funext i
      by_contra hn
      have h := DFunLike.congr_fun hx (Pi.single i (x i)⁻¹)
      change ℓ (Pi.single i (x i)⁻¹ ⬝ᵥ x) = 0 at h
      rw [single_dotProduct, inv_mul_cancel₀ hn, hℓ] at h
      exact one_ne_zero h
    apply LinearMap.IsPerfPair.of_injective hi
    have hs : B.flip = B :=
      LinearMap.ext fun x => LinearMap.ext fun y => congrArg ℓ (dotProduct_comm ..)
    rwa [hs]
  · intro b x y
    change ℓ (y ᵥ* b.val ⬝ᵥ (b⁻¹.val *ᵥ x)) = ℓ (y ⬝ᵥ x)
    rw [← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, b.mul_inv, Matrix.one_mulVec]

lemma line_irred (hus : σ.Unitary) (hi : (σ.res (mirab n K)).Irred) :
    ((π).res (mirab (n+1) K)).Irred := by
  obtain ⟨B, hB, h⟩ := exists_row_pairing (K := K) (n := n)
  obtain ⟨T, hT⟩ := frequency_model hu he B Measure.addHaar
  have : Nontrivial ((π).res (mirab (n+1) K)) := by
    have : Nontrivial σ := hi.1
    have : Nontrivial τ := he.choose.symm.injective.nontrivial
    exact ((s).cellProps K).nontrivial τ
  apply criterion («π» := (π).res (mirab (n+1) K)) hus hi
    T (fun a y => Real.fourierChar (-B a y))
  · simp
  · exact fun f => ae_zero _ B
  · intro b a
    obtain ⟨d, hd, ht⟩ := hT b (push b) (h b)
    exact ⟨⟨_, (mirab (n+1) K).mul_mem (column_mem_mirab a)
      (embedUL_mem_mirab _ b (Nat.lt_succ_self n))⟩, d, by exact_mod_cast hd.ne', ht a⟩

end OAI.NumberTheory.Langlands.ArchGL.Mira
