module

public import OAI.NumberTheory.Langlands.ArchGL.Block
public import OAI.NumberTheory.Langlands.ArchGL.Discrete.Rep
public import OAI.NumberTheory.Langlands.ArchIndCell
public import OAI.NumberTheory.Langlands.MGL.Binary
import OAI.NumberTheory.Langlands.ArchGL.Mira.Line
import OAI.NumberTheory.Langlands.ArchGL.Mira.Criterion
import OAI.NumberTheory.Langlands.HilbRep.Intertwines.Isometry

/-!
# Replacing the final discrete series

For GL₂ over the real field, identify a discrete series with a unitary principal series
after restriction to the mirabolic. We use the explicit discrete series realization
on L² of the real line.
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArchGL.Mira

open Langlands

open _root_.MeasureTheory Langlands.MGL Two
open scoped Matrix InnerProductSpace

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsArch K]
  (h : absDegree K = 1)

local notation "X" => Fin 1 → K

section Matrices

omit [LocalFld K] [IsArch K]

private lemma det_val (b : MGL 1 K) : (MGL.det b).val = b.val 0 0 :=
  Matrix.det_fin_one _

private lemma column_eq (x : X) : column x = upper (x 0) := by
  ext i j
  refine Fin.lastCases ?_ (fun i => ?_) i
  · rw [apply_last_of_mem_mirab (column_mem_mirab x)]
    fin_cases j <;> simp [Matrix.one_apply]
  · refine Fin.lastCases ?_ (fun j => ?_) j
    · rw [column_apply_last]
      fin_cases i; simp
    · rw [column_apply_castSucc]
      fin_cases i; fin_cases j; simp

private lemma embed_eq (b : MGL 1 K) :
    embedUL (Nat.le_succ _) b = torus (MGL.det b) := by
  ext i j
  rw [embedUL_apply]
  fin_cases i <;> fin_cases j <;> simp

end Matrices

local notation "r" => toRealC h

private lemma map_column (x : X) :
    (r).mgl (column x) = upper (r (x 0)) := by
  rw [column_eq]
  ext i j
  rw [ContinuousRingEquiv.mgl_entry]
  fin_cases i <;> fin_cases j <;> simp

private lemma map_embed (b : MGL 1 K) :
    (r).mgl (embedUL (Nat.le_succ _) b) = torus ((r).units (MGL.det b)) := by
  rw [embed_eq]
  ext i j
  rw [ContinuousRingEquiv.mgl_entry]
  fin_cases i <;> fin_cases j <;> simp

open Discrete

abbrev waveRep (k : ℕ) (χ : LocalChar K) : HilbRep (MGL 2 K) :=
  ((rep k).comp (toRealC h).mgl.toMonoidHom (toRealC h).mgl.continuous).detTwist χ

variable (k : ℕ) (χ : LocalChar K)

private lemma wave_mir (x : X) (b : MGL 1 K) (v : H) :
    (waveRep h k χ).ρ (column x * embedUL (Nat.le_succ _) b) v =
      (χ (MGL.det b) : ℂ) • mir ((r).units (MGL.det b)) (r (x 0)) v := by
  change (χ (MGL.det _) : ℂ) • (rep k).ρ ((r).mgl _) v = _
  rw [map_mul, det_column, det_embedUL, one_mul, map_mul, map_column, map_embed, rho_mir]

private lemma wave_irred : ((waveRep h k χ).res (mirab 2 K)).Irred := by
  have : Nontrivial ((waveRep h k χ).res (mirab 2 K)) := (Discrete.irred k).1
  refine irred_iff.mpr (fun v w hw ho => ?_)
  by_contra hv
  apply hw
  apply zero_of_orthog hv
  intro a t
  obtain ⟨a, rfl⟩ := (r).units.surjective a
  obtain ⟨t, rfl⟩ := (r).surjective t
  let b := scalar (Fin 1) a
  let x : X := fun _ => t
  specialize ho ⟨_, (mirab 2 K).mul_mem (column_mem_mirab x)
    (embedUL_mem_mirab (Nat.le_succ _) b (Nat.lt_succ_self 1))⟩
  change ⟪w, (waveRep h k χ).ρ (column x * embedUL (Nat.le_succ _) b) v⟫_ℂ = 0 at ho
  have e : MGL.det b = a := by simp [b]
  rw [wave_mir, inner_smul_right, e] at ho
  exact (mul_eq_zero.mp ho).resolve_left (χ a).ne_zero

variable [NormedAlgebra ℝ K]

private lemma real_smul (t : ℝ) (x : K) : r (t • x) = t * r x := by
  rw [Algebra.smul_def, algebraMap_real, map_mul]
  change (toReal h) (realHom K t) * _ = _
  rw [← toReal_symm h, RingEquiv.apply_symm_apply]

private lemma pairing :
    ∃ B : (X) →ₗ[ℝ] ℝ →ₗ[ℝ] ℝ, B.IsPerfPair ∧
      (∀ x y, (Real.fourierChar (-B x y) : ℂ) =
        Complex.exp (Complex.I * r (x 0) * y)) ∧
      ∀ b : MGL 1 K, ∃ C : ℝ ≃L[ℝ] ℝ,
        (∀ y, C y = ((r).units (MGL.det b) : ℝ) * y) ∧
        ∀ x y, B (b⁻¹.val *ᵥ x) (C y) = B x y := by
  have hn : 2 * Real.pi ≠ 0 := by positivity
  let B : (X) →ₗ[ℝ] ℝ →ₗ[ℝ] ℝ := LinearMap.mk₂ ℝ
      (fun x y => -(r (x 0) * y / (2 * Real.pi)))
      (by intros; rw [Pi.add_apply, map_add]; ring)
      (by intros; rw [Pi.smul_apply, real_smul, smul_eq_mul]; ring)
      (by intros; ring)
      (by intros; simp only [smul_eq_mul]; ring)
  refine ⟨B, ?_, ?_, ?_⟩
  · apply LinearMap.IsPerfPair.of_injective'
    · apply (injective_iff_map_eq_zero B).mpr
      intro x hx
      funext i
      have hx' := DFunLike.congr_fun hx 1
      change -(r (x 0) * 1 / _) = 0 at hx'
      rw [neg_eq_zero, mul_one, div_eq_zero_iff] at hx'
      fin_cases i
      apply (r).injective
      simpa using hx'.resolve_right hn
    · apply (injective_iff_map_eq_zero _).mpr
      intro y hy
      have hy' := DFunLike.congr_fun hy (fun _ => 1)
      change -(r 1 * y / _) = 0 at hy'
      rw [neg_eq_zero, map_one, one_mul, div_eq_zero_iff] at hy'
      exact hy'.resolve_right hn
  · intro x y
    rw [Real.fourierChar_apply]
    congr 1
    change (↑(2 * Real.pi * -(-(r (x 0) * y / (2 * Real.pi)))) : ℂ) * _ = _
    rw [neg_neg, mul_div_cancel₀ _ hn, Complex.ofReal_mul]
    ring
  · intro b
    let d := (r).units (MGL.det b)
    let C := ContinuousLinearEquiv.unitsEquivAut ℝ d
    have e (y) : C y = (d : ℝ) * y :=
      (ContinuousLinearEquiv.unitsEquivAut_apply d y).trans (mul_comm ..)
    refine ⟨C, e, fun x y => ?_⟩
    have hx : r ((b⁻¹.val *ᵥ x) 0) = (d : ℝ)⁻¹ * r (x 0) := by
      have e1 : (b⁻¹.val *ᵥ x) 0 = (MGL.det b : K)⁻¹ * x 0 := by
        rw [← Units.val_inv_eq_inv_val, ← map_inv, det_val]
        simp [Matrix.mulVec, dotProduct]
      rw [e1, map_mul, map_inv₀]
      rfl
    change -(_ * _ / _) = -(_ * _ / _)
    rw [hx, e, mul_mul_mul_comm, inv_mul_cancel₀ d.ne_zero, one_mul]

omit [NormedAlgebra ℝ K] in
private lemma match_wave (hχ : χ.IsUnitary) (x : X) (b : MGL 1 K)
    (v w : H) (hn : ‖w‖ = ‖v‖) {d : ℝ} (hd : 0 < d)
    (he : ∀ᵐ y ∂volume, w y =
      (d : ℂ) * Complex.exp (Complex.I * r (x 0) * y) *
        ((χ (MGL.det b) : ℂ) * v (((r).units (MGL.det b) : ℝ) * y))) :
    w = (waveRep h k χ).ρ (column x * embedUL (Nat.le_succ _) b) v := by
  let z := (waveRep h k χ).ρ (column x * embedUL (Nat.le_succ _) b) v
  have hu : (waveRep h k χ).Unitary :=
    ((unitary k).comp _ _).detTwist _ hχ
  have hz : ‖z‖ = ‖w‖ := (hu _ v).trans hn.symm
  let a := (r).units (MGL.det b)
  let t := Real.sqrt |(a : ℝ)|
  have ht : 0 < t := Real.sqrt_pos.mpr (abs_pos.mpr a.ne_zero)
  have hw : (t : ℂ) • w = (d : ℂ) • z := by
    unfold z
    rw [wave_mir, smul_smul]
    apply Lp.ext
    filter_upwards [Lp.coeFn_smul (t : ℂ) w,
      Lp.coeFn_smul ((d : ℂ) * χ (MGL.det b)) (mir a (r (x 0)) v),
      coe_mir a (r (x 0)) v, he] with y hy hy' hm he'
    rw [hy, hy', Pi.smul_apply, Pi.smul_apply, he', hm, factor]
    simp only [smul_eq_mul, t, a]
    ring
  change w = z
  by_cases h0 : ‖w‖ = 0
  · exact (norm_eq_zero.mp h0).trans (norm_eq_zero.mp (hz.trans h0)).symm
  have ht' := congrArg norm hw
  rw [norm_smul, norm_smul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg ht.le,
    Real.norm_of_nonneg hd.le, hz] at ht'
  rw [mul_right_cancel₀ h0 ht'] at hw
  exact smul_right_injective _ (Complex.ofReal_ne_zero.mpr hd.ne') hw

local notation "shape₂" => Blocks.bin 1 1 rfl

theorem mirab_iso_wave [FiniteDimensional ℝ K] [HasArchCell] (hχ : χ.IsUnitary)
    {τ : HilbRep (∀ i, MGL ((shape₂).size i) K)} (hu : τ.Unitary)
    (he : ∃ e : τ ≃ₗᵢ[ℂ] line χ, ∀ b v,
      e (τ.ρ (pairEquiv 1 1 rfl (b, 1)) v) = (line χ).ρ b (e v)) :
    (((shape₂).lowerInd τ).res (mirab 2 K)).IsIso ((waveRep h k χ).res (mirab 2 K)) := by
  borelize K
  let σ := (shape₂).lowerInd τ
  have hus : σ.Unitary := IndSpec.ind_unitary hu
  have : Nontrivial (σ.res (mirab 2 K)) := by
    have : Nontrivial (line χ) := (ArchGL.line_irred χ).1
    have : Nontrivial τ := he.choose.symm.injective.nontrivial
    exact ((shape₂).cellProps K).nontrivial τ
  obtain ⟨B, _, hB, hC⟩ := pairing h
  obtain ⟨T, hT⟩ := frequency_model hu he B volume
  let T' : σ.res (mirab 2 K) →ₗᵢ[ℂ] (waveRep h k χ).res (mirab 2 K) := T
  refine HilbRep.Intertwines.isIso_of_isometry (e := T') ?_ (wave_irred h k χ)
  intro g v
  change T (σ.ρ g.val v) = (waveRep h k χ).ρ g.val (T v)
  rw [← mirab_decomp g]
  obtain ⟨C, hC', had⟩ := hC (mirabProj g)
  obtain ⟨d, hd, ht⟩ := hT _ C had
  refine match_wave h k χ hχ _ _ (T v) _ ?_ hd ?_
  · exact (T.norm_map _).trans ((hus _ _).trans (T.norm_map _).symm)
  · filter_upwards [ht (lastCol g.val) v] with y hy
    rw [hB, hC'] at hy
    exact hy

end OAI.NumberTheory.Langlands.ArchGL.Mira
