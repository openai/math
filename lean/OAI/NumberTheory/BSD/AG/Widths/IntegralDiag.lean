module

public import OAI.NumberTheory.BSD.AG.Widths.Square

/-!
# Clearing denominators in width diagonalization
-/

@[expose] public section

set_option autoImplicit false
noncomputable section

open scoped ComplexOrder

namespace OAI.NumberTheory.BSD

open FMat

set_option maxSynthPendingDepth 4

variable {W A B : Width} {x y : MarkRow} {I J : Scope}
variable {s t : Bool} {c : Color}
variable {i j k : Axis}

namespace WidthElim

/-- Diagonalization by integral substitutions, only inverse up to
a positive multiple. The diagonal entries are integral too. -/
structure Cleared (J : Scope) (W A B : Width) (n : ℕ) : Prop where
  pos : 0 < n
  fwd : A.In J
  bwd : B.In J
  ag : AGSubst false false A
  ag' : AGSubst false false B
  real : RealMatrix W → RealMatrix A
  real' : RealMatrix W → RealMatrix B
  mul : A * B = n • projW J
  rev : B * A = n • projW J
  diag : Diagonal (pullW A W)
  raw : RawWidth false (pullW A W)

lemma cleared (hr : RatBlock W) (hw : star W = W) (hs : W.In J) :
    ∃ A B n, Cleared J W A B n := by
  have w : BlockWidth W := ⟨hr.toBlock, hw⟩
  obtain ⟨A, B, p, d⟩ := diagonalize w hs
  have a := p.fwd.rat hr
  have b := p.bwd.rat hr
  have ea := a.eventually_agSubst
  have eb := b.eventually_agSubst
  have ed := (hr.pullW a).eventually_agWidth (w.pullW p.fwd.block).herm
  obtain ⟨k, ka, kb, kd⟩ := (ea.and (eb.and ed)).exists
  refine ⟨_, _, (k:ℕ) ^ 2, pow_pos k.pos _, p.fwd.supp.smul _, p.bwd.supp.smul _, ka, kb,
    fun h => (p.fwd.real h).nsmul _, fun h => (p.bwd.real h).nsmul _, ?_, ?_, ?_, ?_⟩
  · rw [smul_mul_assoc, mul_smul_comm, p.mul, smul_smul, sq]
  · rw [smul_mul_assoc, mul_smul_comm, p.rev, smul_smul, sq]
  · intro i j ne
    rw [pullW_nsmul, FMat.smul_apply, d ne, smul_zero]
  · rw [pullW_nsmul, sq, mul_smul]
    exact kd.toRawWidth.nsmul _

namespace Cleared

variable {n : ℕ}

lemma left_inv (p : Cleared J W A B n) : ((n : ℝ)⁻¹ • B) * A = projW J := by
  rw [smul_mul_assoc, p.rev, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
    inv_mul_cancel₀ (by exact_mod_cast p.pos.ne'), one_smul]

lemma right_inv (p : Cleared J W A B n) : A * ((n : ℝ)⁻¹ • B) = projW J := by
  rw [mul_smul_comm, p.mul, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
    inv_mul_cancel₀ (by exact_mod_cast p.pos.ne'), one_smul]

lemma pd (p : Cleared J W A B n) (h : W.PD J) : (pullW A W).PD J :=
  h.pullW p.fwd p.left_inv

lemma diag_nonneg_iff (p : Cleared J W A B n) (hs : W.In J) :
    (∀ i ∈ J, 0 ≤ pullW A W i i) ↔ 0 ≤ W := by
  refine ⟨fun h => ?_, fun h i _ => (FMat.nonneg_iff.mp (pullW_nonneg A h)).diag_nonneg i⟩
  have hp : 0 ≤ pullW A W := by
    rw [p.diag.eq_diag p.fwd.2.pullW]
    exact (PSD.diag h).nonneg
  have h' := pullW_nonneg ((n : ℝ)⁻¹ • B) hp
  rwa [pullW_pullW, p.right_inv, hs.pullW_proj] at h'

lemma diag_nat (p : Cleared J W A B n) (hp : 0 ≤ W) :
    ∃ u : Axis → ℕ, (∀ i, pullW A W i i = (u i : ℂ)) ∧
      pullW A W = ∑ i ∈ J, u i • i.sq := by
  have hd (i : Axis) :=
    nonneg_mem_ZI (p.raw.int rfl rfl) ((FMat.nonneg_iff.mp (pullW_nonneg A hp)).diag_nonneg i)
  choose u hu using hd
  refine ⟨u, hu, (p.diag.eq_diag p.fwd.2.pullW).trans ?_⟩
  simp_rw [diag_eq_sum_sq, hu, Nat.cast_smul_eq_nsmul]

end Cleared
end WidthElim

open WidthElim

lemma RatBlock.exists_diag (hr : RatBlock W) (hp : W.PD J) :
    ∃ A B : Width, A.In J ∧ B.In J ∧ AGSubst false false A ∧ AGSubst false false B ∧
      (∃ n : ℕ, 0 < n ∧ A * B = n • projW J) ∧
      ∃ u : Axis → ℕ, (∀ i ∈ J, 0 < u i) ∧ BSD.pullW A W = ∑ i ∈ J, u i • outer i.row := by
  obtain ⟨A, B, n, p⟩ := cleared hr hp.star_eq hp.1
  obtain ⟨u, e, g⟩ := p.diag_nat hp.nonneg
  refine ⟨A, B, p.fwd, p.bwd, p.ag, p.ag', ⟨n, p.pos, p.mul⟩, u, ?_, g⟩
  intro i hi
  exact Nat.pos_of_ne_zero (fun z => ((p.pd hp).diag_pos hi).ne' (by rw [e, z, Nat.cast_zero]))

lemma RatBlock.exists_multiple (hr : RatBlock W) (hs : W.In J) (hp : 0 ≤ W) :
    ∃ m : ℕ, 0 < m ∧ ∃ (n : ℕ) (x : Fin n → MarkRow),
      (∀ k, (∃ c, AGRow false c (x k)) ∧ (x k).support ⊆ J ∧
        (RealMatrix W → ∀ i, (x k i).im = 0)) ∧
      m • W = ∑ k, outer (x k) := by
  obtain ⟨A, B, m, p⟩ := cleared hr (FMat.nonneg_iff.mp hp).star_eq hs
  obtain ⟨u, -, eq⟩ := p.diag_nat hp
  let e := (Fintype.equivFin ((i : J) × Fin (u i))).symm
  refine ⟨m ^ 2, pow_pos p.pos _, _, fun k => B.rf (e k).1, ?_, ?_⟩
  · exact fun k => ⟨⟨_, p.ag'.rf _⟩, p.bwd.2.support_rf _, fun h i => p.real' h _ _⟩
  · calc
      _ = BSD.pullW B (BSD.pullW A W) := by
        rw [pullW_pullW, p.mul, pullW_nsmul, hs.pullW_proj]
      _ = ∑ i ∈ J, u i • outer (B.rf i) := by
        simp_rw [eq, pullW_sum, pullW_smul, pullW_sq]
      _ = ∑ k : (i : J) × Fin (u i), outer (B.rf k.1) := by
        rw [Fintype.sum_sigma, ← Finset.sum_attach]
        simp
      _ = _ := (e.sum_comp (fun k => outer (B.rf k.1))).symm

end OAI.NumberTheory.BSD
