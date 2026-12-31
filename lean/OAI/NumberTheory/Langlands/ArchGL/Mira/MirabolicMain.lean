module

public import OAI.NumberTheory.Langlands.ArchGL.BinaryInd
public import OAI.NumberTheory.Langlands.ArchGL.Mira.Plane
import OAI.NumberTheory.Langlands.ArchGL.Mira.Line
import OAI.NumberTheory.Langlands.ArchGL.Mira.Cell
import OAI.NumberTheory.Langlands.ParabolicTop
import OAI.NumberTheory.Langlands.HilbRep.TensorOps
import OAI.NumberTheory.Langlands.OpsBasic

/-!
# Irreducibility on the mirabolic
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArchGL.Mira

open Langlands

open Langlands.MGL

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsArch K]
  {a b n : ℕ}

abbrev pair (σ : Rep K a) (τ : Rep K b) :=
  HilbRep.tensor (binParts rfl σ τ)

open Langlands.HilbRep

omit [IsArch K] in
private lemma pair_unitary {σ : Rep K a} {τ : Rep K b} (hs : σ.Unitary) (ht : τ.Unitary) :
    (pair σ τ).Unitary :=
  unitary_tensor _ (by rintro (_|_); exact hs; exact ht)

omit [IsArch K] in
private lemma pair_ext (σ : Rep K a) (τ : Rep K b)
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (e : pair σ τ ≃ₗᵢ[ℂ] E)
    (T : E →L[ℂ] E) (g)
    (h : ∀ x : ∀ i, binParts rfl σ τ i,
      e (tensorPure _ (fun i => (binParts rfl σ τ i).ρ (g i) (x i))) =
      T (e (tensorPure _ x))) :
    ∀ v, e ((pair σ τ).ρ g v) = T (e v) := by
  let E' := e.toLinearIsometry.toContinuousLinearMap
  have H : E'.comp ((pair σ τ).ρ g) = T.comp E' := by
    refine HilbTensor.ext_clm (fun i => binParts rfl σ τ i) (fun x => ?_)
    change e ((tensor _).ρ g (tensorPure _ x)) = _
    rw [ρ_tensorPure]
    exact h x
  exact DFunLike.congr_fun H

omit [IsArch K] in
private lemma pair_map (σ : Rep K a) {τ τ' : Rep K b} (t : τ ≃ₗᵢ[ℂ] τ') :
    ∃ e : pair σ τ ≃ₗᵢ[ℂ] pair σ τ', ∀ g,
      (∀ w, t (τ.ρ (g true) w) = τ'.ρ (g true) (t w)) →
      ∀ v, e ((pair σ τ).ρ g v) = (pair σ τ').ρ g (e v) := by
  let T : ∀ i, binParts rfl σ τ i ≃ₗᵢ[ℂ] binParts rfl σ τ' i
    | false => .refl ℂ σ
    | true => t
  let e : pair σ τ ≃ₗᵢ[ℂ] pair σ τ' := HilbTensor.mapIso T
  have he (x) : e (tensorPure _ x) = tensorPure _ (fun i => T i (x i)) :=
    HilbTensor.mapIso_pure T x
  refine ⟨e, fun g hg => pair_ext _ _ e _ g (fun x => ?_)⟩
  rw [he, he, ρ_tensorPure]
  refine congrArg _ (funext ?_)
  rintro (_|_)
  · rfl
  · exact hg _

open scoped InnerProductSpace

omit [IsArch K] in
private lemma pair_line (σ : Rep K a) (χ : LocalChar K) :
    ∃ e : pair σ (line χ) ≃ₗᵢ[ℂ] σ, ∀ b v,
      e ((pair σ (line χ)).ρ (pairEquiv a 1 rfl (b, 1)) v) = σ.ρ b (e v) := by
  let τ := line χ
  let f := fun x : ∀ i, binParts rfl σ τ i => (show ℂ from x true) • (show σ from x false)
  have hs : Function.Surjective f := fun y =>
    ⟨fun | false => y | true => (1:ℂ), one_smul ℂ y⟩
  obtain ⟨e,he⟩ := HilbTensor.exists_isometryEquiv f (by
      intro x y
      rw [Fintype.prod_bool]
      change ⟪(show ℂ from _) • (show σ from _), (show ℂ from _) • _⟫_ℂ =
        ⟪(show ℂ from _), _⟫_ℂ * _
      rw [inner_smul_left, inner_smul_right, RCLike.inner_apply, mul_comm _ (starRingEnd ℂ _),
        mul_assoc])
    (hs.denseRange.mono Submodule.subset_span)
  change pair σ τ ≃ₗᵢ[ℂ] σ at e
  change ∀ x, e (tensorPure _ x) = f x at he
  refine ⟨e, fun b => pair_ext σ τ e _ _ (fun x => ?_)⟩
  rw [he, he]
  change (show ℂ from τ.ρ 1 (x true)) • σ.ρ b (x false) =
    σ.ρ b ((show ℂ from x true) • (show σ from x false))
  rw [ρ_one, map_smul]

lemma wave (h : absDegree K = 1) (k : ℕ) (χ : LocalChar K) :
    (waveRep h k χ).IsIso ((realDiscrete h (k+1)).detTwist χ) := by
  obtain ⟨u,i,x,hx⟩ := Discrete.isDiscrete_rep k
  obtain ⟨u',i',y,hy⟩ := Discrete.isDiscrete k
  have H := isIso_of_coeff u u' i i' (x := x) (y := y)
    (by rintro rfl; simpa [Discrete.discreteCoeff_one] using congrFun hx 1)
    (fun g => congrFun (hx.trans hy.symm) g)
  exact (H.comp _ (toRealC h).mgl.continuous).twist _

private abbrev Good (σ : Rep K a) : Prop :=
  σ.Unitary ∧ (σ.res (mirab a K)).Irred

omit [LocalFld K] [IsArch K] in
private lemma good_iso {σ τ : Rep K a} (e : σ.IsIso τ) (h : Good σ) : Good τ :=
  ⟨e.unitary h.1, (e.comp (mirab a K).subtype continuous_subtype_val).irred h.2⟩

omit [LocalFld K] [IsArch K] in
private lemma lower_mirab
    (p : (Blocks.bin a 2 rfl).lower K) (hp : p.val ∈ mirab (a+2) K) :
    (Blocks.bin a 2 rfl).lowerProj p true ∈ mirab 2 K := by
  let s : Blocks (a+2) Bool := Blocks.bin a 2 rfl
  have hx : s.coord true (Fin.last 1) = Fin.last (a+1) :=
    Fin.ext (Blocks.val_coord_bin_true ..)
  rw [mem_mirab, ← lastRow_one]
  funext j
  rw [lastRow_apply, lastRow_apply, Blocks.lowerProj_apply, hx,
    apply_last_of_mem_mirab hp, ← hx, Units.val_one, Matrix.one_apply, Matrix.one_apply]
  exact if_congr ((s.strictMono_coord true).injective.eq_iff) rfl rfl

variable [HasArchCell]

private lemma unitary {σ : Rep K a} {τ : Rep K b} (hs : σ.Unitary) (ht : τ.Unitary) :
    (bin rfl σ τ).Unitary :=
  IndSpec.ind_unitary (pair_unitary hs ht)

private lemma iso_mirab {σ : Rep K a} {τ τ' : Rep K 2}
    (hs : σ.Unitary) (ht : τ.Unitary) (ht' : τ'.Unitary)
    (he : (τ.res (mirab 2 K)).IsIso (τ'.res (mirab 2 K))) :
    ((bin rfl σ τ).res (mirab (a+2) K)).IsIso ((bin rfl σ τ').res (mirab (a+2) K)) := by
  obtain ⟨t, htt⟩ := he
  obtain ⟨e, he⟩ := pair_map σ (τ := τ) (τ' := τ') t
  exact cell_iso_res ((Blocks.bin a 2 rfl).cellProps K)
    (pair_unitary hs ht) (pair_unitary hs ht') _
    ((Blocks.bin a 2 rfl).unipotent_le_unip.trans unip_le_mirab) e
    (fun p hp => he _ (htt ⟨_, lower_mirab p hp⟩))

section

variable [NormedAlgebra ℝ K] [FiniteDimensional ℝ K]

private lemma step_line {σ : Rep K a} (hs : Good σ)
    (χ : LocalChar K) (hc : χ.IsUnitary) :
    Good (bin rfl σ (line χ)) := by
  have ht := line_unitary χ hc
  borelize K
  exact ⟨unitary hs.1 ht,
    line_irred (pair_unitary hs.1 ht) (pair_line σ χ) hs.1 hs.2⟩

variable [HasArchTower]

private lemma step_plane {σ : Rep K a} (hs : Good σ) (hd : absDegree K = 1)
    (k : ℕ) (χ : LocalChar K) (hc : χ.IsUnitary) :
    Good (bin rfl σ ((realDiscrete hd (k+1)).detTwist χ)) := by
  have ht := (realDiscrete_unitary hd k).detTwist χ hc
  let τ := line χ
  let p := bin rfl τ τ
  have hu := line_unitary χ hc
  have hp : p.Unitary := unitary hu hu
  have hg : Good (bin rfl σ p) :=
    good_iso (bin_assoc rfl rfl rfl rfl σ τ τ hs.1 hu) (step_line (step_line hs χ hc) χ hc)
  have he : (p.res (mirab 2 K)).IsIso ((waveRep hd k χ).res (mirab 2 K)) :=
    mirab_iso_wave hd k χ hc (pair_unitary hu hu) (pair_line τ χ)
  exact ⟨unitary hs.1 ht,
    (iso_mirab hs.1 hp ht
      (he.trans ((wave hd k χ).comp _ continuous_subtype_val))).irred hg.2⟩

private lemma step {σ : Rep K a} (hs : Good σ) (c : ArchBlock)
    (hd : c.degree = absDegree K) (hu : c.Unitary) :
    Good (bin rfl σ (c.rep K)) := by
  cases c with
  | real | complex =>
    rw [ArchBlock.rep]
    apply step_line hs
    rw [LocalChar.isUnitary_iff, LocalChar.exponent_arch]
    exact hu
  | plane k s =>
    rw [rep_plane k s hd.symm]
    apply step_plane hs
    rw [LocalChar.isUnitary_iff, LocalChar.exponent_normPow]
    exact hu

end

variable [HasArchTower]

theorem mirab_irred {A : Multiset ArchBlock} {π : Rep K n} (h : Of π A) :
    (π.res (mirab n K)).Irred := by
  let := archAlgebra K
  have : FiniteDimensional ℝ K := FiniteDimensional.of_finrank_pos
    (by rw [← absDegree_eq_real_finrank]; exact absDegree_pos K)
  obtain ⟨hv, ι, _, _, c, hc, rfl, hi⟩ := h
  have ht : Good (induce K c hc) :=
    parInd_by_step Good good_iso
      ⟨HilbRep.trivial_unitary, HilbRep.trivial_irred (G := mirab 0 K)⟩
      (shape c hc) (fun i => (c i).rep K)
      (fun i => block_unitary _ (hv.degree _ (by simp)) (hv.unitary _ (by simp)))
      (fun i _ _ hs => step hs _ (hv.degree _ (by simp)) (hv.unitary _ (by simp)))
  exact (good_iso hi.symm ht).2

theorem irred {A : Multiset ArchBlock} {π : Rep K n} (h : Of π A) : π.Irred := by
  obtain ⟨hne, hi⟩ := mirab_irred h
  exact ⟨hne, fun S hc hs => hi S hc fun g => hs g.val⟩

end OAI.NumberTheory.Langlands.ArchGL.Mira
