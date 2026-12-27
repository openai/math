module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Wheel.Layer
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.DualOver
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.ShortExact
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.HomDescent

/-!
# The pairings on X and the relative kernel
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8

open Common CategoryTheory

namespace Wheel

open GS.NatHom
local notation "Ω" => AlgebraicClosure ℚ

variable {E : AV ℚ} {n m : ℕ} [NeZero n] [NeZero m] (W : Wheel E n)

open AV Biext
section
variable (P : Biext E.toGS E.toGS)
local notation "ι" => algebraMap ℚ Ω

theorem exists_px :
    ∃ Q : Biext W.X.toGS W.X.toGS, ∀ j, W.incl j ≫ Q.linear.baseChange Ω =
      P.linear.baseChange Ω ≫ dualOver (W.proj j) := by
  let p := ∑ j, W.proj j ≫ P.linear.baseChange Ω ≫ dualOver (W.proj j)
  have hp (j) : W.incl j ≫ p = P.linear.baseChange Ω ≫ dualOver (W.proj j) := by
    rw [Preadditive.comp_sum, Finset.sum_eq_single j]
    · simp [incl_proj_assoc]
    · intro i _ h; simp [incl_proj_assoc, Ne.symm h]
    · simp
  have hg (σ : GalAbs ℚ) : p.gal σ = p := by
    refine W.incl_ext fun i => ?_
    obtain ⟨j, rfl⟩ : ∃ j, i = j + W.χm σ := ⟨_, (sub_add_cancel i _).symm⟩
    rw [hp, ← incl_gal, ← comp_gal, hp, comp_gal, baseChange_gal, ← dualOver_gal, proj_gal]
  obtain ⟨q, hq⟩ := GS.hom_descent p hg
  obtain ⟨Q, rfl⟩ := linear_surjective W.X W.X q
  exact ⟨Q, fun j => by rw [hq, hp]⟩

/-- The product pairing in split coordinates. -/
def PX : Biext W.X.toGS W.X.toGS := (W.exists_px P).choose

@[reassoc]
lemma incl_px (j : ZMod n) :
    W.incl j ≫ (W.PX P).linear.baseChange Ω = P.linear.baseChange Ω ≫ dualOver (W.proj j) :=
  (W.exists_px P).choose_spec j

@[reassoc]
lemma px_dualIncl (j : ZMod n) :
    (W.PX P).linear.baseChange Ω ≫ dualOver (W.incl j) = W.proj j ≫ P.linear.baseChange Ω :=
  W.incl_ext fun k => by
    rw [incl_px_assoc, incl_proj_assoc, ← dualOver_comp, incl_proj]
    simp only [eq_comm (a := j) (b := k)]
    split <;> simp

lemma px_proj (j : ZMod n) :
    ((W.PX P).bc ι).IsAdjoint (P.bc ι) (W.proj j) (W.incl j) :=
  (isAdjoint_iff_dualOver ..).mpr (W.incl_px P j)

lemma px_incl (j : ZMod n) :
    (P.bc ι).IsAdjoint ((W.PX P).bc ι) (W.incl j) (W.proj j) :=
  (isAdjoint_iff_dualOver ..).mpr (W.px_dualIncl P j).symm

lemma px_ext {Q : Biext W.X.toGS W.X.toGS}
    (h : ∀ j : ZMod n, (Q.bc ι).IsAdjoint (P.bc ι) (W.proj j) (W.incl j)) :
    Q.linear = (W.PX P).linear :=
  GS.baseChange_injective (L := Ω) (W.incl_ext fun j =>
    ((isAdjoint_iff_dualOver ..).mp (h j)).trans (W.incl_px P j).symm)

lemma px_linear_congr {P P' : Biext E.toGS E.toGS} (h : P.linear = P'.linear) :
    (W.PX P).linear = (W.PX P').linear :=
  GS.baseChange_injective (L := Ω) (W.incl_ext fun j => by rw [incl_px, incl_px, h])

lemma px_flip : (W.PX P).flip.linear = (W.PX P.flip).linear :=
  W.px_ext P.flip (fun j => (W.px_incl P j).flip)

lemma px_symm {P : Biext E.toGS E.toGS} (h : P.flip.linear = P.linear) :
    (W.PX P).flip.linear = (W.PX P).linear :=
  (W.px_flip P).trans (W.px_linear_congr h)

lemma px_one : ((one E).PX P).linear = P.linear :=
  ((one E).px_ext P (Q := P) (fun _ => IsAdjoint.refl (P.bc ι))).symm

lemma px_isDuality {P : Biext E.toGS E.toGS} (h : P.IsDuality) :
    (W.PX P).IsDuality := by
  rw [isDuality_iff] at h ⊢
  suffices IsIso ((W.PX P).linear.baseChange Ω) from GS.isIso_of_bc_ff (ff_field ι) _
  let g := (inv P.linear).baseChange Ω
  have hg : g ≫ P.linear.baseChange Ω = 𝟙 _ := by
    rw [← comp_baseChange, IsIso.inv_hom_id, id_baseChange]
  have h'g : P.linear.baseChange Ω ≫ g = 𝟙 _ := by
    rw [← comp_baseChange, IsIso.hom_inv_id, id_baseChange]
  refine ⟨∑ j, dualOver (W.incl j) ≫ g ≫ W.incl j, ?_, ?_⟩
  · rw [Preadditive.comp_sum, ← W.total]
    exact Finset.sum_congr rfl fun j _ => by rw [px_dualIncl_assoc, ← Category.assoc _ g, h'g, Category.id_comp]
  · rw [Preadditive.sum_comp, ← dualOver_id, ← W.total, dualOver_sum]
    exact Finset.sum_congr rfl fun j _ => by
      rw [Category.assoc, Category.assoc, incl_px, ← Category.assoc g, hg, Category.id_comp, dualOver_comp]

lemma px_pow (a b : ℕ) (h : (a : ZMod n) + b = 0) :
    (W.PX P).IsAdjoint (W.PX P) (W.s ^ a) (W.s ^ b) := by
  rw [isAdjoint_iff_linear]
  refine GS.baseChange_injective (L := Ω) (W.incl_ext fun j => ?_)
  dsimp only
  rw [comp_baseChange, comp_baseChange, incl_pow_assoc, incl_px, incl_px_assoc, ← dualOver_baseChange,
    ← dualOver_comp, pow_proj]
  rw [eq_neg_of_add_eq_zero_right h, sub_eq_add_neg]

lemma px_diag : P.IsAdjoint (W.PX P) W.diag W.aug := by
  rw [isAdjoint_iff_linear]
  refine GS.baseChange_injective (L := Ω) (W.incl_ext fun j => ?_)
  dsimp only
  rw [comp_baseChange, comp_baseChange, incl_aug_assoc, incl_px_assoc, ← dualOver_baseChange,
    ← dualOver_comp, diag_proj, dualOver_id]
  simp

lemma px_aug : (W.PX P).IsAdjoint P W.aug W.diag := by
  rw [isAdjoint_iff_linear]
  refine GS.baseChange_injective (L := Ω) ?_
  dsimp only
  rw [comp_baseChange, comp_baseChange, ← dualOver_baseChange, diag_baseChange, aug_baseChange]
  simp [Preadditive.sum_comp, incl_px, Preadditive.comp_sum]

end

namespace Step

variable {W} {V : Wheel E m} (L : W.Step V)

variable (P : Biext E.toGS E.toGS)

lemma px_Δ : (V.PX P).IsAdjoint (W.PX P) L.Δ L.tr := by
  rw [isAdjoint_iff_linear]
  refine GS.baseChange_injective (L := Ω) (W.incl_ext fun j => ?_)
  dsimp only
  rw [comp_baseChange, comp_baseChange, incl_tr_assoc, incl_px, incl_px_assoc, ← dualOver_baseChange,
    ← dualOver_comp, Δ_proj]

lemma px_tr : (W.PX P).IsAdjoint (V.PX P) L.tr L.Δ := by
  rw [isAdjoint_iff_linear]
  refine GS.baseChange_injective (L := Ω) (V.incl_ext fun j => ?_)
  dsimp only
  rw [comp_baseChange, comp_baseChange, incl_Δ_assoc, incl_px_assoc, ← dualOver_baseChange,
    ← dualOver_comp, tr_proj]
  simp [Preadditive.sum_comp, incl_px, Preadditive.comp_sum]

lemma exists_pa : ∃ Q : Biext L.A.toGS L.A.toGS, Q.IsAdjoint (W.PX P) L.i L.d := by
  obtain ⟨f, hf⟩ := L.d_exact.fpqc.desc ((W.PX P).linear ≫ dualHom L.i) (by
    rw [← Category.assoc, (isAdjoint_iff_linear ..).mp (L.px_tr P), Category.assoc,
      ← dualHom_comp, i_tr, dualHom_zero, Limits.comp_zero])
  obtain ⟨Q, rfl⟩ := linear_surjective L.A L.A f
  exact ⟨Q, (isAdjoint_iff_linear ..).mpr hf⟩

/-- Canonical pairing, characterized by `pa_i`. -/
def PA : Biext L.A.toGS L.A.toGS := (L.exists_pa P).choose

lemma pa_i : (L.PA P).IsAdjoint (W.PX P) L.i L.d :=
  (L.exists_pa P).choose_spec

@[reassoc]
lemma d_pa : L.d ≫ (L.PA P).linear = (W.PX P).linear ≫ dualHom L.i :=
  (isAdjoint_iff_linear ..).mp (L.pa_i P)

lemma pa_ext {Q : Biext L.A.toGS L.A.toGS} (h : Q.IsAdjoint (W.PX P) L.i L.d) :
    Q.linear = (L.PA P).linear := by
  rw [← cancel_epi L.d, d_pa, (isAdjoint_iff_linear ..).mp h]

lemma pa_pow (a b : ℕ) (h : (a : ZMod n) + b = 0) :
    (L.PA P).IsAdjoint (L.PA P) (L.sa ^ a) (L.sa ^ b) := by
  rw [isAdjoint_iff_linear, ← cancel_epi L.d, ← pow_d_assoc, d_pa, d_pa_assoc, ← dualHom_comp,
    pow_i, dualHom_comp, ← Category.assoc, (isAdjoint_iff_linear ..).mp (W.px_pow P a b h), Category.assoc]

/-- Pairing against a difference in the first variable, shifting the second. -/
lemma d_skew : L.i ≫ (W.PX P).linear =
    -((L.sa ^ m) ≫ (L.PA P).linear ≫ dualHom L.d) := by
  let b := (-(m : ZMod n)).val
  have hb : (b : ZMod n) = -m := ZMod.natCast_zmod_val _
  have hc : (W.s ^ m) ≫ (W.s ^ b) = 𝟙 _ := GS.baseChange_injective (L := Ω)
    (W.incl_ext fun j => by simp only [comp_baseChange, incl_pow_assoc, incl_pow, hb, add_neg_cancel_right,
      id_baseChange, Category.comp_id])
  have hx := (isAdjoint_iff_linear ..).mp (W.px_pow P m b (by rw [hb, add_neg_cancel]))
  rw [← cancel_epi L.d, d_i_assoc, Preadditive.comp_neg, ← pow_d_assoc, d_pa_assoc, ← dualHom_comp, d_i,
    dualHom_sub, dualHom_id, Preadditive.comp_sub, ← hx, Category.comp_id, Preadditive.comp_sub,
    ← Category.assoc, hc, Preadditive.sub_comp, neg_sub]

private lemma dualD_monic {Z : AV ℚ} (f g : Z.Hom L.A.dual)
    (h : f ≫ dualHom L.d = g ≫ dualHom L.d) : f = g := by
  apply (tEquiv Z L.A).injective
  rw [tEquiv_apply, tEquiv_apply, ← cancel_epi L.d, ← tHom_comp_dualHom, ← tHom_comp_dualHom, h]

lemma pa_flip : (L.PA P).flip.linear = -((L.sa ^ m) ≫ (L.PA P.flip).linear) :=
  L.dualD_monic _ _ (by
    rw [← (isAdjoint_iff_linear ..).mp (L.pa_i P).flip, px_flip,
      Preadditive.neg_comp, Category.assoc]
    exact L.d_skew P.flip)

variable {P}

lemma pa_linear_congr {P P' : Biext E.toGS E.toGS} (h : P.linear = P'.linear) :
    (L.PA P).linear = (L.PA P').linear := by
  rw [← cancel_epi L.d, d_pa, d_pa, W.px_linear_congr h]

lemma pa_skew (h : P.flip.linear = P.linear) :
    (L.PA P).IsAdjoint (L.PA P).flip (𝟙 _) (-(show L.A.toGS ⟶ _ from L.sa ^ m)) := by
  rw [isAdjoint_iff_linear, dualHom_id, Category.comp_id, pa_flip, L.pa_linear_congr h, Preadditive.neg_comp]

lemma pa_isDuality (h : P.IsDuality) : (L.PA P).IsDuality := by
  have hx : IsIso (W.PX P).flip.linear :=
    (isDuality_iff ..).mp ⟨(W.px_isDuality h).2, (W.px_isDuality h).1⟩
  have hy : IsIso (V.PX P).flip.linear :=
    (isDuality_iff ..).mp ⟨(V.px_isDuality h).2, (V.px_isDuality h).1⟩
  obtain ⟨g, hg⟩ := L.tr_exact.fpqc.lift (dualHom L.d ≫ inv (W.PX P).flip.linear) (by
    rw [← cancel_mono (V.PX P).flip.linear, Limits.zero_comp, Category.assoc,
      (isAdjoint_iff_linear ..).mp (L.px_tr P).flip, Category.assoc, IsIso.inv_hom_id_assoc,
      ← dualHom_comp, Δ_d, dualHom_zero])
  have hi := (isAdjoint_iff_linear ..).mp (L.pa_i P).flip
  suffices IsIso (L.PA P).flip.linear from
    ⟨((isDuality_iff ..).mpr this).2, ((isDuality_iff ..).mpr this).1⟩
  refine ⟨g, ?_, L.dualD_monic _ _ ?_⟩
  · rw [← cancel_mono L.i, Category.assoc, hg, ← Category.assoc, ← hi,
      Category.assoc, IsIso.hom_inv_id, Category.comp_id, Category.id_comp]
  · rw [Category.assoc, ← hi, ← Category.assoc, hg, Category.assoc, IsIso.inv_hom_id,
      Category.comp_id, Category.id_comp]
instance isIso_pow (k : ℕ) : IsIso (L.sa ^ k) := by
  induction k with
  | zero => rw [pow_zero, End.one_def]; infer_instance
  | succ k ih => rw [pow_succ, End.mul_def]; infer_instance

/-- Half-shift correction giving an honestly skew pairing when 2 is invertible. -/
lemma exists_skew (hd : P.IsDuality) (hs : P.flip.linear = P.linear)
    (a : ℕ) (h : 2 * (a : ZMod n) = m) :
    ∃ Q : Biext L.A.toGS L.A.toGS, Q.IsDuality ∧ Q.flip.linear = -Q.linear ∧
      (L.PA P).IsAdjoint Q (𝟙 _) (L.sa ^ a) := by
  let b := (-(a : ZMod n)).val
  have hb : (b : ZMod n) = -a := ZMod.natCast_zmod_val _
  have hc : L.sa ^ (b+m) = L.sa ^ a := pow_eq_pow_of_modEq ((ZMod.natCast_eq_natCast_iff ..).mp (by
    rw [Nat.cast_add, hb, ← h, two_mul, neg_add_cancel_left])) L.sa_pow
  have hx := (isAdjoint_iff_linear ..).mp (L.pa_pow P a b (by rw [hb, add_neg_cancel]))
  obtain ⟨Q, hQ⟩ := linear_surjective L.A L.A ((L.sa ^ a) ≫ (L.PA P).linear)
  refine ⟨Q, ?_, ?_, ?_⟩
  · rw [isDuality_iff, hQ]
    have := (isDuality_iff ..).mp (L.pa_isDuality hd)
    infer_instance
  · rw [linear_flip, hQ, tHom_comp, ← linear_flip, pa_flip, L.pa_linear_congr hs, Preadditive.neg_comp,
      Category.assoc, ← hx, ← Category.assoc, ← End.mul_def, ← pow_add, hc]
  · rw [isAdjoint_iff_linear, dualHom_id, Category.comp_id, hQ]

end Step
end Wheel

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8
