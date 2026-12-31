module

public import OAI.NumberTheory.Langlands.MGL.LocalDefs
public import OAI.NumberTheory.Langlands.BZ.BasicTheory
public import OAI.NumberTheory.Langlands.BZ.Heterogeneous
public import OAI.NumberTheory.Langlands.SmRep.InductionUnitary
import OAI.NumberTheory.Langlands.ProductAdjunction
import OAI.NumberTheory.Langlands.BZ.ProductTwist
import OAI.NumberTheory.Langlands.ProductMap
import OAI.NumberTheory.Langlands.BZ.ProductList
import OAI.NumberTheory.Langlands.TwistBasic
import OAI.NumberTheory.Langlands.BZ.Central
import OAI.NumberTheory.Langlands.SmRep.DualLength
import OAI.NumberTheory.Langlands.SmRep.InductionDual
import OAI.NumberTheory.Langlands.SmRep.PullMore
import OAI.NumberTheory.Langlands.SmRep.TwistDual
import OAI.NumberTheory.Langlands.SmRep.OuterDual
import OAI.NumberTheory.Langlands.SmRep.Unitarizable.UnitaryTensor
import OAI.NumberTheory.Langlands.SmRep.TwistTensor
import OAI.NumberTheory.Langlands.Unimodular
import OAI.NumberTheory.Langlands.ParabolicHaar
import OAI.NumberTheory.Langlands.LocalScale

/-!
# Duality and unitarity of induction
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BZ

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K] {a b n : ℕ}

open MGL

omit [IsUltrametricDist K] in
private lemma normPow_real (r : ℝ) (g : MGL n K) :
    (LocalChar.normPow K r (det g) : ℂ) = ((detNorm g ^ r : ℝ) : ℂ) := by
  rw [LocalChar.coe_normPow, Real.rpow_def_of_pos (detNorm_pos _), mul_comm, Complex.ofReal_exp,
    Complex.ofReal_mul]
  rfl

omit [IsUltrametricDist K] in
lemma deltaHalf_eq_sqrt (m : MGL a K × MGL b K) :
    (deltaHalf m : ℂ) =
      (Real.sqrt (detNorm m.1 ^ b / detNorm m.2 ^ a) : ℂ) := by
  have ha := (detNorm_pos m.1).le
  have hb := (detNorm_pos m.2).le
  rw [deltaHalf_apply, Units.val_mul,
    show (b:ℂ)/2 = ↑((b:ℝ)/2) by push_cast; rfl,
    show -(a:ℂ)/2 = ↑(- ((a:ℝ)/2)) by push_cast; ring,
    normPow_real, normPow_real, ← Complex.ofReal_mul]
  rw [Real.sqrt_div (pow_nonneg ha _), Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
    ← Real.rpow_natCast_mul ha, ← Real.rpow_natCast_mul hb, Real.rpow_neg hb]
  simp [div_eq_mul_inv]

section

variable (h : a+b=n)

local notation "P" => Blocks.parabolic (Blocks.bin a b h) K
local notation "ι" => Subgroup.subtypeₜ P
local notation "q" => projHom (K := K) a b h
local notation "δ" => deltaHalf.comp q

omit [IsUltrametricDist K] in
lemma relMod_parabolic : SmRep.relMod ι = δ * δ := by
  rw [SmRep.relMod_unimodular]
  ext p
  rw [SmRep.modulus_apply, Blocks.modularCharacter_parabolic]
  change _ = (deltaHalf (q p) : ℂ) * (deltaHalf (q p) : ℂ)
  rw [deltaHalf_eq_sqrt, ← Complex.ofReal_mul, Real.mul_self_sqrt, Blocks.delta_bin]
  · rfl
  · exact div_nonneg (pow_nonneg (detNorm_pos _).le _) (pow_nonneg (detNorm_pos _).le _)

omit [IsUltrametricDist K] in
lemma normalizingTwist_parabolic : SmRep.NormalizingTwist ι δ := by
  intro p
  rw [relMod_parabolic]
  change (starRingEnd ℂ) (deltaHalf (q p) : ℂ) * _ = _
  rw [conj_deltaHalf]
  rfl

private lemma ind_alt (σ : SmRep (MGL a K × MGL b K)) :
    ind a b h σ = ((σ.pull q).twist δ).ind ι := by
  rw [ind, inflate, SmRep.twist_pull]

lemma dual_ind (σ : SmRep (MGL a K × MGL b K)) :
    (ind a b h σ).dual.IsIso (ind a b h σ.dual) := by
  rw [ind_alt, ind_alt]
  refine ((SmRep.cindIsoInd _ (isCocompact_parabolic h)).isIso.symm.dual.trans
    (SmRep.dual_cind _ (isClosedEmbedding_parabolic h))).trans (SmRep.IsIso.ind _ ?_)
  rw [relMod_parabolic]
  refine (((σ.pull q).twistDual δ).isIso.symm.twist _).trans ?_
  rw [SmRep.twist_twist, mul_inv_cancel_right]
  exact (σ.dualPullIso (isOpenMap_projHom h)).isIso.symm.twist _

lemma unitarizable_ind {σ : SmRep (MGL a K × MGL b K)} (hs : σ.Unitarizable) :
    (ind a b h σ).Unitarizable := by
  rw [ind_alt]
  exact (SmRep.cindIsoInd _ (isCocompact_parabolic h)).unitarizable_iff.mp
    ((hs.pull q).cind (isClosedEmbedding_parabolic h) (normalizingTwist_parabolic h))

variable {π : SmRep (MGL a K)} {τ : SmRep (MGL b K)}

lemma dual_prodAt (hp : π.Admissible) (ht : τ.Admissible) :
    (prodAt h π τ).dual.IsIso (prodAt h π.dual τ.dual) :=
  (dual_ind h _).trans ((exactOp_ind h).iso (π.outerDualIso τ hp ht).isIso.symm)

lemma dual_prod (hp : π.Admissible) (ht : τ.Admissible) :
    (prod π τ).dual.IsIso (prod π.dual τ.dual) :=
  dual_prodAt rfl hp ht

lemma unitarizable_prodAt (hp : π.Unitarizable) (ht : τ.Unitarizable) :
    (prodAt h π τ).Unitarizable :=
  unitarizable_ind h (hp.outer ht)

lemma unitarizable_prod (hp : π.Unitarizable) (ht : τ.Unitarizable) :
    (prod π τ).Unitarizable :=
  unitarizable_prodAt rfl hp ht

variable [BasicTheory K] {h}

lemma unitarizable_of_ind {σ : SmRep (MGL a K × MGL b K)}
    (he : σ.conjugate.IsIso σ.dual)
    (hi : (ind a b h σ).Irred) (hu : (ind a b h σ).Unitarizable) : σ.Unitarizable := by
  rw [ind_alt] at hi hu
  let e := (SmRep.cindIsoInd ((σ.pull q).twist δ) (isCocompact_parabolic h)).isIso
  have hp : (σ.pull q).conjugate.IsIso (σ.pull q).dual := by
    rw [SmRep.conjugate_pull]
    exact (he.pull q).trans (σ.dualPullIso (isOpenMap_projHom h)).isIso
  have hc := e.irred_iff.mpr hi
  obtain ⟨c,hc⟩ := (e.unitarizable_iff.mpr hu).of_cind (isClosedEmbedding_parabolic h)
    (normalizingTwist_parabolic h) hc (BasicTheory.admissible hc) hp
  refine ⟨c,fun m => ?_⟩
  obtain ⟨p,rfl⟩ := surjective_projHom h m
  exact hc p

lemma unitarizable_of_prodAt (hp : π.Irred) (ht : τ.Irred)
    (ep : π.conjugate.IsIso π.dual) (et : τ.conjugate.IsIso τ.dual)
    (hi : (prodAt h π τ).Irred) (hu : (prodAt h π τ).Unitarizable) :
    π.Unitarizable ∧ τ.Unitarizable := by
  have he := (π.conjugateOuter τ).isIso.symm.trans ((ep.outer et).trans
    (π.outerDualIso τ (BasicTheory.admissible hp) (BasicTheory.admissible ht)).isIso)
  have hs := unitarizable_of_ind he hi hu
  exact ⟨hs.of_outer_left ht.nontrivial,hs.of_outer_right hp.nontrivial⟩

end

lemma unitarizable_induce (l : List (Irr K)) (h : ∀ x ∈ l, x.rep.Unitarizable) :
    (induce l).Unitarizable := by
  induction l with
  | nil => exact SmRep.unitarizable_trivial _
  | cons x l ih =>
    exact unitarizable_prod (h x (.head _)) (ih fun y hy => h y (.tail _ hy))

variable [BasicTheory K]

lemma admissible_induce (l : List (Irr K)) : (induce l).Admissible := by
  induction l with
  | nil => exact BasicTheory.admissible (SmRep.irred_trivial _)
  | cons x l ih => exact x.admissible.prodAt rfl ih

lemma dual_induce (l : List (Irr K)) :
    HIso (induce l).dual (induce (l.map Irr.dual)) := by
  induction l with
  | nil =>
    have hi : (induce (K := K) []).Irred := SmRep.irred_trivial _
    apply (HIso.iff_of_irred (hi.dual (admissible_induce _)) hi).mpr
    exact (Irr.eq_one_of_rank_zero rfl).trans (Irr.eq_one_of_rank_zero rfl).symm
  | cons x l ih =>
    rw [List.map_cons, induce_cons, induce_cons]
    exact (HIso.of_isIso (dual_prod x.admissible (admissible_induce _))).trans
      (HIso.prod (.of_isIso x.rep_dual.symm) ih)

namespace Irr

variable {π : SmRep (MGL n K)} {x : Irr K}

lemma Embeds.dual (hx : x.Embeds π) : x.dual.QuotOf π.dual := by
  obtain ⟨rfl,f,hf⟩ := hx
  obtain ⟨e⟩ := x.rep_dual.symm
  exact ⟨rfl,e.toHom.comp f.dual, e.surjective.comp (f.dual_surjective_iff.mpr hf)⟩

lemma QuotOf.dual (hx : x.QuotOf π) : x.dual.Embeds π.dual := by
  obtain ⟨rfl,f,hf⟩ := hx
  obtain ⟨e⟩ := x.rep_dual
  exact ⟨rfl,f.dual.comp e.toHom, (f.dual_injective_iff.mpr hf).comp e.injective⟩

lemma quotient_induce_iff (x : Irr K) (l : List (Irr K)) :
    x.QuotOf (induce l) ↔ x.dual.Embeds (induce (l.map Irr.dual)) := by
  rw [← (dual_induce l).embeds_iff]
  refine ⟨QuotOf.dual, fun h => ?_⟩
  have := h.dual
  rw [x.dual_dual] at this
  exact this.iso (admissible_induce l).isIso_bidual.symm

end Irr

end OAI.NumberTheory.Langlands.BZ
