module

public import OAI.NumberTheory.Langlands.Param.Factors
public import OAI.NumberTheory.Langlands.FRep.FRepFactors
import OAI.NumberTheory.Langlands.FRep.Char

/-!
# Comparison with composition factors
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands

variable {G : Type*} [Group G] [TopologicalSpace G]
  {X Y : FRep ℂ G}

namespace Param

variable (P Q : Param G)

theorem rep_cl_injective : Function.Injective (fun P : Param G => P.rep.cl) :=
  fun A B h => (A.iso_rep_iff B).mp ((FRep.cl_eq_iff ..).mp h)

theorem factors_rep : P.rep.factors.map FRep.Irr.val =
    P.factors.map (fun A => A.rep.cl) := by
  induction P using simple_induction with
  | zero => simp [rep_zero.factors]
  | simple P hp =>
    rw [hp.factors]
    change P.rep.Simple at hp
    rw [hp.factors, Multiset.map_singleton, Multiset.map_singleton]
    rfl
  | add A B hA hB => simp [(A.rep_add B).factors, hA, hB]

theorem rep_factors_le_iff : P.rep.factors ≤ Q.rep.factors ↔ P ≤ Q := by
  have hi : Function.Injective (FRep.Irr.val (k := ℂ) (G := G)) := fun _ _ => FRep.Irr.ext
  rw [← Multiset.map_le_map_iff hi, factors_rep, factors_rep,
    Multiset.map_le_map_iff rep_cl_injective, factors_le_iff]

theorem embeds_rep_iff : P.rep.Embeds Q.rep ↔ P ≤ Q :=
  (P.semisimple_rep.embeds_iff Q.semisimple_rep).trans (P.rep_factors_le_iff Q)

end Param

namespace FRep

theorem rep_toParam_iso_ss (h : X.IsContinuous) :
    (X.toParam h).rep.Iso X.ss :=
  Param.rep_iso _ X.semisimple_ss X.char_ss.symm

@[simp] theorem factors_rep_toParam (h : X.IsContinuous) :
    (X.toParam h).rep.factors = X.factors :=
  (rep_toParam_iso_ss h).factors.trans X.factors_ss

variable (hx : X.IsContinuous) (hy : Y.IsContinuous)

theorem toParam_le_iff : X.toParam hx ≤ Y.toParam hy ↔ X.factors ≤ Y.factors := by
  rw [← Param.rep_factors_le_iff, factors_rep_toParam, factors_rep_toParam]

theorem toParam_eq_iff : X.toParam hx = Y.toParam hy ↔ X.factors = Y.factors := by
  rw [le_antisymm_iff, toParam_le_iff, toParam_le_iff, ← le_antisymm_iff]

theorem IsSubquotient.toParam_le (h : X.IsSubquotient Y) :
    X.toParam hx ≤ Y.toParam hy :=
  (toParam_le_iff ..).mpr h.factors_le

theorem Simple.toParam_le_iff (h : X.Simple) :
    X.toParam hx ≤ Y.toParam hy ↔ X.IsSubquotient Y := by
  rw [FRep.toParam_le_iff, h.factors, Multiset.singleton_le, irr_mem_factors]

theorem Embeds.toParam_le (h : X.Embeds Y) :
    X.toParam hx ≤ Y.toParam hy :=
  h.isSubquotient.toParam_le _ _

theorem Semisimple.toParam_le_iff (sx : X.Semisimple) (sy : Y.Semisimple) :
    X.toParam hx ≤ Y.toParam hy ↔ X.Embeds Y :=
  (FRep.toParam_le_iff ..).trans (sx.embeds_iff sy).symm

theorem Semisimple.homDim_toParam (sx : X.Semisimple) (sy : Y.Semisimple) :
    (X.toParam hx).homDim (Y.toParam hy) = X.homDim Y :=
  (sx.rep_toParam hx).homDim (sy.rep_toParam hy)

end FRep
end OAI.NumberTheory.Langlands
