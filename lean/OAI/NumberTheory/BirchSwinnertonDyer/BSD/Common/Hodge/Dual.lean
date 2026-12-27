module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.ReadsDual.ReadsDual
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.Exp
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.DRFil

import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.BKJet
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.CpLog

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge
open CRep CategoryTheory

variable {p : Nat.Primes} {K : Base p} {V : CRep ℚ_[p] (GalAbs K)}

lemma period_log_detect (hv : IsDR K V)
    (x : DR K V) (b : Periods p V) (j : ℤ)
    (h : ∀ g, logChi K g • x.val + (Periods.gal K V g b - b) ∈ Periods.fil p V j) :
    x ∈ DR.fil K V j := by
  exact dual_vanish_with (cp_log_theorem p) hv x b j h

lemma ReadsDual.congr (hv : IsDR K V) {z : GalAbs K → V} {x y : DR K V} {j : ℤ}
    (hx : ReadsDual K V z x j) (hy : ReadsDual K V z y j) :
    x-y ∈ DR.fil K V j := by
  exact dual_congr_with (cp_log_theorem p) hv hx hy

variable [IsModuleTopology ℚ_[p] V] (hv : IsDR K V)
include hv

lemma goodDual : GoodDual K V (bkDual K V) := by
  exact (good_dual_with (cp_log_theorem p) hv).1

lemma bkDual_reads (z : V.Z1) (j : ℤ) :
    ReadsDual K V z (bkDual K V (H1.mk z)).val j :=
  (goodDual hv z _).mp rfl j

lemma readsDual_iff (z : V.Z1) (x : DR K V) (j : ℤ) :
    ReadsDual K V z x j ↔ (bkDual K V (H1.mk z)).val - x ∈ DR.fil K V j :=
  ⟨(bkDual_reads hv z j).congr hv, (bkDual_reads hv z j).move⟩

lemma bkDual_eq_iff (z : V.Z1) (x : DR K V) :
    (bkDual K V (H1.mk z)).val = x ↔ ∀ j, ReadsDual K V z x j :=
  ⟨fun h => h ▸ bkDual_reads hv z, fun h =>
    sub_eq_zero.mp (D.ext (Periods.ext (fun l =>
      BDR.fil_sep (fun j => (readsDual_iff hv z x j).mp (h j) l))))⟩

lemma bkDual_period (z : V.Z1) :
    ∃ b ∈ Periods.fil p V 0, ∀ g,
      Periods.pure p V (z g) = logChi K g • (bkDual K V (H1.mk z)).val.val +
        (Periods.gal K V g b - b) := by
  exact (good_dual_with (cp_log_theorem p) hv).2 z

lemma bkDual_eq_iff_period (z : V.Z1) (x : DR K V) :
    (bkDual K V (H1.mk z)).val = x ↔
      ∃ b, ∀ g,
        Periods.pure p V (z g) = logChi K g • x.val + (Periods.gal K V g b - b) := by
  obtain ⟨a,-,ha⟩ := bkDual_period hv z
  refine ⟨by rintro rfl; exact ⟨a,ha⟩, ?_⟩
  rintro ⟨b,hb⟩
  apply sub_eq_zero.mp
  refine D.ext (Periods.ext (fun l =>
    BDR.fil_sep (fun j => period_log_detect hv ((bkDual K V (H1.mk z)).val - x) (a-b) j (fun g => ?_) l)))
  rw [D.val_sub, smul_sub, map_sub, sub_sub_sub_comm, sub_add_sub_comm, ← ha, ← hb, sub_self]
  exact Submodule.zero_mem _

lemma bkDual_map {W : CRep ℚ_[p] (GalAbs K)}
    [IsModuleTopology ℚ_[p] W] (hw : IsDR K W) (f : V ⟶ W) (x : V.H1) :
    (bkDual K W (f.H1 x)).val = DR.map K f (bkDual K V x).val := by
  obtain ⟨z,rfl⟩ := H1.mk_surjective x
  rw [Hom.H1_mk, bkDual_eq_iff hw]
  exact fun j => (bkDual_reads hv z j).map f

lemma bkDual_exp (x : Tangent K V) :
    bkDual K V (bkExp K V x) = 0 := by
  have := hv.finite
  obtain ⟨z,e⟩ := H1.mk_surjective (bkExp K V x)
  rw [← e]
  apply Subtype.ext
  change _ = 0
  rw [bkDual_eq_iff hv]
  obtain ⟨b,h,-,d,-,r⟩ := (bkExp_eq_iff x z).mp e.symm
  refine fun j => ⟨_, r, fun g => ?_⟩
  rw [map_add, d.property.1 g, add_sub_add_right_eq_sub, h.coboundary, D.val_zero,
    smul_zero, sub_zero, sub_self]
  exact Submodule.zero_mem _

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge
