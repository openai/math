module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Libra.Foreign
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports.Treasury.Frame
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.SampleSpec.Exp

import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.BaseExtension
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.Filtered
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.MarkChart

/-!
# Geometric Kummer tags
-/

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Libra

open Common Hodge P4.Spec P6.SampleSpec
open BSDSpec Ports Libra Samples
open Module

section
variable (X : P4.Coeff) (p : Nat.Primes)
    (hw : Weights (base p) (X.localRep p).V 0 1)
include hw

public lemma pole (d : DR (base p) (X.localRep p).V) (i) :
    BDR.t p * Periods.col p d.val i ∈ BDR.plus p := by
  have hd : d ∈ DR.fil (base p) (X.localRep p).V (-1) := by rw [hw.1]; trivial
  have ht : BDR.t p ∈ BDR.fil p 1 := by simpa using BDR.t_zpow_mem_fil (p := p) 1
  exact (BDR.mem_fil_zero _).mp (BDR.mul_mem_fil ht (hd _))

public lemma low_of (h : IsDR (base p) (X.localRep p).V) :
    Treasury.Low atlas (profile X) p
      (finrank ℚ_[p] (Tangent (base p) (X.localRep p).V)) := by
  have he : finrank (base p) (DR (base p) (X.localRep p).V) = Fintype.card X.ι :=
    h.finrank_eq.trans (finrank_fintype_fun_eq_card ℚ_[p])
  obtain ⟨b,w,hb⟩ := DR.exists_adapted he
  refine ⟨actual p, (X.localRep p).columns .dr (base p) b, ?_, ?_,
    fun i k => pole X p hw (b k) i, (Finset.univ.filter fun i => ¬w i ≤ 0), ?_, ?_⟩
  · rw [← P4.MatRep.val_colIso _ _ _ _ h]
    exact ((Matrix.isUnit_iff_isUnit_det _).mp (MIso.isUnit_val _)).ne_zero
  · intro i g
    exact (diagonal_col X p g (b i).val).trans
      (congrArg (Periods.col p) ((b i).property.1 g))
  · rw [← Fintype.card_subtype, Fintype.card_subtype_compl, ← hb.finrank_fil, ← he,
      ← Submodule.finrank_quotient_add_finrank (DR.fil (base p) (X.localRep p).V (-0)),
      Nat.add_sub_cancel]
    rw [neg_zero, ← Tangent.ker_mk]
    exact (LinearMap.quotKerEquivOfSurjective _
      (Tangent.mk_surjective (base p) (X.localRep p).V)).finrank_eq.le
  · intro k hk i
    simp at hk
    have hm := (hb.mem_iff k 0).mpr hk
    exact (BDR.mem_fil_zero _).mp (hm _)

end

variable (Y : GS ℚ) [Y.IsSplitSemiAV] (p : Nat.Primes)

public lemma low : Treasury.Low atlas (profile Y.cof) p (finrank ℚ Y.Lie) := by
  rw [← Y.finrank_lieOver (S := ℚ_[p]), ← (Y.cofLieChart p).finrank_eq]
  exact low_of _ p (Y.cof_weights p) (Y.cof_isDR p)

private lemma reads {K : Base p} {V : CRep ℚ_[p] (GalAbs K)}
    {b : Periods p V} {d : DR K V} (h : ReadsLog K V b (Tangent.mk K V d)) :
    b + d.val ∈ Periods.fil p V 0 := by
  obtain ⟨d',he,h⟩ := h
  rw [← sub_eq_zero, ← map_sub, Tangent.mk_eq_zero, DR.mem_fil, D.val_sub] at he
  rw [show b + d.val = (b + d'.val) - (d'.val - d.val) by abel]
  exact sub_mem h he

variable (x : Y.Lie) (d : DR (base p) (Y.cof.localRep p).V)
    (hd : Y.cofLieChart p (Tangent.mk (base p) _ d) = Y.lieExtend ℚ_[p] x)

include hd

private lemma abroad (K : Base p) (s : K) :
    Abroad (AnchorImpl.betti Y) atlas (actual p) x.val
      (Periods.col p d.val) (algebraMap K _) s := by
  obtain ⟨N,y,c,hN,hy,hl,t,ht,hstep,hc⟩ := foreign K Y x _ hd s
  rw [Tangent.resBase_mk, ← map_smul] at hl
  obtain ⟨b,hb,hφ,hplus⟩ := hl
  refine ⟨N,y,t,Periods.col p b,hN,hy,ht,hstep, ?_, ?_⟩
  · intro i
    refine ⟨hb.coeff _, congrFun (congrArg (Periods.col p) hφ) i, ?_⟩
    have hm := (Periods.mem_fil_iff_col 0 _).mp (reads p hplus) i
    rw [map_add, D.val_smul, LinearMap.map_smul_of_tower, Pi.add_apply, Pi.smul_apply,
      Algebra.smul_def] at hm
    exact (BDR.mem_fil_zero _).mp hm
  · intro g hg
    have hg' : g ∈ K.iota.toMonoidHom.range := by
      rw [K.iota_range, IntermediateField.mem_fixingSubgroup_iff]
      rintro _ ⟨v,rfl⟩
      exact hg v
    obtain ⟨g,rfl⟩ := hg'
    refine ⟨c g, ?_, hc g⟩
    rw [scalar_actual, diagonal_col]
    exact congrArg (Periods.col p) (hb.coboundary g)

public lemma kummerTag_of (u)
    (hu : ExpColumn atlas (profile Y.cof) (actual p) (Periods.col p d.val) u) :
    KummerTag (AnchorImpl.betti Y) atlas (actual p) x.val (Periods.col p d.val) u :=
  ⟨hu, pole Y.cof p (Y.cof_weights p) d, x.reduce_eq_zero,
    fun K _ => abroad Y p x d hd (Base.ofField K)⟩

public lemma kummerTag :
    ∃ u, KummerTag (AnchorImpl.betti Y) atlas (actual p) x.val (Periods.col p d.val) u := by
  obtain ⟨z,hz⟩ := CRep.H1.mk_surjective
    (bkExp (base p) _ (Tangent.mk (base p) _ d))
  exact ⟨_, kummerTag_of Y p x d hd _ ((column_iff ..).mpr ⟨z,hz.symm,rfl⟩)⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Libra
