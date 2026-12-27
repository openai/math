module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Placement
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.KummerRes
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.DRFil

/-!
# The polar part

Over a field with a model: formula for the polar part of
de Rham periods in terms of the Lie vector and the formal character.
We use it to deduce K-linearity — in particular, the formula
itself is proved for merely additive forward charts.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common

open Hodge Module
open scoped LocalIntAlgebra

variable {p : Nat.Primes} {K : Base p}

namespace Hodge.BDR

/-- `b` has at most a simple pole, with leading term x/t. -/
structure Leading (b : BDR p) (x : Cp p) : Prop where
  regular : t p * b ∈ fil p 0
  residue : residue (t p * b) = x

namespace Leading

variable {b b' : BDR p} {x y : Cp p}

lemma zero_iff : Leading b 0 ↔ b ∈ fil p 0 := by
  have e : t p * b ∈ fil p 1 ↔ b ∈ fil p 0 := by
    rw [mul_comm, ← zpow_one (t p),mul_t_mem_fil_iff,sub_self]
  rw [← e]
  exact ⟨fun h => (residue_eq_zero_iff ((mem_fil_zero _).mp h.regular)).mp h.residue,
    fun h => ⟨fil_anti p zero_le_one h,residue_eq_zero h⟩⟩

lemma sub (h : Leading b x) (h' : Leading b' y) : Leading (b-b') (x-y) := by
  constructor
  · rw [mul_sub]; exact sub_mem h.regular h'.regular
  · rw [mul_sub,map_sub,h.residue,h'.residue]

lemma smul (h : Leading b x) (z : K) : Leading (z • b) (z • x) := by
  constructor
  · rw [mul_smul_comm]; exact Submodule.smul_of_tower_mem _ z h.regular
  · rw [mul_smul_comm, LinearMap.map_smul_of_tower,h.residue]

lemma cancel {z : K} (hz : z ≠ 0) (h : Leading (z • b) (z • x)) : Leading b x := by
  simpa only [inv_smul_smul₀ hz] using h.smul z⁻¹

lemma integral {n : ACris p} (hb : b * t p = algebraMap _ _ n) :
    Leading b (ACris.θ n) := by
  rw [mul_comm, IsScalarTower.algebraMap_apply _ (BDRPlus p)] at hb
  constructor
  · rw [hb,mem_fil_zero]
    exact ⟨_,rfl⟩
  · rw [hb,residue_plus,← ACris.θ_val]

end Leading
end Hodge.BDR

namespace GroupModel

open GS

variable {Y : GS K} [Y.IsSemiAV]
  (M : GroupModel (LocalInt K) Y)
  [M.scheme.IsSmooth] [M.scheme.Separated] [M.scheme.FiniteType]
  (e : M.scheme.CharPairing K)
  (hn : NoCrisFixed K (Y.VpRep p))
  {J : Y.Lie →+ Tangent K (Y.VpRep p)} (hJ : Y.Fits K J)

include hn hJ

local notation "V" => Y.VpRep p
local notation "T" => M.scheme.intTate K
local notation "O" => CpInt p

lemma reads {x} {a : M.scheme.IntArc K}
    (ha : a.x = M.scheme.lieExtend O x) :
    ReadsLog K V (M.pole e a) (J (p.val^2 • M.lie x)) := by
  obtain ⟨y,hy,he⟩ := M.exp_log x
  obtain ⟨c,hc,hp,hf⟩ := M.pole_kummer e ha
  rw [← hy] at hc
  obtain ⟨b,hb,hf',hr⟩ := hJ y c hc
  rw [hp.unique hb hf hf' hn, ← he]
  exact hr

open BDR

/-- Pole residue formula, tested on coordinate l with integral restriction m. -/
lemma pole_residue (ht : M.scheme.IntTateResults K)
    (x : M.scheme.Lie) (d : DR K V) (hd : Tangent.mk K V d = J (M.lie x))
    (l : Dual ℚ_[p] V) (m : Dual ℤ_[p] T)
    (hm : ∀ v, algebraMap _ _ (m v) = l (M.includeTate v)) :
    Leading (d.val l) (-(Gm.dlog O
      ((e.test (IntArc.asChar m)).diff (M.scheme.lieExtend O x)) : Cp p)) := by
  obtain ⟨a,ha⟩ := M.scheme.intArc_exists K ht (M.scheme.lieExtend O x)
  have h := M.reads e hn hJ ha
  rw [map_nsmul, ← hd, ← map_nsmul] at h
  have h1 := Leading.zero_iff.mpr (h.mk_regular l)
  have h2 := Leading.integral (a.coef_mul_t e m)
  rw [a.numerator_θ,ha] at h2
  rw [Periods.add_apply,pole,a.period_apply _ _ _ _ _ hm] at h1
  have h3 := h1.sub h2
  rw [add_sub_cancel_left,zero_sub, ← Nat.cast_smul_eq_nsmul K,D.val_smul,Periods.smul_apply] at h3
  refine Leading.cancel (z := ((p.val^2 : ℕ) : K)) (by simp [p.prop.ne_zero]) ?_
  rw [smul_neg,Nat.cast_smul_eq_nsmul _ _ (_ : Cp p),nsmul_eq_mul,Nat.cast_pow]
  push_cast at h3 ⊢
  exact h3

variable (ht : M.scheme.IntTateResults K)
include ht

private lemma scale_lie (c : LocalInt K) (x : M.scheme.Lie) :
    J (c.val • M.lie x) = c.val • J (M.lie x) := by
  obtain ⟨e⟩ := ht.pairing
  obtain ⟨d,hd⟩ := Tangent.mk_surjective K V (J (M.lie x))
  obtain ⟨d',hd'⟩ := Tangent.mk_surjective K V (J (M.lie (c • x)))
  rw [← show M.lie (c • x) = c.val • M.lie x from ((map_smul ..).trans
    (IsScalarTower.algebraMap_smul K c _).symm),
    ← hd, ← hd', ← map_smul, ← sub_eq_zero, ← map_sub,Tangent.mk_eq_zero]
  intro l
  obtain ⟨b,hb,m,hm⟩ := IntArc.clear V M.includeTate l
  have h := (M.pole_residue e hn hJ ht _ d' hd' _ m hm).sub
    ((M.pole_residue e hn hJ ht _ d hd _ m hm).smul c.val)
  have h0 (w : M.scheme.Lie) :
      (Gm.dlog O ((e.test (IntArc.asChar m)).diff (M.scheme.lieExtend O (c • w)))).val =
        c.val • (Gm.dlog O ((e.test (IntArc.asChar m)).diff (M.scheme.lieExtend O w))).val := by
    rw [map_smul, ← IsScalarTower.algebraMap_smul O c,map_smul,map_smul,Algebra.smul_def c.val]
    rfl
  rw [h0,smul_neg,sub_self,Leading.zero_iff] at h
  change (d' - c.val • d).val (b • l) ∈ _ at h
  rw [map_smul] at h
  exact ((Submodule.restrictScalars ℚ_[p] (fil p 0)).smul_mem_iff hb).mp h

lemma chart_scaling [CategoryTheory.IsIso M.generic]
    (z : K) (v : Y.Lie) :
    J (z • v) = z • J v := by
  suffices h : ∀ z : K, ‖z‖ ≤ 1 → ∀ v, J (z • v) = z • J v by
    rcases le_or_gt ‖z‖ 1 with hz | hz
    · exact h _ hz _
    have hz0 := norm_pos_iff.mp (zero_lt_one.trans hz)
    have hh := h z⁻¹ (by rw [norm_inv]; exact inv_le_one_of_one_le₀ hz.le) (z • v)
    rw [inv_smul_smul₀ hz0] at hh
    rw [hh,smul_inv_smul₀ hz0]
  intro z hz v
  obtain ⟨n,hn',x,hx⟩ := M.placed_log v
  have h : J (z • M.lie x) = z • J (M.lie x) :=
    M.scale_lie hn hJ ht ⟨z,hz⟩ x
  rw [← smul_right_inj (show (n : K) ≠ 0 by exact_mod_cast hn'),
    Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul,
    ← map_nsmul, smul_comm n z, smul_comm n z, ← map_nsmul, ← hx,
    smul_comm z, map_nsmul, map_nsmul,h, smul_comm]

end GroupModel
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
