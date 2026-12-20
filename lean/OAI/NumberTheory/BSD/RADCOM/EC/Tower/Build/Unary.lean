module
public import OAI.NumberTheory.BSD.RADCOM.EC.Tower.Bridge
public import OAI.NumberTheory.BSD.RADCOM.EC.Coord.WidthRank
import OAI.NumberTheory.BSD.RADCOM.EC.Tower.Build.Pencil
import OAI.NumberTheory.BSD.RADCOM.EC.Tower.BridgeAPI
import OAI.NumberTheory.BSD.RADCOM.EC.Tower.Basic
import OAI.NumberTheory.BSD.RADCOM.EC.Tower.Standard
import OAI.NumberTheory.BSD.RADCOM.EC.Tower.WidthBasic
import OAI.NumberTheory.BSD.RADCOM.HMat.DetBasic

/-!
# Unary cases of the tower laws

By the WidthRank input, at positive unary width `q`, dimensions at
sufficiently divisible levels `D` equal `D² q`. Thus pencil lifting
holds by dimension count.

Also there cannot be sections at negative width. Else such a nonzero
section has nonzero product with at least one of the two sections of a
pencil at the opposite (positive) width. This product is therefore a
nonzero scalar; hence the negative-width section is a unit. But then
the positive width has rank at most one, contradiction.
-/

namespace OAI.NumberTheory.BSD.RADCOM.Tower.Construction

open Filter Module HMat

variable {T : Tower} {i : ℕ} {q : ℚ} {s t a : T.A}

section Opposite

variable [T.BasicLaws] {W : HMat ℕ}

private lemma unit_aux (hs : s ∈ T.H (-W)) (ht : t ∈ T.H W)
    (hn : ¬IsUnit s) : t*s = 0 := by
  have := T.mul_mem ht hs
  rw [add_neg_cancel, T.mem_H_zero] at this
  obtain ⟨x,hx⟩ := this
  obtain rfl | h := eq_or_ne x 0
  · rw [← hx, map_zero]
  · have hu := (isUnit_iff_ne_zero.mpr h).map (algebraMap KB T.A)
    rw [hx] at hu
    exact (hn (isUnit_of_mul_isUnit_right hu)).elim

private lemma unit (h : W.Step) (ha : a ∈ T.H (-W)) (hne : a ≠ 0) :
    IsUnit a := by
  by_contra hn
  obtain ⟨s,t,hp⟩ := exists_pencil (T := T) h
  exact hne (hp.bpf.cancel (by rw [mul_zero]; exact unit_aux ha hp.left hn)
    (by rw [mul_zero]; exact unit_aux ha hp.right hn))

private lemma rank_le [T.Levels] (h : W.Step) (ha : a ∈ T.H (-W)) (hne : a ≠ 0) (D : ℕ) :
    finrank KB (T.level D W) ≤ 1 := by
  obtain ⟨p,hp⟩ := T.pts_nonempty
  let f := p.toLinearMap.comp (T.level D W).subtype
  have hf : Function.Injective f := by
    apply (injective_iff_map_eq_zero f).mpr
    intro x hx
    change p x = 0 at hx
    have := T.mul_mem ha (T.level_le D W x.property)
    rw [neg_add_cancel, T.mem_H_zero] at this
    obtain ⟨c,hc⟩ := this
    have : c = 0 := by simpa [hx] using congrArg p hc
    apply Subtype.ext
    change x.val = 0
    apply (unit h ha hne).mul_right_inj.mp
    rw [← hc, this, map_zero, mul_zero]
  simpa using LinearMap.finrank_le_finrank_of_injective hf

end Opposite

variable [Curve.WidthRank] [T.CoreBridge]

private lemma rank (T : Tower) [T.CoreBridge] (i : ℕ) (hq : 0 < q) :
    ∀ᶠ D in divFilter, (finrank KB (T.level D (q • diagId {i})) : ℝ) = D^2 * (q : ℝ) := by
  have h : (q • diagId {i}).Allowed := (Graded.diagId _).rat_smul _
  filter_upwards [divFilter.eventually_pos,h.eventually_doubled_sq] with D hD hd
  rw [(T.levelEquiv hD hd.standard).finrank_eq, levelLine,
    Curve.WidthRank.finrank T.E kbI (s := {i}) hd.standard]
  all_goals
    rw [← Nat.cast_smul_eq_nsmul ℝ, ← Rat.cast_smul_eq_qsmul ℝ, smul_smul, Nat.cast_pow]
  · rw [smul_restr, restr_diagId, det_smul, abs_of_pos (by positivity)]
    simp
  · exact (on_diagId _).smul _
  · exact (posDefOn_diagId _).smul (by positivity)

variable [T.BasicLaws] [T.Levels]

public lemma nonneg_unary (ha : a ∈ T.H (q • diagId {i})) (hne : a ≠ 0) :
    0 ≤ q := by
  by_contra! hq
  have h : 0 < -q := neg_pos.mpr hq
  obtain ⟨n,hn⟩ := exists_nat_gt (1 / ((-q : ℚ) : ℝ))
  have ev : ∀ᶠ D in divFilter, n ≤ D := (eventually_ge_atTop n).filter_mono divFilter.le_atTop
  obtain ⟨D,hD,he⟩ := (ev.and (rank T i h)).exists
  have gt : 1 < (D : ℝ)^2 * ((-q : ℚ) : ℝ) := by
    rw [← div_lt_iff₀ (by exact_mod_cast h : 0 < ((-q : ℚ) : ℝ))]
    exact hn.trans_le (by exact_mod_cast hD.trans (Nat.le_self_pow (by decide) D))
  rw [← he] at gt
  apply gt.not_ge
  exact_mod_cast rank_le ((Step.axis i).rat_smul h.le)
    (by rw [neg_smul, neg_neg]; exact ha) hne D

public lemma pencil_lift_unary {v : ℚ} (h : T.Pencil (q • diagId {i}) s t) (hq : 0 ≤ q)
    (ha : a ∈ T.H (v • diagId {i})) (hv : 2*q < v) :
    ∃ u ∈ T.H (v • diagId {i} - q • diagId {i}),
      ∃ w ∈ T.H (v • diagId {i} - q • diagId {i}), a = s*u + t*w := by
  refine pencil_lift_dim h ha ?_
  filter_upwards [rank T i (show 0 < v by linarith), rank T i (show 0 < v-q by linarith),
    rank T i (show 0 < v-q-q by linarith)] with D h₀ h₁ h₂
  rw [← sub_smul, ← sub_smul]
  apply Nat.cast_injective (R := ℝ)
  rw [Nat.cast_add, Nat.cast_mul, h₀, h₁, h₂]
  push_cast; ring

end OAI.NumberTheory.BSD.RADCOM.Tower.Construction
