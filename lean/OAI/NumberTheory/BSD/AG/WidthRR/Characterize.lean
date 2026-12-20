module

public import OAI.NumberTheory.BSD.AG.Widths.Pull
public import OAI.NumberTheory.BSD.AG.Widths.PullOK

import OAI.NumberTheory.BSD.AG.Widths.Shear
import OAI.NumberTheory.BSD.AG.FMat.Det
import OAI.NumberTheory.BSD.AG.FMat.Order
import OAI.NumberTheory.BSD.AG.Grade.Generate

/-!
# Characterizing the determinant by elementary moves

Suppose a putative dimension on strictly positive ordinary widths

* works for the empty scope
* scales as expected for adding an independent axis
* survives change of variables (even on doubled widths only)
* has vanishing second differences along certain rank one steps

Then it necessarily equals the determinant.

A key trick to prove this on doubled widths: use rank one interpolation
from two values of the parameter *both* allowing elimination of one
off-diagonal row by an integral shear.
-/

noncomputable section

namespace OAI.NumberTheory.BSD.AG.WidthRR

open scoped ComplexOrder
open FMat

public structure DimensionRules (f : Scope → Width → ℂ) : Prop where
  empty : f ∅ 0 = 1
  block {J : Scope} {W : Width} (hw : RawWidth false W) (hp : W.PD J)
      {i : Axis} (hi : i ∉ J) {n : ℕ} (hn : 0 < n) :
    f (insert i J) (W + n • i.sq) = f J W * n
  shear {J : Scope} {W M N : Width}
      (hw : RawWidth false W) (hj : W.In J)
      (hm : AGSubst false false M) (hn : AGSubst false false N)
      (hmj : M.In J) (hnj : N.In J) (hmn : M * N = projW J) (hnm : N * M = projW J) :
    f J (pullW M (2 • W)) = f J (2 • W)
  mid {J : Scope} {W : Width} (hw : RawWidth false W) (hp : W.PD J)
      {c : Color} {x : MarkRow} (hx : AGRow false c x) (hj : x.support ⊆ J)
      {n : ℕ} (hn : n = 2 ∨ n = 3 ∧ PureRow false x) :
    let V := n • FMat.outer x
    f J W + f J (W + V + V) = 2 * f J (W + V)

variable {J : Scope} {W : Width} {f : Scope → Width → ℂ}

private theorem back (d : ℕ → ℂ) {a : ℕ} (ha : 0 < a)
    (h₁ : d 1 = 0) (h₂ : d (a+1) = 0)
    (h : ∀ k, d k + d (k+1+1) = 2 * d (k+1)) : d 0 = 0 := by
  have hdiff (k : ℕ) : d (k+1) = d k - d 0 := by
    induction k with
    | zero => rw [sub_self, h₁]
    | succ k ih =>
      linear_combination h k + ih
  have he (k : ℕ) : d (k+1) = -(k:ℂ) * d 0 := by
    induction k with
    | zero => simp [h₁]
    | succ k ih =>
      rw [hdiff, ih, Nat.cast_succ]
      ring
  have ha' : -(a:ℂ) ≠ 0 := neg_ne_zero.mpr (Nat.cast_ne_zero.mpr ha.ne')
  exact (mul_eq_zero.mp ((he a).symm.trans h₂)).resolve_left ha'

public theorem pd_step (hp : W.PD J) {x : MarkRow} (hj : x.support ⊆ J) (n : ℕ) :
    (W + n • outer x).PD J :=
  hp.add_psd ((In.outer hj).smul _) ((PSD.outer x).smul n.zero_le)

private def Good (f : Scope → Width → ℂ) (J : Scope) (W : Width) : Prop :=
  f J W = W.det J

private theorem interpolate (r : DimensionRules f) (hw : RawWidth false W) (hp : W.PD J)
    {c : Color} {x : MarkRow} (hx : AGRow false c x) (hj : x.support ⊆ J)
    {n : ℕ} (hn : n = 2 ∨ n = 3 ∧ PureRow false x)
    {a : ℕ} (ha : 0 < a)
    (h : ∀ k : ℕ, k = 1 ∨ k = a+1 → Good f J (W + (k*n) • outer x)) :
    Good f J W := by
  let A (k : ℕ) := W + (k*n) • outer x
  have z : A 0 = W := by simp [A]
  rw [← z, Good, ← sub_eq_zero]
  apply back (fun k => f J (A k) - (A k).det J) ha
    (sub_eq_zero.mpr (h 1 (.inl rfl))) (sub_eq_zero.mpr (h (a+1) (.inr rfl)))
  have step (k : ℕ) : A (k+1) = A k + n • outer x := by
    simp only [A, add_mul, one_mul, add_smul, add_assoc]
  intro k
  have h₁ := r.mid (W := A k) (hw.add (hx.outer.nsmul _)) (pd_step hp hj _) hx hj hn
  dsimp only at h₁
  rw [← step, ← step] at h₁
  have h₂ := (A (k+1)).det_outer_mid_smul (s := J) x (n : ℤ)
  rw [natCast_zsmul, ← step, show A (k+1) - _ = A k from sub_eq_iff_eq_add.mpr (step k)] at h₂
  linear_combination h₁ - h₂

/-! ### Reduction to doubled widths -/

/-- Good on an entire class among PD widths. -/
private def OnClass (f : Scope → Width → ℂ) (J : Scope) (B : Width) : Prop :=
  ∀ W : Width, RawWidth false W → W.PD J →
    ∀ U, RawWidth false U → W = B + 2 • U → Good f J W

private theorem shift (r : DimensionRules f)
    (hw : RawWidth false W) (hj : W.In J) :
    RawWidth false W ∧ ∀ B, OnClass f J B → OnClass f J (B+W) := by
  apply hw.outer_induction hj (fun W =>
    RawWidth false W ∧ ∀ B, OnClass f J B → OnClass f J (B+W))
  · exact ⟨.zero, fun _ h => by rwa [add_zero]⟩
  · rintro V Z ⟨hv,sv⟩ ⟨hz,sz⟩
    refine ⟨hv.add hz, fun B h => ?_⟩
    rw [← add_assoc]
    exact sz _ (sv _ h)
  · rintro V ⟨hv,sv⟩
    refine ⟨hv.neg, fun B h T ht hp U hu he =>
      sv B h T ht hp (U - V) (hu.sub hv) ?_⟩
    rw [he]; abel
  · intro c x hx hj hpure _ _
    refine ⟨hx.outer, ?_⟩
    intro B h T ht hp U hu he
    refine interpolate r ht hp hx hj (.inr ⟨rfl, fun i _ _ => hpure i⟩) (a := 2)
      (by decide) ?_
    intro k hk
    obtain ⟨m,hm⟩ : ∃ m : ℕ, 1 + k * 3 = 2 * m := by
      rcases hk with rfl|rfl
      · exact ⟨2,rfl⟩
      · exact ⟨5,rfl⟩
    apply h _ (ht.add (hx.outer.nsmul _)) (pd_step hp hj _)
      (U + m • outer x) (hu.add (hx.outer.nsmul _))
    rw [he, smul_add, ← mul_smul, ← hm, add_smul, one_smul]
    abel

private theorem reduce (r : DimensionRules f)
    (even : ∀ U : Width, RawWidth false U → U.PD J → Good f J (2 • U))
    (hw : RawWidth false W) (hp : W.PD J) : Good f J W := by
  have base : OnClass f J 0 := by
    rintro _ _ h U hu rfl
    rw [zero_add] at h ⊢
    refine even U hu ?_
    have q := h.smul (show (0:ℝ) < 2⁻¹ by norm_num)
    rwa [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, Nat.cast_ofNat, inv_mul_cancel₀ (by norm_num),
      one_smul] at q
  exact (shift r hw hp.supp).2 0 base W hw hp 0 .zero (by simp)

private def AllGood (f : Scope → Width → ℂ) (J : Scope) : Prop :=
  ∀ W : Width, RawWidth false W → W.PD J → Good f J W

/-! ### Blocks -/

variable {i : Axis}

private theorem diagonal (hw : RawWidth false W) (hp : W.PD J) (hi : i ∈ J) :
    ∃ n : ℕ, 0 < n ∧ W i i = n := by
  have h := hp.diag_pos hi
  obtain ⟨n,he⟩ := real_mem_ZI (hw.int rfl rfl) h.2.symm
  rw [he] at h
  have hn : 0 < n := by exact_mod_cast h
  refine ⟨n.toNat, by omega, he.trans ?_⟩
  exact_mod_cast (Int.toNat_of_nonneg hn.le).symm

private theorem block (r : DimensionRules f) (ih : AllGood f J) (hi : i ∉ J)
    (hw : RawWidth false W) (hp : W.PD (insert i J))
    (h : ∀ j ∈ J, W i j = 0) : Good f (insert i J) W := by
  have hi' := Finset.mem_insert_self i J
  obtain ⟨n,hn,he⟩ := diagonal hw hp hi'
  let V := W.restrict J J
  have hv : RawWidth false V := hw.restrict J
  have hsub := Finset.subset_insert i J
  have hpd : V.PD J := hp.restrict hsub
  have split : W = V + n • i.sq := by
    refine hp.supp.ext ((hpd.supp.mono hsub).add ((In.sq hi').smul _)) ?_
    have ne {j} (hj : j ∈ J) : j ≠ i := by rintro rfl; contradiction
    intro j hj' k hk'
    rw [FMat.add_apply, restrict_apply, Axis.nsmul_sq, single_apply]
    rcases Finset.mem_insert.mp hj' with rfl|hj <;> rcases Finset.mem_insert.mp hk' with rfl|hk
    · simp [hi, he]
    · simp [hi, ne hk, h _ hk]
    · simp only [hi, and_false, ne hj, false_and, ite_false, add_zero]
      rw [← hw.herm, star_apply, h _ hj, star_zero]
    · simp [hj, hk, ne hj]
  rw [split, Good, r.block hv hpd hi hn, ih _ hv hpd, Axis.nsmul_sq,
    hpd.supp.2.det_add_single hi]

/-! ### If the row can be cleared -/

variable {x : MarkRow}

private theorem clear (r : DimensionRules f) (ih : AllGood f J) (hi : i ∉ J)
    (hw : RawWidth false W) (hp : W.PD (insert i J))
    (hx : AGRow false i.color x) (hj : x.support ⊆ insert i J)
    (hz : x i = 0) (he : ∀ j ∈ J, W i j + W i i * x j = 0) :
    Good f (insert i J) (2 • W) := by
  let I := insert i J
  have hi' : i ∈ I := Finset.mem_insert_self ..
  let M := shearW I i x
  let N := shearW I i (-x)
  have hm : AGSubst false false M := hx.shearW rfl
  have hn : AGSubst false false N := hx.neg.shearW rfl
  have hmj : M.In I := In.shearW hi' hj
  have hnj : N.In I := In.shearW hi' (by simpa)
  have mn := shearW_mul_neg hi' hj hz
  have nm := shearW_neg_mul hi' hj hz
  have hdet : M.det I = 1 := det_shear hz
  have hp' : (2 • W).PD I := by rw [two_smul]; exact hp.add hp
  have hg : Good f I (pullW M (2 • W)) := by
    apply block r ih hi ((hw.nsmul _).pullW hm) (hp'.conj_of_left_inverse hmj nm)
    intro j hj'
    rw [hp'.supp.pullW_shearW_apply, hz, star_zero, zero_mul, zero_mul,
      add_zero, add_zero, two_smul, FMat.add_apply, FMat.add_apply]
    linear_combination 2 * he j hj'
  rw [Good, ← r.shear hw hp.supp hm hn hmj hnj mn nm, hg]
  refine hp'.supp.det_conj.trans ?_
  rw [hdet, star_one, one_mul, mul_one]

/-! ### Engineering two clearable rows -/

private theorem doubled (r : DimensionRules f) (ih : AllGood f J) (hi : i ∉ J)
    (hw : RawWidth false W) (hp : W.PD (insert i J)) :
    Good f (insert i J) (2 • W) := by
  let I := insert i J
  have hi' : i ∈ I := Finset.mem_insert_self ..
  obtain ⟨a,ha,he⟩ := diagonal hw hp hi'
  let b := W.rf i - a • i.row
  have hb : AGRow false i.color b := by
    have h : AGRow false i.color (W.rf i) := {
      toBlockRow := hw.toBlock.rf i
      rat := hw.rat i
      int := fun _ => hw.int rfl
    }
    exact h.sub (i.agRow.nsmul _)
  have hiS := Axis.support_row_subset hi'
  have hbj : b.support ⊆ I :=
    Finsupp.support_sub.trans (Finset.union_subset
      (hp.supp.2.support_rf i) (Finsupp.support_smul.trans hiS))
  have hbi : b i = 0 := by simp [b, he]
  -- Interpolate along the square of y.
  let y := i.row - (2*a+3) • b
  have hy : AGRow false i.color y := i.agRow.sub (hb.nsmul _)
  have hyj : y.support ⊆ I :=
    Finsupp.support_sub.trans (Finset.union_subset hiS (Finsupp.support_smul.trans hbj))
  have hyi : y i = 1 := by simp [y, hbi]
  have hp' : (2 • W).PD I := by rw [two_smul]; exact hp.add hp
  apply interpolate r (hw.nsmul 2) hp' hy hyj (.inl rfl) ha
  intro n hn
  -- For both values the first row is cleared by (n+1) b.
  rw [mul_comm n, mul_smul, ← smul_add]
  refine clear r ih hi (hw.add (hy.outer.nsmul _)) (pd_step hp hyj _)
    (hb.nsmul (n+1)) (Finsupp.support_smul.trans hbj)
    (by rw [Finsupp.smul_apply, hbi, smul_zero]) ?_
  intro j hj
  have hz : i.row j = 0 := by
    rw [Axis.row_apply, ite_eq_right (show j ≠ i by rintro rfl; contradiction)]
  have hbj' : b j = W i j := by simp [b, hz]
  have hyj' : y j = -((2*a+3) • W i j) := by
    rw [Finsupp.sub_apply, Finsupp.smul_apply, hz, hbj', zero_sub]
  simp only [FMat.add_apply, FMat.smul_apply, outer_apply, Finsupp.smul_apply,
    hyi, hyj', star_one, hbj', he, nsmul_eq_mul]
  rcases hn with rfl|rfl <;> push_cast <;> ring

private theorem all_good (r : DimensionRules f) (J : Scope) : AllGood f J := by
  induction J using Finset.induction with
  | empty =>
    intro W hw hp
    have : W = 0 := hp.supp.ext (.zero) (by simp)
    rw [this, Good, det_empty, r.empty]
  | insert i J hi ih =>
    intro W hw hp
    exact reduce r (fun _ => doubled r ih hi) hw hp

public theorem DimensionRules.eq_det (r : DimensionRules f)
    (hw : RawWidth false W) (hp : W.PD J) : f J W = W.det J :=
  all_good r J W hw hp

end OAI.NumberTheory.BSD.AG.WidthRR
