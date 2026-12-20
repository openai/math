module
public import OAI.NumberTheory.BSD.RADCOM.C04.Horizontal.HJet
public import OAI.NumberTheory.BSD.RADCOM.C04.Horizontal.Core
public import OAI.NumberTheory.BSD.RADCOM.C04.Horizontal.JetFan
public import OAI.NumberTheory.BSD.RADCOM.Pencil.Diag.Basic
public import OAI.NumberTheory.BSD.RADCOM.Pencil.Diag.Erase
import OAI.NumberTheory.BSD.RADCOM.C04.Fan.Cylinder
import OAI.NumberTheory.BSD.RADCOM.Rank.On.Spec
import OAI.NumberTheory.BSD.RADCOM.Rank.On.Coh
import OAI.NumberTheory.BSD.RADCOM.C04.Fan.MonoScale
import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Tensor
import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.TensorComp
import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.TotalTensor

/-!
# Proof helpers for horizontal packets

Factorization on diagonal widths.
-/

public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Coh.HJetProof

open HMat Sheet Arr Ob Cut

variable {s t : Finset ℕ} {A B : HMat ℕ} {i : ℕ} {q r : ℚ}

lemma splitAxis (ha : A.DP s) (hi : i ∈ s) :
    ∃ (q : ℚ) (B : HMat ℕ), 0 < q ∧ B.DP (s.erase i) ∧
      A.diagonal i = q ∧ A = q • diagId {i} + B := by
  obtain ⟨q,e⟩ := ha.rat i
  exact ⟨q, _, Rat.cast_pos.mp (e.symm ▸ ha.pos hi), ha.erase hi, e.symm, by
    rw [← e, Rat.cast_smul_eq_qsmul, add_sub_cancel]⟩

lemma diag_axis (i : ℕ) (q : ℚ) : (q • diagId {i}).diagonal i = q := by
  rw [← Rat.cast_smul_eq_qsmul ℝ, diagonal_smul, diagonal_diagId]
  simp

lemma diag_off {i j : ℕ} (hne : i ≠ j) (q : ℚ) : (q • diagId {j}).diagonal i = 0 := by
  rw [← Rat.cast_smul_eq_qsmul ℝ, diagonal_smul, diagonal_diagId]
  simp [hne]

lemma axis (i : ℕ) (hq : 0 < q) : (q • diagId {i}).DP {i} :=
  (DP.diagId _).rat_smul hq

lemma subStep (ha : A.DP s) (hi : i ∈ s) (hr : (r : ℝ) < A.diagonal i) :
    (A - r • diagId {i}).DP s := by
  obtain ⟨q,B,_,hB,e,e'⟩ := splitAxis ha hi
  rw [e] at hr
  have := (axis i (sub_pos.mpr (Rat.cast_lt.mp hr))).add_union hB
  rw [Finset.singleton_union, Finset.insert_erase hi, sub_smul] at this
  rwa [e', add_sub_right_comm]

lemma subSteps {d : ℕ → ℚ} (ha : A.DP s) (h : t ⊆ s)
    (hd : ∀ i ∈ t, (d i : ℝ) < A.diagonal i) :
    (A - ∑ i ∈ t, d i • diagId {i}).DP s := by
  induction t using Finset.induction_on generalizing A with
  | empty => simpa using ha
  | @insert i t hi ih =>
    obtain ⟨h1,h2⟩ := Finset.insert_subset_iff.mp h
    rw [Finset.sum_insert hi, ← sub_sub]
    apply ih (subStep ha h1 (hd _ (Finset.mem_insert_self ..))) h2
    intro j hj
    rw [diagonal_sub, diag_off (by rintro rfl; contradiction), sub_zero]
    exact hd j (Finset.mem_insert_of_mem hj)

variable (W : Coh) [W.Coords] [HorizontalAPI] (E : Curve)

lemma horiz_factor (ha : A.DP s) (hi : i ∈ s) :
    W.horiz E A = W.unary i (A.diagonal i) *
      W.horiz E (A - A.diagonal i • HMat.diagId {i}) := by
  obtain ⟨q,B,hq,hB,e,rfl⟩ := splitAxis ha hi
  rw [W.horiz_add E (axis i hq).toPD hB.toPD (by simp),
    W.horiz_axis E _ hq, e, Rat.cast_smul_eq_qsmul, add_sub_cancel_left]

lemma apart (ha : A.PD s) (hb : B.PD t) (h : Disjoint s t) :
    (W.η.ob (W.horiz E A)).Apart (W.η.ob (W.horiz E B)) := by
  apply W.η.apart_obT
  apply (W.colors_horiz E ha).apart (W.colors_horiz E hb)
  exact Set.disjoint_image_of_injective Nat.cast_injective (Finset.disjoint_coe.mpr h)

variable (a : Color)

lemma hjet_axis (i : ℕ) (q : ℚ) (P b) :
    W.hjet E a (q • diagId {i}) i P b = W.jet (a.curve E) i q P b := by
  rw [hjet, diag_axis, Rat.cast_smul_eq_qsmul, sub_self, W.horiz_zero,
    W.η.ob_one, full_one, mul_one]

lemma hjet_add_left (ha : A.DP s) (hb : B.DP t) (h : Disjoint s t)
    (hi : i ∈ s) (P b) :
    W.hjet E a (A+B) i P b =
      W.hjet E a A i P b * (W.η.ob (W.horiz E B)).full := by
  rw [hjet, diagonal_add, hb.on.diagonal_eq_zero (Finset.disjoint_left.mp h hi),
    add_zero, add_sub_right_comm, W.horiz_add E (ha.erase hi).toPD hb.toPD
      (h.mono_left (Finset.erase_subset ..)),
    W.η.ob_mulT, full_mul, ← mul_assoc]
  rfl

variable [JetLaw]

lemma reg_hjet (ha : A.DP s) (hi : i ∈ s) (P b) :
    W.Reg (W.horiz E A) (W.hjet E a A i P b) := by
  rw [hjet, horiz_factor W E ha hi]
  exact (W.reg_jet ..).mul (W.neutral_horiz E (ha.erase hi).toPD).bundle.reg_full

lemma hjet_le (ha : A.DP s) (hi : i ∈ s) (P b) :
    W.hjet E a A i P b ≤ (W.η.ob (W.horiz E A)).full :=
  (reg_hjet W E a ha hi P b).le

lemma hjet_add_right (ha : A.DP s) (hb : B.DP t) (h : Disjoint s t)
    (hi : i ∈ t) (P b) :
    W.hjet E a (A+B) i P b =
      (W.η.ob (W.horiz E A)).full * W.hjet E a B i P b := by
  rw [add_comm, hjet_add_left W E a hb ha h.symm hi]
  exact (apart W E hb.toPD ha.toPD h.symm).commute_cut (hjet_le W E a hb hi P b) le_rfl

variable {W} in
lemma cut_hjet {V : Coh} [V.Coords] (F : W.Map V) [F.Coords]
    (ha : A.DP s) (hi : i ∈ s) (P b) :
    F.g.cut (W.hjet E a A i P b) = V.hjet E a A i P b := by
  rw [hjet, F.g.cut_mul, F.map_jet, F.g.cut_fullT, ← F.eta_ob, F.ob_horiz E (ha.erase hi).toPD]
  rfl

lemma fan_hjet (ha : A.DP s) (hi : i ∈ s) :
    IsFan ⊥ (W.η.ob (W.horiz E A)).full (A.diagonal i) (W.hjet E a A i) := by
  rw [horiz_factor W E ha hi]
  exact (W.fan_jet (a.curve E) i (ha.pos hi)).map
    (W.scaleOn_right _ _).toLatMapOn (fun _ _ => rfl)

lemma fam_hjet (ha : A.DP s) (ht : t ⊆ s) :
    IsFanFam ⊥ (W.η.ob (W.horiz E A)).full t A.diagonal (W.hjet E a A) where
  le := bot_le
  fan hi := fan_hjet W E a ha (ht hi)
  stable := by
    intro i j hi hj ne g d
    obtain ⟨q,B,hq,hB,e,rfl⟩ := splitAxis ha (ht hi)
    have hx := axis i hq
    have h1 := Finset.mem_singleton_self i
    have h2 : j ∈ s.erase i := Finset.mem_erase.mpr ⟨ne.symm,ht hj⟩
    have hd : Disjoint ({i} : Finset ℕ) (s.erase i) := by simp
    rw [W.horiz_add E hx.toPD hB.toPD hd, e, ← diag_axis i q,
      hjet_add_right W E a hx hB hd h2]
    exact (fan_hjet W E a hx h1).stable_cylinder_right
      (W.scaleOn_right _ _).toLatMapOn
      (fun _ _ => (hjet_add_left W E a hx hB hd h1 ..).symm)
      (hjet_le W E a hB h2 g d)

lemma fam_hdy (ha : A.DP s) (ht : t ⊆ s) :
    IsFanFam ⊥ (W.η.ob (W.horiz E A)).full t A.diagonal (W.hdy E a A) :=
  (fam_hjet W E a ha ht).comp (fun _ => Subtype.val) (fun _ _ => Subtype.val_injective)

variable {p : Nat.Primes} {h : ℝ}

omit [HorizontalAPI] [JetLaw] in
private lemma good_curve (hp : E.Good p) : (a.curve E).Good p := by
  cases a
  · exact hp
  refine ⟨hp.1, ?_⟩
  change ¬ (p.val : ℤ) ∣ 4 * (-1) ^ 3 + 27 * 0 ^ 2
  have : ¬(p.val : ℤ) ∣ 4 := by
    exact_mod_cast Nat.not_dvd_of_pos_of_lt (by decide) hp.1
  simpa using this

lemma fan_hdyAt (hp : E.Good p) (hh : 0 ≤ h) (ha : A.DP s) (hi : i ∈ s) :
    IsFan ⊥ ((W.place p).red h (W.horiz E A)).full
      (A.diagonal i) (W.hdyAt E a p h A i) := by
  have jet := fun (g : (a.curve E).Point KB) => W.reg_jet (a.curve E) i (A.diagonal i) g
  have n := (W.neutral_horiz E (ha.erase hi).toPD).bundle
  rw [horiz_factor W E ha hi]
  refine (W.fan_spec_jet (a.curve E) i (good_curve E a hp) hh (ha.pos hi)).map
    ((W.place p).scaleOn_right hh (jet 0 0).bundle n).toLatMapOn ?_
  intro g d
  rw [hdyAt, hjetAt, hjet, horiz_factor W E ha hi]
  exact (((jet g d).dom (W.place p)).spec_mul_red_full hh n).symm

lemma fam_hdyAt (hp : E.Good p) (hh : 0 ≤ h) (ha : A.DP s) (ht : t ⊆ s) :
    IsFanFam ⊥ ((W.place p).red h (W.horiz E A)).full t A.diagonal (W.hdyAt E a p h A) :=
  (monoScaleOn_spec p hh (W.neutral_horiz E ha.toPD).bundle).isFanFam
    (.ofLen bot_le) (((W.place p).tor_red hh _).strict.isStrictOn bot_le)
    (fam_hdy W E a ha ht)
    (fun _ hi => fan_hdyAt W E a hp hh ha (ht hi)) (fun _ _ _ _ => rfl)

lemma spec_hjet_rect (hp : E.Good p) (hh : 0 ≤ h) (ha : A.DP s) (ht : t ⊆ s)
    (g : ℕ → (a.curve E).Point KB) (d : ℕ → ℝ) (hg : ∀ i ∈ t, g i ∈ (a.curve E).dyadic) :
    (W.place p).spec h (W.horiz E A) (t.sup fun i => W.hjet E a A i (g i) (d i)) =
      t.sup fun i => W.hjetAt E a p h A i (g i) (d i) := by
  let f (i) : (a.curve E).dyadic := if hi : i ∈ t then ⟨g i, hg i hi⟩ else 0
  have he (i) (hi : i ∈ t) : (f i : (a.curve E).Point KB) = g i := by simp [f,hi]
  have m := monoScaleOn_spec p hh (W.neutral_horiz E ha.toPD).bundle
  have h1 := fam_hdy W E a ha ht
  have h2 := fam_hdyAt W E a hp hh ha ht
  have r := m.map_packetRect (.ofLen bot_le)
    (((W.place p).tor_red hh _).strict.isStrictOn bot_le)
    h1 (fun _ hi => h2.fan hi) (fun _ _ _ _ => rfl)
    h1.stable_lo (S := t) (Set.Subset.refl _) f d
  rw [m.lo, packetRect, packetRect, fjoin_bot, fjoin_bot] at r
  refine (congrArg _ (Finset.sup_congr rfl ?_)).trans (r.trans (Finset.sup_congr rfl ?_))
  · intro i hi
    rw [hdy, he _ hi]
  · intro i hi
    rw [hdyAt, he _ hi]

end OAI.NumberTheory.BSD.RADCOM.Coh.HJetProof
