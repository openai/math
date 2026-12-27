module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Macro.Roll.Peek
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Macro.Obj.Purity

/-! Calculus of full-band objects of Rolls. -/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.Filter Filter

namespace BSD.Ad.Macro

variable {I : Type} {e : Macro I}

lemma fits_film (e : Macro I) {α : Type} [Finite α] (A : Strip I α) :
    e.full.Fits A.outer (film I α) := by
  refine e.eventually_full (Eventually.of_forall fun i => ?_)
  exact (tendsto_window α).eventually (eventually_ge_atTop (A i))

lemma Fits.outer {α : Type} {A B : Strip I α} (h : e.Fits B A) :
    e.full.Fits B.outer A.outer := e.eventually_fst.mpr h

namespace Roll

open Obj
open World.Pad (exp_det)

variable {J K : Span}
variable {α β γ δ : Type}
variable [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
variable [Fintype γ] [DecidableEq γ] [Fintype δ] [DecidableEq δ]

variable (x y : e.Roll J α) (z w : e.Roll J β)

lemma rep_full : x.full.Rep (x.views (film I α)) := x.rep_peek _

lemma caps_full : x.full.Caps J.lo J.hi := x.caps_peek _

lemma rep_restrict (A : Strip I α) :
    (x.restrict A).Rep (fun j => (x.p j.1).view (A j.1)) :=
  x.rep_peek A.outer

lemma restrict_eq_digits (A : Strip I α) :
    x.restrict A = x.full.digits A.outer :=
  (x.digits_peek (e.fits_film A)).symm

lemma digits_full {A : Strip (I × ℕ) α} (h : e.full.Fits A (film I α)) :
    x.full.digits A = x.peek A :=
  x.digits_peek h

lemma len_full_sub :
    x.full.len - y.full.len = x.len - y.len := by simp [len_full]

lemma len_monotone {x y : e.Roll J α} (h : x.full ≤ y.full) : x.len ≤ y.len := by
  rw [← sub_nonneg, ← len_full_sub]
  exact sub_nonneg.mpr (len_mono h)

lemma eq_full_of_len {x y : e.Roll J α} (h : x.full ≤ y.full) (k : y.len ≤ x.len) :
    x.full = y.full := by
  apply eq_of_len h
  rw [← sub_nonneg, len_full_sub]
  exact sub_nonneg.mpr k

lemma peek_mono {x y : e.Roll J α} (h : x.full ≤ y.full) (A : Strip (I × ℕ) α) :
    x.peek A ≤ y.peek A :=
  D_eq_zero.mp (le_antisymm ((D_peek_le ..).trans_eq (D_eq_zero.mpr h)) (D_nonneg ..))

lemma peek_congr {x y : e.Roll J α} (h : x.full = y.full) (A : Strip (I × ℕ) α) :
    x.peek A = y.peek A :=
  le_antisymm (peek_mono h.le A) (peek_mono h.ge A)

lemma full_congr {x y : e.Roll J α} (h : ∀ᶠ i in e.filter, x.p i = y.p i) :
    x.full = y.full := by
  refine (x.rep_full.congr ?_).unique y.rep_full
  filter_upwards [e.eventually_fst.mpr h] with j hj
  rw [views, views, hj]

lemma full_ten :
    (x.full.tensor z.full).Iso (Wire.bundle (film I (α ⊕ β))) (x.ten z).full :=
  x.peek_ten z (film I (α ⊕ β))

lemma full_perm (a : α ≃ β) :
    x.full.Iso (Wire.relabel a (film I β)) (x.perm a).full :=
  x.peek_perm a (film I β)

@[simp] lemma ten_full_le :
    (x.ten z).full ≤ (y.ten w).full ↔ x.full ≤ y.full ∧ z.full ≤ w.full :=
  ((x.full_ten z).le_iff (y.full_ten w)).symm.trans tensor_le_tensor

@[simp] lemma ten_full_eq :
    (x.ten z).full = (y.ten w).full ↔ x.full = y.full ∧ z.full = w.full :=
  ((x.full_ten z).eq_iff (y.full_ten w)).symm.trans tensor_inj

@[simp] lemma perm_full_eq (a : α ≃ β) :
    (x.perm a).full = (y.perm a).full ↔ x.full = y.full :=
  ((x.full_perm a).eq_iff (y.full_perm a)).symm

/-! ## Action -/

variable (g : I → Matrix α α ℝ)


lemma act_one : x.act 1 = x := ext fun _ => World.Pad.Deck.act_one _

lemma act_low : (x.low y).act g = (x.act g).low (y.act g) :=
  ext fun _ => (World.Pad.Deck.act_low ..).symm

lemma act_high : (x.high y).act g = (x.act g).high (y.act g) :=
  ext fun _ => (World.Pad.Deck.act_high ..).symm

lemma clip_act (h : K ≤ J) :
    (x.act g).clip h = (x.clip h).act g :=
  ext fun _ => World.Pad.Deck.act_clip _ _ h

lemma len_act :
    (x.act g).len = x.len - J.width • e.dense (fun i => Real.log |(g i).det|) := by
  rw [len,len]
  ddense
  exact Eventually.of_forall fun i => World.Pad.Deck.len_act (x.loc i) (g i)

lemma len_full_act :
    (x.act g).full.len = x.full.len - J.width • e.dense (fun i => Real.log |(g i).det|) := by
  rw [len_full,len_act,len_full]
  abel

lemma d2_act :
    (x.act g).full.d2 (y.act g).full = x.full.d2 y.full := by
  rw [d2_full, d2_full]
  simp only [p_act, World.Pad.Deck.act_dist]

lemma D_act :
    (x.act g).full.D (y.act g).full = x.full.D y.full := by
  rw [D_full, D_full]
  simp only [p_act, World.Pad.gap_act (x.loc _) (y.loc _)]

@[simp] lemma act_full_le :
    (x.act g).full ≤ (y.act g).full ↔ x.full ≤ y.full := by
  rw [← D_eq_zero, ← D_eq_zero, D_act]

@[simp] lemma act_full_eq :
    (x.act g).full = (y.act g).full ↔ x.full = y.full := by
  rw [le_antisymm_iff,act_full_le,act_full_le,← le_antisymm_iff]

lemma pure_act_iff :
    (x.act g).full.Pure J.lo J.hi ↔ x.full.Pure J.lo J.hi := by
  let L := e.dense (fun i => Real.log |(g i).det|)
  have key (t : ℝ) (ht : t ∈ Set.Icc J.lo J.hi) :
      ((x.act g).full.clip J.lo t).len = (x.full.clip J.lo t).len - (t-J.lo) • L := by
    let K : Span := ⟨J.lo,t,ht.1,(sub_le_sub_right ht.2 _).trans J.small⟩
    have h : K ≤ J := ⟨le_rfl,ht.2⟩
    simpa only [← clip_act, full_clip] using! (x.clip h).len_full_act g
  constructor
  · intro h
    refine Pure.of_clip_len x.caps_full ((x.act g).full.size J.lo J.hi + L) (fun t ht => ?_)
    dlinarith [h.clip_len le_rfl ht.1 ht.2, key t ht]
  · intro h
    refine Pure.of_clip_len (caps_full _) (x.full.size J.lo J.hi - L) (fun t ht => ?_)
    dlinarith [h.clip_len le_rfl ht.1 ht.2, key t ht]

lemma full_act_act {g h : I → Matrix α α ℝ}
    (hg : ∀ᶠ i in e.filter, (g i).det ≠ 0) (hh : ∀ᶠ i in e.filter, (h i).det ≠ 0) :
    ((x.act g).act h).full = (x.act (h*g)).full := by
  apply full_congr
  filter_upwards [hg,hh] with i gi hi
  exact (World.Pad.Deck.act_mul _ hi gi).symm

lemma full_act_congr {g h : I → Matrix α α ℝ} (k : g =ᶠ[e.filter] h) :
    (x.act g).full = (x.act h).full := by
  apply full_congr
  filter_upwards [k] with i ki
  simp only [p_act, ki]

lemma act_neg : x.act (-g) = x.act g :=
  ext fun i => (x.round i).act_neg _

/-! ## Dilation -/

variable (s t : I → ℝ)

lemma dilate_zero : x.dilate 0 = x :=
  ext fun i => (x.p i).dilate_zero

lemma dilate_dilate : (x.dilate s).dilate t = x.dilate (s+t) :=
  ext fun i => (x.p i).dilate_dilate _ _

lemma dilate_act : (x.dilate t).act g = (x.act g).dilate t :=
  ext fun i => (x.p i).dilate_act _ _

lemma dilate_clip (h : K ≤ J) : (x.dilate t).clip h = (x.clip h).dilate t :=
  clip_act x _ h

lemma dilate_ten : (x.ten z).dilate t = (x.dilate t).ten (z.dilate t) :=
  ext fun i => (x.p i).dilate_ten _ _

lemma dilate_low : (x.low y).dilate t = (x.dilate t).low (y.dilate t) :=
  act_low ..

lemma dilate_high : (x.high y).dilate t = (x.dilate t).high (y.dilate t) :=
  act_high ..

lemma len_full_dilate :
    (x.dilate t).full.len = x.full.len - (J.width * Fintype.card α) • e.dense t := by
  rw [dilate, len_full_act, ← smul_smul]
  simp only [Matrix.det_smul, Matrix.det_one, mul_one, abs_pow, Real.log_pow,
    abs_of_pos (Real.exp_pos _), Real.log_exp, dense_smul]

lemma D_dilate :
    (x.dilate t).full.D (y.dilate t).full = x.full.D y.full :=
  D_act ..

@[simp] lemma dilate_full_le : (x.dilate t).full ≤ (y.dilate t).full ↔ x.full ≤ y.full :=
  act_full_le ..

@[simp] lemma dilate_full_eq : (x.dilate t).full = (y.dilate t).full ↔ x.full = y.full :=
  act_full_eq ..

lemma D_dilate_sub :
    (x.dilate s).full.D (y.dilate t).full = x.full.D (y.dilate (t-s)).full := by
  rw [← D_dilate x (y.dilate (t-s)) s, dilate_dilate, sub_add_cancel]

variable {s t}

lemma dilate_le_dilate (h : ∀ᶠ i in e.filter, t i ≤ s i) :
    (x.dilate s).full ≤ (x.dilate t).full := by
  rw [← D_eq_zero]
  refine le_antisymm ?_ (D_nonneg ..)
  rw [D_dilate_sub, D_full, ← e.dense_const (J.width * (Fintype.card α * Rotor.wing 0))]
  ddense
  filter_upwards [h] with i hi
  rw [p_dilate, (x.round i).gap_dilate (x.loc i)]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (Rotor.wing_mono (sub_nonpos.mpr hi)) (by positivity)) J.width_nonneg

lemma dilate_le_of_dense (h : e.dense t ≤ e.dense s) :
    (x.dilate s).full ≤ (x.dilate t).full := by
  have htotal : (∀ᶠ i in e.filter, t i ≤ s i) ∨ ∀ᶠ i in e.filter, s i ≤ t i :=
    Ultrafilter.eventually_or.mp (Eventually.of_forall fun _ => le_total ..)
  rcases htotal with h' | h'
  · exact x.dilate_le_dilate h'
  · apply le_of_eq
    symm
    refine eq_of_len (x.dilate_le_dilate h') ?_
    rw [len_full_dilate, len_full_dilate]
    exact sub_le_sub_left (smul_le_smul_of_nonneg_left h
      (mul_nonneg J.width_nonneg (by positivity))) _

lemma dilate_eq_of_dense (h : e.dense s = e.dense t) :
    (x.dilate s).full = (x.dilate t).full :=
  le_antisymm (x.dilate_le_of_dense h.ge) (x.dilate_le_of_dense h.le)

lemma dilate_le (ht : ∀ᶠ i in e.filter, 0 ≤ t i) : (x.dilate t).full ≤ x.full := by
  simpa only [dilate_zero] using x.dilate_le_dilate (s:=t) (t:=0) ht

lemma le_dilate (ht : ∀ᶠ i in e.filter, t i ≤ 0) : x.full ≤ (x.dilate t).full := by
  simpa only [dilate_zero] using x.dilate_le_dilate (s:=0) (t:=t) ht

@[simp] lemma full_dilate_const (c : ℝ) :
    (x.dilate (fun _ => c)).full = x.full := by
  have h : e.dense (fun _ => c) = e.dense 0 :=
    (e.dense_const _).trans (e.dense_const 0).symm
  rw [x.dilate_eq_of_dense h, dilate_zero]

end Roll
end BSD.Ad.Macro

end OAI.NumberTheory.BirchSwinnertonDyer
