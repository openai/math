module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Visit.Reel
public import OAI.NumberTheory.Langlands.PlacesRational

@[expose] public section

set_option autoImplicit false

noncomputable section

/-! ## Combine: Common critical cut calculus -/

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Visit

variable {v w u p : Pin}

/-- Compare two equal widths on a common critical cut. -/
def Reel.comp {E : Point} (R : Reel E) (v p u w : Pin) : (R.T u).X →ₗ[E.R] (R.T w).X :=
  (R.cut v w p).comp (R.i u v)

variable {E : Point} {R Y : Reel E}

namespace Reel.Splits
variable (a : R.Splits)
include a

theorem via (c : Clip v u p) {x} (h : R.cut v u p x = 0) :
    x = 0 ∨ (0 < span (v-p) ∧ ∃ y, R.i (v-p) v y = x) := by
  by_cases e : v = u
  · subst u
    left
    exact ((a.left c x).symm.trans (congrArg _ (a.refl _ c.pos x))).trans h
  · exact .inr ⟨c.less e, (a.zero c (c.less e) x).mp h⟩

theorem tail (c : Clip v u p) (hw : w ≤ v - p) (pw : 0 < span w) (x) :
    R.cut v u p (R.i w v x) = 0 := by
  rw [a.zero c (pw.trans_le (span_mono hw))]
  exact ⟨_, a.transit pw hw (sub_le_self _ c.nn) x⟩

theorem compare (c : Clip v u p) (d : Clip v w p) (x) :
    R.comp v p u w (R.cut v u p x) = R.cut v w p x := by
  change R.cut v w p (R.i u v _) = _
  rw [← sub_eq_zero, ← map_sub]
  have e : R.cut v u p (R.i u v (R.cut v u p x) - x) = 0 := by
    rw [map_sub, a.left c, sub_self]
  rcases a.via c e with h|⟨pw,y,hy⟩
  · rw [h, map_zero]
  · exact (a.zero d pw _).mpr ⟨y, hy⟩

theorem undo (c : Clip v u p) (d : Clip v w p) (x) :
    R.comp v p w u (R.comp v p u w x) = x :=
  (a.compare d c (R.i _ _ x)).trans (a.left c x)

theorem convey {f : R.Readout Y} (b : Y.Splits) (g : R.Natural Y f)
    (c : Clip v u p) (x) :
    Y.cut v u p (f v x) = f u (R.cut v u p x) := by
  rw [← b.left c (f u _), ← g _ _ c.pos c.le]
  rw [← sub_eq_zero, ← map_sub, ← map_sub]
  have e : R.cut v u p (x - R.i u v (R.cut v u p x)) = 0 := by
    rw [map_sub, a.left c, sub_self]
  rcases a.via c e with h|⟨pw,y,hy⟩
  · rw [h, map_zero, map_zero]
  · rw [← hy, g _ _ pw (sub_le_self _ c.nn)]
    exact b.tail c le_rfl pw _

end Reel.Splits

end OAI.NumberTheory.Langlands.BlochKato.TP.Visit

/-! ## Wing: Interval pin geometry -/

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Visit

namespace Purse
variable (q : Purse) {v : Pin} {d e : ℝ}

theorem pay_pay (v : Pin) (d e : ℝ) : q.pay (q.pay v e) d = q.pay v d := by
  rw [pay, span_pay, pay, pay, add_assoc, ← add_smul]
  rw [show e - span v + (d-e) = d - span v by abel]

theorem apart (hd : 0 ≤ d) (he : 0 ≤ e) :
    d • q.q ⊓ e • Pin.H = 0 := by
  ext x
  have h := congrArg (fun p : Pin => p x) q.off
  simp only [Voice.inf_apply, Voice.zero_apply] at h
  simp only [Voice.inf_apply, Voice.zero_apply, Voice.smul_apply]
  rcases min_choice (q.q x) (Pin.H x) with hq|hh
  · rw [hq] at h
    rw [h, mul_zero, min_eq_left]
    exact mul_nonneg he (Pin.H_nonneg x)
  · rw [hh] at h
    rw [h, mul_zero, min_eq_right]
    exact mul_nonneg hd (q.nn x)

theorem clip (hd : 0 < d) (hv : d ≤ span v) :
    Clip v (q.pay v d) (d • Pin.H) where
  nn := smul_nonneg hd.le Pin.H_nonneg
  eq := by simp
  pos := by simpa
  off := by
    rw [pay, sub_add_cancel_left, ← neg_smul, neg_sub]
    exact q.apart (sub_nonneg.mpr hv) hd.le

theorem clip_one (hv : 1 ≤ span v) : Clip v (q.pay v 1) Pin.H := by
  simpa only [one_smul] using q.clip zero_lt_one hv

theorem clip_prefix (v) (hd : 0 < d) (he : d ≤ e) :
    Clip (q.pay v e) (q.pay v d) (d • Pin.H) := by
  simpa only [pay_pay] using q.clip hd (he.trans_eq (q.span_pay v e).symm)

end Purse

theorem Purse.clip_suffix (q : Purse) {u v : Pin} {r : ℝ} (hu : 0 < span u)
    (hr : 0 ≤ r) (hv : v = u + r • Pin.H) : Clip v u (span u • q.q) where
  nn := smul_nonneg hu.le q.nn
  eq := by rw [map_smul, q.one, smul_eq_mul, mul_one]
  pos := hu
  off := by
    rw [hv, add_sub_cancel_left]
    rw [inf_comm]
    exact q.apart hu.le hr

theorem Purse.suffix_pay (q : Purse) (w : Pin) (j k : ℝ) :
    q.pay (w + j • Pin.H) (k+j) = q.pay w k + j • Pin.H := by
  rw [pay, pay, span_add, map_smul, Pin.width_H, smul_eq_mul,
    mul_one, add_sub_add_right_eq_sub]
  abel

end OAI.NumberTheory.Langlands.BlochKato.TP.Visit

/-! ## Tower: The layer flag -/

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Visit

namespace Tower

/-- The wide spectator, width W. Increase at infinity. -/
def wide (W : ℕ) : Pin := ((W:ℝ)-1) • Pin.H

@[simp] theorem span_wide (W : ℕ) : span (wide W) = W := by
  simp only [span, wide, map_smul, Pin.width_H, smul_eq_mul, mul_one]
  abel

variable {W : ℕ}

/-- Suffix starting at the j-th unit of width. -/
def rest (j : Fin W) : Pin := wide W - ((j:ℕ) : ℝ) • Pin.H

theorem gap (j : Fin W) : wide W = rest j + ((j:ℕ) : ℝ) • Pin.H :=
  (sub_add_cancel ..).symm

theorem rest_le (j : Fin W) : rest j ≤ wide W :=
  sub_le_self _ (smul_nonneg (by positivity) Pin.H_nonneg)

@[simp] theorem span_rest (j : Fin W) : span (rest j) = (W:ℝ) - j.val := by
  simp [rest]

theorem span_rest_ge (j : Fin W) : 1 ≤ span (rest j) := by
  rw [span_rest, le_sub_iff_add_le, add_comm]
  exact_mod_cast j.isLt

theorem rest_anti : Antitone (rest (W:=W)) := by
  intro i j h
  unfold rest
  exact sub_le_sub_left (smul_le_smul_of_nonneg_right
    (by exact_mod_cast Fin.le_def.mp h) Pin.H_nonneg) _

theorem rest_later {i j : Fin W} (h : i < j) : rest j ≤ rest i - Pin.H := by
  unfold rest
  rw [sub_sub]
  apply sub_le_sub_left
  nth_rw 2 [← one_smul ℝ Pin.H]
  rw [← add_smul]
  exact smul_le_smul_of_nonneg_right (by exact_mod_cast Fin.lt_def.mp h) Pin.H_nonneg

/-- The disjoint pins used for coordinates. -/
def port (j : Fin W) : Pin := Pin.base (.finite (Infinite.natEmbedding _ j))

@[simp] theorem mass (j : Fin W) : Pin.width (port j) = 1 := Pin.width_base _

theorem toll (j : Fin W) : 0 ≤ port j := Pin.base_nonneg _

private theorem away {j : Fin W} {x : PinPoint} (h : port j x ≠ 0) :
    Pin.H x = 0 ∧ ∀ i, i ≠ j → port i x = 0 := by
  simp [port] at h
  refine ⟨by simp [Pin.H, h], ?_⟩
  intro i ne
  have : j.val ≠ i.val := fun e => ne (Fin.ext e.symm)
  simp [port, h, this]

theorem apart {i j : Fin W} (h : i ≠ j) : port i ⊓ port j = 0 := by
  ext x
  rw [Voice.inf_apply, Voice.zero_apply]
  by_cases e : port j x = 0
  · rw [e]
    exact min_eq_right (toll i x)
  · rw [(away e).2 i h]
    exact min_eq_left (toll j x)

theorem clip (j : Fin W) : Clip (wide W) 0 (port j) where
  nn := toll j
  eq := by simp
  pos := by simp
  off := by
    rw [sub_zero, wide]
    ext x
    rw [Voice.inf_apply, Voice.zero_apply, Voice.smul_apply]
    by_cases e : port j x = 0
    · have : 1 ≤ W := Nat.zero_le _ |>.trans_lt j.isLt
      rw [e, min_eq_right]
      exact mul_nonneg (sub_nonneg.mpr (by exact_mod_cast this)) (Pin.H_nonneg x)
    · rw [(away e).1, mul_zero, min_eq_left]
      exact toll j x

def marks (j : Fin W) : Pin := ∑ i ∈ Finset.Ioi j, port i

theorem marks_nn (j : Fin W) : 0 ≤ marks j :=
  Finset.sum_nonneg fun i _ => toll i

theorem marks_one {i j : Fin W} (h : i < j) : port j ≤ marks i :=
  Finset.single_le_sum (f:=port) (fun i _ => toll i) (Finset.mem_Ioi.mpr h)

/-- Subtract all later marks, to isolate a unit layer. -/
def leaf (j : Fin W) : Pin := rest j - marks j

@[simp] theorem span_leaf (j : Fin W) : span (leaf j) = 1 := by
  have hi : j.val ≤ W - 1 := by omega
  have hw : 1 ≤ W := by omega
  simp only [leaf, span_sub, span_rest, marks, map_sum, mass, Finset.sum_const,
    Fin.card_Ioi, nsmul_eq_mul, mul_one, Nat.cast_sub hi, Nat.cast_sub hw, Nat.cast_one]
  abel

theorem leaf_le (j : Fin W) : leaf j ≤ rest j := sub_le_self _ (marks_nn j)

/-- Vanishes through all later ports. -/
theorem leaf_jumps {i j : Fin W} (h : i < j) : leaf i ≤ wide W - port j :=
  sub_le_sub (rest_le _) (marks_one h)

/-- Suffix side. -/
theorem leaf_in (j : Fin W) : Clip (rest j) (leaf j) Pin.H where
  nn := Pin.H_nonneg
  eq := by simp
  pos := by simp
  off := by
    rw [leaf, sub_sub_cancel]
    ext x
    rw [Voice.inf_apply, Voice.zero_apply]
    by_cases e : Pin.H x = 0
    · rw [e, min_eq_right]
      exact marks_nn j x
    · have z : marks j x = 0 := by
        rw [marks, Voice.sum_apply]
        exact Finset.sum_eq_zero fun i _ => by
          by_contra h; exact e (away h).1
      rw [z, min_eq_left]
      exact Pin.H_nonneg x

/-- Coordinate side. -/
theorem leaf_out (j : Fin W) : Clip (wide W) (leaf j) (port j) where
  nn := toll j
  eq := by simp
  pos := by simp
  off := by
    have h : 0 ≤ wide W - leaf j :=
      sub_nonneg.mpr ((leaf_le _).trans (rest_le _))
    ext x
    rw [Voice.inf_apply, Voice.zero_apply]
    by_cases e : port j x = 0
    · rw [e, min_eq_right]
      exact h x
    · have z : marks j x = 0 := by
        rw [marks, Voice.sum_apply]
        exact Finset.sum_eq_zero fun i hi => (away e).2 i (Finset.mem_Ioi.mp hi).ne'
      simp only [leaf, rest, Voice.sub_apply, Voice.smul_apply, z, (away e).1,
        mul_zero, sub_zero, sub_self]
      exact min_eq_left (toll j x)

end OAI.NumberTheory.Langlands.BlochKato.TP.Visit.Tower

/-! ## Bundle: Bundling layers -/

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Visit

open Tower

variable {E : Point} {W : ℕ}

namespace Reel

variable (R : Reel E)

abbrev Base := (R.T 0).X
abbrev Tuple (W : ℕ) := Fin W → R.Base

def slip (j : Fin W) : R.Base →ₗ[E.R] (R.T (leaf j)).X :=
  R.comp (wide W) (port j) 0 (leaf j)

def load (s : Finset (Fin W)) (v : Pin) : R.Tuple W →ₗ[E.R] (R.T v).X :=
  ∑ j ∈ s, (R.i (leaf j) v).comp ((R.slip j).comp (LinearMap.proj j))

theorem load_eq (s : Finset (Fin W)) (v : Pin) (x) :
    R.load s v x = ∑ j ∈ s, R.i _ v (R.slip j (x j)) := by
  simp [load, LinearMap.sum_apply]

def full (W : ℕ) := R.load (W:=W) Finset.univ (wide W)

def tail (j : Fin W) := R.load (Finset.Ici j) (rest j)

/-- Tuple measure after change of coordinates (W copies expressed by exposing their ports). -/
def coord (j : Fin W) : R.Tuple W →ₗ[E.R] R.Base :=
  (R.cut (wide W) 0 (port j)).comp (R.full W)

namespace Splits
variable {R} (a : R.Splits)
include a

/-- Triangularity. -/
theorem upper (j : Fin W) (x : R.Tuple W) (h : ∀ i, j < i → x i = 0) :
    R.coord j x = x j := by
  rw [coord, LinearMap.comp_apply, full, load_eq, map_sum, Finset.sum_eq_single j]
  · exact a.undo (clip j) (leaf_out j) _
  · intro i _ ne
    rcases lt_or_gt_of_ne ne with hi|hi
    · exact a.tail (clip j) (leaf_jumps hi) (leaf_in i).pos _
    · rw [h i hi, map_zero, map_zero, map_zero]
  · simp

/-- If earlier layers vanish, bulk load rises from the tail. -/
theorem deep (j : Fin W) (x : R.Tuple W) (h : ∀ i, i < j → x i = 0) :
    R.i _ _ (R.tail j x) = R.full W x := by
  rw [Reel.tail, load_eq, map_sum, full, load_eq]
  calc
    _ = ∑ i ∈ Finset.Ici j, R.i _ (wide W) (R.slip i (x i)) := by
      refine Finset.sum_congr rfl fun i hi => ?_
      exact a.transit (leaf_in i).pos
        ((leaf_le _).trans (rest_anti (Finset.mem_Ici.mp hi))) (rest_le j) _
    _ = _ := Finset.sum_subset (Finset.subset_univ _) fun i _ hi => by
      rw [h i (lt_of_not_ge (fun h => hi (Finset.mem_Ici.mpr h))), map_zero, map_zero]

theorem lead (j : Fin W) (x : R.Tuple W) :
    R.cut _ (leaf j) Pin.H (R.tail j x) = R.slip j (x j) := by
  rw [Reel.tail, load_eq, map_sum, Finset.sum_eq_single_of_mem j (by simp)]
  · exact a.left (leaf_in j) _
  · intro i hi ne
    exact a.tail (leaf_in j) ((leaf_le _).trans
      (rest_later ((Finset.mem_Ici.mp hi).lt_of_ne ne.symm))) (leaf_in i).pos _

end Splits

/-- x regular unit prefix after change of origins, compensated in q. -/
abbrev brim (q : Purse) (j : Fin W) : Pin := q.pay (rest j) 1

theorem clip_brim (q : Purse) (j : Fin W) : Clip (rest j) (brim q j) Pin.H :=
  q.clip_one (span_rest_ge j)

/-- Back from a brim to the base, by two unit comparisons. -/
def back (q : Purse) (j : Fin W) : (R.T (brim q j)).X →ₗ[E.R] R.Base :=
  (R.comp (wide W) (port j) (leaf j) 0).comp
    (R.comp (rest j) Pin.H (brim q j) (leaf j))

def toe (q : Purse) (j : Fin W) : (R.T (rest j)).X →ₗ[E.R] R.Base :=
  (R.back q j).comp (R.cut _ _ Pin.H)

theorem Splits.toe_tail {R : Reel E} (a : R.Splits)
    (q : Purse) (j : Fin W) (x : R.Tuple W) :
    R.toe q j (R.tail j x) = x j := by
  rw [toe, back, LinearMap.comp_apply, LinearMap.comp_apply,
    a.compare (clip_brim q j) (leaf_in j), a.lead]
  exact a.undo (clip j) (leaf_out j) _

theorem Splits.toe_map {R P : Reel E} (a : R.Splits) (b : P.Splits)
    {f : R.Readout P} (h : R.Natural P f)
    (q : Purse) (j : Fin W) (x) :
    P.back q j (P.cut _ _ Pin.H (f _ x)) = f 0 (R.toe q j x) := by
  simp only [toe, back, LinearMap.comp_apply,
    a.compare (clip_brim q j) (leaf_in j), b.compare (clip_brim q j) (leaf_in j)]
  rw [a.convey b h (leaf_in j), comp, LinearMap.comp_apply,
    ← h _ _ (leaf_out j).pos (leaf_out j).le, a.convey b h (clip j)]
  rfl

end OAI.NumberTheory.Langlands.BlochKato.TP.Visit.Reel
