module

public import OAI.NumberTheory.BSD.C07.Pair.Base
public import OAI.NumberTheory.BSD.C06.Poly.Defs
import OAI.NumberTheory.BSD.C06.Poly.Calc
import OAI.NumberTheory.BSD.C13.CashRat

/-!
# Parameters and growth for the real directions argument

Two cones under a common depth envelope L. This gives:
* Every packet tested in either cone has depth ≤L.
* The harmonic criterion holds above diagonal widths 4L; we'll
  use 8L as a base for mixed widths.
* Along ray widths ≥t, a fixed-threshold cone covers the entire
  depth-2L packet cloud and its length fraction is O(1/t) as
  t gets large.

We also give the final numerical contradiction to quadratic growth.
-/

set_option autoImplicit false

noncomputable section
namespace OAI.NumberTheory.BSD.C07.Rays
public section

open Filter
open scoped BSD.CashRat

structure Envelope (B : Box) where
  L : ℚ
  pos : 0 < L

namespace Envelope
variable {B : Box} (D : Envelope B)

def floorFreq (B : Box) : ℝ := min B.band.lower 1

private lemma floor_pos (B : Box) : 0 < floorFreq B :=
  lt_min B.band.lower_pos zero_lt_one

private lemma floor_le_freq (B : Box) : floorFreq B ≤ B.band.lower := min_le_left _ _
private lemma floor_le_one (B : Box) : floorFreq B ≤ 1 := min_le_right _ _

def Covers (e : ℝ) : Prop := e ≤ floorFreq B * D.L

lemma for_two (B : Box) (e₁ e₂ : ℝ) :
    ∃ D : Envelope B, D.Covers e₁ ∧ D.Covers e₂ := by
  obtain ⟨L, hL⟩ := exists_rat_gt (max ((max e₁ e₂) / floorFreq B) 0)
  obtain ⟨h, h'⟩ := max_lt_iff.mp hL
  rw [div_lt_iff₀' (floor_pos B)] at h
  exact ⟨⟨L, Rat.cast_pos.mp h'⟩, max_le_iff.mp h.le⟩

lemma packets {e l : ℝ} (he : D.Covers e) (hl : B.band.upper ≤ l)
    (j : TriIdx B l e) : j.d ≤ D.L ∧ j.k ≤ D.L := by
  have hsub := (Band.lower_anti j.sub.1).trans j.b.band.lower_lt_upper.le
  have H : floorFreq B * (j.d + j.k) ≤ e := by
    rw [mul_add]
    apply le_trans _ j.bound
    apply le_add_of_nonneg_of_le
    · exact mul_nonneg (B.band.upper_pos.le.trans hl) j.b.pos.le
    exact add_le_add
      (mul_le_mul_of_nonneg_right ((floor_le_freq B).trans hsub) j.hd)
      (mul_le_of_le_one_left j.hk (floor_le_one B))
  have h' := le_of_mul_le_mul_left (H.trans he) (floor_pos B)
  exact ⟨(le_add_of_nonneg_right j.hk).trans h', (le_add_of_nonneg_left j.hd).trans h'⟩

private lemma harm_ge {t a c ν : ℝ} (ht : 0 < t)
    (ha : t ≤ a) (hc : t ≤ c) (hν : B.band.lower ≤ ν) :
    floorFreq B * t / 2 ≤ harm (ν * a) c := by
  rw [← harm_self]
  have h := mul_pos (floor_pos B) ht
  apply harm_mono h h
  · exact mul_le_mul ((floor_le_freq B).trans hν) ha ht.le (B.band.lower_pos.le.trans hν)
  · exact (mul_le_of_le_one_left ht.le (floor_le_one B)).trans hc

lemma fits {a c e : ℝ} (he : D.Covers e)
    (ha : 4 * (D.L : ℝ) ≤ a) (hc : 4 * (D.L : ℝ) ≤ c) :
    e < harm (B.band.lower * a) c := by
  have := D.pos
  apply lt_of_lt_of_le _ (harm_ge (by positivity) ha hc le_rfl)
  cash [floor_pos B] unfold [Covers]

/-- Cone threshold at the merged ray, slope the upper frequency. -/
def budget : ℝ :=
  B.band.upper * B.h + (B.band.upper * (2 * D.L) + 2 * D.L)

lemma covers_cloud :
    B.band.upper * B.h + (B.band.upper * (2 * D.L) + 2 * D.L) ≤ D.budget :=
  le_rfl

lemma budget_pos : 0 < D.budget := by
  have := B.band.upper_pos
  have := B.pos
  have := D.pos
  unfold budget
  positivity

def K : ℝ := 2 * D.budget / floorFreq B

lemma K_pos : 0 < D.K :=
  div_pos (mul_pos (by norm_num) D.budget_pos) (floor_pos B)

private lemma K_mul : D.K * floorFreq B = 2 * D.budget :=
  div_mul_cancel₀ _ (floor_pos B).ne'

structure Large (t : ℚ) : Prop where
  depth : 2*D.L < t
  enough : D.K < t

lemma eventually_large : ∀ᶠ t : ℚ in atTop, D.Large t := by
  obtain ⟨x, hx⟩ := exists_rat_gt D.K
  filter_upwards [eventually_gt_atTop (2*D.L), eventually_ge_atTop x] with t h ht
  exact ⟨h, hx.trans_le (Rat.cast_le.mpr ht)⟩

variable {D} {t : ℚ}

lemma Large.pos_real (ht : D.Large t) : 0 < (t : ℝ) :=
  D.K_pos.trans ht.enough

lemma Large.pos (ht : D.Large t) : 0 < t :=
  Rat.cast_pos.mp ht.pos_real

lemma Large.fits {a c : ℝ} (ht : D.Large t) (ha : t ≤ a) (hc : t ≤ c) :
    D.budget < harm (B.band.lower * a) c := by
  apply lt_of_lt_of_le _ (harm_ge (B := B) ht.pos_real ha hc le_rfl)
  cash only [ht.enough, floor_pos B, D.K_mul]

lemma Large.fraction {a c s y : ℝ} (ht : D.Large t) (ha : t ≤ a) (hc : t ≤ c)
    (hs : B.band.lo ≤ s) (hy : 0 ≤ y) :
    max (D.budget - B.band.upper * y) 0 / harm (Real.exp s * a) c ≤ D.K / t := by
  have h := harm_ge (B := B) ht.pos_real ha hc (Real.exp_le_exp.mpr hs)
  have hp := (half_pos (mul_pos (floor_pos B) ht.pos_real)).trans_le h
  rw [div_le_div_iff₀ hp ht.pos_real]
  calc
    _ ≤ D.budget * t :=
      mul_le_mul_of_nonneg_right (max_le
        (sub_le_self _ (mul_nonneg B.band.upper_pos.le hy))
        D.budget_pos.le) ht.pos_real.le
    _ = D.K * (floorFreq B * t / 2) := by cash only [D.K_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left h D.K_pos.le

end Envelope

/-! ## Growth -/

private lemma leading {a b c d : ℝ}
    (h : ∀ᶠ t : ℚ in atTop, (((t : ℝ) * a + b) * t + c) * t + d ≤ 0) :
    a ≤ 0 := by
  by_contra! ha
  let z := max (-d) 0
  let y := max (z - c) 0
  obtain ⟨q, hq⟩ := exists_rat_gt ((y - b) / a)
  obtain ⟨t, ht, h1, h2⟩ := (h.and ((eventually_ge_atTop 1).and
    (eventually_ge_atTop q))).exists
  have h1' : 1 ≤ (t : ℝ) := by exact_mod_cast h1
  have mul_ge {x : ℝ} (hx : 0 ≤ x) : x ≤ x * t := le_mul_of_one_le_right hx h1'
  have s : y < t * a + b := by
    rw [← sub_lt_iff_lt_add, ← div_lt_iff₀ ha]
    exact hq.trans_le (Rat.cast_le.mpr h2)
  have v : z < ((t : ℝ) * a + b) * t + c := by
    rw [← sub_lt_iff_lt_add]
    exact ((le_max_left _ _).trans_lt s).trans_le
      (mul_ge ((le_max_right _ _).trans s.le))
  apply ht.not_gt
  rw [← sub_lt_iff_lt_add, zero_sub]
  exact ((le_max_left _ _).trans_lt v).trans_le
    (mul_ge ((le_max_right _ _).trans v.le))

open EP FMat

private lemma value (P : Poly) (W : Width) {x y : MarkRow} (hx : SqRow x) (hy : SqRow y)
    (t : ℝ) :
    P (W + t • outer x + t • outer y) =
      (t * ((u x * u y) • P) W + ((u x • P) W + (u y • P) W)) * t + P W := by
  rw [P.add_smul_outer hy, P.add_smul_outer hx, Poly.add_smul_outer _ hx, mul_smul]
  cash only

/-- A $1/t$ fraction bound eliminates positive quadratic growth. -/
lemma coefficient_nonpos (P R : Poly) (W : Width)
    {x y : MarkRow} (hx : SqRow x) (hy : SqRow y) (K : ℝ)
    (h : ∀ᶠ t : ℚ in atTop,
      let V := W + (t : ℝ) • outer x + (t : ℝ) • outer y
      P V ≤ R V * (K / t)) :
    ((u x * u y) • P) W ≤ 0 := by
  apply leading
    (b := ((u x • P) W + (u y • P) W) - ((u x * u y) • R) W * K)
    (c := P W - ((u x • R) W + (u y • R) W) * K)
    (d := -(R W * K))
  filter_upwards [h, eventually_gt_atTop 0] with t ht ht0
  dsimp only at ht
  rw [value _ _ hx hy, value _ _ hx hy,
      ← mul_div_assoc, le_div_iff₀ (Rat.cast_pos.mpr ht0)] at ht
  cash only [ht]

end
end OAI.NumberTheory.BSD.C07.Rays
