module

import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.Basic.Frames
public import OAI.AlgebraicGeometry.ZilberPink.Grid.Rounding
public import OAI.AlgebraicGeometry.ZilberPink.Availability.CaseBlock
public import OAI.AlgebraicGeometry.ZilberPink.Availability.DeterminantCost

/-!
# Length formula ingredients

Gauge log-determinant (volume in lattice coordinates)
and two-flag score.
-/

@[expose] public section
noncomputable section
namespace OAI.AlgebraicGeometry.ZilberPink.Availability

open OAI.NumberTheory.Transcendence Groups Matrix
open scoped Kronecker
open Nonstandard PeriodBounds MarkedSystems FormalFlags FlagInterpolation

variable [M : World] [Arith M]
variable {i j t : Type} [DecidableEq i] [Fintype i] [DecidableEq j] [Fintype j]
  [DecidableEq t] [Fintype t]
variable {k β : ★ℝ}
variable {X : Case i} {Y : Case j} {Z : Case t} {m n v : ℕ}

open Grid

/-- Log-magnitude in k units (junk at zero). -/
def lg (k x : ★ℝ) := zoom (sLog k) (sLog |x|)

lemma lg_one : lg k 1 = 0 := by rw [lg,abs_one,RealAPI.log_one,map_zero]

lemma lg_neg (x) : lg k (-x) = lg k x := by rw [lg,abs_neg]; rfl

lemma lg_mul {x y} (h : x ≠ 0) (g : y ≠ 0) :
    lg k (x*y) = lg k x + lg k y := by
  rw [lg,abs_mul,RealAPI.log_mul (abs_pos.mpr h).ne' (abs_pos.mpr g).ne', map_add]
  rfl

lemma lg_inv (x) : lg k x⁻¹ = -lg k x := by
  rw [lg,abs_inv,RealAPI.log_inv,map_neg]; rfl

lemma lg_rpow_self (h : Huge k) (e : ★ℝ) : lg k (k ^ e) = trim e := by
  rw [lg,abs_of_pos (RealAPI.rpow_pos_of_pos h.pos _),RealAPI.log_rpow h.pos,
    zoom_apply,mul_div_cancel_right₀ _ h.log.ne_zero]

lemma lg_mono (h : Huge k) {x y} (hx : x ≠ 0) (e : |x| ≤ |y|) :
    lg k x ≤ lg k y :=
  zoom_mono h.log.nonneg (RealAPI.log_le_log (abs_pos.mpr hx) e)

lemma lg_cost (h : Huge k) {x} (hx : x ≠ 0) (a : ℝ) :
    Cost k a |x| ↔ lg k x ≤ realEmbed a := by
  constructor
  · intro c
    by_cases e : sLog |x| / sLog k ≤ realEmbed a
    · exact (trim_mono e).trans_eq (trim_real _)
    have l : Limited (sLog |x| / sLog k) := by
      obtain ⟨q,t⟩ := exists_rat_gt a
      exact (Limited.map_real realEmbed a).between (Limited.ratCast q)
        (le_of_not_ge e) ((div_le_iff₀ h.log.pos).mpr
          ((RealAPI.log_rpow h.pos _) ▸ RealAPI.log_le_log (abs_pos.mpr hx) (c q t)))
    rw [lg,zoom_apply,trim_of_limited l]
    exact realEmbed.monotone' ((cost_iff_log h (abs_pos.mpr hx) l).mp c)
  · intro e q t
    by_contra! s
    have c := lg_mono h (RealAPI.rpow_pos_of_pos h.pos _).ne'
      ((abs_of_pos (RealAPI.rpow_pos_of_pos h.pos _)).le.trans s.le)
    rw [lg_rpow_self h,trim_ratCast, ← map_ratCast realEmbed] at c
    exact (realEmbed.monotone'.strictMono_of_injective realEmbed.toRingHom.injective t).not_ge (c.trans e)

lemma lg_subpower (h : Huge k) {x} (hx : x ≠ 0) :
    Subpower k |x| ↔ lg k x ≤ 0 := by rw [Subpower,lg_cost h hx,map_zero]

omit [Fintype i] in
lemma lg_prod {s : Finset i} {x : i → ★ℝ} (h : ∀ a ∈ s, x a ≠ 0) :
    lg k (∏ a ∈ s, x a) = ∑ a ∈ s, lg k (x a) := by
  induction s using Finset.induction_on with
  | empty => simp [lg_one]
  | @insert a s ha ih =>
    have c := h a (Finset.mem_insert_self ..)
    have d : ∀ a ∈ s, x a ≠ 0 := fun a ha => h _ (Finset.mem_insert.mpr (.inr ha))
    rw [Finset.prod_insert ha,lg_mul c (Finset.prod_ne_zero_iff.mpr d),ih d,Finset.sum_insert ha]

lemma lg_pow {x} (hx : x ≠ 0) (n : ℕ) : lg k (x ^ n) = n * lg k x := by
  induction n with
  | zero => simp [lg_one]
  | succ n ih =>
    rw [pow_succ,lg_mul (pow_ne_zero _ hx) hx,ih,Nat.cast_succ,add_mul,one_mul]

def bulkLog (k : ★ℝ) (D : GL i (★ℝ)) := lg k D.val.det

lemma bulkLog_one : bulkLog k (1 : GL i (★ℝ)) = 0 := by
  simp [bulkLog,lg_one]

lemma det_ne (D : GL i (★ℝ)) : D.val.det ≠ 0 :=
  ((Matrix.isUnit_iff_isUnit_det _).mp D.isUnit).ne_zero

lemma bulkLog_mul (D E : GL i (★ℝ)) : bulkLog k (D * E) = bulkLog k D + bulkLog k E := by
  rw [bulkLog, Units.val_mul, Matrix.det_mul,lg_mul (det_ne _) (det_ne _)]
  rfl

lemma bulkLog_inv (D : GL i (★ℝ)) : bulkLog k D⁻¹ = -bulkLog k D :=
  eq_neg_of_add_eq_zero_left (by rw [← bulkLog_mul,inv_mul_cancel,bulkLog_one])

lemma bulkLog_sum (D : GL i (★ℝ)) (E : GL j (★ℝ)) :
    bulkLog k (glSum (D,E)) = bulkLog k D + bulkLog k E := by
  rw [bulkLog, glSum_val, det_fromBlocks_zero₂₁,lg_mul (det_ne _) (det_ne _)]
  rfl

lemma bulkLog_dilate (x : (★ℝ)ˣ) (D : GL i (★ℝ)) :
    bulkLog k (dilate x D) = Fintype.card i * lg k x.val + bulkLog k D := by
  rw [bulkLog, show (dilate x D).val = x.val • D.val from rfl,det_smul,
    lg_mul (pow_ne_zero _ x.ne_zero) (det_ne _), lg_pow x.ne_zero]
  rfl

section
variable [Giant k] {D E : GL i (★ℝ)}

lemma bulkLog_nonpos (h : MaxEntry (Subpower k) D.val) : bulkLog k D ≤ 0 :=
  (lg_subpower Giant.huge (det_ne D)).mp h.det

lemma bulkLog_zero (h : Both (Subpower k) D) : bulkLog k D = 0 := by
  refine (bulkLog_nonpos h.val).antisymm ?_
  rw [← neg_nonpos, ← bulkLog_inv]; exact bulkLog_nonpos h.back

lemma GaugeClose.bulkLog (h : GaugeClose (Subpower k) D E) : Availability.bulkLog k D = Availability.bulkLog k E := by
  have e := bulkLog_zero h.both
  rw [bulkLog_mul,bulkLog_inv] at e
  linear_combination -e

lemma bulkLog_le {a : ℝ} (h : MaxEntry (Cost k a) D.val) :
    bulkLog k D ≤ Fintype.card i * realEmbed a := by
  have p := RealAPI.rpow_pos_of_pos (Giant.huge (u := k)).pos (-realEmbed a)
  let x := Units.mk0 _ p.ne'
  have e : lg k x.val = -realEmbed a := by
    dsimp [x]
    rw [lg_rpow_self Giant.huge,map_neg,trim_real]
  have c : Holds (Cost k (-a)) x.val := (lg_cost Giant.huge p.ne' _).mpr (by rw [← map_neg] at e; exact e.le)
  have t := h.smul c
  rw [neg_add_cancel] at t
  have n := bulkLog_nonpos (D := dilate x D) t
  rw [bulkLog_dilate,e,mul_neg] at n
  linarith

lemma bulkLog_abs_le {a : ℝ} (h : Both (Cost k a) D) :
    |bulkLog k D| ≤ Fintype.card i * realEmbed a :=
  abs_le'.mpr ⟨bulkLog_le h.val,(bulkLog_inv D) ▸ bulkLog_le h.back⟩

end

namespace Case

/-- The budget-independent part of the size formula. -/
def score (k η : ★ℝ) (X : Case i) :=
  bulkLog k X.D + η * ht X.F + (1 - η) * ht X.G

variable {η : ★ℝ}

lemma ht_jump {a : ℤ} : ht (ModuleFlag.jump a : ModuleFlag (★ℂ) i) = Fintype.card i * a := by
  have s : Shows (ModuleFlag.jump a : ModuleFlag (★ℂ) i) (fun _ => a) 1 :=
    ⟨isUnit_one, (FlagGeneration.jump_framed _).symm⟩
  rw [s.ht]
  simp

lemma score_marker : score k η (marker i) = 0 := by
  simp [score,marker,bulkLog_one,ht_jump]

lemma score_regauge [Giant k] {D} (e : GaugeClose (Subpower k) X.D D) :
    score k η (X.regauge D) = score k η X := by
  unfold score
  rw [e.bulkLog]
  rfl

lemma score_sum (a : X.Good k) (b : Y.Good k) :
    score k η (X.sum Y) = score k η X + score k η Y := by
  have e : ht (X.sum Y).F = ht X.F + ht Y.F :=
    ht_pair (finite_flag a.active) (finite_flag b.active)
  have d : ht (X.sum Y).G = ht X.G + ht Y.G :=
    ht_pair (finite_flag a.dormant) (finite_flag b.dormant)
  unfold score
  rw [e,d,Int.cast_add,Int.cast_add, show (X.sum Y).D = glSum (X.D,Y.D) from rfl,bulkLog_sum]
  ring

lemma Block.score_eq [Giant k] {H : Case (i ⊕ j)} {D}
    (b : Block k β X H Y D) (c : H.Good k) :
    score k η H = score k η X + score k η Y := by
  obtain ⟨_,c⟩ := c
  have a := b.left.active
  have g := b.left.dormant
  rw [map_matInl] at a g
  have x := a.ht c.active
  have y := g.ht c.dormant
  have x' := b.right.active.push_eq
  have y' := b.right.dormant.push_eq
  rw [map_matSnd] at x' y'
  unfold score
  rw [x,y,x',y',b.like.bulkLog]
  unfold bulkLog
  rw [b.upper.det,lg_mul (det_ne _) (det_ne _)]
  push_cast
  ring

end Case

end OAI.AlgebraicGeometry.ZilberPink.Availability
