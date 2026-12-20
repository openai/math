module
public import OAI.NumberTheory.BSD.C03.Sat
public import OAI.NumberTheory.BSD.Prob.Degree.LawDefs
import OAI.NumberTheory.RankCircuits.Cash

/-!
# The degree function of a bundle

`B.D` is the degree on generic cuts given by saturated degrees.
We introduce aliases `B.law`, `B.call`, etc. for its slope law, call
and put curves, strict and weak optimizers.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open OAI.NumberTheory.HeckeWeil.AR

namespace OAI.NumberTheory.BSD.AC.Bundle
variable {A : AC} (B : A.Bundle)

protected def D : Degree B.Cut where
  reg := B.Good
  d := B.price
  reg_bot := B.good_bot
  reg_top := B.good_top
  reg_inf := Good.inf
  reg_sup := Good.sup
  d_bot := B.price_bot
  supermod hx hy := (B.price_super hx hy).trans_eq (add_comm ..)
  bdd := by
    obtain ⟨M,h⟩ := B.price_bdd
    exact ⟨M, fun x _ => h x⟩
  d_eq_zero := B.price_of_not_good

@[simp] theorem reg_D : B.D.reg = B.Good := rfl
@[simp] theorem d_D : B.D.d = B.price := rfl
@[simp] theorem extd_D : B.D.extd = B.deg := rfl

theorem closed_D : B.D.Closed := by
  rw [Degree.closed_iff_levels, reg_D, d_D]
  intro s
  simpa only [B.coe_le_deg] using B.deg_closed s

def law : Law := B.D.law
def call : ℝ → ℝ := B.D.call
def put : ℝ → ℝ := B.D.put
def strict : ℝ → B.Cut := B.D.strict
def weak : ℝ → B.Cut := B.D.weak

def SlopesLE (s : ℝ) : Prop := B.call s = 0
def SlopesGE (s : ℝ) : Prop := B.put s = 0

@[simp] theorem law_D : B.D.law = B.law := rfl
@[simp] theorem call_D : B.D.call = B.call := rfl
@[simp] theorem put_D : B.D.put = B.put := rfl
@[simp] theorem strict_D : B.D.strict = B.strict := rfl
@[simp] theorem weak_D : B.D.weak = B.weak := rfl

variable {X : B.Cut} {s t : ℝ}

theorem call_nonneg (s : ℝ) : 0 ≤ B.call s := B.D.call_nonneg s
theorem put_nonneg (s : ℝ) : 0 ≤ B.put s := B.D.put_nonneg s

theorem put_eq (s : ℝ) : B.put s = B.call s - B.mass + s * B.rank := by
  rw [put, Degree.put_eq, call_D, d_D, price_top]
  rfl

theorem le_call (hx : B.Good X) (s : ℝ) :
    B.price X - s * len X ≤ B.call s :=
  B.D.le_call hx s

theorem call_le (h : ∀ X, B.Good X → B.price X - s * len X ≤ t) :
    B.call s ≤ t :=
  B.D.call_le h

theorem le_put (hx : B.Good X) (s : ℝ) :
    s * (B.rank - len X) - (B.mass - B.price X) ≤ B.put s := by
  rw [put_eq]
  cash only [B.le_call hx s]

theorem put_le (h : ∀ X, B.Good X →
    s * (B.rank - len X) - (B.mass - B.price X) ≤ t) :
    B.put s ≤ t := by
  rw [put_eq, ← le_sub_iff_add_le, sub_le_iff_le_add]
  exact B.call_le fun X hx => by cash only [h X hx]

theorem dlen_le_call (U : B.obj.Cut) (s : ℝ) :
    A.dlen U - s * len U ≤ B.call s := by
  refine le_trans ?_ (B.le_call (B.good_generic U) s)
  rw [B.len_generic]
  exact sub_le_sub_right (B.dlen_le_price U) _

theorem call_le_of_dlen (h : ∀ U : B.obj.Cut, A.dlen U - s * len U ≤ t) :
    B.call s ≤ t :=
  B.call_le fun X hx => by
    simpa only [B.price_def, hx.len_sat] using h (B.sat X)

theorem slope_upper_iff : B.SlopesLE s ↔ ∀ X, B.Good X → B.price X ≤ s * len X :=
  ⟨fun h _ hx => sub_nonpos.mp ((B.le_call hx s).trans_eq h),
   fun h => le_antisymm (B.call_le fun X hx => sub_nonpos.mpr (h X hx)) (B.call_nonneg _)⟩

theorem slope_lower_iff :
    B.SlopesGE s ↔ ∀ X, B.Good X → s * (B.rank - len X) ≤ B.mass - B.price X :=
  ⟨fun h _ hx => sub_nonpos.mp ((B.le_put hx s).trans_eq h),
   fun h => le_antisymm (B.put_le fun X hx => sub_nonpos.mpr (h X hx)) (B.put_nonneg _)⟩

theorem slope_upper_iff_deg : B.SlopesLE s ↔ ∀ X, B.deg X ≤ ↑(s * len X) := by
  simp only [slope_upper_iff, deg_le_coe]

theorem semistable_iff_slopes : B.Semistable s ↔ B.SlopesLE s ∧ B.SlopesGE s := by
  rw [Semistable, ← slope_upper_iff_deg, SlopesLE, SlopesGE, put_eq]
  constructor
  · rintro ⟨em,ec⟩
    exact ⟨ec, by rw [ec, em, sub_add_cancel]⟩
  · rintro ⟨ec,ep⟩
    exact ⟨by cash only [ec, ep], ec⟩

variable {B}

theorem Semistable.slopesLE (h : B.Semistable s) : B.SlopesLE s :=
  (B.semistable_iff_slopes.mp h).1

theorem Semistable.slopesGE (h : B.Semistable s) : B.SlopesGE s :=
  (B.semistable_iff_slopes.mp h).2

theorem SlopesLE.call_eq (h : B.SlopesLE s) : B.call s = 0 := h
theorem SlopesGE.put_eq (h : B.SlopesGE s) : B.put s = 0 := h

theorem SlopesLE.price_le (h : B.SlopesLE s) (hx : B.Good X) : B.price X ≤ s * len X :=
  B.slope_upper_iff.mp h _ hx

theorem SlopesGE.le_mass_sub (h : B.SlopesGE s) (hx : B.Good X) :
    s * (B.rank - len X) ≤ B.mass - B.price X :=
  B.slope_lower_iff.mp h _ hx

theorem SlopesLE.mass_le (h : B.SlopesLE s) : B.mass ≤ s * B.rank := by
  rw [← B.price_top]
  exact h.price_le B.good_top

theorem SlopesGE.le_mass (h : B.SlopesGE s) : s * B.rank ≤ B.mass := by
  simpa using h.le_mass_sub B.good_bot

theorem SlopesLE.mono (h : B.SlopesLE s) (hst : s ≤ t) : B.SlopesLE t :=
  B.slope_upper_iff.mpr fun X hx =>
    (h.price_le hx).trans (mul_le_mul_of_nonneg_right hst (len_nonneg X))

theorem SlopesGE.mono (h : B.SlopesGE s) (hts : t ≤ s) : B.SlopesGE t :=
  B.slope_lower_iff.mpr fun X hx =>
    (mul_le_mul_of_nonneg_right hts
      (sub_nonneg.mpr X.len_le_vol)).trans (h.le_mass_sub hx)

end OAI.NumberTheory.BSD.AC.Bundle
