module

public import OAI.NumberTheory.Langlands.CoreBasic
public import OAI.NumberTheory.Langlands.Ac.Rescale
public import OAI.NumberTheory.Langlands.QLinear.QLinear

@[expose] public section

noncomputable section

namespace OAI.Logic.Langlands.Mix

open MeasureTheory NumberTheory.Langlands.Depths

/-- Positive rescaling (`factor`: old → new depths and lengths). -/
structure Dial where
  factor : ℝ
  pos : 0 < factor

namespace Dial

open NumberTheory.Langlands

variable (s : Dial)

/-- From new depths back to old depths. -/
def old (t : ℝ) := s.factor⁻¹ * t

theorem pos_old : 0 < s.factor⁻¹ := inv_pos.mpr s.pos

theorem mono : StrictMono s.old := strictMono_id.const_mul s.pos_old

theorem add (t u) : s.old (t + u) = s.old t + s.old u := mul_add ..

theorem sub (t u) : s.old (t - u) = s.old t - s.old u := mul_sub ..

theorem zero : s.old 0 = 0 := mul_zero _

theorem nonneg {t} (ht : 0 ≤ t) : 0 ≤ s.old t := mul_nonneg s.pos_old.le ht

theorem factor_mul_old (t) : s.factor * s.old t = t := mul_inv_cancel_left₀ s.pos.ne' _

theorem old_mul (t) : s.old (s.factor * t) = t := inv_mul_cancel_left₀ s.pos.ne' _

/-- Same category, rescale both depth and length. -/
def cat (C : Ac) : Ac := C.rescale s.factor s.pos

instance (C : Ac) [QLinear C] : QLinear (s.cat C) := ‹QLinear C›

variable {C : Ac}

def un : AF (s.cat C) C := AF.id C

variable [Abel C]

instance : Abel (s.cat C) := ‹Abel C›

instance [Measured C] : Measured (s.cat C) :=
  inferInstanceAs (Measured (C.rescale s.factor s.pos))

theorem length [Measured C] (X : s.cat C) : len (s.cat C) X = s.factor * len C (s.un X) := rfl

instance [Measured C] [LengthComplete C] : LengthComplete (s.cat C) :=
  inferInstanceAs (LengthComplete (C.rescale s.factor s.pos))

variable [TauDepth C]

instance : TauDepth (s.cat C) := by
  letI : Tau (s.cat C) := {
    tau t X := tau (s.old t) (s.un X)
    tau_nonpos ht X := tau_nonpos (mul_nonpos_of_nonneg_of_nonpos s.pos_old.le ht) (s.un X)
    tau_add hs ht X := by
      rw [s.add]
      exact tau_add (s.nonneg hs) (s.nonneg ht) (s.un X)
    tau_nat _ {_ _} f := tau_nat _ (s.un.map f)
  }
  exact Tau.withDepth _

theorem tau_eq (t : ℝ) (X : s.cat C) : s.un.map (tau t X) = tau (s.old t) (s.un X) := rfl

theorem killed (t) (X : s.cat C) : Killed t X ↔ Killed (s.old t) (s.un X) := by
  unfold Killed
  rw [← tau_range, ← tau_range]
  rfl

variable [Measured C] [LocalCore C]

def lengthAt (e : Eval C) : Length (s.cat C) ℝ where
  toFun X := s.factor * evlen e (s.un X)
  zero := by change _ * evlen e 0 = _; rw [Length.zero, mul_zero]
  add h := (congrArg (s.factor * ·) ((evlen e).add h)).trans (mul_add ..)
  nonneg _ := mul_nonneg s.pos.le (Length.nonneg ..)

instance : LocalCore (s.cat C) where
  Ω := Eval C
  μ := evalLaw C
  ev := s.lengthAt
  continuous X := continuous_const.mul (continuous_evlen (s.un X))
  mean X := by
    rw [s.length]
    change (∫ e, s.factor * evlen e (s.un X) ∂evalLaw C) = _
    rw [integral_const_mul, integral_evlen]
  torsion X := by
    obtain ⟨d, hd⟩ := LocalCore.torsion (s.un X)
    refine ⟨s.factor * d, ?_⟩
    change tau (s.old (s.factor * d)) (s.un X) = 0
    rw [s.old_mul]
    exact hd
  bounded X := by
    obtain ⟨b, hb⟩ := bounded_evlen (s.un X)
    refine ⟨b, fun e t ht =>
      (mul_le_mul_of_nonneg_left (hb e _ (s.nonneg ht)) s.pos.le).trans_eq ?_⟩
    rw [mul_left_comm, s.factor_mul_old]

def point (e : Eval (s.cat C)) : Eval C := e

theorem ev (e : Eval (s.cat C)) (X : s.cat C) :
    evlen e X = s.factor * evlen (s.point e) (s.un X) := rfl

theorem h (e : Eval (s.cat C)) (X : s.cat C) (t) :
    (evlen e).h X t = s.factor * (evlen (s.point e)).h (s.un X) (s.old t) := by
  rw [← Length.sb_tau_ker, ← Length.sb_tau_ker]
  rfl

theorem profile (e : Eval (s.cat C)) (X : s.cat C) (t) :
    (evlen e).profile X t = (evlen (s.point e)).profile (s.un X) (s.old t) := by
  have hm : max (s.old t) 0 = s.old (max t 0) := by
    rw [s.mono.monotone.map_max, s.zero]
  unfold Length.profile
  rw [hm]
  let f : Set.Ioi (max t 0) → Set.Ioi (s.old (max t 0)) :=
    fun x => ⟨s.old x, s.mono x.property⟩
  have hf : Function.Surjective f := by
    rintro ⟨y, hy⟩
    have hx : max t 0 < s.factor * y := s.mono.lt_iff_lt.mp (by rw [s.old_mul]; exact hy)
    exact ⟨⟨_, hx⟩, Subtype.ext (s.old_mul y)⟩
  rw [← hf.iSup_comp]
  apply iSup_congr
  intro x
  rw [s.h, s.h, ← mul_sub]
  conv => lhs; rhs; rw [← s.factor_mul_old (_ - _), s.sub]
  rw [mul_div_mul_left _ _ s.pos.ne']
end Dial

end OAI.Logic.Langlands.Mix
