module
public import OAI.NumberTheory.BSD.RADCOM.C10.Qry.Signal
public import OAI.NumberTheory.BSD.RADCOM.ST.ZFacts

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C10.Pulse
open scoped Quaternion

variable {G : QGroup}

/-- Translate on the right. Scales mixed degree on the right, shifts wave offset. -/
def rt (p : Pulse) (z : Z G) : Pulse :=
  .make (p.q * z.s) (p.offset + z.t)

@[simp] lemma q_rt (p : Pulse) (z : Z G) : (p.rt z).q = p.q * z.s := rfl

lemma offset_rt {p : Pulse} (hp : p ≠ 0) (z : Z G) : (p.rt z).offset = p.offset + z.t :=
  offset_make (mul_ne_zero (mt q_eq_zero.mp hp) z.s_ne_zero) _

@[simp] lemma zero_rt (z : Z G) : (0 : Pulse).rt z = 0 := by simp [rt]

@[simp] lemma make_rt (q : ℍ) (b : ℝ) (z : Z G) :
    (make q b).rt z = make (q * z.s) (b + z.t) := by
  by_cases h : q = 0
  · simp [h]
  rw [rt, q_make, offset_make h]

lemma make_eq (p : Pulse) : make p.q p.offset = p := by
  by_cases h : p.q = 0
  · simp [q_eq_zero.mp h]
  ext <;> simp [offset_make h]

@[simp] lemma rt_one (p : Pulse) : p.rt (1 : Z G) = p := by simp [rt, make_eq]

lemma rt_rt (p : Pulse) (z z' : Z G) : (p.rt z).rt z' = p.rt (z*z') := by
  rw [← make_eq p, make_rt, make_rt, make_rt]
  simp [mul_assoc, add_assoc]

end OAI.NumberTheory.BSD.RADCOM.C10.Pulse
