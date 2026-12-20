module
public import OAI.NumberTheory.BSD.RADCOM.C03.Limit.TLink

/-! Operations on links. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Coh.Ultra
open Sheet Filter Topology

variable {ι : Type*} [Small.{1} ι] [UPTheory]
variable {U : Ultrafilter ι} {W : ι → Coh} {V : Coh} {L : Ultra U W V}

namespace TLink
variable [L.FractionLaws] (x y : L.TLink) (a b : L.BLink)

@[simp] theorem src_zero : (0 : L.TLink).src = 0 := rfl

@[simp] theorem tgt_zero : (0 : L.TLink).tgt = 0 := rfl

@[simp] theorem num_zero : (0 : L.TLink).num = 0 := rfl

@[simp] theorem p_zero : (0 : L.TLink).p = fun i => (0 : (W i).C.Ob).id := rfl

@[simp] theorem q_zero : (0 : L.TLink).q = (0 : V.C.Ob).id := rfl

@[simp] theorem src_mul : (x * y).src = x.src * y.src := rfl

@[simp] theorem tgt_mul : (x * y).tgt = x.tgt * y.tgt := rfl

@[simp] theorem num_mul : (x * y).num = x.num * y.num := rfl

@[simp] theorem p_mul : (x * y).p = x.p * y.p := rfl

@[simp] theorem q_mul : (x * y).q = x.q * y.q := rfl

@[simp] theorem src_plus : (x.plus y).src = fun i => x.src i ⊞ y.src i := rfl

@[simp] theorem tgt_plus : (x.plus y).tgt = x.tgt ⊞ y.tgt := rfl

@[simp] theorem num_plus : (x.plus y).num = x.num.plus y.num := rfl

@[simp] theorem p_plus : (x.plus y).p = fun i => x.p i ⊞ y.p i := rfl

@[simp] theorem q_plus : (x.plus y).q = x.q ⊞ y.q := rfl

@[simp] theorem src_mulLeft : (x.mulLeft a).src = a.src * x.src := rfl

@[simp] theorem tgt_mulLeft : (x.mulLeft a).tgt = a.tgt * x.tgt := rfl

@[simp] theorem num_mulLeft : (x.mulLeft a).num = a * x.num := rfl

@[simp] theorem p_mulLeft : (x.mulLeft a).p = fun i => (a.src i).id * x.p i := rfl

@[simp] theorem q_mulLeft : (x.mulLeft a).q = a.tgt.id * x.q := rfl

@[simp] theorem src_mulRight : (x.mulRight a).src = x.src * a.src := rfl

@[simp] theorem tgt_mulRight : (x.mulRight a).tgt = x.tgt * a.tgt := rfl

@[simp] theorem num_mulRight : (x.mulRight a).num = x.num * a := rfl

@[simp] theorem p_mulRight : (x.mulRight a).p = fun i => x.p i * (a.src i).id := rfl

@[simp] theorem q_mulRight : (x.mulRight a).q = x.q * a.tgt.id := rfl

instance : Semigroup L.TLink where
  mul_assoc _ _ _ := ext (mul_assoc ..) (mul_assoc ..) (mul_assoc ..) (mul_assoc ..)
    (mul_assoc ..)

@[simp] theorem mulLeft_one : x.mulLeft 1 = x := by
  apply ext <;> simp [Ob.id_one]

@[simp] theorem mulRight_one : x.mulRight 1 = x := by
  apply ext <;> simp [Ob.id_one]

theorem mulLeft_mul : x.mulLeft (a * b) = (x.mulLeft b).mulLeft a := by
  apply ext <;> simp [Ob.id_mul, mul_assoc]

theorem mulRight_mul : x.mulRight (a * b) = (x.mulRight a).mulRight b := by
  apply ext <;> simp [Ob.id_mul, mul_assoc]

theorem mulRight_mulLeft :
    (x.mulLeft a).mulRight b = (x.mulRight b).mulLeft a := by
  apply ext <;> simp [mul_assoc]

theorem mulLeft_mul_assoc : x.mulLeft a * y = (x * y).mulLeft a := by
  apply ext
  · exact mul_assoc ..
  · exact mul_assoc ..
  · exact mul_assoc ..
  · exact funext (fun _ => mul_assoc ..)
  · exact mul_assoc ..

theorem mul_mulRight_assoc : (x * y).mulRight a = x * y.mulRight a := by
  apply ext
  · exact mul_assoc ..
  · exact mul_assoc ..
  · exact mul_assoc ..
  · exact funext (fun _ => mul_assoc ..)
  · exact mul_assoc ..

theorem mulRight_mul_assoc : x.mulRight a * y = x * y.mulLeft a := by
  apply ext
  · exact mul_assoc ..
  · exact mul_assoc ..
  · exact mul_assoc ..
  · exact funext (fun _ => mul_assoc ..)
  · exact mul_assoc ..

namespace Cut
variable {x} {A : ∀ i, (W i).C.Cut} {B : V.C.Cut} (h : x.Cut A B)

@[simp] theorem src_sub : h.sub.src = fun i => (x.src i).sub (A i) := rfl

@[simp] theorem tgt_sub : h.sub.tgt = x.tgt.sub B := rfl

@[simp] theorem num_sub : h.sub.num = h.numerator := rfl

@[simp] theorem p_sub : h.sub.p = fun i => (x.p i).subMap ((x.p i).comap (A i)) (A i) := rfl

@[simp] theorem q_sub : h.sub.q = x.q.subMap (x.q.comap B) B := rfl

@[simp] theorem src_quot : h.quot.src = fun i => (x.src i).quot (A i) := rfl

@[simp] theorem tgt_quot : h.quot.tgt = x.tgt.quot B := rfl

@[simp] theorem num_quot : h.quot.num = x.num := rfl

@[simp] theorem p_quot : h.quot.p = fun i => (x.src i).proj (A i) ⊚ x.p i := rfl

@[simp] theorem q_quot : h.quot.q = x.tgt.proj B ⊚ x.q := rfl

omit [L.FractionLaws]

@[simp] theorem src_numerator :
    h.numerator.src = fun i => (x.num.src i).sub ((x.p i).comap (A i)) := rfl

@[simp] theorem tgt_numerator : h.numerator.tgt = x.num.tgt.sub (x.q.comap B) := rfl

@[simp] theorem g_numerator : h.numerator.g = x.num.g := rfl

end Cut
end TLink

namespace Lines
variable {v : ∀ i, (W i).Place} {w : V.Place} (p : L.Lines v w)
variable (s t : ℝ) (a : L.BLink) (x : L.TLink)

@[simp] theorem src_line : (p.line t).src = fun i => (v i).line t := rfl

@[simp] theorem tgt_line : (p.line t).tgt = w.line t := rfl

@[simp] theorem g_line : (p.line t).g = 1 := rfl

@[simp] theorem src_shift : (p.shift t a).src = fun i => (v i).shift t (a.src i) := rfl

@[simp] theorem tgt_shift : (p.shift t a).tgt = w.shift t a.tgt := rfl

@[simp] theorem g_shift : (p.shift t a).g = a.g := one_mul a.g

@[simp] theorem line_zero : p.line 0 = 1 :=
  BLink.ext (funext fun i => (v i).zero) w.zero rfl

theorem line_add : p.line (s+t) = p.line s * p.line t :=
  BLink.ext (funext fun i => (v i).add s t) (w.add s t) (one_mul 1).symm

@[simp] theorem shift_zero : p.shift 0 a = a := by simp [shift]

theorem shift_add : p.shift (s+t) a = p.shift s (p.shift t a) := by
  rw [shift, line_add, mul_assoc]
  rfl

variable [L.FractionLaws]
variable {h : ℝ} (hh : 0 ≤ h) {l u : ℝ} (e : l ≤ u)

@[simp] theorem src_shiftT : (p.shiftT t x).src = fun i => (v i).shift t (x.src i) := rfl

@[simp] theorem tgt_shiftT : (p.shiftT t x).tgt = w.shift t x.tgt := rfl

@[simp] theorem num_shiftT : (p.shiftT t x).num = p.shift t x.num := rfl

@[simp] theorem p_shiftT : (p.shiftT t x).p = fun i => (v i).shiftArr t (x.p i) := rfl

@[simp] theorem q_shiftT : (p.shiftT t x).q = w.shiftArr t x.q := rfl

@[simp] theorem src_red : (p.red hh a).src = fun i => (v i).red h (a.src i) := rfl

@[simp] theorem tgt_red : (p.red hh a).tgt = w.red h a.tgt := rfl

@[simp] theorem num_red : (p.red hh a).num = a := rfl

@[simp] theorem p_red : (p.red hh a).p = fun i => (v i).reduce h (a.src i) := rfl

@[simp] theorem q_red : (p.red hh a).q = w.reduce h a.tgt := rfl

@[simp] theorem src_win : (p.win e a).src = fun i => (v i).win l u (a.src i) := rfl

@[simp] theorem tgt_win : (p.win e a).tgt = w.win l u a.tgt := rfl

@[simp] theorem num_win : (p.win e a).num = p.shift u a := rfl

@[simp] theorem p_win : (p.win e a).p = fun i => (v i).winProj l u (a.src i) := rfl

@[simp] theorem q_win : (p.win e a).q = w.winProj l u a.tgt := rfl

@[simp] theorem shiftT_zero : p.shiftT 0 x = x := by simp [shiftT]

theorem shiftT_add : p.shiftT (s+t) x = p.shiftT s (p.shiftT t x) := by
  rw [shiftT, line_add, TLink.mulLeft_mul]
  rfl

end Lines
end OAI.NumberTheory.BSD.RADCOM.Coh.Ultra
