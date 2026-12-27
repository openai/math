module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WrdCtrl

/-!
# Scaling cutoffs of coefficient words

An offset added to the log-cutoff may depend on the letter (in particular,
plus versus minus). `shift` is the special case of a constant offset.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WW

open Wrd (ins)

variable {I J : Type}

@[instance_reducible]
def offset (f : Letter → ℝ) (x : Wrd I) : Wrd I :=
  ⟨x.ι, ind (motive := fun u => WTree _ u.ι)
    WTree.base (fun a t => .atom a (t.1, t.2 + f a)) (fun _ _ => .prod) x⟩

@[instance_reducible]
def shift (d : ℝ) : Wrd I → Wrd I := offset (fun _ => d)

variable (f g : Letter → ℝ) (d e : ℝ)
variable (s : Shape) (a : Letter) (t : I × ℝ) (i : I) (c : ℝ) (x y : Wrd I)

@[simp] theorem offset_base : (base s : Wrd I).offset f = base s := rfl
@[simp] theorem offset_atom : (atom a t).offset f = atom a (t.1, t.2 + f a) := rfl
@[simp] theorem offset_ins : (ins a i c).offset f = ins a i (c + f a) := rfl
@[simp] theorem offset_mul : (x * y).offset f = x.offset f * y.offset f := rfl
@[simp] theorem offset_one : (1 : Wrd I).offset f = 1 := rfl

@[simp] theorem shift_base : (base s : Wrd I).shift d = base s := rfl
@[simp] theorem shift_atom : (atom a t).shift d = atom a (t.1, t.2 + d) := rfl

@[simp] theorem shift_ins : (ins a i c).shift d = ins a i (c + d) := rfl
@[simp] theorem shift_mul : (x * y).shift d = x.shift d * y.shift d := rfl
@[simp] theorem shift_one : (1 : Wrd I).shift d = 1 := rfl

theorem shift_eq_offset : x.shift d = x.offset (fun _ => d) := rfl

theorem shift_eq_map : x.shift d = x.map (fun t => (t.1, t.2 + d)) := by
  induction x <;> simp_all [Wrd.ins]

@[simp] theorem offset_zero : x.offset 0 = x := by induction x <;> simp_all
@[simp] theorem shift_zero : x.shift 0 = x := offset_zero x

theorem offset_offset : (x.offset f).offset g = x.offset (f + g) := by
  induction x <;> simp_all [add_assoc]

theorem shift_shift : (x.shift d).shift e = x.shift (d + e) :=
  offset_offset (fun _ => d) (fun _ => e) x

theorem offset_congr {x : Wrd I} {f g : Letter → ℝ} (h : x.All (fun a _ => f a = g a)) :
    x.offset f = x.offset g := by
  induction x <;> simp_all

theorem offset_dual : x.dual.offset f = (x.offset (fun a => f a.dual)).dual := by
  induction x <;> simp_all

theorem shift_dual : x.dual.shift d = (x.shift d).dual := offset_dual _ _

theorem offset_reaxis (σ : I → J) : (x.reaxis σ).offset f = (x.offset f).reaxis σ := by
  induction x <;> simp_all

theorem shift_reaxis (σ : I → J) : (x.reaxis σ).shift d = (x.shift d).reaxis σ := offset_reaxis _ _ _

@[simp] theorem bare_offset : (x.offset f).bare = x.bare := by
  induction x <;> simp_all
@[simp] theorem bare_shift : (x.shift d).bare = x.bare := bare_offset _ _

@[simp] theorem length_offset : (x.offset f).length = x.length := by
  induction x <;> simp_all
@[simp] theorem length_shift : (x.shift d).length = x.length := length_offset _ _

@[simp] theorem axes_offset : (x.offset f).axes = x.axes := by
  induction x <;> simp_all
@[simp] theorem axes_shift : (x.shift d).axes = x.axes := axes_offset _ _

@[simp] theorem all_offset (p : Letter → I × ℝ → Prop) :
    (x.offset f).All p ↔ x.All (fun a t => p a (t.1, t.2 + f a)) := by
  induction x <;> simp_all

@[simp] theorem all_shift (p : Letter → I × ℝ → Prop) :
    (x.shift d).All p ↔ x.All (fun a t => p a (t.1, t.2 + d)) := all_offset ..

variable (k : Letter → ℝ)

theorem margin_offset : (x.offset f).margin k i = x.margin (fun a => k a * Real.exp (f a)) i := by
  induction x <;> simp_all [Real.exp_add, mul_comm, mul_left_comm]

theorem margin_shift : (x.shift d).margin k i = Real.exp d * x.margin k i := by
  induction x with
  | base => simp
  | mul => simp_all [mul_add]
  | ins =>
    simp only [shift_ins, margin_ins, Real.exp_add]
    split <;> ring

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WW
