module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.Fee
public import Mathlib.Data.Finsupp.SMul

/-!
## Dilation of poles

We work with positive dilation factors, bundled with their actions
so the trivial dilation can act by definitionally the identity.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide

variable {V : Type}

structure Dilation where
  s : ℝ
  pos : 0 < s
  val : ℝ → ℝ
  down : ℝ → ℝ
  pole {V : Type} : Pole V → Pole V
  val_eq (x) : val x = s*x
  down_eq (x) : down x = x/s
  pole_eq {V : Type} (a : Pole V) : pole a = s • a

namespace Dilation

def ofPos {s : ℝ} (h : 0 < s) : Dilation :=
  ⟨s,h,(s * ·),(· / s),(s • ·),fun _ => rfl,fun _ => rfl,fun _ => rfl⟩

instance : One Dilation :=
  ⟨⟨1,one_pos,id,id,id,(by simp),(by simp),(by simp)⟩⟩

variable (d e : Dilation) (x : ℝ) (a : Pole V)

@[ext] theorem ext (h : d.s = e.s) : d = e := by
  have hv : d.val = e.val := by funext; rw [val_eq, val_eq, h]
  have hd : d.down = e.down := by funext; rw [down_eq, down_eq, h]
  have hp : @d.pole = @e.pole := by funext; rw [pole_eq, pole_eq, h]
  cases d; cases e; cases h; cases hv; cases hd; cases hp; rfl

@[simp] theorem one_s : (1 : Dilation).s = 1 := rfl
@[simp] theorem one_val : (1 : Dilation).val x = x := rfl
@[simp] theorem one_down : (1 : Dilation).down x = x := rfl
@[simp] theorem one_pole : (1 : Dilation).pole a = a := rfl
@[simp] theorem ofPos_s {s : ℝ} (h : 0 < s) : (ofPos h).s = s := rfl

theorem nz : d.s ≠ 0 := d.pos.ne'

@[simp] theorem val_zero : d.val 0 = 0 := by simp [val_eq]
@[simp] theorem down_zero : d.down 0 = 0 := by simp [down_eq]
@[simp] theorem val_neg : d.val (-x) = -d.val x := by simp [val_eq]
@[simp] theorem down_neg : d.down (-x) = -d.down x := by simp [down_eq, neg_div]
@[simp] theorem down_val : d.down (d.val x) = x := by simp [val_eq, down_eq, d.nz]
@[simp] theorem val_down : d.val (d.down x) = x := by
  rw [val_eq, down_eq, mul_comm, div_mul_cancel₀ _ d.nz]

@[simp] theorem pole_apply (v : V) : d.pole a v = d.val (a v) := by simp [pole_eq, val_eq]

theorem depth_pole (v : V) : d.val (-a v) = -d.pole a v := by simp

@[simp] theorem deg_pole : deg (d.pole a) = d.val (deg a) := by
  rw [pole_eq,val_eq,deg,deg,Finsupp.mul_sum]
  exact Finsupp.sum_smul_index (fun _ => rfl)

variable {x y : ℝ} {a}

@[simp] theorem val_le : d.val x ≤ d.val y ↔ x ≤ y := by simp [val_eq,d.pos]
@[simp] theorem down_le : d.down x ≤ d.down y ↔ x ≤ y := by
  rw [← d.val_le,val_down,val_down]

@[gcongr] theorem mono : Monotone d.val := fun _ _ => (d.val_le).mpr
@[gcongr] theorem down_mono : Monotone d.down := fun _ _ => (d.down_le).mpr

@[gcongr] theorem pole_mono : Monotone (d.pole (V:=V)) :=
  fun a b h v => by simpa using h v

theorem read_le {v : V} (h : x ≤ -a v) : d.val x ≤ -d.pole a v :=
  (d.mono h).trans (d.depth_pole ..).le


def toll : Toll :=
  ⟨d.val,d.mono,fun x => ⟨_,(d.val_down x).le⟩,fun x => ⟨_,(d.val_down x).ge⟩⟩
def invToll : Toll :=
  ⟨d.down,d.down_mono,fun x => ⟨_,(d.down_val x).le⟩,fun x => ⟨_,(d.down_val x).ge⟩⟩

variable (x)
@[simp] theorem toll_apply : d.toll x = d.val x := rfl
@[simp] theorem invToll_apply : d.invToll x = d.down x := rfl
@[simp] theorem toll_edge : d.toll.edge x = d.val x := by simp [Toll.edge]
@[simp] theorem invToll_edge : d.invToll.edge x = d.down x := by simp [Toll.edge]

def fee : Fee V := ⟨fun _ => d.toll, by simp [Function.HasFiniteSupport]⟩
def invFee : Fee V := ⟨fun _ => d.invToll, by simp [Function.HasFiniteSupport]⟩

variable (a)
@[simp] theorem fee_apply (v : V) : d.fee v = d.toll := rfl
@[simp] theorem invFee_apply (v : V) : d.invFee v = d.invToll := rfl
@[simp] theorem fee_pay : d.fee.pay a = d.pole a := by ext; simp
theorem invFee_pay : d.invFee.pay a = d.s⁻¹ • a := by
  ext
  simp [down_eq,div_eq_inv_mul]
@[simp] theorem pole_inv : d.pole (d.invFee.pay a) = a := by ext; simp
@[simp] theorem inv_pole : d.invFee.pay (d.pole a) = a := by ext; simp

end Dilation


variable (d e : Dilation)

namespace Toll
variable (t : Toll)

def rescale : Toll := e.invToll * t * d.toll
@[simp] theorem rescale_apply (x) : t.rescale d e x = e.down (t (d.val x)) := rfl
@[simp] theorem rescale_edge (x) : (t.rescale d e).edge x = e.down (t.edge (d.val x)) := by
  simp [rescale]
@[simp] theorem rescale_one : (1 : Toll).rescale d d = 1 := by ext; simp
@[simp] theorem rescale_shift (x) : (shift x).rescale d d = shift (d.down x) := by
  ext
  rw [rescale_apply, shift_apply, shift_apply, Dilation.down_eq, add_div]
  rw [← d.down_eq, d.down_val, ← d.down_eq]

end Toll

namespace Fee
variable (f : Fee V)

def rescale : Fee V := e.invFee * f * d.fee
@[simp] theorem rescale_apply (v) : f.rescale d e v = (f v).rescale d e := rfl
@[simp] theorem rescale_one : (1 : Fee V).rescale d d = 1 := by ext; simp
@[simp] theorem rescale_shift (a : Pole V) :
    (shift a).rescale d d = shift (d.invFee.pay a) := by ext; simp

end Fee
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide
