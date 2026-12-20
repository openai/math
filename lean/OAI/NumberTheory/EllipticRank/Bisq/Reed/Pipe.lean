module
public import OAI.NumberTheory.EllipticRank.Bisq.Reed.Step

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Bisque
open Square Igneous NSA Growth ScaleSeq HX HX.Obj Archive Tally
set_option synthInstance.maxSize 4096

variable {z : Archive}
open Igneous.Radio Ramp
open scoped Rack
open scoped Bench Kilnbits

namespace Rotor

variable {d : ℕ} (p : 0 < d)
abbrev Seat (d : ℕ) := Fin (2^d)

variable (j : Seat d)

def bit := decide (j.val % 2 = 1)

include p in
theorem split : 2^d = 2^(d-1)*2 := by
  rw [← pow_succ,Nat.sub_add_cancel p]

def left : Seat d := ⟨j.val / 2, by omega⟩

def right (p : 0 < d) (j : Seat d) : Seat d :=
  ⟨j.val / 2 + 2^(d-1), by have := split p; omega⟩

def twin (p : 0 < d) (j : Seat d) : Seat d :=
  ⟨2*(j.val / 2)+(1-j.val%2), by have := split p; omega⟩

def rot : Seat d := if bit j then right p j else left j

theorem paired :
    left (twin p j) = left j ∧ right p (twin p j) = right p j ∧
      bit (twin p j) ≠ bit j := by
  simp [left,right,twin,bit]
  omega

theorem twin_bij : Function.Bijective (twin p) := by
  have h : Function.Involutive (twin p) := by
    intro x
    apply Fin.ext
    simp only [twin]
    omega
  exact h.bijective

theorem rot_bij : Function.Bijective (rot p) := by
  apply Finite.injective_iff_bijective.mp
  intro x y h
  have := split p
  simp only [rot,bit,decide_eq_true_eq] at h
  apply Fin.ext
  split_ifs at h <;> simp [left,right] at h <;> omega

def dive (k u : ℕ) : Seat d :=
  ⟨(j.val / 2^k + u * 2^(d-k)) % 2^d, Nat.mod_lt _ (by positivity)⟩

theorem dive_val {k u} (l : k ≤ d) (h : u < 2^k) :
    (dive j k u).val = j.val / 2^k + u * 2^(d-k) := by
  have e : 2^(d-k) * 2^k = 2^d := by rw [← pow_add, Nat.sub_add_cancel l]
  have a : j.val / 2^k < 2^(d-k) := by
    rw [Nat.div_lt_iff_lt_mul (by positivity),e]; exact j.isLt
  apply Nat.mod_eq_of_lt
  calc
    _ < (1+u) * 2^(d-k) := by rw [add_mul,one_mul]; omega
    _ ≤ 2^d := by rw [mul_comm, ← e]; exact Nat.mul_le_mul_left _ (by omega)

theorem dive_start : dive j 0 0 = j := by
  apply Fin.ext
  rw [dive_val _ (by omega) (by norm_num)]
  simp

theorem dive_end {u} (h : u < 2^d) : dive j d u = ⟨u,h⟩ := by
  apply Fin.ext
  rw [dive_val _ le_rfl h]
  simp [Nat.div_eq_of_lt j.isLt]

theorem dive_step {k u} (l : k < d) (h : u < 2^k) :
    left (dive j k u) = dive j (k+1) u ∧
    right p (dive j k u) = dive j (k+1) (u + 2^k) := by
  have a : (dive j k u).val / 2 = j.val / 2^(k+1) + u * 2^(d-(k+1)) := by
    rw [dive_val _ l.le h,show d-k = d-(k+1)+1 by omega,pow_succ, ← mul_assoc,
      Nat.add_mul_div_right _ _ (by decide), Nat.div_div_eq_div_mul, pow_succ]
  constructor
  · exact Fin.ext (a.trans (dive_val _ l (by rw [pow_succ]; omega)).symm)
  · apply Fin.ext
    simp only [right]
    rw [a,dive_val _ l (by rw [pow_succ]; omega),add_mul,
      ← pow_add,show k+(d-(k+1)) = d-1 by omega,add_assoc]

end Rotor

theorem rot_pos : 0 < full := Qbits_pos _

@[internal] def side (j : Pipe) : fixed Bool := ★(Rotor.bit j)

@[internal] def below (j : Pipe) : Pipe := ★(Rotor.left j)

@[internal] def above (j : Pipe) : Pipe := ★[p := rot_pos](Rotor.right p j)

@[internal] def twin (j : Pipe) : Pipe := ★[p := rot_pos](Rotor.twin p j)

@[internal] def rot (j : Pipe) : Pipe := ★[p := rot_pos](Rotor.rot p j)

@[internal] def dive (j : Pipe) (k u : ℕˢ) : Pipe := ★(Rotor.dive j k u)

@[internal] def socket (u : ℕˢ) : Pipe :=
  ★[d:=full](⟨u % 2^d, Nat.mod_lt _ (by positivity)⟩)

theorem twin_bij : Function.Bijective twin := by
  unfold Function.Bijective Function.Injective Function.Surjective
  standardize; exact Rotor.twin_bij (by assumption)

theorem rot_bij : Function.Bijective rot := by
  unfold Function.Bijective Function.Injective Function.Surjective
  standardize; exact Rotor.rot_bij (by assumption)

theorem dive_step (j) {k u} (l : k < full) (h : u < 2^k) :
    below (dive j k u) = dive j (k+1) u ∧ above (dive j k u) = dive j (k+1) (u + 2^k) := by
  standardize with l h; exact Rotor.dive_step _ _ l h

theorem dive_start (j) : dive j 0 0 = j := by standardize; exact Rotor.dive_start _

theorem dive_end (j) {u} (h : u < 2^full) : dive j full u = socket u := by
  standardize with h
  rw [Rotor.dive_end _ h]; exact Fin.ext (Nat.mod_eq_of_lt h).symm

theorem twins (j) :
    below (twin j) = below j ∧ above (twin j) = above j ∧
    ((side j = std false ∧ side (twin j) = std true ∧ rot j = below j ∧ rot (twin j) = above j) ∨
     (side j = std true ∧ side (twin j) = std false ∧ rot j = above j ∧ rot (twin j) = below j)) := by
  have h := rot_pos
  standardize with h
  obtain ⟨l,r,b⟩ := Rotor.paired h j
  refine ⟨l,r,?_⟩
  cases e : Rotor.bit j <;> simp [e] at b <;> simp [Rotor.rot,e,b,l,r]
