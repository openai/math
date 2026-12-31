module

public import OAI.MathematicalPhysics.NewtonianGravity.Three.Dim
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Algebra.Module.Pi
public import Mathlib.LinearAlgebra.BilinearMap
public import Mathlib.Algebra.Algebra.Rat
public import Mathlib.Tactic.DeriveFintype
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Abel

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Three

variable {d : ℕ} {K : Type*}

/-! ## Coordinates and lifts -/

namespace Axis

def pair : Axis d → Fin d
  | .inl i | .inr i => i

@[simp] theorem pair_inl (i : Fin d) : pair (.inl i) = i := rfl
@[simp] theorem pair_inr (i : Fin d) : pair (.inr i) = i := rfl
@[simp] theorem pair_swap (a : Axis d) : pair a.swap = a.pair := by cases a <;> rfl
@[simp] theorem swap_ne_self (a : Axis d) : a.swap ≠ a := by cases a <;> nofun

variable [CommRing K]

/-- Sign of the Hamiltonian vector field of a coordinate. -/
def sign : Axis d → K
  | .inl _ => -1
  | .inr _ => 1

/-- Hamiltonian vector field of a coordinate. -/
def vec (a : Axis d) : Pairs d K :=
  Pi.single a.swap a.sign

theorem vec_apply (a b : Axis d) :
    vec a b = if b = a.swap then (a.sign : K) else 0 :=
  Pi.single_apply ..

@[simp] theorem vec_self (a : Axis d) : a.vec a = (0 : K) :=
  Pi.single_eq_of_ne a.swap_ne_self.symm _

theorem vec_of_ne {a b : Axis d} (h : a.pair ≠ b.pair) : a.vec b = (0 : K) :=
  Pi.single_eq_of_ne (by rintro rfl; exact h (pair_swap a).symm) _

end Axis

namespace Pairs

variable [CommRing K]

/-- p dq -/
def pq : Pairs d K →ₗ[K] Pairs d K →ₗ[K] K :=
  LinearMap.mk₂ K (fun x y => ∑ i, x (.inr i) * y (.inl i))
    (by intros; simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib])
    (by intros; simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum])
    (by intros; simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib])
    (by intro c x y; simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm _ c, Finset.mul_sum])

/-- dq ∧ dp -/
def bracket : Pairs d K →ₗ[K] Pairs d K →ₗ[K] K :=
  pq.flip - pq

theorem pq_apply (x y : Pairs d K) :
    pq x y = ∑ i, x (.inr i) * y (.inl i) := rfl

theorem bracket_apply (x y : Pairs d K) :
    bracket x y = pq y x - pq x y := rfl

@[simp] theorem bracket_self (x : Pairs d K) : bracket x x = 0 := sub_self _

theorem bracket_swap (x y : Pairs d K) :
    -(bracket x y) = bracket y x := neg_sub ..

@[simp] theorem bracket_vec_left (a : Axis d) (x : Pairs d K) :
    bracket a.vec x = x a := by
  cases a <;> simp [bracket_apply, pq_apply, Axis.vec_apply, Axis.sign]

@[simp] theorem bracket_vec_right (a : Axis d) (x : Pairs d K) :
    bracket x a.vec = -x a := by rw [← bracket_swap, bracket_vec_left]

end Pairs

/-- Linear symplectic group in the canonical coordinates. -/
structure Sp (d : ℕ) (K : Type*) [CommRing K] where
  linear : Pairs d K ≃ₗ[K] Pairs d K
  bracket_linear (x y : Pairs d K) :
    Pairs.bracket (linear x) (linear y) = Pairs.bracket x y

namespace Sp

variable [CommRing K]

theorem linear_injective : Function.Injective (linear (d := d) (K := K)) := by
  rintro ⟨x, _⟩ ⟨y, _⟩ (h : x = y)
  cases h
  rfl

instance : EquivLike (Sp d K) (Pairs d K) (Pairs d K) where
  coe f := f.linear
  inv f := f.linear.symm
  left_inv f := f.linear.left_inv
  right_inv f := f.linear.right_inv
  coe_injective' _ _ h _ := linear_injective (DFunLike.coe_injective h)

instance : LinearEquivClass (Sp d K) K (Pairs d K) (Pairs d K) where
  map_add f := map_add f.linear
  map_smulₛₗ f := map_smul f.linear

@[ext high] theorem ext {f g : Sp d K} (h : ∀ x, f x = g x) : f = g :=
  DFunLike.ext _ _ h

variable (f g : Sp d K) (x y : Pairs d K)

@[simp] theorem linear_apply : f.linear x = f x := rfl

@[simp] theorem bracket_apply : Pairs.bracket (f x) (f y) = Pairs.bracket x y :=
  f.bracket_linear ..

instance : One (Sp d K) where
  one := ⟨LinearEquiv.refl _ _, fun _ _ => rfl⟩

instance : Mul (Sp d K) where
  mul f g := ⟨g.linear.trans f.linear,
    fun x y => (f.bracket_apply _ _).trans (g.bracket_apply x y)⟩

instance : Inv (Sp d K) where
  inv f := ⟨f.linear.symm, fun x y => by
    rw [← f.bracket_linear, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]⟩

@[simp] theorem one_apply : (1 : Sp d K) x = x := rfl

@[simp] theorem mul_apply : (f * g) x = f (g x) := rfl

@[simp] theorem inv_apply_apply : f⁻¹ (f x) = x := f.linear.left_inv x

@[simp] theorem apply_inv_apply : f (f⁻¹ x) = x := f.linear.right_inv x

instance : Group (Sp d K) where
  mul_assoc _ _ _ := ext fun _ => rfl
  one_mul _ := ext fun _ => rfl
  mul_one _ := ext fun _ => rfl
  inv_mul_cancel a := ext fun z => a.inv_apply_apply z

section
open Pairs
theorem bracket_ext {x y : Pairs d K} (h : ∀ z, bracket x z = bracket y z) : x = y := by
  funext a
  have := h a.vec
  rw [bracket_vec_right, bracket_vec_right] at this
  exact neg_injective this

/-- Bundle a permutation as symplectic if its adjoint is its inverse. -/
def ofAdj (f : Equiv.Perm (Pairs d K))
    (h : ∀ x y, bracket (f x) y = bracket x (f⁻¹ y)) : Sp d K where
  linear :=
    { toEquiv := f
      map_add' := fun x y => bracket_ext fun z => by
        change bracket (f (x + y)) z = bracket (f x + f y) z
        rw [h, map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, h, h]
      map_smul' := fun s x => bracket_ext fun z => by
        change bracket (f (s • x)) z = bracket (s • f x) z
        rw [h, map_smul, map_smul, LinearMap.smul_apply, LinearMap.smul_apply, h] }
  bracket_linear := fun x y => by
    change bracket (f x) (f y) = _
    exact (h _ _).trans (congrArg (bracket x) (f.left_inv y))

end

end Sp

/-- A reduced invertible map and its additive longitude shift.
Products are compositions, rightmost acts first. -/
structure Lift (d : ℕ) (K : Type*) where
  f : Equiv.Perm (Pairs d K)
  k : Pairs d K → K

namespace Lift

@[ext] theorem ext {A B : Lift d K} (hf : ∀ z, A.f z = B.f z) (hk : ∀ z, A.k z = B.k z) :
    A = B := by
  obtain ⟨f, k⟩ := A
  obtain ⟨f', k'⟩ := B
  exact congrArg₂ Lift.mk (Equiv.ext hf) (funext hk)

variable [CommRing K] (A B : Lift d K) (z : Pairs d K)

instance : One (Lift d K) where
  one := ⟨1, fun _ => 0⟩

instance : Mul (Lift d K) where
  mul A B := ⟨A.f * B.f, fun z => B.k z + A.k (B.f z)⟩

instance : Inv (Lift d K) where
  inv A := ⟨A.f⁻¹, fun z => -A.k (A.f⁻¹ z)⟩

@[simp] theorem f_one : (1 : Lift d K).f = 1 := rfl
@[simp] theorem f_mul : (A * B).f = A.f * B.f := rfl
@[simp] theorem f_inv : (A⁻¹).f = A.f⁻¹ := rfl

@[simp] theorem k_one : (1 : Lift d K).k z = 0 := rfl
@[simp] theorem k_mul : (A * B).k z = B.k z + A.k (B.f z) := rfl
@[simp] theorem k_inv : (A⁻¹).k z = -A.k (A.f⁻¹ z) := rfl

instance : Group (Lift d K) where
  mul_assoc _ _ _ := ext (fun _ => rfl) (fun _ => (add_assoc ..).symm)
  one_mul _ := ext (fun _ => rfl) (fun _ => add_zero _)
  mul_one _ := ext (fun _ => rfl) (fun _ => zero_add _)
  inv_mul_cancel _ := ext (by simp) (by simp)

def eval (x : Pairs d K × K) : Pairs d K × K :=
  (A.f x.1, x.2 + A.k x.1)

@[simp] theorem eval_one (x : Pairs d K × K) : (1 : Lift d K).eval x = x :=
  Prod.ext rfl (add_zero _)

@[simp] theorem eval_mul (x : Pairs d K × K) : (A * B).eval x = A.eval (B.eval x) :=
  Prod.ext rfl (add_assoc ..).symm

/-- Homomorphism sending a linear symplectic map to its lift with zero shift. -/
def linear : Sp d K →* Lift d K where
  toFun F := ⟨F.linear.toEquiv, fun _ => 0⟩
  map_one' := rfl
  map_mul' _ _ := ext (fun _ => rfl) (fun _ => (add_zero _).symm)

@[simp] theorem f_linear (F : Sp d K) : (linear F).f z = F z := rfl

@[simp] theorem k_linear (F : Sp d K) : (linear F).k z = 0 := rfl

/-- The lift of a constant Hamiltonian. -/
def central (c : K) : Lift d K := ⟨1, fun _ => c⟩

omit [CommRing K] in
@[simp] theorem f_central (c : K) : (central c : Lift d K).f = 1 := rfl

omit [CommRing K] in
@[simp] theorem k_central (c : K) : (central c : Lift d K).k z = c := rfl

end Lift

namespace Lift

variable [CommRing K] [Algebra ℚ K] (A : Lift d K) (z : Pairs d K)

/-- The lift of a linear Hamiltonian. -/
def translate (v : Pairs d K) : Lift d K :=
  ⟨Equiv.addRight v, fun x => (1 / 2 : ℚ) • Pairs.bracket v x⟩

@[simp] theorem f_translate (v : Pairs d K) : (translate v).f z = z + v := rfl

@[simp] theorem k_translate (v : Pairs d K) :
    (translate v).k z = (1 / 2 : ℚ) • Pairs.bracket v z := rfl

/-- Shift expressed in the p dq convention. -/
def cot : K := A.k z + (1 / 2 : ℚ) • (Pairs.pq z z - Pairs.pq (A.f z) (A.f z))

/-- Centered placement (§CC), with `cot` vanishing on the center path. -/
def center (v : Pairs d K) : Lift d K :=
  central ((1 / 2 : ℚ) • Pairs.pq v v) * translate v

@[simp] theorem f_center (v : Pairs d K) : (center v).f z = z + v := rfl

@[simp] theorem k_center (v : Pairs d K) :
    (center v).k z =
      (1 / 2 : ℚ) • Pairs.bracket v z + (1 / 2 : ℚ) • Pairs.pq v v := rfl

end Lift

namespace Lift

variable [CommRing K]

/-- Change reduced units by `u`, hence action units by its square. -/
def rescale (u : Kˣ) (A : Lift d K) : Lift d K :=
  let s : Equiv.Perm (Pairs d K) := MulAction.toPerm u
  ⟨s * A.f * s⁻¹, fun z => (u : K) ^ 2 * A.k (u⁻¹ • z)⟩

@[simp] theorem f_rescale (u : Kˣ) (A : Lift d K) (z : Pairs d K) :
    (rescale u A).f z = u • A.f (u⁻¹ • z) := rfl

@[simp] theorem k_rescale (u : Kˣ) (A : Lift d K) (z : Pairs d K) :
    (rescale u A).k z = (u : K) ^ 2 * A.k (u⁻¹ • z) := rfl

end Lift

/-- Elementary Hamiltonians: 1, a, a²/2, a³/3, ab (zero if a,b in the same pair). -/
inductive Shape (d : ℕ)
  | ct
  | lin (a : Axis d)
  | quad (a : Axis d)
  | cubic (a : Axis d)
  | mix (a b : Axis d)
  deriving DecidableEq, Fintype, Inhabited

abbrev Elem (d : ℕ) (K : Type*) := Shape d × K

namespace Shape

variable [CommRing K]

def degree : Shape d → ℕ
  | .ct => 0
  | .lin .. => 1
  | .quad .. | .mix .. => 2
  | .cubic .. => 3

/-- Coordinates on which the Hamiltonian depends. -/
def drivers : Shape d → Finset (Axis d)
  | .ct => ∅
  | .lin a | .quad a | .cubic a => {a}
  | .mix a b => if a.pair = b.pair then ∅ else {a, b}

def H [Algebra ℚ K] (s : Shape d) (z : Pairs d K) : K := match s with
  | .ct => 1
  | .lin a => z a
  | .quad a => (1 / 2 : ℚ) • ((z a) ^ 2)
  | .cubic a => (1 / 3 : ℚ) • ((z a) ^ 3)
  | .mix a b => if a.pair = b.pair then 0 else z a * z b

def X (s : Shape d) (z : Pairs d K) : Pairs d K := match s with
  | .ct => 0
  | .lin a => a.vec
  | .quad a => z a • a.vec
  | .cubic a => (z a) ^ 2 • a.vec
  | .mix a b => if a.pair = b.pair then 0 else z a • b.vec + z b • a.vec

def step (s : Shape d) (t : K) (z : Pairs d K) : Pairs d K := z + t • s.X z

/-- Rate of change of longitude, constant during the shear. -/
def contact [Algebra ℚ K] (s : Shape d) (z : Pairs d K) : K := match s with
  | .ct => 1
  | .lin a => (1 / 2 : ℚ) • z a
  | .quad .. | .mix .. => 0
  | .cubic a => (-1 / 6 : ℚ) • ((z a) ^ 3)

theorem X_congr (s : Shape d) {z w : Pairs d K}
    (h : ∀ a ∈ s.drivers, z a = w a) : s.X z = s.X w := by
  cases s with
  | ct | lin => rfl
  | quad a | cubic a => rw [X, X, h a (Finset.mem_singleton_self a)]
  | mix a b =>
    rw [X, X]
    rw [drivers] at h
    split
    · rfl
    · rename_i hab
      rw [ite_eq_right hab] at h
      rw [h a (Finset.mem_insert_self ..), h b (by simp)]

theorem X_driver (s : Shape d) (z : Pairs d K) {a : Axis d}
    (ha : a ∈ s.drivers) : s.X z a = 0 := by
  cases s with
  | ct => rfl
  | lin | quad | cubic =>
    rw [drivers, Finset.mem_singleton] at ha
    subst a
    simp [X]
  | mix b c =>
    rw [X]
    split
    · rfl
    · rename_i h
      rw [drivers, ite_eq_right h, Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl
      · simp [Axis.vec_of_ne (Ne.symm h)]
      · simp [Axis.vec_of_ne h]

variable (s : Shape d) (t u : K) (z : Pairs d K)

theorem step_driver (a : Axis d) (ha : a ∈ s.drivers) : s.step t z a = z a := by
  rw [step, Pi.add_apply, Pi.smul_apply, X_driver s z ha, smul_zero, add_zero]

@[simp] theorem X_step : s.X (s.step t z) = s.X z := s.X_congr (s.step_driver t z)

@[simp] theorem step_zero : s.step 0 z = z := by rw [step, zero_smul, add_zero]

theorem step_step : s.step t (s.step u z) = s.step (t + u) z := by
  rw [step, X_step, step, step, add_smul, add_assoc, add_comm (u • _)]

def perm : Equiv.Perm (Pairs d K) where
  toFun := s.step t
  invFun := s.step (-t)
  left_inv w := by rw [step_step, neg_add_cancel, step_zero]
  right_inv w := by rw [step_step, add_neg_cancel, step_zero]

end Shape

namespace Shape

variable [CommRing K] [Algebra ℚ K] (s : Shape d) (t u : K) (z : Pairs d K)

def k : K := t * s.contact z

def lift : Lift d K where
  f := s.perm t
  k := s.k t

theorem contact_congr {z w : Pairs d K}
    (h : ∀ a ∈ s.drivers, z a = w a) : s.contact z = s.contact w := by
  cases s with
  | ct | quad | mix => rfl
  | lin a | cubic a => rw [contact, contact, h a (Finset.mem_singleton_self a)]

@[simp] theorem contact_step : s.contact (s.step t z) = s.contact z :=
  s.contact_congr (s.step_driver t z)

@[simp] theorem f_lift : (s.lift t).f z = s.step t z := rfl

@[simp] theorem k_lift : (s.lift t).k z = t * s.contact z := rfl

@[simp] theorem lift_zero : s.lift (0 : K) = 1 :=
  Lift.ext (fun w => s.step_zero w) (fun _ => zero_mul _)

theorem lift_add : s.lift (t + u) = s.lift t * s.lift u := by
  apply Lift.ext (fun w => (s.step_step ..).symm)
  intro w
  rw [Lift.k_mul, k_lift, k_lift, k_lift, f_lift, contact_step, add_mul, add_comm]

theorem lift_neg : s.lift (-t) = (s.lift t)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← lift_add, neg_add_cancel, lift_zero])

end Shape

def Elem.lift [CommRing K] [Algebra ℚ K] (e : Elem d K) : Lift d K := e.1.lift e.2

/-- Long or short root direction, specifying an elementary linear shear.
We allow duplicates and the zero direction (same pair in `short`). -/
inductive Root (d : ℕ)
  | long (a : Axis d)
  | short (a b : Axis d)
  deriving DecidableEq, Fintype

namespace Root

def shape : Root d → Shape d
  | .long a => .quad a
  | .short a b => .mix a b

open Pairs
variable [CommRing K] (r : Root d)

theorem bracket_symm (z w : Pairs d K) :
    bracket (r.shape.X z) w = bracket (r.shape.X w) z := by
  cases r with
  | long a =>
    change bracket (z a • a.vec) w = bracket (w a • a.vec) z
    rw [map_smul, map_smul, LinearMap.smul_apply, LinearMap.smul_apply, bracket_vec_left,
      bracket_vec_left, smul_eq_mul, smul_eq_mul, mul_comm]
  | short a b =>
    rw [shape, Shape.X, Shape.X]
    split
    · simp
    · simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, bracket_vec_left,
        smul_eq_mul]
      rw [mul_comm (z a), mul_comm (z b), add_comm]

def sp (t : K) : Sp d K :=
  Sp.ofAdj (r.shape.perm t) (fun z w => by
    change bracket (r.shape.step t z) w = bracket z (r.shape.step (-t) w)
    rw [Shape.step, Shape.step, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
      map_add, map_smul, neg_smul, ← smul_neg, bracket_swap, r.bracket_symm])

theorem sp_apply (t : K) (z : Pairs d K) : r.sp t z = r.shape.step t z := rfl

@[simp] theorem sp_zero : r.sp (0 : K) = 1 :=
  Sp.ext (fun z => r.shape.step_zero z)

theorem sp_add (t u : K) : r.sp (t + u) = r.sp t * r.sp u :=
  Sp.ext (fun z => (r.shape.step_step t u z).symm)

theorem sp_neg (t : K) : r.sp (-t) = (r.sp t)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← sp_add, neg_add_cancel, sp_zero])

theorem linear_sp [Algebra ℚ K] (t : K) :
    Lift.linear (r.sp t) = r.shape.lift t := by
  refine Lift.ext (fun _ => rfl) ?_
  intro z
  cases r <;> exact (mul_zero t).symm

end Root

/-- The scale factor on a single axis under a reciprocal scaling. -/
def Axis.factor [CommRing K] (r : Fin d → Kˣ) : Axis d → Kˣ
  | .inl i => r i
  | .inr i => (r i)⁻¹

namespace Sp

open Pairs
variable [CommRing K]

/-- Scale qᵢ by rᵢ and pᵢ by rᵢ⁻¹. -/
def scale (r : Fin d → Kˣ) : Sp d K :=
  ofAdj
    { toFun := fun z a => ↑(a.factor r) * z a
      invFun := fun z a => ↑((a.factor r)⁻¹) * z a
      left_inv := fun z => funext fun a => (a.factor r).inv_mul_cancel_left _
      right_inv := fun z => funext fun a => (a.factor r).mul_inv_cancel_left _ }
    (fun z w => by
      change bracket (fun a => ↑(a.factor r) * z a) w =
        bracket z (fun a => ↑((a.factor r)⁻¹) * w a)
      rw [Pairs.bracket_apply, Pairs.bracket_apply, pq_apply, pq_apply, pq_apply, pq_apply]
      simp only [Axis.factor, inv_inv]
      congr 1
      · exact Finset.sum_congr rfl fun _ _ => by rw [mul_left_comm, mul_assoc]
      · exact Finset.sum_congr rfl fun _ _ => by rw [mul_assoc, mul_left_comm])

@[simp] theorem scale_apply (r : Fin d → Kˣ) (z : Pairs d K) (a : Axis d) :
    scale r z a = ↑(a.factor r) * z a := rfl

@[simp] theorem scale_one : scale (d := d) (K := K) 1 = 1 := by
  refine ext fun z => funext fun a => ?_
  cases a <;> simp [Axis.factor]

theorem scale_mul (r s : Fin d → Kˣ) : scale (r * s) = scale r * scale s := by
  refine ext fun z => funext fun a => ?_
  cases a <;>
    simp only [scale_apply, Axis.factor, Pi.mul_apply, mul_inv, Units.val_mul, mul_apply, mul_assoc]

theorem scale_inv (r : Fin d → Kˣ) : scale r⁻¹ = (scale r)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← scale_mul, inv_mul_cancel, scale_one])

def squeeze (i : Fin d) (u : Kˣ) : Sp d K :=
  scale (fun j => if j = i then u else 1)

@[simp] theorem squeeze_one (i : Fin d) : squeeze (K := K) i 1 = 1 := by
  simp only [squeeze, ite_self]
  exact scale_one

theorem squeeze_mul (i : Fin d) (u v : Kˣ) : squeeze i (u * v) = squeeze i u * squeeze i v := by
  unfold squeeze
  rw [← scale_mul]
  refine congrArg scale (funext fun j => ?_)
  rw [Pi.mul_apply]
  split
  · rfl
  · rw [one_mul]

theorem squeeze_inv (i : Fin d) (u : Kˣ) : squeeze i u⁻¹ = (squeeze i u)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← squeeze_mul, inv_mul_cancel, squeeze_one])

variable (i : Fin d) (u : Kˣ) (z : Pairs d K)

@[simp] theorem squeeze_q : squeeze i u z (.inl i) = ↑u * z (.inl i) := by
  rw [squeeze, scale_apply, Axis.factor, ite_eq_left rfl]

@[simp] theorem squeeze_p : squeeze i u z (.inr i) = ↑(u⁻¹) * z (.inr i) := by
  rw [squeeze, scale_apply, Axis.factor, ite_eq_left rfl]

theorem squeeze_off (a : Axis d) (h : a.pair ≠ i) : squeeze i u z a = z a := by
  cases a <;> rw [Axis.pair] at h <;> simp [squeeze, Axis.factor, h]

/-- A product of three long-root shears giving (q,p) ↦ (up,−q/u). -/
def rotate : Sp d K :=
  (Root.long (.inr i)).sp (u : K) *
  (Root.long (.inl i)).sp ((u⁻¹ : Kˣ) : K) *
  (Root.long (.inr i)).sp (u : K)

private theorem shear_q (t : K) :
    (Root.long (.inr i)).sp t z (.inl i) = z (.inl i) + t * z (.inr i) := by
  simp [Root.sp_apply, Root.shape, Shape.step, Shape.X, Axis.vec_apply, Axis.sign]

private theorem shear_p (t : K) :
    (Root.long (.inl i)).sp t z (.inr i) = z (.inr i) - t * z (.inl i) := by
  simp [Root.sp_apply, Root.shape, Shape.step, Shape.X, Axis.vec_apply, Axis.sign, sub_eq_add_neg]

private theorem shear_self (a : Axis d) (t : K) : (Root.long a).sp t z a = z a :=
  Shape.step_driver (.quad a) t z _ (Finset.mem_singleton_self a)

private theorem shear_off (a b : Axis d) (t : K) (h : b.pair ≠ a.pair) :
    (Root.long a).sp t z b = z b := by
  simp [Root.sp_apply, Root.shape, Shape.step, Shape.X, Axis.vec_of_ne h.symm]

@[simp] theorem rotate_q : rotate i u z (.inl i) = ↑u * z (.inr i) := by
  rw [rotate, mul_apply, mul_apply, shear_q, shear_p, shear_self, shear_self,
    mul_sub, Units.mul_inv_cancel_left]
  exact add_sub_cancel ..

@[simp] theorem rotate_p : rotate i u z (.inr i) = -(↑(u⁻¹) * z (.inl i)) := by
  rw [rotate, mul_apply, mul_apply, shear_self, shear_p, shear_self, shear_q,
    mul_add, Units.inv_mul_cancel_left, add_comm _ (z (.inr i)), ← sub_sub, sub_self, zero_sub]

theorem rotate_off (a : Axis d) (h : a.pair ≠ i) : rotate i u z a = z a := by
  rw [rotate, mul_apply, mul_apply, shear_off, shear_off, shear_off] <;> exact h

def turn (i : Fin d) : Sp d K := rotate i 1

@[simp] theorem turn_q : turn i z (.inl i) = z (.inr i) := by simp [turn]

@[simp] theorem turn_p : turn i z (.inr i) = -z (.inl i) := by simp [turn]

theorem turn_off (a : Axis d) (h : a.pair ≠ i) : turn i z a = z a :=
  rotate_off _ _ _ _ h

theorem rotate_eq : rotate i u = squeeze i u * turn i := by
  refine ext fun w => funext fun a => ?_
  rw [mul_apply]
  by_cases h : a.pair = i
  · subst i
    cases a <;> simp
  · rw [rotate_off _ _ _ _ h, squeeze_off _ _ _ _ h, turn_off _ _ _ h]

end Sp

/-!
## Shear algebra

Heisenberg law for lifted translations; interaction with linear maps;
monomial conjugation formulas (long/short root and cubic shear).
Rescaling.
-/

variable [CommRing K]
open Pairs

theorem Pairs.pq_single (a : Axis d) (t : K) (w : Pairs d K) :
    pq (Pi.single a t) w = if a.isRight then t * w a.swap else 0 := by
  cases a <;> simp [pq_apply, Pi.single_apply]

namespace Lift

theorem linear_injective : Function.Injective (linear (d := d) (K := K)) :=
  fun _ _ h => Sp.ext fun z => congrArg (fun A => Lift.f A z) h

@[simp] theorem central_zero : central 0 = (1 : Lift d K) := rfl

theorem central_add (a b : K) :
    central (d := d) (a + b) = central a * central b :=
  ext (fun _ => rfl) (fun _ => add_comm _ _)

theorem central_neg (c : K) :
    central (d := d) (-c) = (central c)⁻¹ := rfl

theorem central_commute (c : K) (A : Lift d K) :
    Commute (central c) A :=
  ext (fun _ => rfl) (fun _ => add_comm _ _)

variable [Algebra ℚ K]

@[simp] theorem translate_zero : translate 0 = (1 : Lift d K) :=
  ext (fun _ => add_zero _) (by simp)

theorem translate_mul (v w : Pairs d K) :
    translate v * translate w =
      central ((1 / 2 : ℚ) • bracket v w) * translate (v + w) := by
  refine ext (fun z => (add_assoc z w v).trans (congrArg _ (add_comm w v))) ?_
  intro z
  simp only [k_mul, k_translate, k_central, f_translate, map_add, LinearMap.add_apply, smul_add]
  rw [← add_assoc, add_comm ((1 / 2 : ℚ) • bracket w z)]

theorem translate_add {v w : Pairs d K} (h : bracket v w = 0) :
    translate (v + w) = translate v * translate w := by
  rw [translate_mul, h, smul_zero, central_zero, one_mul]

theorem translate_neg (v : Pairs d K) :
    translate (-v) = (translate v)⁻¹ :=
  eq_inv_of_mul_eq_one_right (by rw [← translate_add (by simp), add_neg_cancel, translate_zero])

@[simp] theorem cot_one (z : Pairs d K) : (1 : Lift d K).cot z = 0 := by simp [cot]

theorem cot_mul (A B : Lift d K) (z : Pairs d K) :
    (A * B).cot z = B.cot z + A.cot (B.f z) := by
  simp only [cot, k_mul, f_mul, Equiv.Perm.mul_apply, smul_sub]
  abel

theorem cot_inv (A : Lift d K) (z : Pairs d K) :
    (A⁻¹).cot z = -A.cot (A.f⁻¹ z) := by
  apply eq_neg_of_add_eq_zero_left
  rw [← f_inv, ← cot_mul, mul_inv_cancel, cot_one]

omit [CommRing K] in
private theorem double_half {M : Type*} [AddCommGroup M] [Module ℚ M] (x : M) :
    (1 / 2 : ℚ) • x + (1 / 2 : ℚ) • x = x := by
  rw [← add_smul, add_halves, one_smul]

theorem cot_translate (v z : Pairs d K) :
    (translate v).cot z = -pq v z - (1 / 2 : ℚ) • pq v v := by
  simp only [cot, f_translate, k_translate, bracket_apply, map_add, LinearMap.add_apply,
    smul_sub, smul_add]
  conv_rhs => rw [← double_half (pq v z)]
  abel

@[simp] theorem cot_central (c : K) (z : Pairs d K) :
    (central c).cot z = c := by simp [cot]

theorem cot_center (v z : Pairs d K) : (center v).cot z = -pq v z := by
  rw [center, cot_mul, cot_central, cot_translate, sub_add_cancel]

theorem ext_cot {a b : Lift d K} (hf : ∀ z, a.f z = b.f z)
    (hk : ∀ z, a.cot z = b.cot z) : a = b := by
  refine Lift.ext hf fun z => ?_
  specialize hk z
  rw [Lift.cot, Lift.cot, hf] at hk
  exact add_right_cancel hk

theorem center_zero : center 0 = (1 : Lift d K) := by simp [center]

theorem center_mul_center (v w : Pairs d K) :
    center v * center w = center (w + v) * central (-pq v w) := by
  refine ext_cot (fun _ => add_assoc ..) ?_
  intro z
  simp only [cot_mul, cot_center, cot_central, f_center, f_central, Equiv.Perm.one_apply,
    map_add, LinearMap.add_apply]
  abel

theorem linear_translate (A : Sp d K) (v : Pairs d K) :
    linear A * translate v = translate (A v) * linear A :=
  ext (fun _ => map_add A _ _) (by simp)

end Lift

/-! ### Translations and shears -/

namespace Shape

open Lift

variable [Algebra ℚ K]

theorem lift_ct (t : K) : Shape.ct.lift t = (central t : Lift d K) :=
  Lift.ext (by simp [step, X]) (by simp [contact])

theorem lift_lin (a : Axis d) (t : K) :
    (lin a).lift t = translate (t • a.vec) := by
  refine Lift.ext (fun _ => rfl) ?_
  intro z
  rw [k_lift, contact, k_translate, map_smul, LinearMap.smul_apply, bracket_vec_left]
  exact (smul_comm _ t _).symm

theorem lift_lin_swap (a : Axis d) (t : K) :
    (lin a.swap).lift (if a.isRight then -t else t) = Lift.center (Pi.single a t) := by
  have hv : (if a.isRight then -t else t) • Axis.vec a.swap = (Pi.single a t : Pairs d K) := by
    funext b
    simp only [Pi.smul_apply, smul_eq_mul, Axis.vec_apply, Sum.swap_swap, Pi.single_apply]
    cases a <;> simp [Axis.sign, mul_ite]
  rw [lift_lin, hv, Lift.center, pq_single, Pi.single_eq_of_ne a.swap_ne_self]
  simp

omit [Algebra ℚ K] in
theorem bracket_X_zero (s : Shape d) {v : Pairs d K} (h : ∀ a ∈ s.drivers, v a = 0)
    (z : Pairs d K) : bracket (s.X z) v = 0 := by
  cases s with
  | ct => simp [X]
  | lin a | quad a | cubic a =>
      simp [X, h a (Finset.mem_singleton_self a)]
  | mix a b =>
      rw [X]
      split
      · simp
      · rename_i hn
        rw [drivers, ite_eq_right hn] at h
        simp [h a (by simp), h b (by simp)]

theorem lift_commute_translate (s : Shape d) (t : K) {v : Pairs d K}
    (h : ∀ a ∈ s.drivers, v a = 0) :
    Commute (s.lift t) (translate v) := by
  have hz (z : Pairs d K) : ∀ a ∈ s.drivers, (z + v) a = z a := by
    intro a ha
    rw [Pi.add_apply, h a ha, add_zero]
  apply Lift.ext
  · intro z
    change s.step t (z + v) = s.step t z + v
    rw [step, X_congr s (hz z), step]
    exact add_right_comm ..
  · intro z
    simp only [k_mul, k_lift, f_translate, k_translate, f_lift, contact_congr s (hz z)]
    rw [step, map_add, map_smul, ← bracket_swap (s.X z), bracket_X_zero s h,
      neg_zero, smul_zero, add_zero, add_comm]

end Shape

/-! ### Monomial conjugation -/

theorem Sp.inv_vec_of_monomial {A : Sp d K} {x y : Axis d} {a : K}
    (h : ∀ z, A z x = a * z y) : A⁻¹ x.vec = a • y.vec :=
  bracket_ext fun z => by
    rw [← A.bracket_apply (A⁻¹ x.vec), apply_inv_apply, bracket_vec_left,
      h, map_smul, LinearMap.smul_apply, bracket_vec_left, smul_eq_mul]

namespace Root

private theorem conj_aux (A : Sp d K) (r s : Root d) (t u : K)
    (h : ∀ z, A⁻¹ (r.shape.X (A z)) = u • s.shape.X z) :
    A⁻¹ * r.sp t * A = s.sp (t * u) :=
  Sp.ext fun z => by
    rw [Sp.mul_apply, Sp.mul_apply, sp_apply, sp_apply, Shape.step, Shape.step, map_add,
      map_smul, Sp.inv_apply_apply, h, mul_smul]

theorem long_conj {A : Sp d K} {x y : Axis d} {a : K}
    (h : ∀ z, A z x = a * z y) (t : K) :
    A⁻¹ * (long x).sp t * A = (long y).sp (t * a ^ 2) := by
  apply conj_aux
  intro z
  rw [shape, shape, Shape.X, Shape.X, map_smul, h, Sp.inv_vec_of_monomial h,
    smul_smul, smul_smul, mul_right_comm _ _ a, sq]

theorem short_conj {A : Sp d K} {x₁ x₂ y₁ y₂ : Axis d} {a b : K}
    (h : ∀ z, A z x₁ = a * z y₁) (h' : ∀ z, A z x₂ = b * z y₂)
    (hx : x₁.pair ≠ x₂.pair) (hy : y₁.pair ≠ y₂.pair) (t : K) :
    A⁻¹ * (short x₁ x₂).sp t * A = (short y₁ y₂).sp (t * (a * b)) := by
  apply conj_aux
  intro z
  rw [shape, shape, Shape.X, Shape.X, ite_eq_right hx, ite_eq_right hy, map_add, map_smul, map_smul,
    h, h',
    Sp.inv_vec_of_monomial h, Sp.inv_vec_of_monomial h', smul_add]
  simp only [smul_smul]
  rw [mul_right_comm _ _ b, mul_comm _ a, ← mul_assoc a]

theorem long_conj_squeeze_q (i : Fin d) (u : Kˣ) (t : K) :
    (Sp.squeeze i u)⁻¹ * (long (.inl i)).sp t * Sp.squeeze i u =
      (long (.inl i)).sp (t * (u : K) ^ 2) :=
  long_conj (Sp.squeeze_q i u) t

theorem long_conj_squeeze_p (i : Fin d) (u : Kˣ) (t : K) :
    (Sp.squeeze i u)⁻¹ * (long (.inr i)).sp t * Sp.squeeze i u =
      (long (.inr i)).sp (t * ((u⁻¹ : Kˣ) : K) ^ 2) :=
  long_conj (Sp.squeeze_p i u) t

end Root

namespace Shape

variable [Algebra ℚ K]
open Lift

theorem lin_conj {A : Sp d K} {x y : Axis d} {a : K}
    (h : ∀ z, A z x = a * z y) (t : K) :
    (linear A)⁻¹ * (lin x).lift t * linear A = (lin y).lift (t * a) := by
  rw [lift_lin, lift_lin, ← map_inv, linear_translate, map_smul, Sp.inv_vec_of_monomial h,
    smul_smul, map_inv, inv_mul_cancel_right]

theorem quad_conj {A : Sp d K} {x y : Axis d} {a : K}
    (h : ∀ z, A z x = a * z y) (t : K) :
    (linear A)⁻¹ * (quad x).lift t * linear A = (quad y).lift (t * a ^ 2) := by
  have := congrArg linear (Root.long_conj h t)
  rw [map_mul, map_mul, map_inv, Root.linear_sp, Root.linear_sp] at this
  exact this

theorem mix_conj {A : Sp d K} {x₁ x₂ y₁ y₂ : Axis d} {a b : K}
    (h : ∀ z, A z x₁ = a * z y₁) (h' : ∀ z, A z x₂ = b * z y₂)
    (hx : x₁.pair ≠ x₂.pair) (hy : y₁.pair ≠ y₂.pair) (t : K) :
    (linear A)⁻¹ * (mix x₁ x₂).lift t * linear A = (mix y₁ y₂).lift (t * (a * b)) := by
  have := congrArg linear (Root.short_conj h h' hx hy t)
  rw [map_mul, map_mul, map_inv, Root.linear_sp, Root.linear_sp] at this
  exact this

theorem cubic_conj {A : Sp d K} {x y : Axis d} {a : K}
    (h : ∀ z, A z x = a * z y) (t : K) :
    (linear A)⁻¹ * (cubic x).lift t * linear A = (cubic y).lift (t * a ^ 3) := by
  rw [← map_inv]
  apply Lift.ext
  · intro z
    change A⁻¹ ((cubic x).step t (A z)) = (cubic y).step _ z
    rw [step, step, X, X, map_add, map_smul, map_smul, Sp.inv_apply_apply, h,
      Sp.inv_vec_of_monomial h, mul_pow, smul_smul (_ * _) a, mul_right_comm _ _ a,
      ← pow_succ]
    simp only [smul_smul, mul_assoc]
  · intro z
    simp only [k_mul, k_linear, k_lift, f_linear, contact, h, mul_pow, add_zero, zero_add]
    simp only [mul_assoc, mul_smul_comm]

theorem lift_mix_zero {x y : Axis d} (h : x.pair = y.pair) (t : K) :
    (mix x y).lift t = 1 :=
  Lift.ext (by simp [step, X, h]) (by simp [contact])

/-- Pull back a shear if the drivers are scaled by a common factor `a`. -/
theorem lift_conj (s : Shape d) {A : Sp d K} {a : K}
    (h : ∀ x ∈ s.drivers, ∀ z, A z x = a * z x) (t : K) :
    (linear A)⁻¹ * s.lift t * linear A = s.lift (t * a ^ s.degree) := by
  cases s with
  | ct =>
    rw [degree, pow_zero, mul_one, lift_ct, mul_assoc, (central_commute ..).eq, inv_mul_cancel_left]
  | lin x =>
    rw [degree, pow_one]
    exact lin_conj (h x (Finset.mem_singleton_self x)) t
  | quad x => exact quad_conj (h x (Finset.mem_singleton_self x)) t
  | cubic x => exact cubic_conj (h x (Finset.mem_singleton_self x)) t
  | mix x y =>
    by_cases e : x.pair = y.pair
    · rw [lift_mix_zero e, lift_mix_zero e, mul_one, inv_mul_cancel]
    · rw [degree, sq]
      rw [drivers, ite_eq_right e] at h
      exact mix_conj (h x (by simp)) (h y (by simp)) e e t

end Shape

/-! ### Rescaling -/

namespace Lift

variable (u v : Kˣ) (A B : Lift d K) (z : Pairs d K)

@[simp] theorem rescale_one : rescale u (1 : Lift d K) = 1 :=
  ext (fun x => smul_inv_smul u x) (by simp)

theorem rescale_mul : rescale u (A * B) = rescale u A * rescale u B :=
  ext (by simp) (by simp [mul_add])

theorem rescale_inv : rescale u A⁻¹ = (rescale u A)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← rescale_mul, inv_mul_cancel, rescale_one])

@[simp] theorem one_rescale : rescale 1 A = A :=
  ext (by simp) (by simp)

theorem mul_rescale : rescale (u * v) A = rescale u (rescale v A) :=
  ext (by simp [mul_inv_rev, mul_smul]) (by simp [mul_inv_rev, mul_smul, mul_pow, mul_assoc])

theorem rescale_central (t : K) :
    rescale u (central (d := d) t) = central ((u : K) ^ 2 * t) :=
  ext (fun x => smul_inv_smul u x) (fun _ => rfl)

theorem rescale_linear (F : Sp d K) :
    rescale u (linear F) = linear F := by
  refine ext ?_ (fun _ => mul_zero _)
  intro z
  change u • F (u⁻¹ • z) = _
  rw [Units.smul_def _ z, map_smul, ← Units.smul_def, smul_inv_smul, f_linear]

theorem f_rescale_smul : (rescale u A).f (u • z) = u • A.f z := by
  rw [f_rescale, inv_smul_smul]

theorem k_rescale_smul : (rescale u A).k (u • z) = (u : K) ^ 2 * A.k z := by
  rw [k_rescale, inv_smul_smul]

variable [Algebra ℚ K]

theorem rescale_translate :
    rescale u (translate z) = translate (u • z) := by
  refine ext (by simp) ?_
  intro x
  rw [k_rescale, k_translate, k_translate, Units.smul_def, Units.smul_def, map_smul,
    map_smul, LinearMap.smul_apply, mul_smul_comm, smul_eq_mul, smul_eq_mul, sq, mul_assoc,
    Units.mul_inv_cancel_left]

omit [Algebra ℚ K] in
private theorem pq_self (u : Kˣ) (z : Pairs d K) :
    pq (u • z) (u • z) = (u : K) ^ 2 * pq z z := by
  rw [Units.smul_def, map_smul, map_smul, LinearMap.smul_apply, smul_smul, smul_eq_mul, sq]

theorem rescale_center :
    rescale u (center z) = center (u • z) := by
  rw [center, center, rescale_mul, rescale_central, rescale_translate, pq_self, mul_smul_comm]

theorem cot_rescale_smul : (rescale u A).cot (u • z) = (u : K) ^ 2 * A.cot z := by
  rw [cot, cot, k_rescale_smul, f_rescale_smul, pq_self, pq_self, mul_add, mul_smul_comm, mul_sub]

end Lift

namespace Shape

/-- Weight under change of units. -/
def weight (s : Shape d) (u : Kˣ) : K :=
  (u : K) ^ 2 * ((u⁻¹ : Kˣ) : K) ^ s.degree

theorem smul_X_smul (s : Shape d) (a : K) (z : Pairs d K) :
    a • s.X (a • z) = a ^ s.degree • s.X z := by
  cases s with
  | ct => simp [X]
  | lin => rw [X, X, degree, pow_one]
  | quad =>
    rw [X, X, Pi.smul_apply, smul_eq_mul, degree, smul_smul, smul_smul, ← mul_assoc, sq]
  | cubic =>
    rw [X, X, Pi.smul_apply, smul_eq_mul, degree, smul_smul, smul_smul, mul_pow, ← mul_assoc]
    rw [← pow_succ']
  | mix =>
    rw [X, X]
    split
    · simp
    · simp only [smul_add, smul_smul, Pi.smul_apply, smul_eq_mul, degree, ← mul_assoc, sq]

variable [Algebra ℚ K]

theorem H_smul (s : Shape d) (a : K) (z : Pairs d K) :
    s.H (a • z) = a ^ s.degree * s.H z := by
  cases s with
  | mix x y =>
    rw [H, H]
    split
    · exact (mul_zero _).symm
    · simp only [Pi.smul_apply, smul_eq_mul, degree, sq]
      rw [mul_mul_mul_comm]
  | _ => simp only [H, Pi.smul_apply, smul_eq_mul, mul_pow, degree, pow_zero, one_mul,
      pow_one, mul_smul_comm]

theorem contact_smul (s : Shape d) (a : K) (z : Pairs d K) :
    s.contact (a • z) = a ^ s.degree * s.contact z := by
  cases s <;> simp only [contact, Pi.smul_apply, smul_eq_mul, mul_pow, degree, pow_zero, one_mul,
    pow_one, mul_smul_comm, mul_zero]

theorem rescale_lift (s : Shape d) (u : Kˣ) (t : K) :
    Lift.rescale u (s.lift t) = s.lift (s.weight u * t) := by
  apply Lift.ext
  · intro z
    rw [Lift.f_rescale, f_lift, f_lift, step, step, smul_add, smul_inv_smul, weight,
      mul_right_comm, mul_smul, ← smul_X_smul, smul_smul (_ * t), mul_right_comm _ t, sq,
      mul_assoc (u : K) _ (↑(u⁻¹)), Units.mul_inv, mul_one, mul_smul]
    rfl
  · intro z
    rw [Lift.k_rescale, k_lift, k_lift, Units.smul_def, contact_smul, weight,
      mul_right_comm _ _ t, mul_assoc, mul_assoc]

end Shape

end OAI.MathematicalPhysics.NewtonianGravity.Three
