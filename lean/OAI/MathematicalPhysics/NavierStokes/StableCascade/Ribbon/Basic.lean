module

public import OAI.Analysis.VectorCalculus.DifferentialForms
public import OAI.Analysis.Calculus.RightDerivative.Definition
public import OAI.Analysis.Calculus.JetBounds.Basic
import OAI.Analysis.VectorCalculus.Adjugate

/-!
# Affine charts and charging a step

For Paper IV, physically receiving velocity measurements. We consider a step
in a slot with sources of reported vorticity computed in various coordinates.
Charge the Euler defect of each source separately.

Coordinates:
* x raw slot space, t **nominal** slot time.
* y in an affine chart `Seat` with position `place y` in x coords.
* α rate: α·u is a drift in x-space and t-time if u uses effective elapsed
  time. Some fields in the slot can include further boosts and poses
  before being expressed in the (t,x) chart; these enter only via comparing
  to the full drift α·u.
* `plan αu` velocity expressed in (t,y) coordinates.

We use `lieTwo` for transport. For a solenoidal density agrees with
minus curl-cross, as in the chambers. `diffuse` is pulled Laplacian.
Push a two-form g to raw x coords by `push`, with also allowance for
**constant multiplier**.

Right derivatives throughout; `HasDtR` on **closed** time slice,
estimates on right derivatives on half-open.

See `Energy`: `Test.charge` and `Piece.Good.flicker`.
-/

open OAI.Analysis.Calculus.JetBounds OAI.Analysis.Calculus.RightDerivative
open OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace StableCascade.Ribbon

open scoped FastVector
open Set

abbrev Wind := R3 → R3

@[ext] structure Seat where
  A : R3 ≃L[ℝ] R3
  c : R3

namespace Seat

variable (p : Seat)

def refl : Seat := ⟨.refl ℝ _, 0⟩

instance : Inhabited Seat := ⟨refl⟩

def lin : Mat 3 3 := p.A
def inv : Mat 3 3 := p.A.symm
def det : ℝ := p.lin.det

def place (y : R3) : R3 := p.lin y + p.c
def home (x : R3) : R3 := p.inv (x - p.c)

def trans (q : Seat) : Seat := ⟨p.A.trans q.A, q.place p.c⟩
def symm : Seat := ⟨p.A.symm, p.home 0⟩

/-- Vorticity coefficient from y to x. -/
def coeff : Mat 3 3 := p.det⁻¹ • p.lin

def push (g : Wind) : Wind := fun x => p.coeff (g (p.home x))
def pull (q : Wind) : Wind := fun y => (p.det • p.inv) (q (p.place y))

def diffuse (g : Wind) (y : R3) : R3 :=
  ∑ i : Fin 3, fderiv ℝ (fderiv ℝ g) y (p.inv (unitVec i)) (p.inv (unitVec i))

def rate (μ : ℝ) (v g : Wind) : Wind :=
  fun y => μ • p.diffuse g y - lieTwo v g y

/-- Velocity from x to y without subtracting a boost. -/
def turn (u : Wind) : Wind := fun y => p.inv (u (p.place y))

structure Bounds (P : ℝ) : Prop where
  lin : ‖p.lin‖ ≤ P
  inv : ‖p.inv‖ ≤ P
  c : ‖p.c‖ ≤ P

end Seat

/-- With instantaneous velocities. -/
structure Ride extends Seat where
  A' : Mat 3 3
  c' : R3

namespace Ride

def still (p : Seat) : Ride := ⟨p, 0, 0⟩

def refl : Ride := still .refl

instance : Inhabited Ride := ⟨refl⟩

structure Moves (p : ℝ → Ride) (I : Set ℝ) : Prop where
  lin : HasDerivR (fun t => (p t).lin) (fun t => (p t).A') I
  c : HasDerivR (fun t => (p t).c) (fun t => (p t).c') I

variable (p : Ride)

def boost (y : R3) : R3 := p.A' y + p.c'

def plan (u : Wind) : Wind := fun y => p.inv (u (p.place y) - p.boost y)

def trans (q : Ride) : Ride :=
  ⟨p.toSeat.trans q.toSeat, q.A' * p.lin + q.lin * p.A', q.boost p.c + q.lin p.c'⟩

def spin := fun x => p.boost (p.home x)

/-- Nominal time derivative of a push: derivative seen in the moving chart,
minus transport by the motion. See `Moves.push` in Energy. -/
def pushRate (g g' : Wind) : Wind := p.push g' - lieTwo p.spin (p.push g)

end Ride

/-! ## One component over one slice -/

structure Piece where
  pose : ℝ → Ride
  L : ℝ
  g : ℝ → Wind
  g' : ℝ → Wind

namespace Piece

variable (p : Piece)

def q (t : ℝ) : Wind := p.L • (p.pose t).push (p.g t)
def q' (t : ℝ) : Wind := p.L • (p.pose t).pushRate (p.g t) (p.g' t)

instance : Inhabited Piece := ⟨⟨default, 0, 0, 0⟩⟩

/-- Estimates on a feasible piece. -/
structure Good (a b P : ℝ) : Prop where
  moves : Ride.Moves p.pose (Icc a b)
  pose : ∀ t ∈ Icc a b, (p.pose t).Bounds P
  vel : ∀ t ∈ Ico a b, ‖(p.pose t).A'‖ ≤ P ∧ ‖(p.pose t).c'‖ ≤ P
  scale : ‖p.L‖ ≤ P
  evolves : HasDtR p.g p.g' (Icc a b)
  jet : ∀ t ∈ Icc a b, JetBoundOn 4 1 1 (p.g t) univ P
  dot : ∀ t ∈ Ico a b, ∀ y, ‖p.g' t y‖ ≤ P

/-- Source is near-vacuum here. -/
def Tail (ε t : ℝ) (y : R3) : Prop :=
  JetBoundAt 2 1 1 (p.g t) y ε ∧ ‖p.g' t y‖ ≤ ε

/-- Exact local equation. -/
def Law (μ t : ℝ) (y : R3) (v : Wind) : Prop :=
  p.g' t y = (p.pose t).rate μ v (p.g t) y

/-- Local test to charge at raw x. Through laws use α(t) synchronized,
global velocity u. If fitting is only needed in a region the second option
can be restricted to that region. -/
def Fits (ε ν α t : ℝ) (u : Wind) (x : R3) (need : Prop := True) : Prop :=
  let y := (p.pose t).home x
  p.Tail ε t y ∨ (need ∧ ∃ v, p.Law (α * ν) t y v ∧
    JetBoundAt 1 1 1 (v - (p.pose t).plan (α • u)) y ε)

end Piece

/-! ## Composition, inversion, jets -/

namespace Seat

variable (p q s : Seat) (x y : R3)

@[simp] theorem refl_lin : refl.lin = 1 := rfl
@[simp] theorem refl_inv : refl.inv = 1 := rfl
@[simp] theorem refl_c : refl.c = 0 := rfl
@[simp] theorem refl_det : refl.det = 1 := mat_det_one
@[simp] theorem refl_coeff : refl.coeff = 1 := by simp [coeff]
@[simp] theorem refl_place : refl.place y = y := by rw [place, refl_lin, refl_c, add_zero]; rfl
@[simp] theorem refl_home : refl.home x = x := by rw [home, refl_inv, refl_c, sub_zero]; rfl

@[simp] theorem lin_inv : p.lin (p.inv x) = x := p.A.apply_symm_apply x
@[simp] theorem inv_lin : p.inv (p.lin y) = y := p.A.symm_apply_apply y
@[simp] theorem lin_mul_inv : p.lin * p.inv = 1 := ContinuousLinearMap.ext p.lin_inv
@[simp] theorem inv_mul_lin : p.inv * p.lin = 1 := ContinuousLinearMap.ext p.inv_lin

theorem det_mul_inv : p.det * p.inv.det = 1 := by
  rw [det, ← mat_det_mul, lin_mul_inv, mat_det_one]

theorem det_ne : p.det ≠ 0 := left_ne_zero_of_mul (p.det_mul_inv.symm ▸ one_ne_zero)

theorem inv_eq : p.inv = p.lin.inverse :=
  left_inv_eq_right_inv p.inv_mul_lin (mat_mul_inverse p.det_ne)

@[simp] theorem home_place : p.home (p.place y) = y := by
  rw [home, place, add_sub_cancel_right, inv_lin]

@[simp] theorem place_home : p.place (p.home x) = x := by
  rw [place, home, lin_inv, sub_add_cancel]

@[simp] theorem place_zero : p.place 0 = p.c := by rw [place, map_zero, zero_add]

theorem home_affine : p.home = fun x => -p.inv p.c + p.inv x := by
  funext; rw [home, map_sub, add_comm, ← sub_eq_add_neg]

theorem ext' (h : p.lin = q.lin) (hc : p.c = q.c) : p = q := by
  apply Seat.ext _ hc
  exact ContinuousLinearEquiv.ext <| funext fun _ => congr($h _)

@[simp] theorem symm_lin : p.symm.lin = p.inv := rfl
@[simp] theorem symm_inv : p.symm.inv = p.lin := rfl
@[simp] theorem symm_c : p.symm.c = p.home 0 := rfl
@[simp] theorem symm_det : p.symm.det = p.det⁻¹ := eq_inv_of_mul_eq_one_right p.det_mul_inv
@[simp] theorem symm_coeff : p.symm.coeff = p.det • p.inv := by simp [coeff]

@[simp] theorem symm_place : p.symm.place x = p.home x := by
  simp only [place, symm_lin, symm_c, home_affine, map_zero, add_zero]
  exact add_comm ..

theorem place_surjective : Function.Surjective p.place := fun x => ⟨_, p.place_home x⟩

@[simp] theorem symm_home : p.symm.home y = p.place y := by
  rw [← p.symm.home_place (p.place y), symm_place, home_place]

@[simp] theorem symm_symm : p.symm.symm = p := p.symm.symm.ext' p rfl (by simp)

@[simp] theorem trans_lin : (p.trans q).lin = q.lin * p.lin := rfl
@[simp] theorem trans_inv : (p.trans q).inv = p.inv * q.inv := rfl
@[simp] theorem trans_c : (p.trans q).c = q.place p.c := rfl
@[simp] theorem trans_det : (p.trans q).det = q.det * p.det := mat_det_mul q.lin p.lin

theorem trans_coeff : (p.trans q).coeff = q.coeff * p.coeff := by
  rw [coeff, coeff, coeff, trans_lin, trans_det, mul_inv, smul_mul_smul_comm]

@[simp] theorem trans_place : (p.trans q).place y = q.place (p.place y) := by
  rw [place, trans_lin, trans_c]
  unfold place
  rw [map_add, add_assoc]; rfl

@[simp] theorem trans_home : (p.trans q).home x = p.home (q.home x) := by
  obtain ⟨x, rfl⟩ := (p.trans q).place_surjective x
  rw [home_place, trans_place, home_place, home_place]

@[simp] theorem refl_trans : refl.trans p = p := by apply ext' <;> simp
@[simp] theorem trans_refl : p.trans refl = p := by apply ext' <;> simp
@[simp] theorem trans_symm : p.trans p.symm = refl := by
  apply ext'
  · simp
  · simpa only [trans_c, symm_place, place_zero, refl_c] using p.home_place 0

@[simp] theorem symm_trans : p.symm.trans p =
    refl := by simpa only [symm_symm] using p.symm.trans_symm

theorem trans_assoc : (p.trans q).trans s = p.trans (q.trans s) := by
  apply ext' <;> simp [mul_assoc]

theorem symm_trans_eq : (p.trans q).symm = q.symm.trans p.symm := by
  apply ext' <;> simp

/-! ## Field action -/

variable (g h : Wind) (a : ℝ)

@[simp] theorem push_place : p.push g (p.place y) = p.coeff (g y) := by rw [push, home_place]

@[simp] theorem refl_push : refl.push g = g := by funext; simp [push]

@[simp] theorem trans_push : (p.trans q).push g = q.push (p.push g) := by
  funext; rw [push, trans_coeff, trans_home]; rfl

@[simp] theorem symm_push : p.symm.push g = p.pull g := by
  funext; rw [push, pull, symm_coeff, symm_home]

@[simp] theorem symm_pull : p.symm.pull g = p.push g := by rw [← symm_push, symm_symm]

@[simp] theorem push_pull : p.push (p.pull g) = g := by
  rw [← symm_push, ← trans_push, symm_trans, refl_push]

@[simp] theorem pull_push : p.pull (p.push g) = g := by
  rw [← symm_push, ← trans_push, trans_symm, refl_push]

@[simp] theorem trans_pull : (p.trans q).pull g = p.pull (q.pull g) := by
  rw [← symm_push, symm_trans_eq, trans_push, symm_push, symm_push]

@[simp] theorem refl_turn : refl.turn g = g := by funext; simp [turn]
@[simp] theorem trans_turn : (p.trans q).turn g = p.turn (q.turn g) := by
  funext; rw [turn, trans_inv, trans_place]; rfl

@[simp] theorem push_zero : p.push 0 = 0 := funext fun _ => map_zero _
@[simp] theorem push_add : p.push (g + h) = p.push g + p.push h := funext fun _ => map_add ..
@[simp] theorem push_sub : p.push (g - h) = p.push g - p.push h := funext fun _ => map_sub ..
@[simp] theorem push_smul : p.push (a • g) = a • p.push g := funext fun _ => map_smul p.coeff a _

@[simp] theorem pull_zero : p.pull 0 = 0 := funext fun _ => map_zero _
@[simp] theorem pull_add : p.pull (g + h) = p.pull g + p.pull h := funext fun _ => map_add ..
@[simp] theorem pull_sub : p.pull (g - h) = p.pull g - p.pull h := funext fun _ => map_sub ..
@[simp] theorem pull_smul : p.pull (a • g) = a • p.pull g :=
    funext fun _ => map_smul (p.det • p.inv) a _

@[simp] theorem turn_zero : p.turn 0 = 0 := funext fun _ => map_zero _
@[simp] theorem turn_add : p.turn (g + h) = p.turn g + p.turn h := funext fun _ => map_add ..
@[simp] theorem turn_sub : p.turn (g - h) = p.turn g - p.turn h := funext fun _ => map_sub ..
@[simp] theorem turn_smul : p.turn (a • g) = a • p.turn g := funext fun _ => map_smul p.inv a _

/-! ## Spatial regularity -/

open scoped ContDiff

variable {k : ℕ∞ω} {y : R3} {g : Wind}

@[fun_prop] theorem place_smooth : ContDiff ℝ k p.place := p.lin.contDiff.add contDiff_const

@[fun_prop] theorem home_smooth : ContDiff ℝ k p.home :=
  p.inv.contDiff.comp (contDiff_id.sub contDiff_const)

theorem push_smooth (h : ContDiff ℝ k g) : ContDiff ℝ k (p.push g) :=
  p.coeff.contDiff.comp (h.comp p.home_smooth)

theorem pull_smooth (h : ContDiff ℝ k g) : ContDiff ℝ k (p.pull g) :=
  p.symm_push g ▸ p.symm.push_smooth h

theorem det_le_norm : ‖p.det‖ ≤ ‖p.lin‖ ^ 3 := mat_det_le p.lin

namespace Bounds

variable {P Q : ℝ} {p : Seat}

theorem nonneg (h : p.Bounds P) : 0 ≤ P := (norm_nonneg _).trans h.lin

theorem one_le (h : p.Bounds P) : 1 ≤ P := by
  have : 1 ≤ P * P := by
    simpa only [lin_mul_inv, norm_one] using (norm_mul_le p.lin p.inv).trans
      (mul_le_mul h.lin h.inv (norm_nonneg _) h.nonneg)
  by_contra! hlt
  exact not_lt_of_ge this ((mul_le_of_le_one_right h.nonneg hlt.le).trans_lt hlt)

theorem mono (h : p.Bounds P) (le : P ≤ Q) : p.Bounds Q :=
  ⟨h.lin.trans le, h.inv.trans le, h.c.trans le⟩

theorem refl : Seat.refl.Bounds 1 := by constructor <;> simp

theorem place (h : p.Bounds P) (y : R3) : ‖p.place y‖ ≤ P * ‖y‖ + P :=
  (norm_add_le ..).trans (add_le_add ((p.lin.le_opNorm _).trans
    (mul_le_mul_of_nonneg_right h.lin (norm_nonneg _))) h.c)

theorem home (h : p.Bounds P) (x : R3) : ‖p.home x‖ ≤ P * (‖x‖ + P) :=
  (p.inv.le_opNorm _).trans (mul_le_mul h.inv
    ((norm_sub_le ..).trans (add_le_add le_rfl h.c)) (norm_nonneg _) h.nonneg)

theorem symm (h : p.Bounds P) : p.symm.Bounds (P ^ 2) := by
  have hp : P ≤ P ^ 2 := by rw [sq]; exact le_mul_of_one_le_right h.nonneg h.one_le
  refine ⟨h.inv.trans hp, h.lin.trans hp, ?_⟩
  simpa [sq] using h.home 0

private theorem coeffAux (f : ‖p.lin‖ ≤ P) (i : ‖p.inv‖ ≤ P) : ‖p.coeff‖ ≤ P ^ 4 := by
  rw [Seat.coeff, norm_smul, pow_succ, ← symm_det]
  have d := p.symm.det_le_norm.trans (pow_le_pow_left₀ (norm_nonneg _) i _)
  exact mul_le_mul d f (norm_nonneg _) (pow_nonneg ((norm_nonneg _).trans f) _)

theorem coeff (h : p.Bounds P) : ‖p.coeff‖ ≤ P ^ 4 := coeffAux h.lin h.inv

theorem coeff' (h : p.Bounds P) : ‖p.det • p.inv‖ ≤ P ^ 4 :=
  p.symm_coeff ▸ coeffAux (p := p.symm) h.inv h.lin

variable {m : ℕ} {σ r B : ℝ} {x : R3}

private theorem placeJet {n : ℕ} {M : Mat 3 3} (hP : 1 ≤ P) (hf : ‖p.lin‖ ≤ P) (hr : 0 ≤ r)
    (hg : JetBoundAt m σ r g (p.place y) B) (hM : ‖M‖ ≤ P ^ n) :
    JetBoundAt m σ r (fun y => M (g (p.place y))) y (P ^ (n + m) * B) := by
  rw [show p.place = fun y => p.c + p.lin y by funext; exact add_comm ..] at hg ⊢
  have j := (hg.scale hP).pull p.lin (mul_le_mul_of_nonneg_right hf hr)
  rw [pow_add, mul_assoc]
  exact (j.map M).weaken (mul_le_mul_of_nonneg_right hM j.nonneg)

theorem push_jet (h : p.Bounds P) (hr : 0 ≤ r)
    (hg : JetBoundAt m σ r g (p.home x) B) :
    JetBoundAt m σ r (p.push g) x (P ^ (4 + m) * B) := by
  unfold Seat.push
  rw [← show p.symm.place = p.home from funext p.symm_place] at hg ⊢
  exact placeJet h.one_le h.inv hr hg h.coeff

theorem turn_jet (h : p.Bounds P) (hr : 0 ≤ r)
    (hg : JetBoundAt m σ r g (p.place y) B) :
    JetBoundAt m σ r (p.turn g) y (P ^ (m + 1) * B) := by
  rw [add_comm m]
  exact placeJet h.one_le h.lin hr hg (by simpa only [pow_one] using h.inv)

theorem pull_jet (h : p.Bounds P) (hr : 0 ≤ r)
    (hg : JetBoundAt m σ r g (p.place y) B) :
    JetBoundAt m σ r (p.pull g) y (P ^ (4 + m) * B) :=
  placeJet h.one_le h.lin hr hg h.coeff'

end Bounds
end Seat

namespace Ride

variable (p q : Ride) (u v : Wind) (y : R3)

theorem plan_sub : p.plan u - p.plan v = p.turn (u - v) := by
  funext y
  rw [Pi.sub_apply, plan, plan, Seat.turn, ← map_sub, sub_sub_sub_cancel_right, Pi.sub_apply]

theorem plan_add : p.plan (u + v) = p.plan u + p.turn v := by
  rw [add_comm (p.plan u), ← sub_eq_iff_eq_add, plan_sub, add_sub_cancel_left]

theorem plan_congr {u v : Wind} {y : R3} (h : u (p.place y) = v (p.place y)) :
    p.plan u y = p.plan v y := by rw [plan, plan, h]

theorem boost_trans : (p.trans q).boost y = q.boost (p.place y) + q.lin (p.boost y) := by
  dsimp [boost, trans, Seat.place]
  simp only [add_apply, mul_apply_eq_comp, map_add]
  abel

@[simp] theorem plan_trans : (p.trans q).plan u = p.plan (q.plan u) := by
  funext y
  rw [plan, plan, plan, boost_trans]
  change p.inv (q.inv (u ((p.toSeat.trans q.toSeat).place y) - _)) = _
  rw [Seat.trans_place, ← sub_sub, map_sub _ (_ - _), q.inv_lin]

@[simp] theorem plan_still (p : Seat) : (still p).plan u = p.turn u := by
  funext y; simp [plan, boost, still, Seat.turn]

@[simp] theorem plan_refl : refl.plan u = u := by simp [refl]

end Ride

namespace Piece

variable {p : Piece} {ε δ ν α t : ℝ} {u v : Wind} {x y : R3} {need also : Prop}

theorem Tail.mono (h : p.Tail ε t y) (hle : ε ≤ δ) : p.Tail δ t y :=
  ⟨h.1.weaken hle, h.2.trans hle⟩

theorem Fits.mono (h : p.Fits ε ν α t u x need) (hle : ε ≤ δ) (hi : need → also) :
    p.Fits δ ν α t u x also := by
  rcases h with h | ⟨n, w, hw, hj⟩
  · exact Or.inl (h.mono hle)
  · exact Or.inr ⟨hi n, w, hw, hj.weaken hle⟩

theorem Fits.shift {P} (h : p.Fits ε ν α t u x need)
    (hp : (p.pose t).Bounds P) (hδ : 0 ≤ δ)
    (hd : need → JetBoundAt 1 1 1 (u - v) x δ) :
    p.Fits (ε + P ^ 2 * (|α| * δ)) ν α t v x need := by
  rcases h with h | ⟨n, w, hw, hj⟩
  · exact Or.inl (h.mono (le_add_of_nonneg_right (by positivity)))
  · refine Or.inr ⟨n, w, hw, ?_⟩
    rw [← sub_add_sub_cancel w ((p.pose t).plan (α • u)), Ride.plan_sub, ← smul_sub]
    apply hj.add
    refine hp.turn_jet zero_le_one ?_
    rw [Seat.place_home]
    exact (hd n).const_smul α

end Piece

end StableCascade.Ribbon

end

end OAI.MathematicalPhysics.NavierStokes
