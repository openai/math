module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic.CreatorFixed
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic.GroupBasic
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic.DetResult

/-!
# High-leg full turns on tensors

Actions in the initial word, over an arbitrary ring with coset point.
Also calculations at a diagonal point.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic

open LatticeModifications Step Equiv
open scoped Matrix

variable {n : ℕ} {E R S : Type} [CommRing R] [CommRing S]

section Lap

variable (θ : Perm E) (x : D n E R)

/-- Full turns at a single leg. -/
def lap (a : Letter E) (k : ℤ) : Sq n R :=
  leg a.down (around θ x a.factor ^ k)

lemma lap_zero (a) : lap θ x a 0 = 1 := by rw [lap, zpow_zero, leg_one]

lemma lap_add (a k l) : lap θ x a (k + l) = lap θ x a k * lap θ x a l := by
  rw [lap, zpow_add, leg_mul]
  rfl

lemma lap_twist (a k) (g : D n E R) :
    lap θ (twist θ g x) a k * leg a.down (g a.factor) =
      leg a.down (g a.factor) * lap θ x a k := by
  rw [lap, lap, ← leg_mul, ← leg_mul, around_twist, conj_zpow, inv_mul_cancel_right]

lemma map_lap (f : R →+* S) (a k) :
    (lap θ x a k).map f = lap θ (mapD f x) a k := by
  rw [lap, map_leg, lap, around_mapD]
  exact congrArg (leg a.down) (map_zpow (mapInvMat f) _ _)

end Lap

section Motion

variable (d : Lists n E) (θ : Perm E) (x : D n E R)

/-- Full-turn matrices slot by slot (low legs act trivially). -/
def wheel (k : d.High → ℤ) : d.Leg → Sq n R :=
  Sum.elim (fun _ => 1) (fun i => lap θ x (d.highLetter i) (k i))

variable [NeZero n]

/-- Action on the initial word. -/
def motion (k : d.High → ℤ) : Mat (initialWord d) (initialWord d) R :=
  slots[d] (wheel d θ x k)

lemma motion_zero : motion d θ x 0 = 1 := by
  have h : wheel d θ x 0 = 1 := funext (by rintro (_|_); exact rfl; exact lap_zero ..)
  rw [motion, h, slots_one]

lemma motion_add (k l) :
    motion d θ x (k + l) = motion d θ x k * motion d θ x l := by
  have h : wheel d θ x (k + l) = wheel d θ x k * wheel d θ x l := by
    funext i; cases i <;> simp [wheel, lap_add]
  rw [motion, motion, motion, slots_mul, h]

lemma map_motion (f : R →+* S) (k) :
    (motion d θ x k).map f = motion d θ (mapD f x) k := by
  rw [motion, motion, map_slots]
  refine congrArg slots[d] (funext fun i => ?_)
  cases i
  · exact Matrix.map_one _ (map_zero _) (map_one _)
  · exact map_lap ..

lemma motion_twist (g : D n E R) (k) :
    motion d θ (twist θ g x) k * rho (initialWord d) g =
      rho (initialWord d) g * motion d θ x k := by
  rw [motion, motion, rho_slots, slots_mul, slots_mul]
  refine congrArg slots[d] (funext fun i => ?_)
  cases i <;> simp [wheel, lap_twist]

lemma motion_whole (k : E → ℤ) :
    motion d θ x (fun i => k (d.highLetter i).factor) * creator d R = creator d R := by
  refine creator_fixed d (fun σ => around θ x σ ^ k σ) _ (fun _ => ?_) (fun _ => rfl)
  simp [out, back, wheel]

lemma motion_trace (b : d.Block) (k : ℤ) :
    (∑ j, motion d θ x (Pi.single (d.pos (b, j)) k)) * creator d R =
      (lap θ x (d.blocks.get b) k).trace • creator d R := by
  have e (j) : wheel d θ x (Pi.single (d.pos (b, j)) k) =
      fun l => if l = high d b j then lap θ x (d.blocks.get b) k else 1 := by
    funext l
    cases l with
    | inl => simp [wheel, high]
    | inr i =>
      by_cases h : i = d.pos (b, j) <;> simp [wheel, high, h, lap_zero]
  simp only [motion, e]
  exact creator_trace d b _

end Motion

/-! ### Diagonal points -/

/-- Diagonal torus. -/
def diagUnit : (Fin n → Rˣ) →* InvMat n R where
  toFun u := {
    val := Matrix.diagonal (fun i => (u i).val)
    inv := Matrix.diagonal (fun i => ((u i)⁻¹).val)
    val_inv := by simp
    inv_val := by simp
  }
  map_one' := Units.ext (by simp)
  map_mul' _ _ := Units.ext (by simp)

variable {θ : Perm E} {s : D n E ℂ} {roots : E → Fin n → ℂˣ}

private lemma leg_diag (a : Letter E) (k : ℤ) (roots : E → Fin n → ℂˣ) :
    leg a.down (diagUnit (roots a.factor ^ k)) =
      Matrix.diagonal (fun j => (Letter.root roots a j : ℂ) ^ k) := by
  cases h : a.down
  · change Matrix.transpose (Matrix.diagonal _) = _
    rw [Matrix.diagonal_transpose]
    congr 1
    funext j
    simp [Letter.root, h]
  · change Matrix.diagonal _ = _
    congr 1
    funext j
    simp [Letter.root, h]

lemma Diagonal.lap (hs : Diagonal θ s roots) (a : Letter E) (k : ℤ) :
    lap θ s a k = Matrix.diagonal (fun j => (Letter.root roots a j : ℂ) ^ k) := by
  have e : around θ s a.factor = diagUnit (roots a.factor) := Units.ext (hs _)
  rw [Cyclic.lap, e, ← map_zpow, leg_diag]

variable [NeZero n] (d : Lists n E)

private def diagEntry (roots : E → Fin n → ℂˣ) (k : d.High → ℤ) (z : Colors d) : ℂ :=
  ∏ i, (Letter.root roots (d.highLetter i) (z (.inr i)) : ℂ) ^ k i

private lemma motion_diag (hs : Diagonal θ s roots) (k) (w z : Colors d) :
    motion d θ s k (home d w) (home d z) = if w = z then diagEntry d roots k z else 0 := by
  rw [motion, slots_apply]
  split
  · subst w
    rw [Fintype.prod_sum_type]
    simp [wheel, hs.lap, diagEntry]
  · rename_i h
    obtain ⟨l, hl⟩ := Function.ne_iff.mp h
    refine Finset.prod_eq_zero (Finset.mem_univ l) ?_
    cases l <;> simp [wheel, hs.lap, hl]

private lemma contract_diag (hs : Diagonal θ s roots) (k) (i j) :
    ((creator d ℂ)ᵀ * (motion d θ s k * creator d ℂ)) i j =
      ∑ c, diagEntry d roots k (colors d c) := by
  rw [← Matrix.mul_assoc, mul_creator]
  refine Finset.sum_congr rfl (fun c _ => ?_)
  rw [Matrix.mul_apply, ← (home d).sum_comp]
  simp [motion_diag d hs, creator_color]
  rw [mul_right_comm, sign_mul, one_mul]

lemma diagonal_average (hs : Diagonal θ s roots) (k : d.High → ℤ) (i j) :
    ((creator d ℂ)ᵀ * (motion d θ s k * creator d ℂ)) i j =
      (mass d : ℂ) * d.average roots k := by
  rw [contract_diag d hs, Fintype.sum_prod_type]
  have h (c : Choices d) : diagEntry d roots k (colors d c) =
      ∏ l, (d.assignment roots c.2 l : ℂ) ^ k l := rfl
  simp only [h, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have nz : (Fintype.card (d.Block → Perm (Fin n)) : ℂ) ≠ 0 := by
    exact_mod_cast Fintype.card_pos.ne'
  rw [Lists.average, mass, Fintype.card_prod, Nat.cast_mul,
    mul_assoc, mul_inv_cancel_left₀ nz]

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic
