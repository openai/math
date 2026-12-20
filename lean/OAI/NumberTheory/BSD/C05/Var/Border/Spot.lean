module
public import OAI.NumberTheory.BSD.C05.Var.Border.Pair
public import OAI.NumberTheory.BSD.C05.Var.Border.Shift

/-! # Shifted centers on paired axes and shear realization -/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C05

open Resolvent
open Matrix

variable {ι κ ν : Bool → Type}

namespace Plot

/-- A visible width and multiplier. -/
@[ext]
structure Spot (ι : Bool → Type) where
  A : DWidth ι
  μ : ℝ

def Spot.res (S : Spot ι) (e : DInc ν ι) : Spot ν := ⟨S.A.res e, S.μ⟩

def Spot.advance (S : Spot ι) (b : Bool) (p : ι b → ℝ) (m : ℝ) :
    Spot (DPlus ι b) :=
  ⟨S.A.advance b p m, S.μ * m⟩

/-- Spectator row (v,z); or parameter pair (v,L). -/
abbrev Spoke (κ : Bool → Type) (b : Bool) := (κ b → ℝ) × ℝ

end Plot

variable [∀ b, Fintype (κ b)]

namespace Border

variable (B : Border ι κ) (X : DWidth κ)

/-- Condition for shifting. -/
def Good : Prop := ∀ b, Ok (B b).D (X b)

def shade : DWidth ι := fun b => (B b).shade (X b)

def jac : ℝ := ∏ b, j (B b).D (X b)

@[simp] theorem good_zero : B.Good 0 := fun _ => ok_zero _

@[simp] theorem shade_zero : B.shade 0 = B.A := funext fun _ => Cell.shade_zero _

@[simp] theorem jac_zero : B.jac 0 = 1 := by simp [jac]

theorem res_shade (e : DInc ν ι) :
    (B.res e).shade X = (B.shade X).res e :=
  funext fun _ => Cell.res_shade ..

theorem jac_change {B : Border ι κ} {X : DWidth κ}
    {B' : Border ν κ} {X' : DWidth κ} {m d : ℝ} (b : Bool)
    (h : j (B b).D (X b) * m = j (B' b).D (X' b) * d)
    (k : ∀ i, i ≠ b → j (B i).D (X i) = j (B' i).D (X' i)) :
    B.jac X * m = B'.jac X' * d := by
  rw [jac, jac, ← Finset.prod_erase_mul _ _ (Finset.mem_univ b), mul_assoc]
  conv => rhs; rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ b), mul_assoc]
  exact congrArg₂ (· * ·) (Finset.prod_congr rfl fun i hi => k i (Finset.mem_erase.mp hi).1) h

variable {B X}

namespace Good

variable (h : B.Good X)
include h

theorem jac_pos : 0 < B.jac X :=
  Finset.prod_pos fun i _ => (h i).pos

variable (b : Bool) (p : ι b → ℝ) (u : κ b → ℝ) {m : ℝ} (hm : 0 < m)
include hm

theorem advance : (B.advance b p u m).Good X := by
  intro i
  by_cases hi : i = b
  · subst i
    rw [advance_self]
    exact (h b).stab u hm
  · rw [advance_of_ne _ _ _ _ _ hi]
    exact h i

theorem advance_jac :
    (B.advance b p u m).jac X * m = B.jac X * toll (B b).D (X b) u m := by
  apply jac_change b
  · rw [advance_self]
    exact (h b).stab_j u hm
  · intro i hi
    rw [advance_of_ne _ _ _ _ _ hi]
    rfl

theorem advance_shade :
    (B.advance b p u m).shade X =
      (B.shade X).advance b ((B b).wave (X b) p u) (toll (B b).D (X b) u m) := by
  funext i
  rw [shade]
  by_cases hi : i = b
  · subst i
    rw [advance_self, Cell.add_shade _ _ _ hm, Cell.pad_shade, DWidth.advance_self]
    · let e : ι b ↪ DPlus ι b b := .inl
      have w : ((B b).pad e).wave (X b) (plusCol p) u =
          plusCol ((B b).wave (X b) p u) := by
        funext x
        rw [Cell.wave, Pi.sub_apply, mulVec]
        cases x with
        | inl i =>
          change _ - ((B b).pad e).C (e i) ⬝ᵥ _ = _
          rw [Cell.pad_C_in]
          rfl
        | inr i =>
          rw [Cell.pad_C_out, zero_dotProduct, sub_zero]
          · rfl
          · simp [e]
      rw [w]
      rfl
    · exact h b
  · rw [advance_of_ne _ _ _ _ _ hi, Cell.pad_shade, DWidth.advance_of_ne _ _ _ _ hi]
    rfl

end Good
end Border

namespace Plot

variable {b : Bool}

/-- Shear a spectator row along shift X. -/
def Spoke.sweep (r : Spoke κ b) (X : DWidth κ) (a : κ b → ℝ) : Spoke κ b :=
  (r.1 + (X b).mat *ᵥ a, r.2 + (X b).quad a)

@[simp] theorem Spoke.sweep_zero_left (r : Spoke κ b) (a : κ b → ℝ) : r.sweep 0 a = r := by
  simp [sweep, quad]

@[simp] theorem Spoke.sweep_zero_right (r : Spoke κ b) (X : DWidth κ) : r.sweep X 0 = r := by
  simp [sweep, quad]

variable (P : Plot κ) (X : DWidth κ)

/-- Condition for shifting; required only at the base. -/
def Good : Prop := P.B₀.Good X

theorem good_zero : P.Good 0 := P.B₀.good_zero

variable {P}

namespace Lot

/-- Shifted center at a lot. -/
def spot (s : P.Lot) (X : DWidth κ) : Spot s.ax :=
  ⟨s.B.shade X, s.μ * s.B.jac X⟩

@[simp] theorem spot_zero (s : P.Lot) : s.spot 0 = ⟨s.B.A, s.μ⟩ := by simp [spot]

variable {X}

theorem good (s : P.Lot) (h : P.Good X) : s.B.Good X := by
  induction s using step_induction bot_le with
  | base => rw [bot_B]; exact h
  | @step s t b p u m _ _ e ih =>
    change (t.B.res e.equiv.toInc).Good X
    rw [e.res_B]
    exact ih.advance b p u e.pos

theorem spot_pos (s : P.Lot) (h : P.Good X) : 0 < (s.spot X).μ :=
  mul_pos s.μ_pos (s.good h).jac_pos

/-- Lot enlarged by one spectator, remembering only axes compatibility. -/
structure Annex (s : P.Lot) (b : Bool) where
  t : P.Lot
  le : s ≤ t
  equiv : DEquiv (DPlus s.ax b) t.ax
  old (i : Bool) (x : s.ax i) : equiv i (.inl x) = Term.inc (mono le) i x

/-- Spot at the annex, on appended axes. -/
def Annex.draw {s : P.Lot} (e : s.Annex b) (X : DWidth κ) : Spot (DPlus s.ax b) :=
  (e.t.spot X).res e.equiv.toInc

namespace Step

variable {s t : P.Lot} {p : s.ax b → ℝ} {u : κ b → ℝ} {m : ℝ}

def annex (e : Step s t b p u m) : s.Annex b := ⟨_, e.le, e.equiv, e.old⟩

set_option backward.isDefEq.respectTransparency false in
theorem spot (e : Step s t b p u m) (h : P.Good X) :
    e.annex.draw X = (s.spot X).advance b ((s.B b).wave (X b) p u)
      (toll (s.B b).D (X b) u m) := by
  apply Spot.ext
  · change (t.B.shade X).res _ = _
    rw [← Border.res_shade]
    change ((t.B.res e.equiv.toInc).shade X) = _
    rw [e.res_B]
    exact (s.good h).advance_shade b p u e.pos
  · change t.μ * (t.B.res e.equiv.toInc).jac X = _
    rw [e.mult, e.res_B, mul_assoc, mul_comm m, (s.good h).advance_jac b p u e.pos,
      ← mul_assoc]
    rfl

theorem spot_exists (e : Step s t b p u m) (h : P.Good X) :
    ∃ p', ∃ m' > 0, e.annex.draw X = (s.spot X).advance b p' m' :=
  ⟨_, _, ((s.good h) b).toll_pos u e.pos, e.spot h⟩

end Step

variable (s : P.Lot) (X)

/-- Spectator cost given shift and row. -/
def fee (r : Spoke κ b) := r.2 - q (s.B b).D (X b) r.1

/-- Shifted center, extended by a spectator with given row. -/
def wing (r : Spoke κ b) : Spot (DPlus s.ax b) :=
  (s.spot X).advance b ((s.B b).strand (X b) r.1) (s.fee X r)

variable {s X} {r : Spoke κ b}

theorem wing_pos (h : P.Good X) (hr : 0 < s.fee X r) :
    0 < (s.wing X r).μ :=
  mul_pos (s.spot_pos h) hr

theorem sweep_fee (h : P.Good X) (a : κ b → ℝ) :
    toll (s.B b).D (X b) (a - (s.B b).D.mat *ᵥ r.1) (s.fee 0 r) =
      s.fee X (r.sweep X a) := by
  rw [fee, Pi.zero_apply, q_zero_shift]
  exact ((s.good h) b).toll_shear r.1 a r.2

theorem sweep_pos (h : P.Good X) (hr : 0 < s.fee 0 r) (a : κ b → ℝ) :
    0 < s.fee X (r.sweep X a) := by
  rw [← sweep_fee h a]
  exact ((s.good h) b).toll_pos _ hr

theorem fee_pos (h : P.Good X) (hr : 0 < s.fee 0 r) :
    0 < s.fee X r := by simpa using sweep_pos h hr 0

/-- Simultaneous realization of a shear row on a single annex. -/
theorem sweep_exists (hr : 0 < s.fee 0 r) (a : κ b → ℝ) :
    ∃ e : s.Annex b, ∀ X, P.Good X → e.draw X = s.wing X (r.sweep X a) := by
  obtain ⟨t, ⟨e⟩⟩ := s.exists_step b ((s.B b).strand 0 r.1)
    (a - (s.B b).D.mat *ᵥ r.1) hr
  refine ⟨e.annex, fun X h => ?_⟩
  rw [e.spot h, Cell.wave_shear ((s.good h) b), sweep_fee h]
  rfl

theorem wing_exists (hr : 0 < s.fee 0 r) :
    ∃ e : s.Annex b, ∀ X, P.Good X → e.draw X = s.wing X r := by
  simpa using sweep_exists hr 0

end Lot
end Plot
end OAI.NumberTheory.BSD.C05
