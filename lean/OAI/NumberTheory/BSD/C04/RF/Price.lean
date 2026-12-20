module
public import OAI.NumberTheory.BSD.C04.RF.Closure
public import OAI.NumberTheory.BSD.C04.Slot.API
import OAI.NumberTheory.BSD.C03.Degree
import OAI.NumberTheory.BSD.C03.TFree

/-!
# Common prices

Deductions from uniqueness of eval kernel degree (RFUnique).
Normalized slot mass is canonical for full families. It is a minimum
even among pre-full families. This is key to proving no escape of degree
under limits. Also an additivity criterion for fullness.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Filter Topology

namespace OAI.NumberTheory.BSD.BDiag

variable {A : AC} [A.Tensor] {pr : Set Nat.Primes} {V : PlaceEnv A pr}
variable {X Y Z : RDiag A pr}

theorem Pre.mass_tape (hx : X.Pre V) (w : ℝ) : (X.tape w).mass = 0 := by
  simpa using (hx.tape_neutral w).1

theorem Pre.subsingleton_of_zero (hx : X.Pre V) (hz : X.rho = 0) (i : RV) :
    Subsingleton (X.obj i).obj :=
  (X.obj i).free.subsingleton (by rw [(X.obj i).vol_obj, hx.rank, hz, zero_mul])

theorem Pre.mass_of_zero (hx : X.Pre V) (hz : X.rho = 0) (i : RV) :
    (X.obj i).mass = 0 := A.degree_zero (hx.subsingleton_of_zero hz i)

theorem Pre.full_of_zero (hx : X.Pre V) (hz : X.rho = 0) : X.Full V where
  toPre := hx
  fullness B := by
    have h (w) : X.kerMass B w = 0 :=
      A.degree_zero ⟨fun x y => Subtype.ext ((hx.subsingleton_of_zero hz (.tape w)).elim _ _)⟩
    have he : X.evalLoss B = fun _ => 0 := by
      ext w; rw [evalLoss, hx.mass_of_zero hz, h, add_zero]
    rw [he]; exact tendsto_const_nhds

variable [A.Ambient] [RFUnique] [SlotAPI]

private theorem loss_diff (hx : X.Pre V) (hy : Y.Pre V) (B : Box) (w t : ℝ) :
    X.evalLoss B t * Y.rho - Y.evalLoss B t * X.rho =
    (X.slot B w).mass * Y.rho - (Y.slot B w).mass * X.rho := by
  unfold evalLoss
  linear_combination Y.rho * hx.slot_mass B w t - X.rho * hy.slot_mass B w t +
    RFUnique.kerMass hx hy B t

private theorem tends_loss (hx : X.Full V) (hy : Y.Pre V) (B : Box) (w : ℝ) :
    Tendsto (fun t => Y.evalLoss B t * X.rho) atTop
      (𝓝 ((Y.slot B w).mass * X.rho - (X.slot B w).mass * Y.rho)) := by
  have h := ((hx.fullness B).mul_const Y.rho).const_add
    ((Y.slot B w).mass * X.rho - (X.slot B w).mass * Y.rho)
  rw [zero_mul, add_zero] at h
  exact h.congr (fun t => by
    rw [← loss_diff hy hx.toPre B w t, sub_add_cancel])

theorem Full.slot_cheapest (hx : X.Full V) (hy : Y.Pre V) (B : Box) (w : ℝ) :
    (X.slot B w).mass * Y.rho ≤ (Y.slot B w).mass * X.rho := by
  apply sub_nonneg.mp
  exact ge_of_tendsto (tends_loss hx hy B w)
    ((eventually_ge_atTop B.m).mono fun _ ht => mul_nonneg (hy.evalLoss_nonneg ht) X.rho_nonneg)

theorem Full.slot_mass_unique (hx : X.Full V) (hy : Y.Full V) (B : Box) (w : ℝ) :
    (X.slot B w).mass * Y.rho = (Y.slot B w).mass * X.rho :=
  le_antisymm (hx.slot_cheapest hy.toPre B w) (hy.slot_cheapest hx.toPre B w)

theorem Full.mass_unique (hx : X.Full V) (hy : Y.Full V) (i : RV) :
    (X.obj i).mass * Y.rho = (Y.obj i).mass * X.rho := by
  rcases i with ⟨_ | B,w⟩
  · rw [hx.toPre.mass_tape, hy.toPre.mass_tape, zero_mul, zero_mul]
  · exact hx.slot_mass_unique hy B w

theorem Full.degreeBound_of (hx : X.Full V) (hy : Y.Pre V) (hypos : 0 < Y.rho)
    {C : ℝ} (hb : Y.DegreeBound C) : X.DegreeBound C := fun B w => by
  apply le_of_mul_le_mul_right _ hypos
  exact (hx.slot_cheapest hy B w).trans <|
    (mul_le_mul_of_nonneg_right (hb B w) X.rho_nonneg).trans_eq (by ring)

theorem Pre.full_of_le (hy : Y.Pre V) (hx : X.Full V) (hxpos : 0 < X.rho)
    (hle : ∀ B, ∃ w, (Y.slot B w).mass * X.rho ≤ (X.slot B w).mass * Y.rho) :
    Y.Full V where
  toPre := hy
  fullness B := by
    obtain ⟨w, hw⟩ := hle B
    have h := tends_loss hx hy B w
    rw [le_antisymm hw (hx.slot_cheapest hy B w), sub_self] at h
    simpa [mul_assoc, hxpos.ne'] using h.mul_const X.rho⁻¹

/-- If two pre-full pieces have multipliers summing to the full family's and
slot masses summing to at most that family's, they too are full. -/
theorem Full.pass_piece (hx : X.Full V) (hy : Y.Pre V) (hz : Z.Pre V)
    (hr : Y.rho + Z.rho = X.rho)
    (hm : ∀ B w, (Y.slot B w).mass + (Z.slot B w).mass ≤ (X.slot B w).mass) :
    Y.Full V := by
  rcases X.rho_nonneg.eq_or_lt with h | h
  · exact hy.full_of_zero (by linarith [Y.rho_nonneg, Z.rho_nonneg])
  refine hy.full_of_le hx h fun B => ⟨0, ?_⟩
  linear_combination X.rho * (hm B 0) + hx.slot_cheapest hz B 0 -
    (X.slot B 0).mass * hr

end OAI.NumberTheory.BSD.BDiag

namespace OAI.NumberTheory.BSD

variable {A : AC} [A.Tensor] {pr : Set Nat.Primes} {X : RDiag A pr}

namespace PlaceEnv

variable (V : PlaceEnv A pr)

def Productive : Prop :=
  ∃ X : RDiag A pr, X.Full V ∧ 0 < X.rho

open Classical in
/-- Degree per multiplier; zero if no positive-rank full family. -/
def tariff (i : RV) : ℝ :=
  if h : V.Productive then (h.choose.obj i).mass / h.choose.rho else 0

variable {V}

theorem rho_eq_zero (hx : X.Full V) (h : ¬V.Productive) : X.rho = 0 :=
  X.rho_nonneg.eq_or_lt.imp_left Eq.symm |>.resolve_right (fun hr => h ⟨X, hx, hr⟩)

@[simp] theorem tariff_tape (V : PlaceEnv A pr) (w : ℝ) : V.tariff (.tape w) = 0 := by
  unfold tariff
  split
  · rename_i h
    rw [h.choose_spec.1.toPre.mass_tape, zero_div]
  · rfl

variable [A.Ambient] [RFUnique] [SlotAPI]

theorem exists_degreeBound (V : PlaceEnv A pr) :
    ∃ C, ∀ X : RDiag A pr, X.Full V → X.DegreeBound C := by
  by_cases h : V.Productive
  · obtain ⟨Y, hy, hypos⟩ := h
    obtain ⟨C, hc⟩ := hy.degree_bound
    exact ⟨C, fun _ hx => hx.degreeBound_of hy.toPre hypos hc⟩
  · refine ⟨0, fun X hx B w => ?_⟩
    rw [hx.toPre.mass_of_zero (rho_eq_zero hx h), rho_eq_zero hx h, zero_mul]

end PlaceEnv

variable [A.Ambient] [RFUnique] [SlotAPI] {V : PlaceEnv A pr}

theorem BDiag.Full.mass_tariff (hx : X.Full V) (i : RV) :
    (X.obj i).mass = V.tariff i * X.rho := by
  unfold PlaceEnv.tariff
  split
  · rename_i h
    rw [div_mul_eq_mul_div]
    exact (eq_div_iff h.choose_spec.2.ne').mpr (hx.mass_unique h.choose_spec.1 i)
  · rename_i h
    rw [zero_mul]
    exact hx.toPre.mass_of_zero (PlaceEnv.rho_eq_zero hx h) i

end OAI.NumberTheory.BSD
