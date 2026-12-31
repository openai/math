module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Energy.Lens
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Energy.Resolution
public import OAI.NumberTheory.Langlands.Price.Scan
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Energy.Lens.Laws
import OAI.NumberTheory.Langlands.PriceBand
import OAI.NumberTheory.Langlands.Price.Mass
import OAI.NumberTheory.Langlands.Price.D
import OAI.NumberTheory.Langlands.PriceCost

/-! Conflict and shield. Match on all floors pays full masses. -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Energy

open CategoryTheory

def Conflict (lo hi s α : ℝ) (F G : ℝ → ℝ × ℂ) : Prop :=
  (∀ b, (F b).2 = (G b).2) ∧
  ∀ b ∈ Set.Ioo lo hi, (F b).1 + s * α ≤ (G b).1

variable {C : TriCat.{0}} (P : Price C) (v : C → ℝ) {X Y : C}

def screen (f : X ⟶ Y) (b : ℝ) := (P.readIm v b f, P.readIm P.Z b f)

def Shield (M α e : ℝ) (f g : X ⟶ Y) : Prop :=
  P.Capped v 1 ∧ ∀ ω : Lens,
    ω.E P v g - ω.E P v f ≤ M * α * (8 * α + 24 * ω.ε^2) + 8 * e

theorem on_high {G : Type*} [AddCommGroup G] {u : C → G}
    (hu : IsCharge u) (p : ℝ) (f : X ⟶ Y) :
    P.readIm u (p - 1) f = u X + u (P.upper p (C.coneObj f)) := by
  rw [Price.readIm, sub_add_cancel, hu (C.coneObj_ext f)]
  conv_lhs => lhs; rhs; rw [hu (P.cut p _).ext]
  abel

variable {P v} {M α lo hi s e : ℝ} {f g : X ⟶ Y}

theorem Shield.pre (h : Shield P v M α e f g) {A : C} (a : A ≅ X) :
    Shield P v M α e (a.hom ≫ f) (a.hom ≫ g) := by
  refine ⟨h.1, fun ω => ?_⟩
  have eq (z : X ⟶ Y) : ω.E P v (a.hom ≫ z) = ω.E P v z :=
    ω.iso h.1 a (.refl _) (by simp)
  rw [eq, eq]
  exact h.2 ω

theorem Conflict.mass (h : Conflict lo hi s α (screen P v f) (screen P v g)) :
    P.mass (C.coneObj f) = P.mass (C.coneObj g) := by
  have D p : P.D p (C.coneObj f) = P.D p (C.coneObj g) := by
    have t : P.readIm P.Z (p - 1) f = P.readIm P.Z (p - 1) g := h.1 _
    rw [on_high P P.isCharge, on_high P P.isCharge] at t
    rw [Price.D, Price.D, add_left_cancel t]
  exact P.mass_eq_of_r_eq fun p => by rw [P.r_eq, P.r_eq, D, D (p+1)]

theorem Lens.gain (ω : Lens) (hc : P.Capped v 1)
    (h : Conflict ω.lo ω.hi s α (screen P v f) (screen P v g)) :
    ω.ε * ((ω.hi - ω.lo) * (s * α)) ≤ ω.E P v g - ω.E P v f := by
  rw [Lens.E, Lens.E, sub_sub_sub_cancel_right, Lens.bad, Lens.bad, h.mass,
    add_sub_add_left_eq_sub, ← mul_sub]
  refine mul_le_mul_of_nonneg_left ?_ ω.pos.le
  have len : ω.hi - ω.lo = ω.b - ω.a := (add_sub_add_right_eq_sub ..).symm
  rw [Price.bandHigh_eq, Price.bandHigh_eq, ← intervalIntegral.integral_sub
    (hc.int _) (hc.int _), len, ← smul_eq_mul, ← intervalIntegral.integral_const]
  apply intervalIntegral.integral_mono_on_of_le_Ioo ω.le intervalIntegrable_const
    ((hc.int _).sub (hc.int _))
  rintro p ⟨l, r⟩
  have t : P.readIm v (p - 1) f + s * α ≤ P.readIm v (p - 1) g :=
    h.2 _ ⟨lt_sub_iff_add_lt.mpr l, sub_lt_iff_lt_add.mpr r⟩
  rw [on_high P hc.charge, on_high P hc.charge] at t
  linarith only [t]

theorem Conflict.no_shield (h : Conflict lo hi s α (screen P v f) (screen P v g))
    (l : -3 / 4 ≤ lo) (r : hi ≤ -1 / 4)
    (res : Resolution lo hi s M α) :
    ¬ Shield P v M α 0 f g := by
  intro sh
  obtain ⟨pos, -, -, lt, ε, ep, es, gap⟩ := res
  let ω : Lens := ⟨lo, hi, ε, l, r, lt, ep, es⟩
  have t := (ω.gain sh.1 h).trans (sh.2 ω)
  dsimp only [ω] at t
  linarith only [t, mul_lt_mul_of_pos_right gap pos]

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Energy
