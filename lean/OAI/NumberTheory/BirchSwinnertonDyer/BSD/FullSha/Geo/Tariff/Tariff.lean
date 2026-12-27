module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Geo.Packet
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PolesGrowth

/-!
# Tariff basics

Tariffs (finitely supported on places of K) and their pin and total;
lift of a rate at a base place.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Geo.Tariff

open P2

variable {K : Level}

@[expose] def pin (b : Tariff K) : Pole := Pole.ofPlaces K b

theorem isPin (b : Tariff K) : b.pin.IsPin := Pole.isPin_ofPlaces K b
theorem atLevel (b : Tariff K) : b.pin.AtLevel K := Pole.atLevel_ofPlaces ..

@[simp] theorem pin_inl (b : Tariff K) (x) : b.pin (.inl x) = b (x.res K) :=
  Pole.ofPlaces_inl ..

@[simp] theorem pin_inr (b : Tariff K) (z) : b.pin (.inr z) = 0 := b.isPin _

@[simp] theorem pin_down (b : Tariff K) (v) : b.pin.down K v = b v := Pole.down_ofPlaces ..

theorem pin_width (b : Tariff K) : b.pin.width = b.total := by
  have := b.atLevel.width_pin
  rw [b.isPin.pin_eq] at this
  rw [this, total]
  simp [mul_comm]

@[simp] theorem pin_zero : (0 : Tariff K).pin = 0 := by apply Pole.ext' <;> simp

@[simp] theorem pin_neg (a : Tariff K) : pin (-a) = -a.pin := by apply Pole.ext' <;> simp

@[simp] theorem pin_add (a b : Tariff K) : pin (a + b) = a.pin + b.pin := by
  apply Pole.ext' <;> simp

@[simp] theorem pin_sub (a b : Tariff K) : pin (a - b) = a.pin - b.pin := by
  apply Pole.ext' <;> simp

@[simp] theorem pin_inf (a b : Tariff K) : pin (a ⊓ b) = a.pin ⊓ b.pin := by
  apply Pole.ext' <;> simp

@[simp] theorem pin_sup (a b : Tariff K) : pin (a ⊔ b) = a.pin ⊔ b.pin := by
  apply Pole.ext' <;> simp

@[simp] theorem pin_smul (c : ℝ) (b : Tariff K) : pin (c • b) = c • b.pin := by
  apply Pole.ext' <;> simp

@[simp] theorem pin_single (v : Place K) (c : ℝ) :
    pin (Finsupp.single v c) = c • (Cell.place K v).pole := Pole.ofPlaces_single ..

theorem pin_le_pin {a b : Tariff K} : a.pin ≤ b.pin ↔ a ≤ b := Pole.ofPlaces_le K

theorem pin_nonneg {a : Tariff K} (h : 0 ≤ a) : 0 ≤ a.pin := by
  simpa using pin_le_pin.mpr h

@[simp] theorem total_zero : (0 : Tariff K).total = 0 := by simp [← pin_width]

@[simp] theorem total_neg (a : Tariff K) : total (-a) = -a.total := by
  simp [← pin_width]

@[simp] theorem total_add (a b : Tariff K) : total (a + b) = a.total + b.total := by
  simp [← pin_width]

@[simp] theorem total_sub (a b : Tariff K) : total (a - b) = a.total - b.total := by
  simp [← pin_width]

@[simp] theorem total_smul (c : ℝ) (b : Tariff K) : total (c • b) = c * b.total := by
  simp [← pin_width]

@[simp] theorem total_sum {ι : Type*} (s : Finset ι) (f : ι → Tariff K) :
    total (∑ i ∈ s, f i) = ∑ i ∈ s, total (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s h ih => rw [Finset.sum_insert h, total_add, ih, Finset.sum_insert h]

@[gcongr] theorem total_mono {a b : Tariff K} (h : a ≤ b) : a.total ≤ b.total := by
  simpa only [pin_width] using Pole.width_le_width (pin_le_pin.mpr h)

theorem total_nonneg {b : Tariff K} (h : 0 ≤ b) : 0 ≤ b.total := by simpa using total_mono h

@[simp] theorem total_single (v : Place K) (c : ℝ) :
    total (Finsupp.single v c) = K.mass v * c := by
  rw [← pin_width, pin_single, Pole.width_smul, Cell.width_pole, mul_comm]
  rfl

/-- Constant `r` over a base place; zero elsewhere. -/
def over (K : Level) (v : Place ℚ) (r : ℝ) : Tariff K :=
  (r • Pole.atBase v).downFinsupp K

open Classical in
theorem over_apply (v : Place ℚ) (r : ℝ) (w : Place K) :
    over K v r w = if w.below ℚ = v then r else 0 := by
  simp [over, Pole.down_atBase]

@[simp] theorem pin_over (K : Level) (v : Place ℚ) (r : ℝ) :
    (over K v r).pin = r • Pole.atBase v := by
  refine Eq.trans ?_ (((Pole.isPin_atBase v).smul r).pin_eq)
  exact ((Pole.atLevel_atBase v K).smul r).pin_eq_ofPlaces.symm

@[simp] theorem total_over (K : Level) (v : Place ℚ) (r : ℝ) :
    (over K v r).total = r := by simp [← pin_width]

theorem over_nonneg (K : Level) (v : Place ℚ) {r : ℝ} (h : 0 ≤ r) :
    0 ≤ over K v r := by
  intro w
  rw [over_apply]
  split <;> simp [h]

/-- Constant `r` at infinity, zero elsewhere. -/
@[expose] def infinity (K : Level) (r : ℝ) : Tariff K :=
  over K (.infinite ratInf) r

@[simp] theorem infinity_finite (r : ℝ) (v : FPlace K) :
    infinity K r (.finite v) = 0 := by
  rw [infinity, over_apply, _root_.ite_eq_right]
  change Place.finite _ ≠ _
  simp

@[simp] theorem infinity_infinite (r : ℝ) (v : IPlace K) :
    infinity K r (.infinite v) = r := by
  rw [infinity, over_apply, _root_.ite_eq_left]
  exact congrArg Place.infinite (Subsingleton.elim ..)

@[simp] theorem pin_infinity (K : Level) (r : ℝ) :
    (infinity K r).pin = r • Pole.H := pin_over ..

@[simp] theorem total_infinity (K : Level) (r : ℝ) :
    (infinity K r).total = r := total_over ..

theorem infinity_nonneg (K : Level) {r : ℝ} (h : 0 ≤ r) :
    0 ≤ infinity K r := over_nonneg K _ h

/-- Logarithmic profile of a scalar (convention 0 at 0). -/
def logabs (x : K) : Tariff K := (Pole.growth x).downFinsupp K

@[simp] theorem logabs_apply (x : K) (v : Place K) :
    logabs x v = Real.log (v.abs x) := Pole.down_growth x v

theorem exp_logabs {x : K} (h : x ≠ 0) (v : Place K) :
    Real.exp (logabs x v) = v.abs x := by
  rw [logabs_apply, Real.exp_log (v.abs.pos h)]

theorem le_exp_logabs (x : K) (v : Place K) :
    v.abs x ≤ Real.exp (logabs x v) := by
  obtain rfl | h := eq_or_ne x 0
  · simp
  · rw [exp_logabs h]

@[simp] theorem pin_logabs (x : K) :
    (logabs x).pin = Pole.growth x :=
  (Pole.growth_atLevel x).pin_eq_ofPlaces.symm.trans (Pole.isPin_growth _).pin_eq

@[simp] theorem total_logabs (x : K) : (logabs x).total = 0 := by
  rw [← pin_width, pin_logabs, Pole.width_growth]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Geo.Tariff
