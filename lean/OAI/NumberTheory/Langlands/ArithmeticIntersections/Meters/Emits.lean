module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.OnDigit.Model
public import OAI.NumberTheory.Langlands.EN.Em.EmitterBasic
public import OAI.NumberTheory.Langlands.Digit.Geometry.Distance

/-!
# Same-label emissions in digit geometry
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

open Digit EN Lab

variable {K : LabelKit} {G : Geo K} {A : Lab K} {X : Type} [Lattice X]
    {g : Geometry X} [g.Laws] {w : ℝ}

namespace OnDigit

variable {f : X → State G A} {x y : X}

theorem eq_iff (h : OnDigit w g f) (hw : 0 < w) (hx : g.valid x) (hy : g.valid y) :
    f x = f y ↔ g.rank x y = 0 := by
  rw [← dist_eq_zero, ← sq_eq_zero_iff, h.dSq hx hy,
    mul_eq_zero_iff_left hw.ne', g.dSq_eq_zero_iff hx hy]

theorem anchor (h : OnDigit w g f) (t : ℝ) :
    f (g.delta t g.std) = EN.anchor G A t := by rw [h.delta t g.valid_std, h.std]; rfl

/-- Test invariance under any gate. -/
theorem fixed_iff (h : OnDigit w g f) (hw : 0 < w)
    (e : Gate A A) (hx : g.valid x) (hy : g.valid y)
    (he : f y = push e (f x)) :
    push e (f x) = f x ↔ g.gap y x = 0 := by
  have hl : g.cost y = g.cost x := by
    apply mul_left_cancel₀ hw.ne'
    rw [← h.lon hx, ← h.lon hy, he, lon_push]
  rw [← he, h.eq_iff hw hy hx, g.rank_eq_zero_iff hy hx]
  have k := g.cost_sub hx hy
  exact ⟨And.left, fun hz => ⟨hz, by linarith⟩⟩

end OnDigit

variable {D : ALab K}

/-- Emission law on a single additive label. -/
structure Emulates (w : ℝ) (D : ALab K) (g : Geometry X) (f : X → State G D.lab) : Prop
    extends OnDigit w g f where
  pos : 0 < w
  emit {x y} : g.valid x → g.valid y → (Emits D (f x) (f y) ↔ g.gap x y = 0)

namespace Emulates

variable {f : X → State G D.lab} (h : Emulates w D g f) {x y : X}

include h

theorem caps (hx : g.valid x) (a b : ℝ) :
    Caps D (f x) a b ↔ a ≤ b ∧ g.Window a b x := by
  have hl := h.emit hx (g.valid_delta a g.valid_std)
  have hu := h.emit (g.valid_delta b g.valid_std) hx
  rw [h.anchor] at hl hu
  exact ⟨fun v => ⟨v.le, hx, hl.mp v.low, hu.mp v.high⟩,
    fun v => ⟨v.1, hl.mpr v.2.lo, hu.mpr v.2.hi⟩⟩

theorem capped (hx : g.valid x) : Capped D (f x) := by
  obtain ⟨_, _, hab, v, _⟩ := g.exists_window_pair hx hx
  exact ((h.caps hx ..).mpr ⟨hab, v⟩).capped

/-- As an emitter. -/
def em (hx : g.valid x) : Em G D :=
  ⟨f x, h.capped hx, (h.emit hx hx).mpr (g.gap_self hx)⟩

theorem eq_iff (hx : g.valid x) (hy : g.valid y) :
    f x = f y ↔ g.rank x y = 0 :=
  h.toOnDigit.eq_iff h.pos hx hy


theorem em_le (hx : g.valid x) (hy : g.valid y) :
    h.em hx ≤ h.em hy ↔ g.gap y x = 0 :=
  h.emit hy hx

theorem antitone (hx : g.valid x) (hy : g.valid y) (hxy : y ≤ x) :
    h.em hx ≤ h.em hy :=
  (h.em_le hx hy).mpr (g.gap_of_le hy hx hxy)

@[simp] theorem state_em (hx : g.valid x) :
    (h.em hx).state = f x := rfl

@[simp] theorem em_std : h.em g.valid_std = 0 := Em.ext h.std

theorem em_delta (hx : g.valid x) (t : ℝ) :
    h.em (g.valid_delta t hx) = (h.em hx).translate t :=
  Em.ext (h.delta t hx)

theorem isEven (hx : g.valid x) : IsEven D (f x) := (h.em hx).isEven

end Emulates

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
