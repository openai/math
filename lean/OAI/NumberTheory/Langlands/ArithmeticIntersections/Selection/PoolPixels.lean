module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Selection.Pool
public import OAI.NumberTheory.Langlands.EN.PixelAmbient.PixelsAmbient
import OAI.NumberTheory.Langlands.EN.PixelMap.PixelsReg
import OAI.NumberTheory.Langlands.PosReal.Additive
import OAI.NumberTheory.Langlands.EN.GeoBasic

/-!
# Evaluating selected families

Regularity at one time means regularity at all. If the regular
families are smooth, we can evaluate them pointwise to consistent
families; distance squares scale with time.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Selection

open EN MeasureTheory

variable {K L : LabelKit} {R : Grid K L} {G : Geo L} {A : Lab K}
    {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {H : Ω → Geo L}

/-- Regularity at some time implies it at any. -/
theorem Grid.Consistent.reg_of {x : ∀ t, State G (R.part t A)} (hx : R.Consistent x)
    {E : PixelMap G μ H} {t} (ht : E.Reg (x t)) (s : Time) : E.Reg (x s) := by
  have k (a b) : E.Reg (x (a+b)) ↔ E.Reg (x a) ∧ E.Reg (x b) := by
    rw [← hx.add, ← PixelMap.reg_tens_iff]
    constructor
    · intro h
      simpa only [push_symm_push] using h.push (R.combine (.plus a b (a+b) rfl) A).symm
    · exact fun h => h.push _
  exact PosReal.face (p := fun t => E.Reg (x t)) k ht s

variable [TopologicalSpace Ω]

theorem Grid.Consistent.image {x : ∀ t, State G (R.part t A)} (hx : R.Consistent x)
    {E : PixelAmbient G μ H} (hs : ∀ t, E.Smooth (x t)) (ω) :
    R.Consistent (fun t => E.image (x t) ω) :=
  hx.mono fun d h => by
    rw [← E.image_tens (hs _) (hs _), ← E.image_push _ (E.smooth_tens (hs _) (hs _)), h]

namespace Pool

/-- Regular representatives are smooth. -/
def Smooth (P : Pool R G) (E : PixelAmbient G μ H) : Prop :=
  ∀ ⦃A x⦄, P.mem (A := A) x → ∀ t, E.Reg (x t) → E.Smooth (x t)

namespace Smooth

variable {P : Pool R G} {E : PixelAmbient G μ H} (h : P.Smooth E)

noncomputable def pixels :
    Pixels P.geo μ (fun ω => (H ω).pull (R.part 1)) :=
  (E.pull (R.part 1)).sub P.sub fun _ x =>
    by
      have k := h (P.mem_rep x) 1
      erw [rep_one] at k
      exact k

theorem image_eq (x : State P.geo A) (ω) :
    repeated (h.pixels.image x ω) = E.image (P.rep x 1) ω := by
  rw [P.rep_one]; rfl

theorem reg_one (x : State P.geo A) : h.pixels.Reg x ↔ E.Reg (P.rep x 1) := by
  rw [P.rep_one]; rfl

theorem reg_iff (x : State P.geo A) (t) : h.pixels.Reg x ↔ E.Reg (P.rep x t) := by
  rw [h.reg_one]
  have k := P.consistent (P.mem_rep x)
  exact ⟨fun h => k.reg_of h _, fun h => k.reg_of h _⟩

theorem smooth {x : State P.geo A} (hx : h.pixels.Reg x) (t) : E.Smooth (P.rep x t) :=
  h (P.mem_rep x) t ((h.reg_iff x t).mp hx)

theorem consistent {x : State P.geo A} (hx : h.pixels.Reg x) (ω) :
    R.Consistent (fun t => E.image (P.rep x t) ω) :=
  (P.consistent (P.mem_rep x)).image (h.smooth hx) ω

end Smooth
end Pool
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Selection
