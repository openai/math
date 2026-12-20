module

public import OAI.NumberTheory.BSD.RADCOM.C05.Geom.StackSign
public import OAI.NumberTheory.BSD.RADCOM.C05.Geom.ArrFlag
public import OAI.NumberTheory.BSD.RADCOM.C05.Geom.StackWidth

/-!
# Sign actions on flags
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet.Stack
open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness

open scoped Classical

variable {C : Sheet} {ι : Type*} [Finite ι] (s : C.Stack ι)

variable [C.Length] [C.Complete]

def signFlag (a : ι → ZMod 2) (x : s.total.Flag) : s.total.Flag :=
  (s.diagSign a).pushFlag s.total x

variable (x y : s.total.Flag) (a b : ι → ZMod 2)

theorem dispSign_eq : s.dispSign x a = dist x (s.signFlag a x) := rfl

/-- Methods include `.cut`, `.dist_map`, `.map_cadd`, `.simple`. -/
theorem via_signFlag : ViaEmbed 1 (s.diagSign a).map (s.signFlag a) :=
  (s.iso_diagSign a).via (s.diagSign_on a)

@[simp] theorem signFlag_zero : s.signFlag 0 x = x := by
  rw [signFlag, diagSign_zero, Arr.pushFlag_id]

theorem signFlag_add : s.signFlag (a + b) x = s.signFlag a (s.signFlag b x) := by
  simp only [signFlag, diagSign_add, Arr.pushFlag_comp (s.diagSign_on b) (s.iso_diagSign b).epi]

theorem signFlag_comm :
    s.signFlag a (s.signFlag b x) = s.signFlag b (s.signFlag a x) := by
  rw [← signFlag_add, add_comm, signFlag_add]

@[simp] theorem signFlag_self : s.signFlag a (s.signFlag a x) = x := by
  have h : a + a = 0 := funext fun i =>
    (show ∀ x : ZMod 2, x + x = 0 by decide) (a i)
  rw [← signFlag_add, h, signFlag_zero]

theorem signFlag_box (f : ∀ i, (s.part i).Flag) :
    s.signFlag a (s.boxFlag f) = s.boxFlag f :=
  atCut_ext fun t => by rw [(s.via_signFlag a).cut, atCut_boxFlag, map_diagSign_box]

theorem signFlag_chargeFlag (c : ι → ℝ) :
    s.signFlag a (s.chargeFlag c) = s.chargeFlag c :=
  s.signFlag_box ..

theorem dispSign_nonneg : 0 ≤ s.dispSign x a := dist_nonneg

@[simp] theorem dispSign_zero : s.dispSign x 0 = 0 := by simp [dispSign_eq]

theorem dispSign_add_le : s.dispSign x (a + b) ≤ s.dispSign x a + s.dispSign x b := by
  rw [dispSign_eq, signFlag_add, dispSign_eq, dispSign_eq,
    ← (s.via_signFlag a).dist_map x (s.signFlag b x)]
  exact dist_triangle ..

theorem dispSign_le : s.dispSign x a ≤ s.dispSign y a + 2 * dist x y := by
  rw [dispSign_eq, dispSign_eq]
  have h := dist_triangle y (s.signFlag a y) (s.signFlag a x)
  rw [(s.via_signFlag a).dist_map, dist_comm y x] at h
  linarith [dist_triangle x y (s.signFlag a x)]

theorem dispSign_congr {a b : ι → ZMod 2} (h : ∀ i, 0 < (s.part i).rk → a i = b i) :
    s.dispSign x a = s.dispSign x b := by
  rw [dispSign, dispSign, s.diagSign_congr h]

end OAI.NumberTheory.BSD.RADCOM.Sheet.Stack
