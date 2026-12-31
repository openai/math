module

import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcBasic
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseLift
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Plate.Core
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ExteriorEllAxialK

/-!
# Masks and rotational symmetries for optical plates

More vocabulary that can be used by the parts that don't need the
details of implementing the plates.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Plate

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open ZoomCalc

/-- Dependence on spatial momentum by direction only. -/
def Conic0 {R : Type} [Field R] [LinearOrder R] [IsStrictOrderedRing R] (f : Fn R) : Prop :=
  ∀ {z : Pt R}, z.2 ≠ 0 → ∀ {r}, 0 < r → f (zoom r z) = f z

variable [Zoom]

structure Regular0 (w : ℝ) (f : Fn K) : Prop where
  nonneg : 0 ≤ w
  conic : Conic0 f
  hol (z) : z ∈ band → Hol f (disc w z)
  lifts : LiftsOn f band
  paid : Paid (-w) f

structure Joint0 (w : ℝ) (f : Family K) : Prop where
  nonneg : 0 ≤ w
  conic (v) : Conic0 (f v)
  hol (x) : x ∈ familyBand → Hol (Function.uncurry f) (disc w x)
  lifts : LiftsOn (Function.uncurry f) familyBand
  paid (v) : Paid (-w) (f v)

variable {w e : ℝ} {f : Fn K}

theorem Regular0.mono (h : Regular0 w f) (he : w ≤ e) : Regular0 e f :=
  { h with
    nonneg := h.nonneg.trans he
    hol := fun z hz _ ha hx => h.hol z hz ha (fun _ ht => disc_anti he (hx ht))
    paid := h.paid.mono (neg_le_neg he) }

theorem Joint0.mono {F : Family K} (h : Joint0 w F) (he : w ≤ e) : Joint0 e F :=
  { h with
    nonneg := h.nonneg.trans he
    hol := fun z hz _ ha hx => h.hol z hz ha (fun _ ht => disc_anti he (hx ht))
    paid := fun v => (h.paid v).mono (neg_le_neg he) }

theorem Joint0.zero (h : 0 ≤ w) : Joint0 w 0 :=
  ⟨h, fun _ _ _ _ _ => rfl, fun _ _ => Hol.const 0, LiftsOn.const 0, fun _ => Paid.zero⟩

theorem Regular0.holAt (h : Regular0 w f) {z} (hz : z ∈ band) : HolAt f z := ⟨w,h.hol _ hz⟩

/-- Nonzero momentum. -/
def slit : Set (Pt K) := { z | z.2 ≠ 0 }

theorem band_subset_slit : band ⊆ slit := fun _ => ne_zero_of_mem_band

/-- Rotation on phase space. -/
def rot (θ : K) (z : Pt K) : Pt K :=
  (AxK.rot θ z.1, ksp (AxK.rot θ (ktx 0 z.2)))

/-- The whole rotation orbit has a common value. Sometimes we want
this condition in a particular phase space patch, without imposing
it on a whole fiber. -/
def AxialAt (F : Fn K) (z : Pt K) : Prop :=
  ∀ θ, F (rot θ z) = F z

/-- Time period `t` is one of those for frequency `ν`. -/
def Turn (ν t : K) : Prop := IntK (ν * t / (2*K.pi))

def Time (ν : K) (F : Fn K) : Prop :=
  ∀ t, Turn ν t → ∀ z ∈ slit, F (shift t z) = F z

def Spin (m : K) (F : Fn K) : Prop :=
  ∀ θ, Turn m θ → ∀ z ∈ slit, F (rot θ z) = F z

def rigid (t θ : K) : Pt K → Pt K := shift t ∘ rot θ

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Plate
