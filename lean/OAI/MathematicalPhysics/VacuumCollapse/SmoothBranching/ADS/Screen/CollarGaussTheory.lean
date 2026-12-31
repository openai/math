module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Kiosk.CollarStation

/-!
# Gaussian readings: local API

For the low stationary modes and the setup of tomography we only need
bounded windows in inner time. Accordingly all conclusions here, even
the oscillatory ones, are deterministic from data on such a window.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen

set_option autoImplicit false
set_option genSizeOf false

@[expose] public section
noncomputable section

open ZoomCalc AxK Kin
open scoped Matrix

variable [Zoom]

namespace Kiosk

def spanTime (T : K) : Set K := {t | Price 0 (t - T)}

def TwoTame (g : Inn) (T : K) : Prop :=
  ∀ x ∈ tray T, ∀ n ≤ 2, ∀ v, Price 0 v → Price 0 (iterZ n g x v)

def spinTime (f α : K → K) (x : KV 4) : KV 4 :=
  ktx (f (x 0)) (ksp (rot (α (x 0)) x))

/-- Normalize lapse and connection in a moving coordinate frame.
One open temporal disc suffices. -/
structure Whitening (a : Dials) (T : K) (f α : K → K) : Prop where
  hol : Hol (fun t => (f t, α t)) (disc 0 T)
  rates (t) (ht : t ∈ disc 0 T) : High 0 (difZ f t 1 - 1, difZ α t 1)
  lapse (t) (ht : t ∈ disc 0 T) : difZ f t 1 = (a (f t)).2.1⁻¹
  spin (t) (ht : t ∈ disc 0 T) : difZ α t 1 = -(a (f t)).2.2 / (a (f t)).2.1

structure GaussLocal (w : ℝ) : Prop where
  regular_os {g T} (hg : Booth w g T) (i) :
    RegularZ w (fun p : K × KS2 => os w g p.1 i p.2) (spanTime T ×ˢ Set.univ)
  price_os {g T} :
    Booth w g T → ∀ i n, Price (-2*w) (os w g T i n)
  eq_os {g g' T} :
    Booth w g T → Booth w g' T → Set.EqOn g g' (tray T) → os w g T = os w g' T
  arc_os {g : K → Inn} {T} :
    (∀ z ∈ delta, Booth w (g z) T) → (∀ x ∈ tray T, Arc (fun z => g z x)) →
      ∀ i n, Arc (fun z => os w (g z) T i n)
  shift_os {g g' T s} :
    Booth w g (T+s) → Booth w g' T →
    (∀ x ∈ tray T, g' x = g (shiftT s x)) →
    os w g' T = os w g (T+s)
  boundary_os {g T} :
    Booth w g T → TwoTame g T →
      ∀ i n, Price w (os w g T i n - wallObs g T i n)
  chart_os {g g' T φ} :
    Booth w g T → Booth w g' T →
    RegularZ w φ (tray T) →
    (∃ p > w, ∀ x ∈ tray T, Price p (φ x - x)) →
    (∀ t ∈ spanTime T, ∀ n, φ (face t n) = face t n) →
    Set.EqOn g' (gpull φ g) (tray T) → os w g' T = os w g T
  arc_wallObs {g : K → Inn} {T} :
    (∀ z ∈ delta, Booth w (g z) T) → (∀ x ∈ tray T, Arc (fun z => g z x)) →
      ∀ i n, Arc (fun z => wallObs (g z) T i n)
  trace_eq {r : Reader} {c : Pair} {T f α g} :
    (∀ i, GoodTest (r.test i)) →
    Whitening c.2 T f α →
    Hol (fun t => (c.2 t).2) (disc 0 (f T)) →
    Booth w c.1 (f T) → Booth w g T →
    (∀ x ∈ tray T, x 0 ∈ disc 0 T → g x = gpull (spinTime f α) c.1 x) →
    traceJets w r g T = rawJets w r c (f T) (α T)

end Kiosk

class GaussTheory : Prop where
  gaussLocal [Zoom] {w : ℝ} : 0 < w → Kiosk.GaussLocal w

namespace Kiosk
export GaussTheory (gaussLocal)
end Kiosk

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen
