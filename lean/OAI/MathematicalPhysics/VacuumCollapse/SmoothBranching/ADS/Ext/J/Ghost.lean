module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.SysRawSidon
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.SysCount

/-!
# Serializing a short multiset spectrum

Use positive multisets (antipodal letters are distinct), so
there are no large fibers when reading out products.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Ghost

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc
open scoped ZoomCalc.Tablet

variable [Zoom] {R : Type}

def span (A : Type) [Reps A R] [Tabular A] (cap : ℕ) : K :=
  (tabCard (ℤˣ × A) + 1) ^ (cap + cap) + 1

variable {A : Type} [Reps A R] [Tabular A]

def tick (cap : ℕ) (m : Ink A) : Zed :=
  (m.map (exists_sidon (ℤˣ × A) cap).choose).sum

def ph (cap : ℕ) (m : Ink A) (θ : K) : KC :=
  KC.wave ((tick cap m : K) / span A cap * θ)

def synth (cap : ℕ) (F : Ink A → KC) (θ : K) : KC :=
  ∫ᶻ m, ph cap m θ * F m ∂Ink.countZ A cap

def rd (cap : ℕ) (f : K → KC) (m : Ink A) : KC :=
  if m.card ≤ cap then
    ∫ᶻ t : K, ph cap m (-(span A cap * t)) * f (span A cap * t) ∂unitZ
  else 0

open Classical in
def conv (F G : Ink A → KC) (m : Ink A) : KC :=
  ∑ p ∈ m.antidiagonal.toFinset, F p.1 * G p.2

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Ghost
