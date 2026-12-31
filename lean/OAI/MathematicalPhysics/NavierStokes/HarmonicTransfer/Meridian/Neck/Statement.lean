module

public import OAI.Analysis.AsymptoticField.ChangeOfScale.Zoom
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Meridian.Long.Statement
import OAI.Analysis.AsymptoticField.StandardScale.Basic


open OAI.Analysis.AsymptoticField.ChangeOfScale OAI.Analysis.AsymptoticField.StandardScale
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer.Meridian.Neck
open Analysis.AsymptoticField Set
open Long (clock run)

section
variable [Scale]

/-- Map of program time and label to meridian position. -/
abbrev Loop := (𝓡 × 𝓡) → Plane

def Ds (y : Loop) (t s : 𝓡) := deriv (fun s => y (t, s)) s

def width (a : 𝓡) := {h : 𝓡 | h ≼ₚ a}

structure Geometry {b} (p : Avg.Program b) (r : 𝓡) (y : Loop) : Prop where
  short : Long.Admissible r (fun s => y (0, s))
  reg : RegularOn y (clock ×ˢ univ)
  period {t} : t ∈ clock → Function.Periodic (fun s => y (t, s)) 1
  motion {t} (ht : t ∈ run) (s) :
    deriv (fun t => y (t, s)) t = p.velocity t (y (t, s))

  pos {t} (ht : t ∈ run) (s) : 0 < (y (t, s)).1
  bound {t} (ht : t ∈ run) (s) : cmag (y (t, s)) ≤ 100
  lower {t} (ht : t ∈ run) (s) : cexp (-t) ≼ₐ (y (t, s)).1
  later {t u} : t ∈ run → u ∈ run → t ≤ u →
    ∀ s, (y (u, s)).1 ≼ₚ (y (t, s)).1

  jet_a {t} (ht : t ∈ run) (s) :
    VJet .poly (width (y (t, s)).1) (fun s => (y (t, s)).1) s (y (t, s)).1
  jet_z {t} (ht : t ∈ run) (s) :
    VJet .poly (width (y (t, s)).1) (fun s => (y (t, s)).2) s 1
  stretch {t} (ht : t ∈ run) (s) :
    1 ≼ₚ (y (t, s)).1 * cmag (Ds y t s)
  upward {t s} : t ∈ run → (y (t, s)).1 ≺ₚ 1 →
    0 < (Ds y t s).2

  gap {t s u} : t ∈ run → cmag (y (t, s) - y (t, u)) ≺ₚ 1 →
    ∃ k ∈ cInt, s - u - k ≼ₚ (y (t, s)).1 * cmag (y (t, s) - y (t, u))

lemma Geometry.limited {b} {p : Avg.Program b} {r} {y} (g : Geometry p r y)
    {t} (ht : t ∈ run) (s) : Limited (y (t, s)) := by
  exact limited_iff.mpr ⟨100, by rw [fixed_ofNat]; exact g.bound ht s⟩

def OnArc (δ s : 𝓡) := ∃ k ∈ cInt, |s - k| ≤ δ

open scoped Topology

/-- Small deformation f → g at terminal time, supported in a regular arc. -/
structure Edit (δ : 𝓡) (f g : 𝓡 → Plane) : Prop where
  reg : Regular g
  period : Function.Periodic g 1
  patch (s) :
    g =ᶠ[𝓝 s] f ∨
    OnArc δ s ∧ cmag (g s - f s) ≤ δ ∧ cmag (deriv g s - deriv f s) ≤ δ ∧
      VJet .poly (width 1) g s 1

/-- Neck loop scheduled to attain the given radius squared over two at height zero.
The last clause both guarantees a regular arc and permits editing the loop there. -/
structure Armed {b} (p : Avg.Program b) (r A T s₀ : 𝓡) (y : Loop) : Prop where
  time : T ∈ run
  scale : A ≼ₐ cexp (-T)
  loop : Geometry p r y
  center : y (T, s₀) = (A, 0)
  editable : ∃ δ ∈ Ioo (0 : 𝓡) 1, 1 ≼ₚ δ ∧
    (∀ s, OnArc δ s → 1 ≼ₐ (y (T, s)).1) ∧
    ∀ g, Edit δ (fun s => y (T, s)) g →
      ∃ y', Geometry p r y' ∧ ∀ s, y' (T, s) = g s

/-- Desired property of the autonomous mean polynomial, robust under averaging
at any high enough frequency. The target `A` may vary after the program is chosen. -/
def Successful {b} (r : 𝓡) (m : PolyB b 𝓡) : Prop :=
  ∀ {N : 𝓡}, 0 < N → clogN ^ 5 ≼ₐ N ^ 6 →
    ∀ {p : Avg.Program b}, Avg.Works p N 1 (fun _ => m) →
      ∀ A, 0 < A → A ≺ₚ 1 → ∃ T s₀ y, Armed p r A T s₀ y

end

open Zoom

def Replay [Zoom] {b} (r : ↑z[𝓡]) (m : ↑z[PolyB b 𝓡]) : Prop :=
  ∀ (r' : ↓z[𝓡]) (m' : ↓z[PolyB b 𝓡]),
    r ↡ r' → m ↡ m' → ↓z[Successful r' m']

/-- Success, even if we project parameters to a lesser scale.
We do not project flows; only the parameters need to descend. -/
def Replayable [sc : Scale] {b} (r : 𝓡) (m : PolyB b 𝓡) : Prop :=
  ∀ (s : Scale) (h : Ev i, s.n i ≤ sc.n i),
    letI : Zoom := ⟨sc, s, h⟩
    Replay r m

lemma Replayable.descend [Zoom] {b} {r : ↑z[𝓡]} {m : ↑z[PolyB b 𝓡]}
    {r' : ↓z[𝓡]} {m' : ↓z[PolyB b 𝓡]}
    (h : ↑z[Replayable r m]) (hr : r ↡ r') (hm : m ↡ m') :
    ↓z[Successful r' m'] :=
  h wee smaller r' m' hr hm

/-- Successful designs, with flexibility in the two highest weighted degrees of the
polynomial, for the guard construction. `r`, `δ` are small but non-infinitesimal. -/
class Theory : Prop where
  production [Scale] : ∃ r₀ ∈ Ioo (0 : 𝓡) 1, 1 ≼ₐ r₀ ∧
    ∀ r ∈ Ioc 0 r₀, 1 ≼ₐ r → ∀ b : ℕ, 200 ≤ b →
      ∃ δ ∈ Ioo (0 : 𝓡) 1, 1 ≼ₐ δ ∧
        ∀ (Z : Bin b 𝓡) (W : Bin (b - 1) 𝓡), cmag Z ≤ δ → cmag W ≤ δ →
          ∃ m : PolyB b 𝓡, Avg.Target (fun _ => m) 1 ∧ Replayable r m ∧
            m (Fin.last b) = Z ∧ m ⟨b - 1, by omega⟩ = W ∧ cmag m ≤ δ⁻¹

export Theory (production)

end HarmonicTransfer.Meridian.Neck

end

end OAI.MathematicalPhysics.NavierStokes
