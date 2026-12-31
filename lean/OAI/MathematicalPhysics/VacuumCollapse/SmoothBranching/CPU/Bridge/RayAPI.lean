module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Bridge.PacketJets
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Bridge.ShellAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Annual
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.DrumTuned

/-!
# Reading off messages at a station (Cl2–4)

These contracts tie replay to the stationary equation and its
linearization. They include:

* Taylor/indicial approximation for a packet;
* a homogeneity equation for the integral words across the replay band;
* reading off the true amplitude, in an exact (not smoothed)
  decomposition keeping a tail of very small amplitude. In this
  decomposition we can work locally near any point.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Bridge

set_option autoImplicit false
@[expose] public section
noncomputable section

open Ultra Param Weyl Cal Low
open scoped Matrix.Norms.Elementwise

variable [Device] [Playback] [RedRead]

/-- Decomposition packet. C is the full nominal amplitude and D is
its variation (not including operating directly on a varied tape).
Aperture motion is handled separately by the `V` term. -/
def overlay :
    Hy (Plate → Book → (ℝ → Shell) → (ℝ → Shell) → (SmoothBranching.V 4 → ℝ) → ℤ → Fld) :=
  fun s bk C D V p x =>
    let T := cal.time p
    packet s T
      (fun t => cam s (T - t) (C t + D t) + cam s (T - t) (C t) * bk.pages p) (film s) x +
    V x • body s T (fun t => cam s (T - t) (C t)) (film s) x

attribute [irreducible] overlay

variable [Motor]

section
variable [Scale]

@[upar_def] def photoDepth : Hy ℕ := giant 1900
@[upar_def] def photoGain : Hy ℝ := giant 1240

structure Realization (s : Hy Plate) (bk : Hy Book) (v : Hy Low.Pair) (u : Hy Fld)
    (Y : Hy Fld) (C D : Hy (ℝ → Shell)) (shade : Hy (V 4 → ℝ)) (x : Hy (V 4)) : Prop where
  eqn : Ev (u x + v.1 x = Y x + ∑' p : ℤ, overlay s bk C D shade p x)
  continuous : Ev (ContinuousAt Y x ∧ ContinuousAt C (x 0) ∧ ContinuousAt D (x 0) ∧
    ContinuousAt shade x)
  floor : Jet (S + B + B/2) 0 (-(3 * b * B)) (fun z => Y (tx (x 0) z)) (sp x)
  costC : ‖C (x 0)‖ ≲[sub] 1
  costD : ‖D (x 0)‖ ≲[sub] 1
  depth : Ev ((C (x 0)).depth ≤ photoDepth ∧ (D (x 0)).depth ≤ photoDepth)
  highC : Ev ((C (x 0) - Motor.center s (x 0)).On (high s photoGain))
  highD : Ev ((D (x 0) - v.2 (x 0)).On (high s photoGain))
  shade_sp : Typed 0 0 (fun z => shade (tx (x 0) z)) (sp x)
  shade_vanish : Mic 0 0 (feet s x) → Ev (shade x = 0)

/-- What we can read from the stationary ray. -/
structure RayAt (c : Hy ℝ) (s : Hy Plate) (bk : Hy Book) (v : Hy Low.Pair) (u : Hy Fld)
    (wave : Hy (V 4 → WJ.LC EAlg.SymIx ℝ)) : Prop where
  support {t : Hy ℝ} : NearTime c t → Ev ((v.2 t).On (high s (-1)))
  homogeneous {t T q : Hy ℝ} : NearTime c t →
    Band s T t q → Std YY q → Ev (b ≤ q) →
    ‖induce s T (symbols s v.1) (head s T v) t‖ ≲[sub] hh ^ (1.97 * (A : ℝ))
  pde {x : Hy (V 4)} {T q : Hy ℝ} {P : Hy (ℝ → Shell)} : InCh x → NearTime c (x 0) →
    Band s T (x 0) q → Std YY q → Ev (b ≤ q) →
    (∀ t : Hy ℝ, Mic 0 (x 0) t →
      Ev ((P t).depth ≤ giant 1274) ∧ Jet 2 0 (-200) P t) →
      ‖(wave x).resid (WJ.j2 (packet s T P (film s)) x)
        - signal s T (induce s T (symbols s v.1) P) (film s) x‖
        ≲[sub] hh ^ (q * S + 2 * A)
  photo {x : Hy (V 4)} : InCh x → NearTime c (x 0) →
    ∃ (Y : Hy Fld) (C D : Hy (ℝ → Shell)) (shade : Hy (V 4 → ℝ)),
      ∀ z : Hy (V 4), Mic 0 x z → Realization s bk v u Y C D shade z

end

class Ray [Stab.Bench] [Stab.Scope] [Stab.Stock] [Annual] : Prop where
  read [Scale] {c : Hy ℝ} {R : Hy Fld} {bk : Hy Book} :
    Alive c → Force A R → BookOk c bk →
    let v : Hy Low.Pair := play (focus c) R bk
    let tk := show Hy Stab.Station from ticket (focus c)
    (∀ t : Hy ℝ, NearTime c t → PairRead t (A - 100) v) →
    RayAt c (focus c) bk v (uT tk) (linT tk + dlinT tk v.1)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Bridge
