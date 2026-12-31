module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Bridge.Defs

/-!
# Replay launch specifications

* Geometry at the annual red stations
* Price and singularities of sending fields
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Bridge

set_option autoImplicit false
@[expose] public section
noncomputable section

open Ultra Param Weyl Cal Low
open scoped Matrix.Norms.Elementwise

/-- Coordinates are polynomial in space in the construction.
Bounds for coordinates are for the spatial components
(the time is absolute, not necessarily moderate even when alive). -/
structure RedMap [Scale] (F : Hy (V 4 → V 4)) : Prop where
  time : Ev (∀ x, F x 0 = x 0)
  pos {x : Hy (V 4)} : Lim ‖sp x‖ → Lim ‖sp (F x)‖
  jet {x : Hy (V 4)} :
    Lim ‖sp x‖ → Jet (giant 1252) 0 0 (fun y => sp (F y)) x
  space (t : Hy ℝ) {y : Hy (V 3)} :
    Lim ‖y‖ → Typed 0 0 (fun z => sp (F (tx t z))) y

structure OnRed [RedRead] [Scale] (s : Hy Plate) : Prop where
  chart : RedMap (RedRead.chart s)
  unchart : RedMap (RedRead.unchart s)
  left : Ev (Function.LeftInverse (RedRead.unchart s) (RedRead.chart s))
  right : Ev (Function.LeftInverse (RedRead.chart s) (RedRead.unchart s))
  cut {y : Hy (V 3)} : Lim ‖y‖ → Typed 0 0 (RedRead.cut s) y
  cut_one {y : Hy (V 3)} : Mic 0 0 y → Ev (RedRead.cut s y = 1)
  mixed (t : Hy ℝ) : RedRead.mixed s t ≐[Budget.level YY] 1
  mixed_jet (t : Hy ℝ) : Jet (giant 1252) 0 0 (RedRead.mixed s) t

structure AgreesRed [RedRead] [Scale] (s z : Hy Plate) : Prop where
  chart {x : Hy (V 4)} :
    Lim ‖sp x‖ → ‖RedRead.chart s x - RedRead.chart z x‖ ≺[powb] 1
  unchart {x : Hy (V 4)} :
    Lim ‖sp x‖ → ‖RedRead.unchart s x - RedRead.unchart z x‖ ≺[powb] 1
  cut {y : Hy (V 3)} :
    Lim ‖y‖ → RedRead.cut s y - RedRead.cut z y ≺[powb] 1
  mixed (t : Hy ℝ) : RedRead.mixed s t - RedRead.mixed z t ≺[powb] 1

class RedOK [Device] [RedRead] : Prop where
  geom [Scale] {s : Hy Plate} : AlivePlate s → OnRed s
  agrees [Scale] {s z : Hy Plate} :
    AlivePlate s → AlivePlate z → Ev (cal.Adj s z) → AgreesRed s z

variable [Device] [Playback]

class Pitch : Prop where
  exp [Scale] {i p : Hy ℤ} :
    AliveStack i → Ev (p ∈ pages (dest i)) → ∃ q : Hy ℝ, PageExp i p q
  window [Scale] {i p : Hy ℤ} {q : Hy ℝ} :
    AliveStack i → Ev (p ∈ pages (dest i)) → PageExp i p q →
      Ev (q ∈ Set.Icc (1 - 1.03 * δ) (1 - 0.97 * δ))
  page [Scale] {i p : Hy ℤ} {q t : Hy ℝ} :
    AliveStack i → PageExp i p q → Lim (t - start i) →
      pageK i p t ≐[sub] hh ^ (-q)
  amplitude [Scale] {s : Hy Plate} {k q : Hy ℝ} :
    AlivePlate s → Ev (0 < k) → k ≐[sub] hh ^ (-q) → Ev (q ∈ Set.Icc 0 1) →
      k ^ (-(rates s).m) ≲[sub] hh ^ (q * S - 12) ∧
      hh ^ (q * S + 12) ≲[sub] k ^ (-(rates s).m)

variable [RedRead] [Low.Program] [Pulse]
structure Solo [Scale] (f : Hy Fld) (x : Hy (V 4)) (q : Hy ℝ) : Prop where
  continuous : Ev (ContinuousAt f x)
  value : ‖f x‖ ≲[sub] hh ^ (q * S - 100)
  absent {k : Hy (V 4)} {a r : Hy ℝ} :
    Std YY a → FoundR 0 f x k a → Freq (sp k) r → Ev (r ≤ q)

structure Sending [Scale] (n : Hy Fld) (x : Hy (V 4)) : Prop where
  continuous : Ev (ContinuousAt (launch n) x)
  value : ‖launch n x‖ ≲[sub] hh ^ (0.999 * (S : ℝ))
  pin : (¬‖launch n x‖ ≺[powb] 1) →
    ∃ (i : Hy ℤ) (l : Hy Lane), Job i l ∧ Mic ρ (Pulse.mark i l) x
  at_job {i : Hy ℤ} {l : Hy Lane} :
    Job i l → Mic 0 (Pulse.mark i l) x →
      Ev (launch n x = ∑ p ∈ pages (dest i), source i l p n x)
  solo {i : Hy ℤ} {l : Hy Lane} {p : Hy ℤ} {q : Hy ℝ} :
    Job i l → Ev (p ∈ pages (dest i)) → PageExp i p q →
      Solo (source i l p n) x q

class Sent : Prop where
  sends [Scale] {n : Hy Fld} {x : Hy (V 4)} :
    DiskJet kReader 0 0 n → InCh x → Sending n x
  /-- Rewrite a single sending contribution in the column's origin.
  Compare the packet profile calculation of Cl. -/
  formula [Scale] {i : Hy ℤ} {l : Hy Lane} {p : Hy ℤ} :
    Job i l → Ev (p ∈ pages (dest i)) →
    Ev (∀ (n : Fld) (x : V 4),
      let s := cal.labelStack i
      let t := x 0
      let y := sp (RedRead.unchart s x)
      let t₀ := origin i
      source i l p n x =
        ((RedRead.cut s y * vol s (cal.time p - t)) *
          (RedRead.mixed s t * lam s (t₀ - t))) •
          ((Dz * (Pulse.nom i l t + Pulse.var i l n t)).act
            (Weyl.dilate (shift s (cal.time p - t₀)) (scalar i l p))
            ((rates s).dil (t₀ - t) * y)))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Bridge
