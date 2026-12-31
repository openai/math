module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Write.Glow
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Spec.Pilot
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Weyl.Vertical
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Write.Listen
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Spec.Ports
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Spec.Calculus

/-!
# Writer terminal compilation

Cr2–4. These contracts are stages of
the compilation. They concern the 4 slots of a write job; each
signal has been sent from an earlier gate (itself with 4 slots).
Conjugation is already applied on slots 2, 3 (zero-based).

* Brushes: recipe as tagged polynomials, leading amplitudes;
  computable without knowing the low program.
* Palette: with that program, profiles determining the tags.
* Glow: individual waves for replay, realized through
  spectral synthesis. Match the compiled recipe.

This last match is on a core (including a lower bound on the
emission coordinate). All comparisons here need only values.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Write

set_option autoImplicit false

@[expose] public section

noncomputable section

open Ultra Param Cal Code Spec Low EAlg Feas Quad Tagged
open Micro (cis)
open scoped ContDiff ComplexConjugate

class Brushes where
  paint : Hy (ℤ → Lane → Fld → Fin 4 → Quad.Cell)

class Palette where
  tint : Hy (ℤ → Lane → ℤ → Harm → ℝ → ℂ)

export Brushes (paint)
export Palette (tint)

variable [Device]

/-- Leading unsigned scale at sensed slot. -/
def dye [Meter] [Shapes] : Hy (ℤ → Lane → Fld → ℂ) :=
  fun k l m => ((h k ^ ι : ℝ) : ℂ) * (Complex.I * ratio * listen k l m)

/-- Leading signed amplitudes; argument `r` for the potentially
darkened slot. -/
def paintHead [WriterMap] [Pilot] [Ink] : Hy (ℤ → Lane → ℂ → Fin 4 → SymIx → ℂ) :=
  fun k l r i c =>
    let v := tagVec (cal.write k) ⟨jobGate k l, i⟩ c
    if i = 0 then ink k l * v else if i = 1 then r * v else conj v

class BrushesOK [WriterMap] [Pilot] [Ink] [Meter] [Shapes] [Brushes] : Prop where
  quality [Scale] {k : Hy ℤ} {l : Hy Lane} : Job k l →
    ∀ {m : Hy Fld}, ReadCost 0 m → ∀ (i : Fin 4) (c : SymIx),
      Quality driverLvl {i} 0 (paint k l m i c)
  poly [Scale] {k : Hy ℤ} {l : Hy Lane} : Job k l → ReadPoly (paint k l)
  approx [Scale] {k : Hy ℤ} {l : Hy Lane} : Job k l →
    ∀ {m : Hy Fld}, ReadCost (0.4 * ι) m → ∀ (i : Fin 4) (c : SymIx),
      let r : Hy ℂ := if l.2.isSome then dye k l m else 1
      Quality driverLvl {i} ((if l.2.isSome ∧ i = 1 then 1.5 else 0.1) * ι)
        (paint k l m i c - fun _ z => paintHead k l r i c * z i 0)

class BrushesExec [Brushes] : Prop where
  exec [Session] {W : Work} {k : Var ℤ} {b : Hy Bool} {s : Hy ℕ} :
    WriteHere W k b s → ∀ {l : Hy Lane}, Ev (l ∈ lanes laneN laneR) →
      ∀ {m : Var Fld}, ReadExec .low W (start k) m →
        ∀ (i : Fin 4) (c : SymIx),
          RunsP driverLvl (plan .low) W (paint k l m i c)

variable [WriterMap] [Ribbons]

section
open Stab
variable [Bench] [Stock] [Annual] [Colors] [Playback] [Low.Program]

/-- Density after longitudinal Fourier transform `vertHat`. -/
def density : Hy (ℤ → Lane → ℤ → ℝ → V 2 → ℂ) :=
  fun k l p t Y =>
    let d := h k * K k l p
    let a := (jobCanvas k l).a
    let z := rates (cal.labelStack k)
    let Δ := cal.time p - gateTime k l
    let angles := fun i : Fin 2 => z.dil Δ i.succ * Y i
    ((|a| / (2 * Real.pi * d) : ℝ) : ℂ) *
      Weyl.vertHat (scalar k l p) (tx (a*t/d) angles) ()

class PaletteOK [Angular] [Palette] : Prop where
  tag [Scale] {k : Hy ℤ} {l : Hy Lane} : Job k l →
    ∀ {p : Hy ℤ}, Ev (p ∈ pages (dest k)) →
    ∀ {n : Hy Harm}, Ev (n ∈ harmonics k) →
      Ev (ContDiff ℝ ∞ (tint k l p n)) ∧
      (∀ {t : Hy ℝ}, Ev (tint k l p n t ≠ 0) → t ≐[sub] h k * K k l p) ∧
      ∀ t : Hy ℝ, Typed (1.02 * α) (-18) (tint k l p n) t
  synthesis [Scale] {k : Hy ℤ} {l : Hy Lane} : Job k l →
    ∀ {p : Hy ℤ}, Ev (p ∈ pages (dest k)) →
    ∀ (t : Hy ℝ) {Y : Hy (V 2)}, Ev (‖Y‖ ≤ 2) →
      ‖(∑ n ∈ harmonics k, cis (freq n ⬝ᵥ (Y + offset k l t)) * tint k l p n t) -
        density k l p t Y‖ ≺[powb] 1

end

section
omit [Device] [WriterMap] [Ribbons]

/-- Temporal cutoff used for the slots after slot zero. -/
def wheel : ℝ → ℂ := Spec.win

lemma wheel_one {x : ℝ} (h : |x| ≤ 1) : wheel x = 1 := win_one h
lemma wheel_zero {x : ℝ} (h : 2 ≤ |x|) : wheel x = 0 := win_zero h
lemma wheel_smooth : ContDiff ℝ ∞ wheel := win_smooth

end

variable [Clock]

structure Swatch [Scale] (k : Hy ℤ) (l : Hy Lane) (n : Hy Harm)
    (i : Fin 4) (f : Hy CFld) : Prop where
  ch : Ch 1 (-20) f
  patch {x : Hy (V 4)} : Ev (f x ≠ 0) → Mic σ0 (gateMark k l) x
  typed (x : Hy (V 4)) : Typed 1 (-20) f x
  demod (x : Hy (V 4)) : Typed 0.8 (-20)
    (fun y => cis (-(Hb.sign i * Q k n *
      (inFace (jobGate k l) (cal.write k) i).phase y / h k)) • f y) x

variable [Glow]

class GlowOK [Playback] : Prop where
  first [Scale] {k : Hy ℤ} {l : Hy Lane} : Job k l →
    ∀ {r : Hy Fld}, ValidN r →
    ∀ {p : Hy ℤ}, Ev (p ∈ pages (dest k)) →
    ∀ {n : Hy Harm}, Ev (n ∈ harmonics k) →
      Swatch k l n 0 (first k l r p n) ∧
      ∀ {x : Hy (V 4)}, Ev (first k l r p n x ≠ 0) →
        (inFace (jobGate k l) (cal.write k) 0).phase x ≐[sub] h k * K k l p
  rest [Scale] {k : Hy ℤ} {l : Hy Lane} : Job k l →
    ∀ {r : Hy Fld}, ValidN r →
    ∀ {i : Fin 4}, i ≠ 0 →
    ∀ {n : Hy Harm}, Ev (n ∈ harmonics k) →
      Swatch k l n i (rest k l r i n) ∧
      ∀ {x : Hy (V 4)}, Ev (rest k l r i n x ≠ 0) →
        (inFace (jobGate k l) (cal.write k) i).phase x ≲[sub] hh ^ (0.89 * δ)

section

open Stab
variable [Bench] [Stock] [Annual] [Colors] [Palette]

/-- Actual assignment for tags. The argument is relative to gate mark. -/
def paintTags : Hy (ℤ → Lane → ℤ → Harm → V 4 → Tags) :=
  fun k l p n X i j =>
    let w := jobCanvas k l
    if i = 0 then
      (((h k ^ (3 * α)) ^ j : ℝ) : ℂ) * iteratedDeriv j (tint k l p n) (w.T X)
    else iteratedDeriv j wheel (w.U i X / h k ^ (0.9 * δ))

class TraceOK [Angular] [Brushes] : Prop where
  approx [Scale] {k : Hy ℤ} {l : Hy Lane} : Job k l →
    ∀ {r : Hy Fld}, ValidN r →
    ∀ {p : Hy ℤ}, Ev (p ∈ pages (dest k)) →
    ∀ {n : Hy Harm}, Ev (n ∈ harmonics k) →
    ∀ (i : Fin 4) (c : SymIx) {X : Hy (V 4)},
      let w : Hy Canvas := jobCanvas k l
      ‖X‖ ≲[sub] hh ^ (0.86 * δ) →
      w.V X ≲[sub] hh ^ (0.06 : ℝ) →
      hh ^ (1.1 * δ) ≲[sub] w.T X →
      ‖leaf k l r p (fun _ => n) i (gateMark k l + X) c -
          cis (w.carrier (h k) (tilt k l) (ell k l n) i X) *
            (if i = 0 then (w.T X : ℂ)^2 else 1) *
            paint k l (rd k l r) i c
              (w.vars (h k) (ell k l n) X) (paintTags k l p n X)‖ ≲[sub]
        hh ^ (2 * (A : ℝ))

end

class GlowMid [Built] [Annual] [Cabinet] [Schedule] [RunsModel] [Playback] : Prop where
  mid [Scale] {k : Hy ℤ} {l : Hy Lane} : Job k l →
    ∀ {r : Hy Fld}, ValidN r →
    ∀ {x : Hy (V 4)}, Mic σ0 (gateMark k l) x →
    ∀ (i : Fin 4) {b : Hy ℝ},
      EnvTag i ((inFace (jobGate k l) (cal.write k) i).phase x) b →
      ‖orient (mid (jobGate k l) (cal.write k) r) i x - castLight k l r i x‖ ≲[sub]
        hh ^ (1.90 * (A : ℝ) + b)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Write
