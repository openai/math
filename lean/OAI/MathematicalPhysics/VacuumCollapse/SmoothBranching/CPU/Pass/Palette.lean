module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.PassWired
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.RibbonTicket
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Code.CPUModelSlots
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.TrialExec

/-!
# Leading matrices and sensors

Interface between bridge passages and the leading-order polarization
programming (Ci4, Co). This describes focused integral-slip trials,
with no assumptions on calendar scheduling.

For each passage we ask for an *ideal* matrix, whose action on helicities
is invertible-diagonal. At a pair of passages bracketing
a dark sensor we also use the shared transverse derivative at the junction;
this gives a second matrix with a similar polarization rule.
`glint` is the pair of helicity transmission factors of the ideal matrix.

We ask for comparisons with `Ink.jet`, including its dependence on
the normalized smooth field. At leading order the passage picks up
a scalar phase variation (we indicate just its constant and linear terms);
the pair also picks up a sensor term due to transverse differentiation.

Finally we require *separation*: at a polarizer, traversing its two
alternatives must give a nondegenerate helicity response (`split`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Pass

set_option autoImplicit false
@[expose] public section
noncomputable section

open Ultra Feas Param Stab Code
open scoped Matrix.Norms.Elementwise

@[upar_def] def paintGain : Hy ℝ := 0.01 / Λ

def socketFlag [Bench] [Stock] [Flags] [UIdx] (t : Trial) (x : Hb.Socket) : PolFlag :=
  Flags.flag (factory t.req) x.cord

def glint [Bench] [Stock] [Flags] [Paint] [UIdx] (t : Trial) (p : Span) : Fin 2 → ℂ :=
  ttDiag (socketFlag t p.src) (socketFlag t p.dst) (Paint.ideal t p)

def inkPhase [Paint] [UIdx] (t : Trial) (p : Span) (i : ℤ) (m : Fld) : ℂ :=
  1 + Complex.I * Paint.act t p i m

variable [Built]

/-- Pair datum for a sensor: measured across two successive passage kernels
by taking a derivative with respect to their shared endpoint. -/
def pairJet [Ink] [UIdx] (t : Trial) (g : Gate) (j i : ℤ) (m : Fld) : Proc :=
  let l := layout.sensorLeft g
  let r := layout.sensorRight g
  Ink.jet t r i m {.src 1} * Ink.jet t l j m 0 +
    Ink.jet t r i m 0 * Ink.jet t l j m {.dst 1}

/-- Leading formula for `pairJet`, with the sensor contribution. -/
def pairLead [Paint] [UIdx] (t : Trial) (g : Gate) (j i : ℤ) (m : Fld) : Proc :=
  let l := layout.sensorLeft g
  let r := layout.sensorRight g
  (inkPhase t l j m * inkPhase t r i m) •
    (Paint.pair t g +
      (Complex.I * Paint.sensor t g i m) • (Paint.ideal t r * Paint.ideal t l))

variable [Cal.Device] [Cal.Program]

def Dark [Scale] (t : Hy Trial) (g : Hy Gate) : Prop :=
  Ev (g ∈ layout.gates ∧ layout.dark g) ∧ Wired t g.bank

local notation "ly" => Budget.level YY

class PaletteOK [Bench] [Stock] [Flags] [Paint] [Ink] : Prop where
  polar [Scale] {t : Hy Trial} {p : Hy Span} : InkSlot t p →
    Ev (Polar (socketFlag t p.src) (socketFlag t p.dst) (Paint.ideal t p))
  ideal [Scale] {t : Hy Trial} {p : Hy Span} : InkSlot t p →
    ‖Paint.ideal t p‖ ≲[ly] 1
  tt [Scale] {t : Hy Trial} {p : Hy Span} : InkSlot t p → ∀ k : Hy (Fin 2),
    ‖glint t p k‖ ≐[ly] 1
  leading [Scale] {t : Hy Trial} {p : Hy Span} : InkSlot t p →
    ∀ (i : Hy ℤ) {m : Hy Fld}, ReadCost 0 m →
    ‖Ink.jet t p i m 0 - inkPhase t p i m • Paint.ideal t p‖ ≲[sub] hh ^ paintGain
  act [Scale] {t : Hy Trial} {p : Hy Span} : InkSlot t p →
    ∀ (i : Hy ℤ) {m : Hy Fld} {a : Hy ℝ}, ReadCost a m → Paint.act t p i m ≲[sub] hh ^ a
  act_smul [Scale] {t : Hy Trial} {p : Hy Span} : InkSlot t p →
    Ev (∀ i (c : ℝ) m, Paint.act t p i (c • m) = c * Paint.act t p i m)
  stable [Scale] {t u : Hy Trial} {p : Hy Span} : InkSlot t p → InkSlot u p →
    Ev (t.Twist u (hh ^ (0.98 : ℝ))) →
    ‖Paint.ideal t p - Paint.ideal u p‖ ≲[sub] hh ^ (0.1 : ℝ)
  ideal_comp [Session] {q : Precision} {W : Work} {t : Var Trial} {p : Hy Span} :
    Trial.Feasible q W t → (∀ [Point], Active W → InkSlot t p) →
    Comp (plan q) W (Paint.ideal t p)
  split [Scale] {t : Hy Trial} {g : Hy Gate} :
    Ev (g ∈ layout.emitters) → Wired t g.outBank →
    ∀ j : Hy (Fin 2),
    ‖let k := fun b => glint t (polarLeft g j b) * glint t (polarRight g j b)
     k false 0 * k true 1 - k true 0 * k false 1‖ ≐[ly] 1
  pair_polar [Scale] {t : Hy Trial} {g : Hy Gate} : Dark t g →
    Ev (Polar (socketFlag t (layout.sensorLeft g).src)
      (socketFlag t (layout.sensorRight g).dst) (Paint.pair t g))
  pair [Scale] {t : Hy Trial} {g : Hy Gate} : Dark t g → ‖Paint.pair t g‖ ≲[sub] 1
  pair_leading [Scale] {t : Hy Trial} {g : Hy Gate} : Dark t g →
    ∀ {j i : Hy ℤ}, Ev ((j : ℝ) + t.N g.bank = i) →
    ∀ {m : Hy Fld}, ReadCost (0.4 * ι) m →
    ‖pairJet t g j i m - pairLead t g j i m‖ ≲[sub] hh ^ (0.8 * ι)
  sensor [Scale] {t : Hy Trial} {g : Hy Gate} : Dark t g →
    ∀ (i : Hy ℤ) {m : Hy Fld} {a : Hy ℝ}, ReadCost a m → Paint.sensor t g i m ≲[sub] hh ^ a
  sensor_smul [Scale] {t : Hy Trial} {g : Hy Gate} : Dark t g →
    Ev (∀ i (c : ℝ) m, Paint.sensor t g i (c • m) = c * Paint.sensor t g i m)
  pair_stable [Scale] {t u : Hy Trial} {g : Hy Gate} : Dark t g → Dark u g →
    Ev (t.Twist u (hh ^ (0.98 : ℝ))) →
    ‖Paint.pair t g - Paint.pair u g‖ ≲[sub] hh ^ (0.1 : ℝ)
  pair_comp [Session] {q : Precision} {W : Work} {t : Var Trial} {g : Hy Gate} :
    Trial.Feasible q W t → (∀ [Point], Active W → Dark t g) →
    Comp (plan q) W (Paint.pair t g)

namespace InkSlot
export PaletteOK (polar ideal tt leading act act_smul stable)
end InkSlot

namespace Dark
export PaletteOK (pair_polar pair pair_leading sensor sensor_smul pair_stable)
end Dark

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Pass
