module

public import OAI.MathematicalPhysics.NewtonianGravity.Three.Plug.Inner
public import OAI.MathematicalPhysics.NewtonianGravity.Three.CGSpec
public import OAI.MathematicalPhysics.NewtonianGravity.Three.ProcessorSpec

/-!
# Gluing the processor

* `Socket`: given the controller (bottom program), specify exactly what
  mechanical realization of bottom ticks we need from §CF. In particular
  identify ports at the two hatch cuts, entering the machine at one and
  leaving at the other.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Three.Plug
open Filter Mask
open scoped FastCore

variable (D : Dim)

abbrev Row := ℕ × Setting D

abbrev Ctl := Row D → Controller (Cmd D.d)

variable {D} (S : Setup D) (k : Knobs)

/-- Settings context. Physical builds use sufficiently large size
index, correctly sized settings and the mass accuracy condition.
No microcode requirement until executing a digital program. -/
abbrev ctx := Setting.ctx S k

abbrev Good (c : Ctl D) :=
  Output (ctx S k) k Cmd.blank Cmd.hatch c

abbrev machine (c : Ctl D) :=
  CG.machine k Prod.fst c

abbrev Model :=
  Cal.Model D (ctx S k).l

abbrev Bottom (c : Ctl D) :=
  CG.Bottom D (ctx S k).l (machine k c)

/-- State at which to cut. Enter at the last hatch of the journal
(beginning-of-tick port), leave at the first (arrival port). -/
def hatch (c : Ctl D) (side : Side) (i : Row D) : State :=
  let j := (c i).journal
  j.snap (bif side then j.first else j.last)

section
variable {S k} {c : Ctl D} (hc : Good S k c)
include hc

theorem hatch_ok (side : Side) : ∀ᶠ i in (ctx S k).l,
    (machine k c i).Valid (hatch c side i) ∧ (machine k c i).emit (hatch c side i) = .hatch := by
  filter_upwards [hc.ok] with i hi
  have j := hi.journal
  cases side
  · exact ⟨j.valid _ j.last_lt.le, j.at_last⟩
  · exact ⟨j.valid _ (j.first_le.trans j.last_lt.le), j.at_first⟩

end

def spot {S k} {c : Ctl D} (b : Bottom S k c) (side : Side)
    (i : Row D) (w : State) : D.NPhase → D.State :=
  (bif side then b.arrived else b.src) (i, w)

def asDock (d : D.Dock) (side : Side) (i : Row D) (s : NBScale D)
    (x : D.NPhase) : D.State :=
  d i.1 i.2 side ((s.w x.1, s.energy x.1), s.base x.1, k.h i.1 • x.2)

open Asymptotics in
/-- Requirements for plugging in a realization of the controller. -/
structure Socket (j : ℝ) (c : Ctl D) (d : D.Dock) (M : Model S k) (b : Bottom S k c) : Prop where
  model : M.Accurate (ctx S k) k
  precise : NBScale.Precise (ctx S k) M.nb
  nb : M.nb = fun i => S.nb j k i.1 i.2
  rad : M.rad =Θ[(ctx S k).l] (fun i => scaleL i.1 ^ (-k.b) * k.h i.1)
  bottom : b.Good (ctx S k) k M
  cost : ∀ᶠ i in (ctx S k).l, b.cost i ≤ scaleL i.1 ^ (50 * k.A)
  dock (side) : ∀ᶠ i in (ctx S k).l, ∀ x : D.NPhase, x.1.q = k.qPhys i.1 →
    spot b side i (hatch c side i) x = asDock k d side i (M.nb i) x
  port (side) (w : Row D → State) (hw : ∀ᶠ i in (ctx S k).l, (machine k c i).Valid (w i)) :
    Mech.PortOK M.nb M.sFun (k.qPhys ∘ Prod.fst)
      (fun i => scaleL i.1 ^ (-1 + 50 * k.A)) (fun i => spot b side i (w i)) (ctx S k).l
  smooth (side) (w : Row D → State) (hw : ∀ᶠ i in (ctx S k).l, (machine k c i).Valid (w i))
      (x : D.NPhase) (hx : x ∈ D.phaseDom) :
    AEst (ctx S k).l (fun _ => x) 1
      (fun i p => spot b side i (w i) (((k.qPhys i.1, p.1.data), p.1.spin), p.2))
      (fun i => scaleL i.1 ^ (2 : ℝ))

end OAI.MathematicalPhysics.NewtonianGravity.Three.Plug

/-!
## Processor contract

There is a single good controller for which **any** realization
satisfying `Socket` can be plugged in, giving the processor
conclusions of §T and the hatch interface of §CK.2.
-/

namespace OAI.MathematicalPhysics.NewtonianGravity.Three.Plug
open Filter

variable {D : Dim} (S : Setup D) (k : Knobs)

def Works (c : Ctl D) : Prop :=
  ∀ (V : Virtual D), VirtualFor k V →
    ∀ j, 0 < j → ∀ d M b, Socket S k j c d M b →
      ∃ mc ch bus proc f,
        ChartsSpec S k j mc ch ∧ BusDecode S k j mc bus ∧
        RunsDigital S k j mc V ch bus proc ∧ InnerSpec S k j d ch f

def Contract : Prop :=
  ∀ D, ∀ᶠ k in hierarchy, ∀ S : Setup D,
    ∃ c, Good S k c ∧ Works S k c

end OAI.MathematicalPhysics.NewtonianGravity.Three.Plug
