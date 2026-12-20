module
public import OAI.NumberTheory.HeckeWeil.Flats.Press.Maps

/-! Exterior line updates. -/

set_option autoImplicit false
@[expose] public section
noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Flats.Press

open scoped Circuit Classical

namespace Turn

variable {c : Scale} {f : Format c} (t : Turn f)

/-- Pull, high lane and pack index for retrieving old lane. -/
@[oom_inline] abbrev RequestIndex := (t.Cells × t.g.C) × (Vec t.h × Vec t.k)

/-- Needed old lanes (sampling at low lane zero): tabulate mixer map. -/
def requests (p : t.Pat) (m : Bool) (i : t.Index) : t.RequestIndex → f.X :=
  let plan := p.plan m
  tabulate c (fun a : t.Index × t.Z => (t.mix a.1).get a.2) (fun z =>
    (i, (plan.pull z.1.1 z.1.2).2.1 + (z.2.1, 0), z.2.2))

@[wire_rule] lemma requests_gates :
    Gates (fun a : t.Pat × Bool × t.Index => t.requests a.1 a.2.1 a.2.2)
      (toll c ⌜200000⌝) := by
  unfold requests; wire; oom

/-- Public data gathered at pulls. -/
@[oom_inline] abbrev Parcel :=
  (t.Cells × t.g.C) →
    (Vec f.n → f.J → Line c.Outer (lo c)) × Layout t.g t.k f.D

/-- Gather old base lines and layout for each pull. -/
def parcel (s : f.Lines) (p : t.Pat) (m : Bool) : t.Parcel :=
  let plan := p.plan m
  batch (fun b : t.Boxes => (s b.1, p.layout b))
    (fun z => (plan.pull z.1 z.2).1)

@[wire_rule] lemma parcel_gates :
    Gates (fun a : f.Lines × t.Pat × Bool => t.parcel a.1 a.2.1 a.2.2)
      (toll c ⌜200000⌝) := by
  unfold parcel; wire; oom

/-- New line routing type. -/
@[oom_inline] abbrev NewLines := Lines c.Outer t.Cells t.Slots t.h (lo c)

/-- Suffices for forwarding lines. -/
def send (s : f.Lines) (p : t.Pat) (m : Bool) (i : t.Index) : t.NewLines :=
  let request := t.requests p m i
  let found := t.parcel s p m
  let plan := p.plan m
  fun b x a =>
    let d := found (b, a.1)
    if d.2.active a.2.1 ∧ d.2.body a.2.1 = (plan.pull b a.1).2.2 then
      let z := request ((b, a.1), x, a.2.1)
      let line := d.1 z.1 a.2.2
      line.map fun v => (v.1, v.2 + z.2)
    else none

lemma send_eq (s p m i) : t.send s p m i = p.nextLines m (t.mix i) s := rfl

@[wire_rule] lemma send_gates :
    Gates (fun a : f.Lines × t.Pat × Bool × t.Index => t.send a.1 a.2.1 a.2.2.1 a.2.2.2)
      (toll c ⌜210000⌝) := by
  -- avoid zeta reduction
  unfold send
  simp (config := { zeta := false }) only [Circuit.option_map]
  wire; oom

end OAI.NumberTheory.HeckeWeil.Flats.Press.Turn
