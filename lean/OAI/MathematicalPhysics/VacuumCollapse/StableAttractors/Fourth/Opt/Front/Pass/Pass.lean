module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Opt.Front.Office

/-!
# From a cleared tape to an optical charting venue

Protocol between tape geometry and panel estimates. `Readable`
certifies a site in outer coordinates. In non-dummy use:
wherever the placement of a venue point is seen (covered by some
tape), the **assigned** tape applies; at focus we even have estimates
on the read function in a neighborhood. Includes center-line calibration and
stencil room. Much less is required at a dummy site.

This, with the ledger and graph assembly, suffices to run the
through-ribbon procedure of `Office`. In particular, one asking
for the graph move doesn't need any further verification relating
their straight chart to the tape, besides matching and estimates
already specified in the office protocol.

See `PassAPI`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Opt.Front.Pass

set_option autoImplicit false

@[expose] public section
noncomputable section

open Ep (K shutter)
open scoped Accelerate
open Set ER Ribbon Kit

variable [Epoch]

section
variable [Cur] (R : Region) (j : Task)

/-- Within shutter distance of a tape, in outer coordinates. -/
def near (a : ℝ) (q : X 4) :=
  ∃ z : X 4, dist z q ≤ shutter ∧ j.place a z ∈ R.seen

/-- Width to reserve around shutter, based on proposed chart.
For non-dummy test `near` on whole service domain, not just target. -/
def width (a : ℝ) (dummy : Bool) (s : Shape) : ℝ :=
  if dummy then shutter else
  sSup (insert shutter {m | ∃ x ∈ s.dom, near R j a (s.q x) ∧ m = |x 0|})

variable (v : Site)

/-- Read assigned tape coordinates (label, transverse pair, tick)
of point q in outer coordinates, going via cylinder and master. -/
def read (q : X 4) :=
  (R.tapes v.lens).back (R.master (j.place v.a q) - (R.roster v.lens).offset)

/-- Clear of the tape's label and transverse edges. -/
def focus (q : X 4) : Prop :=
  |read R j v q 0| ≤ 7.2 * (R.roster v.lens).s.r ∧
    ‖xx (read R j v q)‖ ≤ 0.95 * (R.roster v.lens).s.width

end

section
variable (R : Region) (j : Task) (v : ℋ Site)

/-- Transition estimates at a focused point. Includes a comparison:
at the label we're reading, the transverse tape distance controls
the distance to the axis ray (in powers, plus an `ℓ³` residual).
In a neighborhood, high estimates with isotropic soft costs;
the transverse coordinate readout has a tail-depth gain on derivatives
once a simple diagonal ramp is subtracted. -/
structure Aperture (q : ℋ (X 4)) : Prop where
  attention :
    K.g.Dom (X.tail q - (v.ray (read R j v q 0) (q 0)).1)
      (‖xx (read R j v q)‖ + v.ℓ ^ 3)
  jac : K.g.Dom (jac (read R j v) q) 1
  high :
    ∃ diag : ℋ (X 2), K.g.Dom diag 1 ∧
      ∀ z : ℋ (X 4), Ev (dist z q ≤ (Real.sqrt (light R))⁻¹) →
        K.g.Sym ⊤ (read R j v) z (fun _ => light R) 1 ∧
        K.g.Drift ⊤ (fun x => xx (read R j v x) - diag * X.tail (X.tail x)) z
          (fun _ => light R) (j.d v.a (q 0) ^ (0.6 : ℝ))

/-- For macro crossings at a tape point with tick very small.
Columns 3 (tick), 0 (label) of the inverse of the read Jacobian
are calibrated to ruling and fan. -/
structure AtBend (q : ℋ (X 4)) : Prop where
  point : K.g.Dom (q - v.lens.pt) shutter
  fan : ∃ M : ℋ (Mat 4),
    Ev (M.mm (jac (read R j v) q) = Mat.one _) ∧ K.g.Dom M 1 ∧
    K.Mag 0 (M 0 3) ∧ K.Mag 0 (M 0 0) ∧ Ev (0 < M 0 0) ∧
    K.g.Dom (M.tp 3 - M 0 3 •
      Ray.event 1 (Ray.rhs Ep.stationI 0 v.lens.t v.lens.z)) shutter ∧
    ∃ θ : ℋ ℝ, Ev (θ ∈ Icc 0 1) ∧
      K.g.Dom (M.tp 0 - M 0 0 • Ray.event 1
        (Ray.rhs Ep.stationI 0 v.lens.t (Cast.fan v.lens θ).z)) shutter

/-- At a point seen: the assigned tape applies; tape depth and chart
depth parameter comparable in powers; extra tests at focus or near bend. -/
structure Spotted (q : ℋ (X 4)) : Prop where
  tape :
    Ev (let w := read R j v q
        let c := R.roster v.lens
        v.active = true ∧ v.lens.Ok ∧ v.ℓ = c.s.ℓ ∧ w ∈ c.box ∧
        w 3 ∈ Ioo c.s.lo (c.hi - c.s.width) ∧
        R.roster.place R.tapes v.lens w = R.master (j.place v.a q))
  depth :
    let d : ℋ ℝ := (R.roster v.lens).s.d (read R j v q 3)
    K.g.Dom d (j.d v.a (q 0)) ∧ K.g.Dom (j.d v.a (q 0)) d
  focused : Ev (focus R j v q) → Aperture R j v q
  bend : Ev (|read R j v q 3| < shutter ^ 20) →
    j ≠ .short ∧ R = .interior ∧
      (j = .crossing → AtBend R j v q)

/-- At a venue point in non-dummy use:

* Good for use of installation formulas (`Region.visible` etc.).
* Seeing even after negligible displacement in cylinder implies
  `near`; this in turn requires proximity to the zero-label ray.
* On an active axis (`innerRange`), the readout detects label, zero transverse
  coordinate, and label covector (all to negligible errors).
* At a point seen, the `Spotted` data. -/
structure Clear (q : ℋ (X 4)) : Prop where
  ambient :
    Ev (let y := j.place v.a q
        y ∈ R.visible ∧ R.projects y ∧
        CAt ⊤ R.master y ∧ (jac R.master y).det ≠ 0 ∧
        (y ∉ R.seen → q ∈ _root_.interior {z | j.place v.a z ∉ R.seen}))
  master :
    let y : ℋ (X 4) := j.place v.a q
    K.g.Sym ⊤ (jac R.master) y (fun _ => 1) 1 ∧
    K.g.Sym ⊤ (fun z => (jac R.master z).inv) y (fun _ => 1) 1
  stencil (p : ℋ (X 4)) : K.Negl (p - j.place v.a q) →
    Ev (p ∈ R.seen) → Ev (near R j v.a q)
  centered : Ev (near R j v.a q) →
    Ev (v.active = true) ∧
      K.g.Dom (X.tail q - (v.ray 0 (q 0)).1) shutter
  contact_test (u : ℋ ℝ) : Ev (v.active = true) → Ev (innerRange u) →
    K.Negl (X.tail q - (v.ray u (q 0)).1) →
      K.Negl (read R j v q 0 - u) ∧ K.Negl (xx (read R j v q)) ∧
      ∀ w : ℋ (X 4), K.g.Dom w 1 →
        K.Negl (fderiv ℝ (read R j v) q w 0 + contact v u (q 0) w)
  record : Ev (j.place v.a q ∈ R.seen) → Spotted R j v q

/-- Clearance and width protocol. -/
structure Readable (V : ℋ (Set (X 4))) : Prop extends Quality v where
  width : Ev (v.width = Pass.width R j v.a v.dummy)
  crossing : j = .crossing → Ev (v.dummy = false) → Ev v.lens.Ok
  permit (q : ℋ (X 4)) : Ev (q ∈ V) → Permit R j v.a q
  clear (q : ℋ (X 4)) : Ev (q ∈ V) → Ev (v.dummy = false) → Clear R j v q

end

/-- Through-ribbon assembly principle. -/
def Through : Prop :=
  ∀ (R : Region) (j : Task) (o : Office R j), Valid o →
    ∀ (v : ℋ Site) (V : ℋ (Set (X 4))), Readable R j v V → Venue o v V

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Opt.Front.Pass
