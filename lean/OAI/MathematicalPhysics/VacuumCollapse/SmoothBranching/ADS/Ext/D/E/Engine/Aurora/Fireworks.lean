module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Aurora.Anchor

/-!
# Additional scans for variation of a wage tag

Work on a particular job and date; raise one tag in proportion
to the head. These scans are on external families: we need not
impose them on the fields as such, nor run the timeline any
differently. The slowness condition here is via polynomial
approximation.

We also specify the crucial conditions for using this scan through
the evaluation of leg components on the windows. The shift multiplies
through the view entries by slow changes, not requiring them exactly
unchanged through a tag sweep. Conversely, the cost of changing
between leg and slot demodulation *is* invariant.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Aurora

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Place

variable [Request] [Design] [Forecast] [Zoom]
variable {b : Book} {j : Jar b}

open scoped Classical

/-- Scan settings. Variation is vertical in digit space; no slot motion. -/
structure Fuse (m : Menu) where
  rail : Rail
  job : Job m
  date : Date m
  tag : Tag

namespace Fuse
variable {m : Menu} (f : Fuse m)

/-- Raise a single tag; the shear will multiply this by the head. -/
def bump (t : K) (job : Job m) (tag : Tag) : K :=
  if job = f.job ∧ tag = f.tag then t else 0

/-- Shift E, not G. -/
def shift (t : K) (l : Ticket m) : Ticket m :=
  (Code.shift f.date .head (f.bump t) l.1, l.2)

section
variable (f : Fuse b.page) (s : Show j)

def scan (d : SeatPoint) : Scan b.page where
  wash := .car f.rail
  path _ := d
  turn := f.shift
  dye t l := s.dye d (f.shift t l)

def stem {a : Atlas b} (t : K) (k : Stem a) : Stem a :=
  (k.c, k.r, k.r.shift f.date .head (f.bump t k.job) k.x)

/-- Can run this scan. -/
structure Ready : Prop where
  order : f.job.date ≤ f.date
  ahead : s.program.count ≤ f.date.val + 1
  root_cut : f.job.kind = .cut → 0 < f.date.val
  int ⦃t⦄ : t ∈ f.rail.set → IntK t
  wage : f.rail.wage ≤ b.i 2

end

end Fuse

/-- Cost through a speaking stem, translating leg to slot phase. -/
def Show.fee (s : Show j) (d : SeatPoint) (k : Stem j.a) : KC :=
  s.dye d k.word * KC.phase (j.a.note k.c k.r k.x (j.beat d) (j.here k.c d))

structure Fuse.Lit (f : Fuse b.page) (s : Show j) (v : Vignette j) : Prop where
  fee ⦃d k t⦄ : s.Speaks d k → s.Speaks d (f.stem t k) →
    s.fee d (f.stem t k) = s.fee d k
  view (d k) : ∃ p, Pixelwise p f.rail.ok ∧
    ∀ t ∈ f.rail.set, s.Speaks d (f.stem t k) → v.view d.2.2 (f.stem t k).code = p t

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Aurora
