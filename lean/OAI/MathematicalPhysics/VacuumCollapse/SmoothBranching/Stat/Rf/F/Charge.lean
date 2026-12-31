module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.F.Base

/-!
# Physical meaning of the outputs (Rf2)

With explicit background, evaluate the geometric residuals on the field
perturbed by `l, h` (lower and higher slots). These give charges split into
two groups according to the order after taking the weighting into account.
Also evaluate the auxiliary potential RHS, incremental flux, and force.

We include all background derivatives in this evaluation, and the supplied
**spatial** derivatives of the increments, but no **temporal** derivatives
of the increments. Those will be supplied by the solved evolution.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.F

set_option autoImplicit false

@[expose] public section

noncomputable section

open scoped Extensions.Matrix

open scoped ContDiff Topology Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

open CEFE Micro
open scoped FastFD

/-! ## Charge components -/

def Mid.dl (m : Mid) := m.1
def Mid.h (m : Mid) := m.2

def Out₁.E (p : Out₁) := p.1
set_option linter.dupNamespace false in
def Out₁.F (p : Out₁) := p.2.1
def Out₁.potential (p : Out₁) := p.2.2.1
def Out₁.flux (p : Out₁) := p.2.2.2

def Out₀.G (r : Out₀) := r.1
def Out₀.ea (r : Out₀) := r.2.1.1
def Out₀.hp (r : Out₀) := r.2.1.2
def Out₀.force (r : Out₀) := r.2.2

/-! ## Charge evaluation -/

namespace Backdrop

variable (b : Backdrop) (r : Response)

def actualRequest (m : Mid) : Request :=
  (b.B, fun i => (m.dl i).potential, b.aux 0 + m.h.momentum)

def actual (l : Low) (m : Mid) : V 4 × Current :=
  r (b.cof + l.cof) (b.actualRequest m)

def forcing (u : Split) (Y : Current) : V 4 :=
  consError u.I u.A Y (traceTerm b u Y) 0

end Backdrop

def partialIncr (dl : Sp3 Low) (t : TopSlot) : SplitD :=
  ofPartials (join 0 (fun i => fieldSplit (dl i) (t i)))

def charge (r : Response) (b : Backdrop) (d : SplitD) (l : Low) (m : Mid)
    (t : TopSlot) : Out₁ × Out₀ :=
  let u := b.perturb l m.h
  let a := b.actual r l m
  let z := u.res (d + partialIncr m.dl t) a.2
  ((z.E, z.F, a.1, a.2 - b.aux),
    (z.G, extractBoth u.cof z.H, b.forcing u a.2 - b.forcing b.bg.toSplit b.aux))

namespace Canvas

variable (c : Canvas) (r : Response)

def bgD := splitD (fun z => (c.bg z).toSplit)

def chargeAt (z : V 4) (u : In₁) :=
  charge r (c.base z) (c.bgD z) u.1.1 u.1.2 u.2

end Canvas

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.F
