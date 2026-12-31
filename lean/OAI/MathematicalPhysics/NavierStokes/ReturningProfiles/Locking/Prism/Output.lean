module

public import OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Locking.Sec.Image
public import OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Locking.SecantChallenge
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.PhysicalCascade.Feeds

/-! # Snapshot and message regularity at session triples

Part of the §11 through-slot estimate. On the full challenges we
pay for the entire year range and actual message supplies.
-/

open OAI.MathematicalPhysics.NavierStokes.StableCascade
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.NormEstimates
open scoped OAI.Analysis.VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Locking.Prism

open Analysis.AsymptoticField StableCascade.PhysicalCascade StableCascade.Mesh StableCascade.Calendar
open scoped Analysis.VectorCalculus.FastVector

public section

wvariable Calendar Markers Almanac Command Swept Intake PoseLine Camera Telegraph

class Developed : Prop where
  good : Ev i, ∀ c : Challenge i, c.full = true → ∀ {a}, a ≤ maxAge →
    c.P.Movie i a (fun b => PhysicalCascade.movie (c.s b))

structure Projection {i : ℕ} (c : Challenge i) : Prop where
  movie {a} : a ≤ maxAge → c.P.Movie i a (fun b => PhysicalCascade.movie (c.s b))
  k {a j} : a < maxAge → Positive i j →
    c.P.Bill (high 949.2 i) (fun b => Telegraph.k (c.s b) a j)
  j {a j} : a < maxAge → Positive i j →
    c.P.Bill (high 949.2 i) (fun b => Telegraph.j (c.s b) a j)
  d {a j} : a < maxAge → Positive i j →
    c.P.Bill (high 949.2 i) (fun b => Telegraph.d (c.s b) a j)
  w {a j} : a < maxAge → Positive i j →
    c.P.Bill (high 949.2 i) (fun b => Telegraph.w (c.s b) a j)

class Projected : Prop where
  good : Ev i, ∀ c : Challenge i, c.full = true → Projection c

end

end OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Locking.Prism
