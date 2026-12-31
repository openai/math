module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondTailHistory
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.SecondStationGood
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondRawPlays

/-!
# The interior gain step in the wedge upgrade

Nominal low station sequence; observations over a past-open time interval;
on interior the bad scale is the depth in the active band and 1 elsewhere.
We gain regularity of the lab solutions "crude" (all orders at inverse bad
scale cost). Hence smooth through the lower barrier with full control there,
and smooth through all boundaries off-axis, using retarded extensions.

See `LoftCuts` for geometry of gain and `LoftAPI` for the main
results (`Loft.Good.nonlinear`, `linear`, `aux`).
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tail

set_option autoImplicit false

open Filter Topology

open Wedge Cyl ER Set Aug

/-- One wedge gain problem. The hypotheses live on an NSA family
of solutions `p`, each with domain the moving diffeomorphic image
of a wedge (`D.wedge`). See `Nominal` for the convergence hypotheses
and the station data (`s` is the shared stationary reference). -/
structure Loft (c : Source.Config) where
  G : Gauge
  s : Station c
  D : ℋ Drum
  p : ℋ (Play c)

namespace Loft
variable {c : Source.Config} (B : Loft c)

abbrev b := B.s.v

/-- Standing hypotheses. -/
structure Good : Prop extends Nominal B.G B.s B.D B.p where
  station : B.s.Good

variable (I : ℋ (Set ℝ))

/-- Interior test in aligned coordinates. -/
def Open (y : ℋ (X 4)) : Prop := Ev (y 0 ∈ I ∧ y ∈ interior B.D.wedge)

/-- Closed-wedge punctured test. -/
def Closed (y : ℋ (X 4)) : Prop := Ev (y 0 ∈ I ∧ y ∈ B.D.wedge ∩ B.D.punct)

open Classical in
/-- Crude scale in aligned coordinates. The transition set is
`strip`, the closed portion of the active band within tail depth. -/
def depthBad (D : Drum) : X 4 → ℝ := D.strip.piecewise D.ρ fun _ => 1

open Classical in
theorem depthBand {D : Drum} {y : X 4} (hy : y ∈ D.strip) :
    depthBad D y = D.ρ y := piecewise_eq_of_mem _ _ _ hy

open Classical in
theorem depthOff {D : Drum} {y : X 4} (hy : y ∉ D.strip) :
    depthBad D y = 1 := piecewise_eq_of_notMem _ _ _ hy

/-- Crude scale on the given wedge. -/
def bad : ℋ (X 4 → ℝ) := depthBad B.D

/-- Core domain in lab. -/
def core : ℋ (Set (X 4)) := B.p.phi '' B.D.core

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Exponent used for low spatial derivatives in cusp estimates. -/
def k (c : Source.Config) := 80*c.r/100

variable (R : ℋ ℝ) (w : ℋ (ℝ → ℝ))

/-- Interior forcing hypothesis in aligned variables. -/
def Input (f : ℋ (X 4 → E)) : Prop :=
  ∀ y : ℋ (X 4), B.Open I y → B.G.Sym ⊤ f y (fun _ => R / B.bad y) (w (y 0))

/-- Preliminary bounds on the aligned cusp term. Note we cannot
assume smoothness of its time-only inputs. -/
structure Seam (T : ℋ TenF) : Prop where
  low (y : ℋ (X 4)) : B.Open I y → DataJet.First B.G (k c) T y 1 (w (y 0))
  high (y : ℋ (X 4)) : B.Open I y → DataJet.First B.G ⊤ T y (1 / B.bad y) (w (y 0))

/-- Envelope and stripe cost admissibility. -/
structure Prices : Prop where
  past : Ev (Past I)
  R : Ev (1 ≤ R)
  envelope : Envelope B.G B.b.κ I w

/-- Low run hypotheses, allowing speed variation too. -/
structure Line (u : ℋ (Feed ℝ)) (x : ℋ (Run c ℝ)) : Prop where
  lin : Ev (B.p.Lin I u x)
  slots (t : ℋ ℝ) (ht : Ev (t ∈ I)) : B.G.Sym c.W x.slots t 1 (w t)
  g (y : ℋ (X 4)) (hy : Ev (y ∈ B.p.lab I)) : B.G.Sym c.W x.g y 1 (w (y 0))
  snap (t : ℋ ℝ) (ht : Ev (t ∈ I)) :
    SnapBd B.G (workHi c) (B.p.slice t) (B.p.linSnap u x t).ofReal (w t)

/-- Low bounds for the auxiliary vector wave (constraint propagation). -/
def Aux (h : ℋ VecF) : Prop :=
  ∀ x : ℋ (X 4), Ev (x ∈ B.p.domain) →
    B.G.Sym (40*c.r/100 : ℕ) h x 1 (w (x 0))

/-- Additional base regularity input before linear and auxiliary gain. -/
structure Fresh : Prop where
  slots (t : ℋ ℝ) : B.G.Sym ⊤ B.p.slots t 1 1
  low (y : ℋ (X 4)) : B.Open univ y →
    B.G.Sym (k c + 20) B.p.g (B.p.phi y) 1 1
  high (y : ℋ (X 4)) : B.Open univ y → ∀ w : List (Fin 4), w.length ≤ 10 →
    B.G.Sym ⊤ (pds w B.p.g) (B.p.phi y) (fun _ => 1 / B.bad y) 1

variable [CompleteSpace E]

/-- Full-wedge extension. -/
def ext (h : ℋ (X 4 → E)) : ℋ (X 4 → E) := extend B.p.domain h

/-- Regular representative from core. -/
def rep (h : ℋ (X 4 → E)) : ℋ (X 4 → E) := extend B.core h

/-- Gain output for lab solution h. -/
structure Warm (h : ℋ (X 4 → E)) : Prop where
  crude (y : ℋ (X 4)) (hy : B.Open I y) :
    B.G.Sym ⊤ h (B.p.phi y) (fun _ => R / B.bad y) (w (y 0))
  smooth (y : ℋ (X 4)) (hy : B.Closed I y) : UCAt ⊤ (B.ext h) (B.p.phi y)
  rep (x : ℋ (X 4)) : Ev (x 0 ∈ I) →
    B.G.Sym ⊤ (B.rep h) x (fun _ => R) (w (x 0))

end Loft

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tail
