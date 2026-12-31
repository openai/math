module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.ArrayPairAPI
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Pulse.SingleSpec
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Dome

/-!
# Placing the array before cap termination

Interface for arrays from the singles (`Pulse.Singly`). We give the
continuous families with echo, the shape estimates, the pointwise
residual tests and the estimates where terminating. The arrays are:

* Weak: unmodified linear/quadratic combinations as in Mo2.
* Strong: delay the pulses as in Mm, given the macroscopic increment to
  which they should be added. The estimates include the variations in that
  increment used for the correction step, as in Mn.

We also package estimates on sums of the single
(pre-delay) **reduced** residuals (in the weak case, through
quadratic only, also using the notation F for that part). The
reduced residual is the gravity jump plus Z C applied to the
increment, always using the gauge operators defined at the original
background, even in the calculation over a macroscopic perturbation.

As in Xj, we only have the good residual estimates through
a collar beyond the latitude cap, and have additional estimates
for the C gauge itself in the collar band; further out we just have
a rougher estimate on the gravity jump and C. We don't cut the
fields further here. At termination one switches on **both**
the gauge and the stress within the band, so there is no need to
estimate the reduced residual beyond it.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section
open scoped Extensions.Matrix
open SmoothBranching SmoothBranching.Rig

open SmoothBranching.Rig.Zoom Bench SmoothBranching.Cyl SmoothBranching.Ultra Filter Set
open scoped Matrix Matrix.Norms.Elementwise
  SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed SmoothBranching.FastInstances.Elementwise Topology

sb_fix_matrix

open Branching.Rig.Pulse SmoothBranching.Rig.Pulse SmoothBranching.Render Optic

local notation "H" => EAlg.Ten ℝ

/-! ## Weak arrays -/

section

variable [Zoom] [Depth] [Bench]

/-- Through quadratic. -/
def weakField : Hy (Kit → Suite → Fans H) :=
  fun d s i =>
    let A := amp d i.1
    A • s.h₁ i + A ^ 2 • s.h₂ i

def weakF : Hy (Kit → Suite → Fans H) :=
  fun d s i =>
    let A := amp d i.1
    A • P d.g (pole d) (s.h₁ i) +
      A ^ 2 • (P d.g (pole d) (s.h₂ i) + quad d.g (s.h₁ i))

/-- Combination of the corresponding model slots. -/
def weakModel : Hy (Kit → Suite → ℕ → Fabric) :=
  fun d s j => Phase.quad (d.profile j) (s.k₂ j) (amp d j)

/-- Estimate used for H⁺: wool through one ordinary derivative. -/
structure WoolOne {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (d : Hy Kit) (A : Hy ℝ) (f : Hy (V 4 → E)) (x : Hy (V 4)) : Prop where
  jet : RawJet poly (A * wool d x) r f x
  rpd (i : Fin 4) : RawJet poly (A * wool d x) r (rpd i f) x

structure WeakVisit (d : Hy Kit) (s : Hy Suite) : Prop where
  mold : WeakMold d (weakField d s)
  inset : WeakInset d (weakField d s) (weakModel d s)
  zero : Ev (d.zero → weakField d s = 0 ∧ weakF d s = 0)
  residual {x : Hy (V 4)} (hx : Ev (x ≠ 0)) :
    RawJet poly (r ^ (2.5 : ℝ) * ledger d x) r
      (F d.g (pole d) (chorus (weakField d s)) - chorus (weakF d s)) x
  regular {x : Hy (V 4)} (hx : Ev (x ≠ 0)) (hl : Ev (lat x ≤ protect)) :
    WoolOne d (r ^ 2) (chorus (weakF d s)) x
  gauge {x : Hy (V 4)} (hx : Ev (x ≠ 0)) (hl : Ev (lat x ∈ Icc cap protect)) :
    WoolOne d (r ^ 2) (C d.g (pole d) (chorus (weakField d s))) x

structure WeakRun (a : Hy Lot) (s : Hy Songs) : Prop where
  visit {p : Hy Param} (hp : Ev (p ∈ a.K)) : WeakVisit (a.d p) (s.row p)
  fields : Carols a (fun p => weakField (a.d p) (s.row p))
  regular : Carols a (fun p => weakF (a.d p) (s.row p))

/-! ## Strong arrays -/

/-- Latitude through which we prove even the interaction estimates.
Leave space to use the single-pulse hypotheses (`protect`) at shifted points. -/
def stop : Hy ℝ := cap + (cap0 - cap) / 8

def strongF : Hy (Kit → Suite → Fans H) :=
  fun d s i => F d.g (pole d) (s.h i)

def strongModel : Hy (Kit → Keys → ℕ → Fabric) :=
  fun d k j => k (d.quiet j) (amp d j)

/-- A macroscopic increment for the nil response test. The two
variation parameters aren't scaled. We require joint jets at
parameter zero and don't impose echo. -/
def Canvas (v : Hy (Nil H)) : Prop :=
  ∀ x : Hy (V 4), Ev (x ≠ 0) → Joint subp r (rad x) v x

/-- Allowable macroscopic family. -/
structure Scroll (a : Hy Lot) (v : Hy (Param → Fabric)) : Prop where
  jet {p : Hy Param} (hp : Ev (p ∈ a.K)) {x : Hy (V 4)} (hx : Ev (x ≠ 0)) :
    RawJet subp r 1 (v p) x
  echo {p : Hy Param} (hp : Ev (p ∈ a.K)) : Ev (Echo period (v p))
  tracks (n : ℕ) : Ev (Tracks n a.K v)

/-- Reduced jump with macro increment. -/
def before : Hy (Kit → Fabric → Fabric → Fabric) :=
  fun d v h => grav (d.g + v + h) - grav (d.g + v) + gaugeZ (panelField d) (C d.g (pole d) h)

/-- Delaying at a single lot point: takes a macro field, returns the delayed array. -/
abbrev Relay := Fabric → Fans H

/-- Its action on nil tests. -/
abbrev answer (ρ : Relay) (v : Nil H) : Gusts H :=
  fun i t => ρ (v t) i

structure Response (d : Hy Kit) (k : Hy Keys) (s : Hy Suite)
    (v : Hy (Nil H)) (f : Hy (Gusts H)) : Prop where
  mold : NilMold d √b f
  inset : StrongInset d (fun i => f i 0) (strongModel d k)
  residual {x : Hy (V 4)} (hx : Ev (x ≠ 0)) (hl : Ev (lat x ≤ stop)) :
    AtScale poly x r (r ^ 2 * ledger d x)
      (fun t => before d (v t) (gust f t) - chorus (strongF d s))
  gauge {x : Hy (V 4)} (hx : Ev (x ≠ 0)) (hl : Ev (lat x ∈ Icc cap stop)) :
    AtScale poly x r (r ^ 2 * fee d x)
      (fun t => C d.g (pole d) (gust f t) - chorus s.dye)

structure StrongVisit (d : Hy Kit) (k : Hy Keys) (s : Hy Suite) (ρ : Hy Relay) : Prop where
  zero : Ev (d.zero → (∀ v, ρ v = 0) ∧ strongF d s = 0 ∧ s.dye = 0)
  tilt : Ev (∀ v z, Tilt period z v → Tilt period z (gust (answer ρ v)))
  response {v : Hy (Nil H)} (hv : Canvas v) :
    Response d k s v (answer ρ v)
  regular {x : Hy (V 4)} (hx : Ev (x ≠ 0)) (hl : Ev (lat x ≤ protect)) :
    RawJet subp r 1 (chorus (strongF d s)) x
  dye {x : Hy (V 4)} (hx : Ev (x ≠ 0)) :
    RawJet subp r 1 (chorus s.dye) x

structure StrongRun (a : Hy Lot) (s : Hy Songs) (ρ : Hy (Param → Relay)) : Prop where
  visit {p : Hy Param} (hp : Ev (p ∈ a.K)) :
    StrongVisit (a.d p) s.k (s.row p) (ρ p)
  regular : Carols a (fun p => strongF (a.d p) (s.row p))
  dye : Carols a (fun p => (s.row p).dye)
  fields {v : Hy (Param → Fabric)} (hv : Scroll a v) :
    Carols a (fun p => ρ p (v p))

omit [Bench] in
lemma Canvas.const {v : Hy Fabric}
    (hv : ∀ x : Hy (V 4), Ev (x ≠ 0) → RawJet subp r 1 v x) :
    Canvas (fun _ => v) := by
  intro x hx
  have h : Solo subp r (1 * rad x) v x := hv x hx
  simpa only [one_mul] using h.joint

lemma Scroll.const {a : Hy Lot} {v : Hy (Param → Fabric)}
    (hv : Scroll a v) {p : Hy Param} (hp : Ev (p ∈ a.K)) :
    Canvas (fun _ => v p) :=
  .const fun _ => hv.jet hp

omit [Bench] in
lemma canvas_zero : Canvas (fun _ => (0 : Fabric)) :=
  fun _ _ => .zero

/-! ## Collar estimates -/

/-- Cruder but also available beyond `protect`.
A first-derivative estimate on the metric field itself
is accessible via `NilMold.wool_first` and `Venue.high_wool`. -/
structure CrownJets (d : Hy Kit) (A : Hy ℝ) (v : Hy (Nil H))
    (f : Hy (Gusts H)) (x : Hy (V 4)) : Prop where
  gauge :
    AtScale poly x r (A * r)
      (fun t => C d.g (pole d) (gust f t))
  gravity :
    AtScale poly x r (A * r * fee d x)
      (fun t => grav (d.g + v t + gust f t) - grav (d.g + v t))

end

class DelayAPI : Prop where
  weakRun [Zoom] [Depth] [Bench] [Early] [Slow] [Deep] [Brief] (hw : weak = true)
      {a : Hy Lot} (ha : Sweep a) {s : Hy Songs} (hs : Singly a s) :
    WeakRun a s
  strongRun [Zoom] [Depth] [Bench] [Early] [Slow] [Deep] [Brief] (hw : weak = false)
      {a : Hy Lot} (ha : Sweep a) {s : Hy Songs} (hs : Singly a s) :
    ∃ ρ : Hy (Param → Relay), StrongRun a s ρ
  crown [Zoom] [Depth] [Bench] [Early] [Slow] [Deep] [Brief]
      {d : Hy Kit} (hd : Spot d) {A : Hy ℝ} (ha : A ≲[subp] √b)
      {v : Hy (Nil H)} (hv : Canvas v)
      {f : Hy (Gusts H)} (hf : NilMold d A f)
      {x : Hy (V 4)} (hx : Ev (x ≠ 0)) (hc : Ev (Crown x)) :
    CrownJets d A v f x

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Dome
