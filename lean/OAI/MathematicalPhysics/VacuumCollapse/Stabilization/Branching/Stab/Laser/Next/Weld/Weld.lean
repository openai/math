module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Next.Edit
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.Cipher
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.Across
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Next.Weld

/-!
# Across charts in the laser continuation

This is the interface between two successive instances of `StageAPI`.
How do we get a WKB representative to start the second stage, from
a representative obtained at the first stage? Use the actual change of
variables on the WKB waves; it transfers the *evaluated* field exactly,
not just up to errors in high-frequency approximation.

We set this up between two suitable decks (`Crossing`). Along the overlap,
the matching is for:
* the beam,
* settings (so the local equations transform geometrically),
* the reference state,
* the column (a variation at the reference),
* the actual trace and its variation. Here we let an extra negligible
  correction have been done before switching — we pass from a first-stage
  state to a **sent** field `u`, then switch `u` into the second stage.

The representative transforms by `warp`, with results packaged in
`Crafted`. In particular:
* Stamp accuracy transfers: the error of the evaluated field relative
  to the trace, the residuals and the asymptotics.
* This works also for *increments* of representatives (`Deck.Twin`).
-/

set_option autoImplicit false
set_option genInjectivity false
set_option genSizeOf false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix
open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Laser
  SmoothBranching.Stab.Laser.Next

open Branching.Ha SmoothBranching.Ha SmoothBranching.WJ Branching.EAlg SmoothBranching.EAlg Branching.Ground SmoothBranching.Ground SmoothBranching.Ultra Set SmoothBranching.World
open scoped Topology Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed

sb_fix_matrix

/-! ## Representative transfer -/

/-- Dependent variable change; depends only on spatial coordinate. -/
def chart (p : V 3 × Ten ℝ) : Ten ℝ := pass (tx 0 p.1) p.2

/-- Transfer through the chart on values, still in the old spacetime coordinates. -/
def turn (K : ℝ) (r : Rep) : Rep :=
  (fun x => chart (sp (switchI x), r.g x),
   fun z => stepDiff chart (sp (switchI z.1), r.g z.1) K⁻¹ (0, r.amp z), r.φ)

/-- Switch only the spacetime coordinates. -/
def flip (r : Rep) : Rep :=
  (r.g ∘ switchF, fun z => r.amp (switchF z.1, z.2), r.φ ∘ switchF)

/-- Exact transfer on the belt. -/
def warp (K : ℝ) (r : Rep) : Rep := flip (turn K r)

/-! ## Two compatible decks -/

/-- Preimage in west coordinates, restricting to the chart belt. -/
def pullZone (A : Set Sp) : Set Sp :=
  {x | OnBelt (rad (sp x))} ∩ switchI ⁻¹' A

def lap (e : Deck) : Set Sp := pullZone e.collar

/-- We transfer certificates on all of the target collar. -/
structure Crossing (w e : Deck) (m j : ℕ) : Prop where
  west : ∃ q b, w.Firm q b ∧ m + W ≤ q
  east : ∃ q b, e.Firm q b
  levels : 2*j + 3 ≤ m
  radius (x : Sp) : x ∈ e.collar → radF (sp x) ∈ Ioo 0.123 0.133
  goes : MapsTo switchF e.collar w.active
  period : e.P = w.P
  width : EqOn e.beam.ρ (w.beam.ρ ∘ switchF) e.collar
  phase : EqOn e.beam.φ (w.beam.φ ∘ switchF) e.collar
  shrinking : w.rate = -1
  expanding : e.rate = 1
  compatible : Ha.Compatible w.setup e.setup
  quiet : w.setup.locus = ∅
  sliced (x : Sp) : x ∈ closure e.collar → Sliced (switched w.u x)
  reference : EqOn e.u.uncurry (across w.u).uncurry e.collar

/-! ## Certificates -/

abbrev Cert (w : Deck) (ω : Scale) (A : Set Sp) (n : ℕ) (p : Hy Request) (r : Hy Rep)
    (a : Hy Request) :=
  Accurate ω w.beam A n 1 a.2.uncurry (w.label ω.K p r - w.blank)

/-- Matching columns. -/
structure Link (w e : Deck) (m : ℕ) (a b : Hy Request) : Prop where
  bound : JB w.active m 1 a.2.uncurry
  col : Ev (EqOn b.2.uncurry (dAcross w.u a.2).uncurry e.collar)

/-- Sending a first-stage certified trace into the second stage. -/
structure Sends (w e : Deck) (m : ℕ) (ω : Scale) (p : Hy Request) (r : Hy Rep)
    (a : Hy Request) (u : Hy State) (q b : Hy Request) : Prop where
  cert : Cert w ω w.active m p r a
  link : Link w e m a b
  small : Negl ω (lap e) m (u - p.2).uncurry
  trace : Ev (EqOn q.2.uncurry (across u).uncurry e.collar)

structure Crafted (w e : Deck) (m j : ℕ) : Prop where
  echo {r : Rep} (h : Rep.Periodic w.active w.P r) (K : ℝ) :
    Rep.Periodic e.collar e.P (warp K r)
  rested {r : Rep} (h : w.Rested w.active r) (K : ℝ) :
    e.Rested e.collar (warp K r)
  cert {ω} {p : Hy Request} {r : Hy Rep} {a : Hy Request} {u : Hy State} {q b : Hy Request}
    (h : Sends w e m ω p r a u q b) :
    Cert e ω e.collar j q (warp ω.K r) b
  twin {ω} {p : Hy Request} {r : Hy Rep} {a : Hy Request} {u : Hy State} {q b : Hy Request}
    {s t c d : Hy Request} {v : Hy State}
    (h : Sends w e m ω p r a u q b)
    (hw : w.Twin ω w.active m p r s c)
    (link : Link w e m c d)
    (small : Negl ω (lap e) m (v - s.2).uncurry)
    (trace : Ev (EqOn t.2.uncurry (dAcross u v).uncurry e.collar)) :
    e.Twin ω e.collar j q (warp ω.K r) t d
  pair {ω} {p : Hy Request} {r : Hy Rep} {a : Hy Request} {r' : Hy Rep}
    (h : Cert w ω w.active m p r a)
    (ha : JB w.active m 1 a.2.uncurry)
    (diff : RepNegl ω w.active m (r' - r)) :
    RepNegl ω e.collar j (warp ω.K r' - warp ω.K r)

class API : Prop where
  cross {w e : Deck} {m j : ℕ} (h : Crossing w e m j) : Crafted w e m j

export API (cross)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Next.Weld
