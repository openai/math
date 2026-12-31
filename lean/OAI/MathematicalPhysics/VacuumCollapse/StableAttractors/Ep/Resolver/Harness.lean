module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Resolver.Stroke
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Resolver.Windup
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Accelerate

/-!
# Virtual stage estimates and chart transitions

A pair of `Rig`s drives the regular metric, frame and scale corrections
through the tuned draft. We follow this plot both on the reference stage
(all times) and on each birth's virtual stage (early through the slot and
slightly beyond the birth window of interest). Here we collect:

* smallness through jets, illumination, and exact behavior at plot center,
* transition maps that fit jet tests, also through comoving offsets
  with sufficiently large depth (below smaller depths the virtual
  displacement vanishes where needed),
* application to winding reels.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Resolver

set_option autoImplicit false
open scoped Accelerate
open Filter Topology

open Wedge ER Packet Cyl Function
variable [Epoch]

namespace Harness

/-- Stage-plot abbreviations (pointwise). -/
abbrev StagePlot := X 2 → Stage
abbrev StrokePath := X 2 → Stroke

section
variable [Cur]

abbrev refP (u : StrokePath) : StagePlot := fun q => (u q).reference
abbrev atB (u : StrokePath) (b : Birth) : StagePlot := fun q => (u q).stage b

/-- Stage transition, from source chart to target chart. -/
def swing (src tgt : StagePlot) (q : X 2) : X 4 → X 4 :=
  (tgt q).back ∘ (src q).chart

/-- Stage transition at comoving offset c. -/
def orbit (src tgt : StagePlot) (c : ℝ) (q : X 2) : X 4 → X 4 :=
  uncom focus rates c ∘ swing src tgt q ∘ com focus rates c

end

/-- Window in which we use the virtual stage. -/
def window (b : ℋ Birth) (t : ℋ ℝ) := K.Bd (0.04 * p) (b.d t)

/-- Parameter cap enlarged to compare with an independent frame. -/
def inflate (v : ℋ (X 2)) : ℋ (X 2) := pay (10 * p) • v

/-- Fair spacetime prices for chart transitions. -/
def fare (R r : ℋ ℝ) := K.g.Dom R r ∧ K.Bd (2 * p) r

section
variable (s : ℋ StagePlot) (t R : ℋ ℝ) (v : ℋ (X 2))

/-- Good estimates on this stage at one time: lit, with chart and inverse. -/
structure Present : Prop where
  lit : Lit s 0 t R v
  inv : Ev (∀ᶠ z in 𝓝 (0, t), ∀ x : X 4, x 0 = z.2 →
    ((s z.1).back ((s z.1).chart x) = x) ∧ ((s z.1).chart ((s z.1).back x) = x))
  fits {x : ℋ (X 4)} {r : ℋ ℝ} : Ev (x 0 = t) → ordinary.Dom (X.tail x) 1 → fare R r →
    K.g.Fits ⊤ (uncurry fun q => (s q).chart) (0, x)
        (Sum.elim (inflate v) (fun _ => r)) (fun _ => r) ∧
      K.g.Fits ⊤ (uncurry fun q => (s q).back) (0, x)
        (Sum.elim (inflate v) (fun _ => r)) (fun _ => r)

end

section
variable (src tgt : ℋ StagePlot) (t R : ℋ ℝ) (v : ℋ (X 2))

/-- Chart transition, also through fair anisotropic costs in comoving
coordinates, if the offset-scale depth not too small. -/
structure Transit : Prop where
  macroFits {x : ℋ (X 4)} : Ev (x 0 = t) → ordinary.Dom (X.tail x) 1 →
    K.g.Fits ⊤ (uncurry (swing src tgt)) (0, x)
      (Sum.elim v (fun _ => R)) (fun _ => R)
  offset (c : ℋ ℝ) {y cap : ℋ (X 4)} : Ev (y 0 = t) → K.Bd 0 (X.tail y) →
    ordinary.Dom (X.tail (com focus rates c y)) 1 →
    K.Bd 0 (depth rates c t) → K.Lo (-1.3 * p) (depth rates c t) →
    (∀ i, fare R (cap i)) →
    K.g.Fits ⊤ (uncurry (orbit src tgt c)) (0, y) (Sum.elim v cap) cap

end

variable (m : Mode) (pc : ℋ Pay) (u : ℋ StrokePath) (b : ℋ Birth) (t : ℋ ℝ)

/-- Virtual stage estimates at one time in window (includes exact agreement early). -/
structure VirtualTime : Prop where
  present : Present (atB u b) t m.cap (pc t)
  slots : K.g.Sym ⊤ (uncurry fun q => (atB u b q).slots - (refP u q).slots)
    (0, t) (Sum.elim (pc t) (fun _ => m.cap)) (pay (-0.0005))
  amp : K.g.Sym ⊤ (uncurry fun q => (atB u b q).amp - 1)
    (0, t) (Sum.elim (pc t) (fun _ => m.cap)) (pay (-0.005))
  early : K.Bd (-1.21 * p) (b.d t) →
    Ev (∀ᶠ z in 𝓝 (0, t), (atB u b z.1).slots z.2 = (refP u z.1).slots z.2)
  forward : Transit (refP u) (atB u b) t m.cap (pc t)
  backward : Transit (atB u b) (refP u) t m.cap (pc t)

/-- Virtual stage estimates for one birth:
* global (setting correction, potential, etc),
* exact agreement late,
* local throughout window from the infinite past.
-/
structure Virtual : Prop where
  frozen : Ev (∀ q, (atB u b q).fr.lam = 0 ∧ (atB u b q).fr.f = 0)
  potential : Ev (∀ q x, Reed.PotentialAt (atB u b q).fr.a x)
  settings (x : ℋ (X 4)) : K.g.Sym ⊤ (uncurry fun q => (atB u b q).fr.a - baseLoom.a)
    (0, x) (Sum.elim (pc (x 0)) (fun _ => m.cap)) (pay (-0.006))
  turn {t : ℋ ℝ} : K.Lo (-1.15 * p) (b.d t) →
    Ev (∀ᶠ r in 𝓝 t, ∀ q (x : X 4), x 0 = r →
      (atB u b q).g x = (u q).labB x ∧
      (atB u b q).fr.a x = (u q).law.base.a x)
  time {t : ℋ ℝ} : window b t → VirtualTime m pc u b t

/-- Reference and all virtual stages, over one plot. -/
structure Healthy : Prop where
  zero : Ev (u 0 = 0)
  plot : m.spool.Plot pc 0 (fun q => (u q).draft) (fun q => (u q).rawB)
  direct : m.spool.Direct pc 0 (fun q => (u q).draft) (fun q => (u q).rawB)
  bump (x : ℋ (X 4)) : K.g.Sym ⊤ (uncurry fun q => (u q).bump)
    (0, x) (Sum.elim (pc (x 0)) (fun _ => m.cap)) (pay (-0.006))
  aux (x : ℋ (X 4)) : K.g.Sym ⊤ (uncurry fun q => scaleAux (u q).M)
    (0, x) (Sum.elim (pc (x 0)) (fun _ => m.cap)) (pay (-0.006))
  pose (t : ℋ ℝ) : K.g.Sym ⊤ (uncurry fun q => (u q).draft.conf.pose - baseLoom.pose)
    (0, t) (Sum.elim (pc t) (fun _ => m.cap)) salt
  reference (t : ℋ ℝ) : Present (refP u) t m.cap (pc t)
  forward (t : ℋ ℝ) : Transit (fun _ => hearth) (refP u) t m.cap (inflate (pc t))
  backward (t : ℋ ℝ) : Transit (refP u) (fun _ => hearth) t m.cap (inflate (pc t))
  virtual (b : ℋ Birth) : Virtual m pc u b

end Harness

open Harness Winding

/-- Rigged plots have healthy stages; application to any one lens in the winder. -/
structure Tack : Prop where
  base : Ev ((0 : Stroke).reference = hearth ∧
    (∀ b, (0 : Stroke).stage b = hearth) ∧
    (0 : Stroke).labB = hearth.g)
  healthy {m : Mode} {pc : ℋ Pay} {s : ℋ Strokes} :
    Rigged m pc s → Healthy m pc s.atQ
  scene {m : Mode} {γ : ℋ ℝ} {u : ℋ Harness.StrokePath}
      {s : ℋ (X 2 → Shuttle)} {l : ℋ Kit.Lens} :
    Healthy m (cost γ) u →
    Ev (∀ q, (s q).center.pose = (u q).draft.conf.pose ∧
      (s q).center.a = (u q).law.base.a ∧ (s q).B = (u q).labB ∧
      (s q).stage l = (u q).stage (birth (bID l))) →
    Stitch.Funded (ticket l) (escrow γ l (Wharf.start l)) (fun q => (s q).msg l) →
    Scene s m.cap γ l

theorem Stroke.reference_chart [Cur] (s : Stroke) :
    s.reference.chart = s.draft.chart := Draft.chart_trim _

theorem Stroke.reference_back [Cur] (s : Stroke) :
    s.reference.back = s.draft.back := Draft.back_trim _

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Resolver
