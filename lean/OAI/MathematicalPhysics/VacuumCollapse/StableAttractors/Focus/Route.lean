module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Progress
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Job.Venue.SecondTailRig

/-!
# Routing operations

Interfaces to the exterior packet propagation in [V] K. Label traces are
on width 4w; amplitudes are supported much farther in. Phase traces are
matched up to width 2w. In particular no narrowing of solutions is needed
at successive steps. See `RouteAPI` for results.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus

set_option autoImplicit false

@[expose] public section
noncomputable section

open Veil ER Set
open Corner hiding Pt

variable {c : Source.Config} {j : Job c}

/-- Data on the space of ray labels, provided at each echo. -/
abbrev Tag (j : Job c) (E : Type) := j.Id → ℤ → Pt → E

namespace Job.Venue

variable (v : Venue j)

/-- Reference packet of a given width on the exterior. -/
def band (i : j.Id) (a : ℝ) := v.exterior ∩ (j.beam i).tube j.G a

def cutTime (i : j.Id) (B : Branch) : ℝ := j.tv i + B.sgn * v.half

/-- Label ↦ cut point, reference coordinates. -/
def cutPt (i : j.Id) (B : Branch) (x : Pt) :=
  (j.beam i).a.fire j.G x (v.cutTime i B)

/-- Record the cut data of an actual field. -/
def mark {E : Type} (B : Branch) (f : Pt → E) : Tag j E :=
  fun i n => f ∘ j.echo n ∘ v.cutPt i B

end Job.Venue

namespace Tag

variable {E : Type}

/-- Agreement on working width. -/
def Along (p q : Tag j E) : Prop :=
  ∀ i n, EqOn (p i n) (q i n) (Labels (j.beam i).o (2*j.w))

/-- Bounds through width 4w, for use as cut data. -/
structure Good [NormedAddCommGroup E] [NormedSpace ℝ E]
    (K : Scale) (late : Bool) (p : ℋ (Tag j E)) : Prop where
  smooth : Ev (∀ i n, COn ⊤ (p i n) (Labels (j.beam i).o (4*j.w)))
  bound (i : j.Id) (n : ℋ ℤ) (x : ℋ Pt)
      (_ : Ev (x ∈ Labels (j.beam i).o (4*j.w))) :
    K.g.Sym ⊤ (p i n) x 1 1
  beat : Ev (∀ i n,
    if late then n < 0 → EqOn (p i n) 0 (Labels (j.beam i).o (4*j.w))
    else EqOn (p i n) (p i 0) (Labels (j.beam i).o (4*j.w)))

/-- On width `4w`, data localized to every fixed aperture above `b`.
Widths (`Labels`): sup norm. Apertures (`cap`): chordal Euclidean for
the angular width. -/
def Tight [Zero E] (v : j.Venue) (b : ℝ) (p : ℋ (Tag j E)) : Prop :=
  ∀ a : ℝ, b < a → Ev (∀ i n, ∀ x ∈ Labels (j.beam i).o (4*j.w),
    p i n x ≠ 0 → x ∈ (v.hub i 0).cap a)

end Tag

/-- Cone transfer for propagating vertex data on one branch (at
nonzero duration). Given vertex value `z` in *absolute* duration
normalization, we get the amplitude itself. Indeed `Conic.RC`
propagates amplitude times signed duration, hence also amplitude
times absolute duration on either branch separately. -/
def Job.project (j : Job c) (i : j.Id) (x : Pt) (t : ℝ) (z : Ten ℂ) : Ten ℂ :=
  |t - x 0|⁻¹ • (Conic.RC (j.beam i).a j.base.ice j.base.pull x t).mulVec z

def Job.Venue.projectTag (v : j.Venue) (B : Branch) (p : Tag j (Ten ℂ)) : Tag j (Ten ℂ) :=
  fun i n x => j.project i x (v.cutTime i B) (p i n x)

namespace Job.Venue

variable (v : Venue j)

/-- Outgoing amplitude determined by `p`, incoming zero. -/
def Sent (p : Tag j (Ten ℂ)) (f : Pt → Ten ℂ) : Prop :=
  ∀ i n, ∀ x ∈ v.band i (4*j.w), f (j.echo n x) =
    if j.tv i < x 0 then
      j.project i ((j.beam i).dec x) (x 0) (p i n ((j.beam i).dec x))
    else 0

/-- Scalar transport equation, right-hand side `g`. -/
def PhaseRoute (f g : ScalF) : Prop :=
  ∀ i n, EqOn (eOp j i (f ∘ j.echo n)) (g ∘ j.echo n) (v.band i (2*j.w))

/-- Amplitude transport equation, right-hand side `g`. -/
def AmpRoute (f g : Pt → Ten ℂ) : Prop :=
  ∀ i n, EqOn (aOp j i (f ∘ j.echo n)) (g ∘ j.echo n) (v.band i (2*j.w))

end Job.Venue

/-- Unit estimates for transport sources at depth (extended by one)
bounded below. -/
structure Idle {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (v : j.Venue) (K : Scale) (late : Bool) (f : ℋ (Pt → E)) : Prop where
  smooth : Ev (COn ⊤ f v.exterior)
  beat : Ev (Scroll.Repeat v late f)
  bound (a : ℝ) (_ : 0 < a) (x : ℋ Pt)
      (_ : Ev (x ∈ v.exterior ∧ a ≤ j.ρ x)) :
    K.g.Sym ⊤ f x 1 1

/-- Incoming amplitude condition at a tone, for a candidate
amplitude (compare `World.Incident`). -/
def Tracks (s : Track j) (w : ℋ (World j)) (t : Tone) (f : ℋ (Pt → Ten ℂ)) : Prop :=
  Both s.K (fun G I (d : ℋ (Harp j × Logbook c × (Pt → Ten ℂ))) =>
    s.v.IncAmp G I s.e d.1 d.2.1 t d.2.2) (s.u, w.scroll.toLogbook, f)

namespace World
open Rows

/-- Exterior source for phase transport. Uses eikonal residual
(at mean harmonic). -/
def gapF (w : World j) (t : Tone) : ScalF :=
  fun x => -(coef t w.pen.eik x).re

/-- Exterior source for amplitude transport. Fourier-mode
normalization at nonzero harmonic. -/
def gapA (w : World j) (t : Tone) : Pt → Ten ℂ :=
  fun x => (-(Complex.I * (t.k : ℂ))⁻¹) • (fun l => coef t (w.pen.wave l) x)

end World

/-- Shared hypotheses for preparing both sources. -/
structure Routed (s : Track j) (w : ℋ (World j)) (z : Tick) : Prop where
  healthy : s.Healthy w
  reads (t : Tick) (_ : t ≤ z) : Ev (World.Reads s.r w t)
  dug (t : Tick) (_ : t ≤ z) : World.Dug s.K w t

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus
