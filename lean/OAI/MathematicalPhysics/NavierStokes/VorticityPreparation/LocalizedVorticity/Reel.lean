module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.Caps
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.ControlHypothesesForLensEstimates
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.StationProof
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.Basic

/-! # Renting rigs

A common payment and chamber budget, with rigs to request in local
coordinates. Margin width is controlled by a separate parameter; in
the minus chamber it can be significantly smaller than, e.g., the
packet spacing parameter. The local motion is synthesized without
knowledge of which cell scale will be used on that rig.

Through `ReelScale`, one may ask for any finitely many pocket laws,
available uniformly at every qualifying center, radius, bank scale and
badge (`ForReels.of_pockets`).
-/

open OAI.Analysis.Fourier.RectangularTorus OAI.Analysis.NormEstimates
open OAI.Analysis.VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

open Metric Set

namespace VorticityPreparation.LocalizedVorticity

open Analysis.AsymptoticField Lens
open scoped FastNormed FastVector

structure Reel where
  m : ℝ
  raw : R3 → ℝ → Rig

namespace Reel

variable (l : Reel)

abbrev seat (R : ℝ) : ℝ := R * l.m ^ 10
abbrev work (z : R3) (R : ℝ) : ℝ := l.seat R + 2 * ‖z‖ + 1

abbrev rig (c : Caps) (z : R3) (R : ℝ) : Rig :=
  let r := l.raw z R
  { r with
    pay := { r.pay with P := c.pay.P }
    seat := l.seat R
    work := l.work z R
    scope := l.m * R
    margin := l.m
    speed := c.N }

def Fits (c : Caps) (z : R3) (R : ℝ) : Prop :=
  1 ≤ R ∧ ‖z‖ + l.seat R < c.outer

/-- In local coordinates, the badge misses all copies of the work ball. -/
def Badge (c : Caps) (z : R3) (R : ℝ) (B : Set R3) : Prop :=
  ∀ x ∈ B, ∀ k, l.work z R < ‖x + perShift c.L k‖

structure Clears (c : Caps) (z : R3) (R E : ℝ) (B : Set R3) : Prop where
  fits : l.Fits c z R
  allows : c.Allows E
  badge : l.Badge c z R B

theorem Fits.clears {l : Reel} {c z R E} (h : l.Fits c z R) (he : c.Allows E) :
    l.Clears c z R E ∅ :=
  ⟨h, he, fun _ h => h.elim⟩

structure Good (c : Caps) : Prop where
  margin : l.m ∈ Icc 1 c.N
  outer : c.outer ≤ c.N
  shift {z R} (hf : l.Fits c z R) {s : MotionSchedule} :
    s.Performs (l.rig c z R).pay →
      (s.shifted z).Performs (c.seated (closedBall z (l.seat R)))
  fits : l.Fits c 0 1

end Reel

structure ReelScale [Scale] (c : RepresentativeSequence Caps)
    (l : RepresentativeSequence Reel) (a g s b : ℝ) : Prop
    extends CapsScale c where
  good : Ev i, (l i).Good (c i)
  pocket {z : RepresentativeSequence R3} {R E : RepresentativeSequence ℝ}
    {B : RepresentativeSequence (Set R3)} :
    (Ev i, (l i).Clears (c i) (z i) (R i) (E i) (B i)) →
    PocketScale (fun i => (c i).cell (E i) (B i))
      (fun i => (l i).rig (c i) (z i) (R i)) R a g s b

namespace ReelScale

variable [Scale] {c : RepresentativeSequence Caps}
  {l : RepresentativeSequence Reel} {a g s b : ℝ} (w : ReelScale c l a g s b)
include w

theorem center :
    PocketScale (fun i => (c i).cell (c i).E0) (fun i => (l i).rig (c i) 0 1)
      (fun _ => 1) a g s b := by
  apply w.pocket
  filter_upwards [w.good, w.core] with i hl hc using hl.fits.clears ⟨le_rfl, hc.E0.2⟩

theorem width : 0 < a := w.center.width

theorem growth : Grows fun i => (l i).m := w.center.margin

theorem margin_ge (r : ℝ) : Ev i, r ≤ (l i).m :=
  w.growth.tendsto.eventually (Filter.eventually_ge_atTop r)

end ReelScale

def ForReels (P : Caps → Reel → Prop) : Prop :=
  ∃ C : ℝ, 1 ≤ C ∧ ∀ [Scale] ⦃c l a g s b⦄,
    ReelScale c l a g s b → C * a ≤ g → Ev i, P (c i) (l i)

namespace ForReels

theorem good : ForReels (fun c l => l.Good c) :=
  ⟨1, le_rfl, by intro _ _ _ _ _ _ _ w _; exact w.good⟩

theorem margin (r : ℝ) : ForReels (fun _ l => r ≤ l.m) := by
  refine ⟨1, le_rfl, ?_⟩
  intro _ _ _ _ _ _ _ w _
  exact w.margin_ge r

theorem of_caps {P} (h : ForCaps P) : ForReels (fun c _ => P c) := by
  refine ⟨1, le_rfl, ?_⟩
  intro _ _ _ _ _ _ _ w _
  exact h w.toCapsScale

theorem of_pockets {P} (h : ForPockets P) :
    ForReels (fun c l => ∀ ⦃z R E B⦄, l.Clears c z R E B →
      P (c.cell E B) (l.rig c z R) R) := by
  obtain ⟨C, hC, h⟩ := h
  refine ⟨C, hC, ?_⟩
  intro _ _ _ _ _ _ _ w u
  nonstandard
  exact fun _ _ _ _ v => h (w.pocket v) u

theorem and {P Q} (hp : ForReels P) (hq : ForReels Q) :
    ForReels (fun c l => P c l ∧ Q c l) := by
  obtain ⟨A, hA, hp⟩ := hp
  obtain ⟨B, _, hq⟩ := hq
  refine ⟨max A B, hA.trans (le_max_left ..), ?_⟩
  intro _ _ _ _ _ _ _ w u
  rw [max_mul_of_nonneg _ _ w.width.le, max_le_iff] at u
  exact (hp w u.1).and (hq w u.2)

theorem mono {P Q} (hp : ForReels P) (h : ∀ c l, P c l → Q c l) : ForReels Q := by
  obtain ⟨A, hA, hp⟩ := hp
  refine ⟨A, hA, ?_⟩
  intro _ _ _ _ _ _ _ w u
  exact (hp w u).mono (fun _ => h _ _)

end ForReels
end VorticityPreparation.LocalizedVorticity

end

end OAI.MathematicalPhysics.NavierStokes
