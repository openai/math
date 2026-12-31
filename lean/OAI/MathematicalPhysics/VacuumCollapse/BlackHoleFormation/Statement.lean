module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Experiment.Valid
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.LawHeadline
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Power
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.ADM

/-!
# Formation, concealment, and readings (Paper VI)

* `FormationAndConcealment` gives VI.A.
* `MeasuringConcealment` gives VI.B (includes A).
* `ReadingsTheorem` includes both, with the fixed-observations experiments
  of §1.4. The law here includes the highlighted results on exact thresholds and
  paired clocks, the interval spectrum, and the crossing experiment.

All straight families in these statements already include the pulse strength
conclusion — on the very segments with the two thresholds and (for B and
`ReadingsTheorem`) all the laws.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation

set_option autoImplicit false

@[expose] public section
noncomputable section
open SmoothBranching
open Set Filter
open scoped Topology

def Experiment.levels (e : Experiment) (y : V 3) : ℝ × ℝ := (e.B y, e.C y)

/-- A family. Amplitude runs over an interval, with three further coordinates
for steering; the disk of the headlines sits in the *central horizontal*
two-plane. -/
structure Family where
  l : ℝ
  ρ : ℝ
  U : Set SNews
  book : NewsBook
  series : SNews → Experiment

namespace Family
variable (F : Family)

def ball : Set (V 3) := Metric.ball 0 F.ρ
def block : Set (ℝ × V 3) := Ioo F.l 1 ×ˢ F.ball

/-- Allowed background parameters; in straight mode this is a full neighborhood
of zero. For coordinates one restricts to an appropriate complement. -/
def pages (mode : Mode) : Set SNews := F.U ∩ F.book.work mode

/-- Central section, for open interval × disk × codimension-three coordinates
as in VI.A-B. We can use any disk inside this horizontal slice. -/
def Central : Prop :=
  ∀ D : Set (V 2), D.Nonempty → IsOpen D → MapsTo (tx 0) D F.ball →
    ∃ G : Submodule ℝ SNews,
      IsClosed (G : Set SNews) ∧ Nonempty ((SNews ⧸ G) ≃ₗ[ℝ] ℝ × V 2) ∧
      NewsCoordinates (fun x => F.book.f x.1 (x.2.1, tx 0 x.2.2))
        ((F.U ∩ G) ×ˢ Ioo F.l 1 ×ˢ D) univ

/-- Coordinate, geometric and pulse strength conclusions. -/
structure Valid (j : ℕ) (G : Mat 4 4) (mode : Mode) {q : ℕ} (T : SNews →L[ℝ] V q) : Prop where
  interval : F.l < 1
  radius : 0 < F.ρ
  isOpen : IsOpen F.U
  zero : 0 ∈ F.U
  chart : F.book.Valid mode T F.block F.U
  central : mode = .line → F.Central
  phases : ∀ s ∈ F.pages mode,
    (F.series s).Valid j F.l F.ball (fun z => (F.book.f s z).val)
  /-- Thresholds are jointly continuous with one continuous steering derivative. -/
  regular : ∀ s ∈ F.pages mode,
    TendsCOn 1 (𝓝[F.pages mode] s) (fun t => (F.series t).levels) (F.series s).levels F.ball
  power : ∃ p, F.book.Powered mode p F.block F.U G ∧
    ∀ s ∈ F.pages mode, ∀ z ∈ F.block,
      let sol := (F.series s).sol z
      HasADM sol.g sol.R (p s z) (mode.fine s)

/-- All measurement laws, at every background, with common parameters. -/
def Laws (mode : Mode) (k : Law.Parameters) : Prop :=
  ∀ s ∈ F.pages mode, (F.series s).Law k F.l F.ball

end Family

/-- VI.A, with pulse strength. For the coordinates of A use `Valid.central`. -/
def FormationAndConcealment : Prop :=
  ∀ᶠ j : ℕ in atTop, ∃ F : Family, F.Valid j 1 .line (q := 0) 0

/-- VI.B (including A), with the clock and spectrum theorems. -/
def MeasuringConcealment : Prop :=
  ∀ᶠ j : ℕ in atTop, ∃ F : Family, F.Valid j 1 .line (q := 0) 0 ∧ ∃ k, F.Laws .line k

/-- The combined reading theorem. For each sufficiently large j we do both the
straight-segment and the fixed-flux curved experiments with any given finite
list of linear measurements. -/
def ReadingsTheorem : Prop :=
  ∃ c > 0, ∀ᶠ j : ℕ in atTop, ∃ k : Law.Parameters, k.profile.Rated j c ∧
    ∀ G, NP.Alt.Sphere.Frame G → ∀ mode (q : ℕ) (T : SNews →L[ℝ] V q),
      ∃ F : Family, F.Valid j G mode T ∧ F.Laws mode k

lemma MeasuringConcealment.formationAndConcealment (h : MeasuringConcealment) :
    FormationAndConcealment :=
  h.mono fun _ => Exists.imp fun _ => And.left

open SmoothBranching.NP.Alt.Sphere in
lemma ReadingsTheorem.measuringConcealment (h : ReadingsTheorem) : MeasuringConcealment := by
  obtain ⟨_, _, h⟩ := h
  filter_upwards [h] with j hj
  obtain ⟨k, _, h⟩ := hj
  obtain ⟨F, hv, hl⟩ := h 1 ⟨by simp [pull], by simp [factor, ray]⟩ .line 0 0
  exact ⟨F, hv, k, hl⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation
