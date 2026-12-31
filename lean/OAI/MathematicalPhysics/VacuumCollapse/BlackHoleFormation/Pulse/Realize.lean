module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Old.Aim
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Old.LawBridgeAddress
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical.Route
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Ferry.PhysicalComes
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Optics.SelectQuad
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Power

/-!
# Realizing families by pulse insertion

This is the main interface exporting the pulse part of the argument.
It has quantifiers arranged for threshold selection. First we supply
templates, without committing to an old core. Here is the order:

* choose template
* slip in nonzero spin, still with common launch slab
* choose steering parameter tilt (affine slice)
* now choose old cores and aim targets, with some flexibility to first
  preview the addressing map
* we supply charts over real news, realizing that slice.

We need openness and regularity, but don't require a continuous canonical
choice of auxiliary presentation or of extensions. Instead we ask
for nearby constructions with a smoothness test when the background
is perturbed. This is enough for continuity of invariantly defined
quantities and C¹ dependence (in encoded parameters).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse

set_option autoImplicit false

@[expose] public section
noncomputable section

open Set Filter SmoothBranching.ADS _root_.Star SmoothBranching.ADS.Star Physical Optics SmoothBranching.Ultra
open scoped ContDiff Topology Matrix

namespace Realize
open SmoothBranching

variable {N : ℕ}

/-- Nearby choices with a smooth dependence test. We can take our
choices nearby at two backgrounds infinitesimally close to a given one;
on infinitesimally close parameter secants the first variations must
also agree at standard part. This lets geometric selection arguments
prove not just continuity of thresholds, but C¹ control in steering. -/
def Varies (k : ℕ) (W : Set SNews) (useRun : SNews → Optics.Run → Prop) : Prop :=
  ∀ s ∈ W, ∃ R, (∀ t ∈ W, useRun t (R t)) ∧ RegularRun k (𝓝[W] s) R (R s)

abbrev Permit := (Param → News) → (Param → V 4) → Prop → Optics.Run → Prop

/-- A book of realizations at fixed tolerances, together with permission
to use each run (we take this to be the geometric support certificate
below). -/
def Library (k : ℕ) (P : Prototype N) (u : Tilt N) (δ : ℝ) (G : Mat 4 4)
    (mode : Mode) {q : ℕ} (T : SNews →L[ℝ] V q) (permit : Permit) : Prop :=
  ∃ (C : NewsBook), ∃ U p, IsOpen U ∧ 0 ∈ U ∧
    C.Valid mode T params U ∧ C.Powered mode p params U G ∧
    Varies k (U ∩ C.work mode) (fun s R =>
      R.Near k P u δ ∧ R.Solo ∧ permit (fun z => (C.f s z).val) (p s) (mode.fine s) R)

/-- Certification of the geometric routes supporting a run.
We can place the family as soon as we have matching late solutions. -/
def Supports (D : Set Backdrop) (row : Row) (x : Old.Aim)
    (f : Param → News) (p : Param → V 4) (fine : Prop) (R : Optics.Run) : Prop :=
  ∃ a : Hearth, a.Valid ∧ a.c.lam = 0 ∧ row.reply a.c ∧
    x.Pins (a.b.addr a.f.G) ∧
    ∀ {l disk} {d : Param → Backdrop},
      Ioo l 1 ×ˢ disk ⊆ box 3 →
      (∀ z ∈ Ioo l 1 ×ˢ disk, d z ∈ D) →
      (∀ z ∈ Ioo l 1 ×ˢ disk, ∀ q ∈ Kerr.Cylinder, q 0 < 0.001 →
        (d z).g q = R.g z q) →
      ∃ B, Route a d l disk f R.toPatterns B ∧
        ∀ z ∈ Ioo l 1 ×ˢ disk, (B z).Comes (p z) fine

def Families (D : Set Backdrop) (k : ℕ) (P : Prototype N) (u : Tilt N)
    (row : Row) (x : Old.Aim) : Prop :=
  ∀ δ > 0, ∀ G : Mat 4 4, NP.Alt.Sphere.Frame G → ∀ mode {q : ℕ} (T : SNews →L[ℝ] V q),
    Library k P u δ G mode T (Supports D row x)

def Flexible (D : Set Backdrop) (k : ℕ) (P : Prototype N) : Prop :=
  ∀ u : Tilt N, u.Small →
    ∃ J₀, ∀ J ≥ J₀, ∀ [CoreKit] [CoreClean] {row : Row}, row.Valid J →
      ∃ A, Old.SphereIso A ∧
        ∀ row' : Row, row'.Valid J → row'.sample = row.sample → row'.mass = row.mass →
        (∀ c : Star.Core, c.lam = 0 → row'.reply c → Hearth.Fuel c) →
        ∀ R : Mat 3 3, Rᵀ * R = 1 →
        ∀ {target safe}, IsClosed target → IsOpen safe →
          MapsTo (fun n => A (R *ᵥ n)) target safe →
        ∃ cap > 0, Families D k P u row' ⟨target, cap, safe⟩

end Realize

class RealizeAPI : Prop where
  templates : ∃ D ∈ Backdrop.spinning, ∃ k₀, ∀ k ≥ k₀,
    ∃ N, ∃ t : Template N, t.Valid ∧
      ∀ ε > 0, ∃ P : Prototype N, P.Approximates k t ε ∧ Realize.Flexible D k P

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse
