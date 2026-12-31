module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.GliderGem
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Glider.Book
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Wave.Sheet

/-!
# Choice of glider slots

ADS demit: frequency probe and selection. Start with a provisional layout
(no bias). Take a wave sheet. It determines the bias problem with which to
make the actual choice. For sheets obtained in this new layout, using the
same detuning background through the active region, real pins imply small
real part for the sum of residuals over probe degrees.

This separates choice from the question of obtaining the sheets, and from
the final steering. Lambda here is real, in pocket units.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Glider

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc T.Glide Spool
open scoped Matrix

variable [Request] [Design] [Forecast] [Zoom]

open Wave Fees

variable [J.Ray.Rule]

/-- Properties shared by the provisional and actual choices. -/
structure Complete (f : Gateway) (Λ : K) (q : Book f) : Prop where
  won : f.Won
  gem : Gem f
  ok : q.OK (lin f (Λ : KC))
  audible : q.Audible

variable {σ : Type} [Finite σ] {f : Gateway}

open Classical in
def Tuned (s : Sheet f σ) (cap : ℕ) : Prop :=
  ∀ j w, Price (f.c.p0 + 2 * f.c.detCash)
    (∑ d ∈ MI.cap cap with Probe d, s.tail d j w).re

/-- After the provisional run: can make actual choice. -/
def Leaning (Λ : K) (s : Sheet f σ) (cap : ℕ) : Prop :=
  ∃ g e, let f' := f.reload g e
  ∃ q' : Book f', Complete f' Λ q' ∧
    ∀ (s' : Sheet f' σ) a', s'.Ready cap (Λ : KC) q' a' →
      s.AccordDet cap s' → (∀ j w, (a'.pin j w).im = 0) → Tuned s' cap

class Track : Prop where
  emit (c : Chance) : c.Valid → Prepared c → ∀ Λ : K, Price 0 Λ →
    ∃ H : ℝ, 1 ≤ H ∧
      ∀ r : Foundry, r.c = c → r.Good H → r.Commissions →
        ∃ g e, let f : Gateway := ⟨r, g, e⟩
        ∃ q : Book f, Complete f Λ q ∧
          ∀ {σ : Type} [Finite σ] (s : Sheet f σ) cap a,
            s.Ready cap (Λ : KC) q a → Leaning Λ s cap

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Glider
