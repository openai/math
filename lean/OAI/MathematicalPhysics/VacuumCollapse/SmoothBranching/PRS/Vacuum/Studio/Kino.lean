module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Vacuum.StudioTape
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D.Venue

/-!
# An ordinary formula for the tape

Particular choices for the master algorithm. The definitions also make
explicit that launch data (though dependent on the background via
the preassigned mass) use an ordinary recipe. Compare
`SmoothBranching.Stat.D.Venue`: we spell out its score at arbitrary
frequency and then specialize back, by definitional equality.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Vacuum.Studio.Kino

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped VacuumCollapse.Extensions.Matrix

open Ultra Micro Render Stat Stat.D
open scoped Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise
sb_fix_matrix

section

variable (n : ℝ) (c : Chart) (op : Divider)

def mass (d : Core) := Mass.budget c d (op.face d)

variable [Wave.Data]

def f (d : Core) (j : ℤ) := Wave.make c n d j (mass c op d j)

variable (p : Palette (Slot n) Note)

/-- Ordinary version of `Venue.s`. -/
def score (d : Core) (j : ℤ) : Score (Slot n) where
  dye := p.dye j
  tag := p.tag j
  K := n ^ 100
  box := Wave.box c n
  page u := strike c n j (d.launch + u.2)
  gen u := (f n c op d j).F (Wave.enter c j u.1)
  sing
    | .wave => fun u => (f n c op d j).H (Wave.enter c j u.1)
    | .mass => fun _ => Wave.fee c n (mass c op d j)

variable [Duhamel] (δ : ℝ)

def stage (d : Core) := Score.stage (score n c op p d) (Venue.depth δ)

/-- We will choose `op` depending just on frequency, `R` depending
on frequency and chart, and `p` possibly also depending on period.
As a result *all* dependence of the master algorithm on period is
through the palette. -/
def engine (R : Core → Err.Unary) : Err.Engine (Slot n) where
  troupe d := (stage n c op p δ d).toTroupe n c
  divide d x y i := op.b d x y (dyFreq i)
  solve d l := Err.repair d (R d) l (Venue.depth δ)

end

local notation "N" => Freq.N
variable [Wave.Data] [Freq] [UIdx] (c : Chart) (P : ℕ) (op : Divider)
  (p : Palette NoiseSlot Note)

theorem score_eq (d : Core) :
    score N c op p d = (Venue.build c P op p d).s := rfl

theorem stage_eq [Duhamel] (δ : ℝ) (d : Core) :
    stage N c op p δ d = (Venue.build c P op p d).stage δ := rfl

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Vacuum.Studio.Kino
