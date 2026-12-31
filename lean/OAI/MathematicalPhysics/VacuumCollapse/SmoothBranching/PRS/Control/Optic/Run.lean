module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Games.Slate
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Optic.Blade
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Optic.Level
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Rim.Law
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.ControlLightLantern

/-!
# Invariants for exterior histories

Here are our nonlinear and linear history interfaces (`slate`, `trial`)
for the laser games. And the estimate on evaluations (`Rate`), for
saturation.

At each row we do mean+eikonal in stage A and oscillatory wave in stage B;
we can sometimes skip. At row 2 we skip stage B, since oscillatory order
2 vanishes already. Stage C allows for final homogeneous wave changes to
close the game. Our invariant at the entrance to each stage is
`Ready`; the steps preserve the internal games structure.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Optic

set_option autoImplicit false
set_option genInjectivity false
set_option genSizeOf false

@[expose] public section
noncomputable section

open Cyl Ultra Stab.Laser Stab.Laser.GlobalK
open Games

def meanEnd (n : ℕ) : Stage → ℕ
  | .a => n
  | _ => n + 1

def waveEnd (n : ℕ) : Stage → ℕ
  | .c => n + 1
  | _ => n

def earlyEnd (n : ℕ) (s : Stage) : ℕ :=
  if n = 2 then 3 else waveEnd n s

/-- Border conditions. We impose at row 4 and keep them as low-order
conditions, just at evaluation. -/
structure Border (w : Theater) (j : Job) (h : Hy (Duo Film)) : Prop where
  listen : Ev (∀ i, w.site.listen j.side j.band (h i).g =
    w.scale.a^4 * (Replay.probe i * j.goal).re)
  inactive : Ev (¬j.band.active → knob h = 0)
  special : j.Special →
    ‖knob h - w.scale.a^4 • j.defect‖ ≲[w.scale.sub] w.scale.a^5

structure Ready (w : Theater) (r : Ask) (d : Hy Gain) (n : ℕ) (s : Stage)
    (bg : Hist Film) (u : Hist (Duo Film)) : Prop where
  form : Form w r (w.site.lantern d) bg u
  two : n = 2 → s = .a → Ev (u = kick (w.site.lantern d))
  four : r.linear → n = 4 → s = .a → Ev (u = 0)
  accuracy : Accuracy w r (meanEnd n s) (earlyEnd n s) bg u
  rim : ¬r.pin → Rim.OK w r (meanEnd n s) (waveEnd n s) bg u
  border (j : Job) : r = .reply j → j.pin → 5 ≤ meanEnd n s →
    Border w j (u w.scale.a)

/-- Nonlinear. Our basic game step runs on **pairs** of channels so
it can also handle linearizations; here, double a history. -/
def slate (w : Theater) : Slate Film where
  Good _ n s d u := Ready w .run d n s 0 (twice u)
  Shift _ n u := Shift w .run n (twice u)

/-- Linearization. -/
def trial (w : Theater) (d : Hy Gain) (j : Job) : Trial Film (Duo Film) where
  Good _ n s bg u := Ready w (.reply j) d n s bg u

/-- Estimates at evaluation. For nonlinear history take background
zero and duplicate. -/
structure Rate (w : Theater) (r : Ask) (d : Hy Gain) (n : ℕ)
    (bg : Hy Film) (u : Hy (Duo Film)) : Prop where
  level : Level w r (w.site.lantern d) u
  accuracy : DelRate w r n bg u
  rim : ¬r.pin → Rim.Rate w r n bg u
  border (j : Job) : r = .reply j → j.pin → Border w j u

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Optic
