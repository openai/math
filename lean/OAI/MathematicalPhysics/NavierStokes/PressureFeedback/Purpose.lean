module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Volley
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.VolleyCalendar
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.NonlinearStack.ChamberCriterion
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.NonlinearStack.Isle
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.NonlinearStack.Solver
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Show
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Slot
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.NonlinearStack.Peeler
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Playbill.Semiplay
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Vertical.Fitting
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.FiveLaunchesForRightInversion

/-!
# Vouchers and volleys: the layer services

Programs constructed by splicing islands. Interfaces here:

* EP: program data needed at two milestones (Ghost, full),
  for actual construction;
* RP: program data needed to replay (after EP);
* `PressureFeedback.RP.Postlude`: geometry requested of the two P islands
  separately, so we can prove the joint leading-frame quote.
-/

open OAI.Analysis.AsymptoticField.AnalyticBall OAI.Analysis.AsymptoticField.GaugeSpace
open OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback

open PressureFeedback NonlinearStack Analysis.AsymptoticField Set
open scoped FastCol Matrix Matrix.Norms.Elementwise

variable [Scale] [p : Params]
open OAI.MathematicalPhysics.NavierStokes.PressureFeedback.PolarPhase (pr)
open Real (log)
open BufferedCylinder (Day Hall)
open Material (Farm)

/-!
## EP layer services

Three trays.

* Begin with the E island and all its dials on.
* Add a clock (first isolated slot), no dials.
* Add its probe and the ordinary island; turn on dial for the
  clock's probe.

Two construction milestones. First the service through E, enough
for the Ghost campaign. The full service incorporates its results
(via the voucher).
-/

namespace CoupledStages

variable [StageGeometry]

def speed (s : Stage) (i : Slot 16) : ℝ :=
  if i < 11 then (PolarPhase.pr 430) ^ 2 * PolarPhase.pr 311.15
  else if s = .duo ∧ i = 12 then PolarPhase.pr 362.2 / ‖PolarPhase.P.ell 1‖ ^ 2
  else 0

def wallet (s : Stage) : AnalyticGauge Dial := banner.wallet (speed s)

variable [Calendar]

abbrev Program := Volley world 16 Stage

/-- Program for the first (Ghost) stage only. -/
class Branch where
  sprig : Program

export Branch (sprig)

/-- The final program for both second and third campaigns. -/
class Tree where
  tree : Program

export Tree (tree)

variable [Return.Baseline]

/-- Campaign license for stage s. -/
structure Purpose (s : Stage) (v : Program) : Prop where
  good : (wallet s).Good
  mono {t u x} : u ≤ t → t ≤ s → v.Fine t x → v.Fine u x
  ball {t x y} : t ≤ s → v.Fine t x →
    (wallet s).B (y - x) t.radius → v.Fine t y
  shore (i : Slot 16) : i.succ ≤ s.cut →
    ∀ z ∈ banner.S, banner.Active i z → z.1 ∈ (flag s).core
  service {t} : t ≤ s →
    v.Service (flag s) (pantry s) terms (wallet s) A t t.prev t.cut (PolarPhase.pr 363)
      (log t.radius + p.B 399.9) (log t.radius - p.B 363.5)
  broker {x} : v.Fine s x →
    ∃ M, (desk s).Masked M ∧ Motor.Broker (desk s) M (wallet s) x s.radius (v.leader s)

variable [BufferedCylinder.Day] [BufferedCylinder.Hall] [Material.Farm]
variable [Branch]

/-- Its license, boot price and geometry. -/
class Bud [Slot.Stress] : Prop where
  purpose : Purpose .ghost sprig
  fine : sprig.Fine .ghost 0
  boot : Motor.Covered (desk .ghost)
    ((0, Slot.tau, 0) + (desk .ghost).stress
      (sprig.take .ghost 0)) Stage.ghost.radius
  geometry {x} : sprig.Fine .ghost x → ∀ F,
    Geo.Ghost.Quote (fun p => world.pathF p.2 ((sprig.pack x F).F 11) p.1)

variable [Voucher]

/-- After the Ghost solve: dial and output frame. -/
class Budded [Playbill.GhostID] : Prop where
  paid : (wallet .ghost).B Voucher.dial Stage.ghost.radius
  pref : DifferentialLayer.DPred ((score .ghost).stack.pref 11) G
  near : ∃ F, (pantry .ghost).stock.F.B
    (G - (sprig.pack Voucher.dial F).F 11) (-(terms.a 11))
  reads : ∀ p ∈ world.S, world.pathF p.2 G p.1 =
    Playbill.GhostID.g.F Cadence.nodeN p

variable [Tree]

/-- Fourth-wall charge in Proto for future leading bias. -/
def bias := tree.take .duo 0

/-- The full program (Tree) has license and agrees upstream with Branch. -/
class Bloom : Prop where
  proto : Purpose .proto tree
  duo : Purpose .duo tree
  carry : tree.Fine .proto Voucher.dial
  carryDuo {x} : (wallet .proto).B (x - Voucher.dial) Stage.proto.radius → tree.Fine .duo x
  reprice {s s' r x} : s ≤ s' → 0 ≤ r → (wallet s).B x r → (wallet s').B x r
  agrees (s x F) :
    Agree (score .ghost).stack (score s).stack (sprig.pack x F) (tree.pack x F) 11
  agrees_duo (x F) :
    Agree (score .proto).stack (score .duo).stack (tree.pack x F) (tree.pack x F) 12
  choir (x) (i : Slot 16) : i.succ ≤ 11 → sprig.choir x i = tree.choir x i
  null (x) : tree.take .proto x = 0
  boot : Motor.Covered (desk .proto) ((desk .proto).stress bias) Stage.proto.radius
  bill {x} : (wallet .proto).B (x - Voucher.dial) Stage.proto.radius → tree.take .duo x = bias

/-- After final checkout: pin the voice assignment for replay. -/
class Blossomed [Playbill.FinalID] : Prop where
  issued : ∃ x, tree.Fine .duo x ∧ Playbill.FinalID.f.c.m = tree.choir x

end CoupledStages

/-!
## P service

The two-island program with three trays for solving around
the actual leading dial setting. Includes guarantees on
recognizing the slots and on the leading frame.
-/

namespace RP

section

variable [BannerID]

def speed (i : Slot 5) : ℝ :=
  if i = 1 ∨ i = 5 then PolarPhase.pr 443 / ‖PolarPhase.P.ell i.castSucc‖ ^ 2 else 0

def wallet : AnalyticGauge Dial := banner.wallet speed

variable [Calendar]

class Tree where
  tree : Volley world 5 Tray

export Tree (tree)

variable [Tree]

/-- The service and market license for P alone. -/
class Purpose [Material.Farm] [Return.Baseline] : Prop where
  good : wallet.Good
  mono {t u x} : u ≤ t → tree.Fine t x → tree.Fine u x
  ball {t x y} : tree.Fine t x → wallet.B (y - x) t.radius → tree.Fine t y
  service (t) : tree.Service banner pantry terms wallet A t t.prev t.cut (PolarPhase.pr 363)
    (log t.radius + p.B 462.5) (log t.radius - p.B 464.5)
  broker {x} : tree.Fine .O x →
    ∃ M, desk.Masked M ∧ Motor.Broker desk M wallet x Tray.O.radius (tree.leader .O)
  hush {t x} : tree.Fine t x → ∀ i : Slot 5, i.succ ≤ t.cut →
    ∀ z ∈ banner.S, z.1 ∉ yard 6.28 → tree.choir x i z = 0

/-- Actual projected voices have a dial setting. -/
class Fruit [Playbill.FinalID] : Prop where
  issued : ∃ x, tree.Fine .O x ∧ Playbill.FinalID.f.mP = tree.choir x

/-- Strip solve certificates: flat budgets and left inverses at each seat. -/
class PivotSheet : Prop where
  flat : pantry.stock = LayerSplice.Stock.flat (pantry.stock.test 0 0)
  curl (i : Slot 5) : CurlLift (score.stack.cell i) (pantry.stock.test 0 0)
    (score.stack.compactAt i.succ) (p.B 461)
  left {x} : tree.Fine .O x → ∀ F (i : Slot 5)
    {X}, DifferentialLayer.SPred (score.stack.compactAt i.succ) X →
    ((tree.pack x F).seat i).latch (score.stack.cell i) (0, X)
  detects {x} : tree.Fine .O x → ∀ F (i : Slot 5),
    Detects (score.stack.cell i) (pantry.stock.test 0 0) (score.stack.compactAt i.succ)
      ((tree.pack x F).F i.castSucc) ((tree.pack x F).m i) ((tree.pack x F).X i) (terms.p i)

variable [Material.Farm]
variable [BufferedCylinder.Day] [BufferedCylinder.Hall]

/-- Leading-frame geometry of the full P stack. -/
class Crown : Prop where
  geometry {x} : tree.Fine .O x → ∀ F,
    Geo.Final.Quote (Vertical.ladder (tree.pack x F).F 6)
  steps {x} : tree.Fine .O x → ∀ F, Vertical.Steps banner (tree.pack x F).toFrame
  grade {x} : tree.Fine .O x → ∀ F,
    (Vertical.ladder (tree.pack x F).F).Grade banner VorticityClearance.air

end

/-! ### Geometric input to the splice -/

open Vertical Vertical.Ladder

variable [BufferedCylinder.Day] [BufferedCylinder.Hall] [BannerID] [Calendar] [Material.Farm]

/-- Single island geometry from lo to hi at a given leading dial setting. -/
structure Crest (c : Chamber world 5) (lo hi : Node 5) (x : Dial) : Prop where
  node (n) : lo ≤ n → n ≤ hi → NodeGrade banner VorticityClearance.air (ladder (c.frame x) n)
  edge (i : Slot 5) : lo ≤ i.castSucc → i.succ ≤ hi →
    EdgeGrade banner VorticityClearance.air i
      (ladder (c.frame x) i.castSucc) (ladder (c.frame x) i.succ)
  finish : Geo.Final.Quote (ladder (c.frame x) hi)

class Postlude [Harp] : Prop where
  focus {x} : Harp.focus.Walk banner basement 0 x 2 → Crest Harp.focus 0 2 x
  halo {x} : Harp.halo.Walk banner basement 0 x 6 → Crest Harp.halo 2 6 x

end RP
end PressureFeedback

end

end OAI.MathematicalPhysics.NavierStokes
