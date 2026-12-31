module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.PolarPhaseSchedule
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.FiveLaunchesForRightInversion
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.StressInverse.ProbeBudget
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.NonlinearStack.ChamberCriterion
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.PhaseKit
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TFast
import OAI.Analysis.AsymptoticField.PlanarIsometry.Basic

/-!
# Layer calendars

Data pointers common across solver campaigns.
Separate worlds for E+P, P alone; desk references (A) are always
the anchor from the original datum (in P, the Ghost), not the new
motion over solved Pose candidates.

There are three tray scales in each solver, dictating a cut in
its slot sequence. In EP, we run in progressively fuller stages,
adding one tray of layers to the architecture at each stage; in P
there is one stage.
-/

open OAI.Analysis.AsymptoticField.GaugeSpace OAI.Analysis.AsymptoticField.PlanarIsometry
open OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback

open PressureFeedback NonlinearStack Analysis.AsymptoticField
open scoped FastCol Matrix Matrix.Norms.Elementwise

open PressureFeedback.PolarPhase (pr)
open DifferentialLayer

section Data
variable [Scale] [p : Params]

namespace CoupledStages

set_option backward.isDefEq.respectTransparency false in
inductive Stage where
  | ghost | proto | duo
deriving Fintype

abbrev Tray := Stage

set_option backward.isDefEq.respectTransparency false in
instance : LinearOrder Stage :=
  LinearOrder.lift' Stage.ctorIdx (by decide)

def Stage.launch : Stage → PortEnvironment.Launch
  | .ghost => .Ghost
  | .proto => .Proto
  | .duo => .Duo

/-- End of this tray. -/
def Stage.cut : Tray → Node 16
  | .ghost => 11
  | .proto => 12
  | .duo => Fin.last _

def Stage.prev : Tray → Node 16
  | .ghost => 0
  | .proto => Stage.ghost.cut
  | .duo => Stage.proto.cut

def Stage.radius : Tray → ℝ
  | .ghost => ((PolarPhase.pr 430) ^ 2)⁻¹ / PolarPhase.pr 311.2
  | .proto => ‖PolarPhase.P.ell 0‖ ^ 2 * PolarPhase.pr 465
  | .duo => ‖PolarPhase.P.ell 1‖ ^ 2 / PolarPhase.pr 363

/-- World common to the three stages. -/
class Calendar where
  world : World PolarPhase.K
  pantry : Stage → Pantry world
  ghostCore : Set AsymptoticVector3
  desk : Stage → StressInverse.ProbeBudget
  /-- Anchor for reference motion. -/
  A : DifferentialLayer.Defo world.Sym

export Calendar (world pantry ghostCore desk A)
abbrev terms := PolarPhase.EP.terms

abbrev Dial := Rack PolarPhase.K 16

/--
Keeps the dial setting and deformation at the end of
the Ghost prefix. Used both for carrying over to Proto/Duo
and at the seam between I and Ordinary.
-/
class Voucher [Calendar] where
  dial : Dial
  G : DifferentialLayer.Defo world.Sym

export Voucher (G)

variable [Calendar] [StageGeometry]

/-- At the Ghost stage the motion core tightens to 6.05. -/
def flag (s : Stage) : Banner PolarPhase.K 16 :=
  { banner with core := if s = .ghost then ghostCore else banner.core }

def score (s : Stage) := (flag s).score world 1

end CoupledStages

namespace RP

set_option backward.isDefEq.respectTransparency false in
inductive Tray where
  | T | B | O
deriving Fintype

set_option backward.isDefEq.respectTransparency false in
instance : LinearOrder Tray :=
  LinearOrder.lift' Tray.ctorIdx (by decide)

abbrev launch := PortEnvironment.Launch.Strip

def Tray.cut : Tray → Node 5
  | .T => 1
  | .B => 5
  | .O => 6

def Tray.prev : Tray → Node 5
  | .T => 0
  | .B => Tray.T.cut
  | .O => Tray.B.cut

def Tray.radius : Tray → ℝ
  | .T => (PolarPhase.pr 480)⁻¹
  | .B => ‖PolarPhase.P.ell 1‖ ^ 2 / PolarPhase.pr 446
  | .O => ‖PolarPhase.P.ell 5‖ ^ 2 / PolarPhase.pr 446

class Calendar where
  world : World PolarPhase.KP
  pantry : Pantry world
  desk : StressInverse.ProbeBudget
  A : DifferentialLayer.Defo world.Sym
  /-- Auxiliary ledger-weight (log depth at the Strip station).
  Only used in preparing the slot, not in the solver gauges. -/
  depth_rate : 𝓡 → ℝ

export Calendar (world pantry desk A)
abbrev Dial := Rack PolarPhase.KP 5
abbrev terms := PolarPhase.P.terms

def discountTerms : Terms 5 :=
  { terms with p := fun _ => p.B 362.5, q := p.B 362.5 }

variable [Calendar]

def basement : Pantry world := { pantry with r := Calendar.depth_rate }

def score [BannerID] := banner.score world 1

end RP

/-!
## P islands

Slots of the P phase in two islands.
`focus` = isolated island (I);
`halo` = ordinary (O).
Both in EP and when stripped free of E angles.
`CastTicket`: aperture construction.
`OnStage`: geometric criteria for issuing the slots.
`Concert`: issued slots, with leading Walks; these can be
used again to claim stamping and final geometric quotes.
-/

open Material (Farm)

namespace CoupledStages

variable [Calendar]

class Harp where
  focus : Chamber world 16
  halo : Chamber world 16

export Harp (focus halo)

variable [Harp] [StageGeometry]

class CastTicket [Material.Farm] [Voucher] : Prop where
  f_start : focus.start = 11
  f_shore : focus.shore = yard 6.23 \ yard 6.21
  f_base : focus.base = A
  h_start : halo.start = 13
  h_shore : halo.shore = yard 6.16
  h_base : halo.base = G
  f_ticket : focus.Ticket banner (p.B 362.4) (p.B 362.5) 13
  h_ticket : halo.Ticket banner (p.B 362.4) (p.B 362.5) 17

class OnStage : Prop where
  prelude : Harp.focus.Offers banner (pantry .proto) 0 (p.B 362.4) 12
  focus : Harp.focus.Offers banner (pantry .duo) 0 (p.B 362.4) 13
  halo : Harp.halo.Offers banner (pantry .duo) 0 (p.B 362.4) 17

class Concert : Prop where
  prelude : Harp.focus.Show banner (pantry .proto) terms 0 (p.B 362.5) 12
  focus : Harp.focus.Show banner (pantry .duo) terms 0 (p.B 362.5) 13
  halo : Harp.halo.Show banner (pantry .duo) terms 0 (p.B 362.5) 17

end CoupledStages

namespace RP

variable [Calendar]

class Harp where
  focus : Chamber world 5
  halo : Chamber world 5

export Harp (focus halo)

variable [Harp] [BannerID]

class CastTicket [Material.Farm] : Prop where
  f_start : focus.start = 0
  f_shore : focus.shore = yard 6.23 \ yard 6.21
  f_base : focus.base = A
  h_start : halo.start = 2
  h_shore : halo.shore = yard 6.16
  h_base : halo.base = A
  f_ticket : focus.Ticket banner (p.B 362.4) (p.B 362.5) 2
  h_ticket : halo.Ticket banner (p.B 362.4) (p.B 362.5) 6

class OnStage : Prop where
  focus : Harp.focus.Offers banner basement 0 (p.B 362.4) 2
  halo : Harp.halo.Offers banner basement 0 (p.B 362.4) 6

class Concert : Prop where
  focus : Harp.focus.Show banner basement discountTerms 0 (p.B 362.5) 2
  halo : Harp.halo.Show banner basement discountTerms 0 (p.B 362.5) 6

end RP

end Data

/-! ## Tray radii and spatial scales -/

namespace Playbill

open OAI.MathematicalPhysics.NavierStokes.PressureFeedback.CoupledStages (Stage Tray)
open HarmonicTransfer (FarApart)

abbrev sg := Stage.ghost
abbrev sc := Stage.proto
abbrev sp := Stage.duo

lemma ghost_le (s : CoupledStages.Stage) : Playbill.sg ≤ s :=
  Nat.zero_le _

lemma ghost_proto : Playbill.sg ≤ Playbill.sc := ghost_le _
lemma proto_duo : Playbill.sc ≤ Playbill.sp := by decide
lemma ghost_duo : Playbill.sg ≤ Playbill.sp := ghost_le _

lemma follow (R : CoupledStages.Stage → CoupledStages.Stage → Prop)
    (refl : ∀ s, R s s) (gc : R Playbill.sg Playbill.sc)
      (cp : R Playbill.sc Playbill.sp) (gp : R Playbill.sg Playbill.sp) :
    ∀ ⦃s t⦄, s ≤ t → R s t := by
  rintro (_ | _ | _) (_ | _ | _) h <;>
    first | exact refl _ | exact gc | exact cp | exact gp | exact False.elim ((by decide : ¬ _) h)

lemma cut_mono : Monotone Stage.cut :=
  Playbill.follow (fun s t => s.cut ≤ t.cut) (fun _ => le_rfl) (by decide) (by decide) (by decide)

lemma prev_le (s : CoupledStages.Tray) : s.prev ≤ s.cut := by
  cases s <;> decide

variable [Scale] [p : Params] [FarApart]

abbrev rg := Playbill.sg.radius
abbrev rc := Playbill.sc.radius
abbrev rp := Playbill.sp.radius

lemma rc_eq : Playbill.rc = (PolarPhase.pr 480)⁻¹ ^ 2 * PolarPhase.pr 465 := by
  simp only [Playbill.rc, Stage.radius, PolarPhase.P.norm_ell]
  tfast

lemma rp_eq : Playbill.rp = ((PolarPhase.pr 480)⁻¹ / PolarPhase.pr 470) ^ 2 / PolarPhase.pr 363 := by
  simp only [Playbill.rp, Stage.radius, PolarPhase.P.norm_ell]
  tfast

lemma radius_pos (s : CoupledStages.Tray) : 0 < s.radius := by
  cases s <;> simp only [Stage.radius, PolarPhase.P.norm_ell] <;> tfast

lemma rp_rc : Playbill.rp ≤ Playbill.rc := by rw [Playbill.rp_eq, rc_eq]; tfast
lemma rc_rg : Playbill.rc ≤ Playbill.rg := by rw [Playbill.rc_eq]; tfast

lemma radius_anti : Antitone Stage.radius :=
  Playbill.follow (fun s t => t.radius ≤ s.radius) (fun _ => le_rfl)
    rc_rg rp_rc (rp_rc.trans rc_rg)

lemma radius_rg (s) : Stage.radius s ≤ Playbill.rg := Playbill.radius_anti (ghost_le s)

lemma radius_one (s) : Stage.radius s ≤ 1 := (Playbill.radius_rg s).trans (by tfast)

end Playbill

namespace RP

open PolarPhase
variable [Scale] [p : Params]

abbrev limit : ℝ := Tray.O.radius

namespace Tray

omit [Scale] [Params] in
lemma prev_cut (t : Tray) : t.prev ≤ t.cut := by cases t <;> decide

omit [Scale] [Params] in
lemma last (t : Tray) : t ≤ .O := by cases t <;> decide

variable [Separated p]

lemma limit_low : (pr 481)⁻¹ ≤ limit := by
  unfold limit; rw [radius, P.norm_ell]
  tfast

lemma bo : limit ≤ B.radius := by
  unfold limit; rw [radius, radius, P.norm_ell, P.norm_ell]
  tfast

lemma tb : B.radius ≤ (pr 480)⁻¹ := by
  rw [radius, P.norm_ell]
  tfast

lemma min_radius (t : Tray) : limit ≤ t.radius :=
  match t with | T => bo.trans tb | B => bo | O => le_rfl

lemma max_radius (t : Tray) : t.radius ≤ (pr 480)⁻¹ :=
  match t with | T => le_rfl | B => tb | O => bo.trans tb

lemma radius_pos (t : Tray) : 0 < t.radius :=
  (inv_pos.mpr (Real.exp_pos _)).trans_le (limit_low.trans (min_radius t))

omit [Scale] in
lemma halves : (0 : ℝ) < 2 ∧ (2 : ℝ) ≤ pr 100 := by
  exact ⟨zero_lt_two, (show (2 : ℝ) ≤ p.B 100 + 1 by tfast).trans (Real.add_one_le_exp _)⟩

end Tray

end RP

variable [Scale] [Params]

theorem spatial_cap (a b : ℚ) (x) :
    PolarPhase.spatial a b * x = StressInverse.cap (PolarPhase.pr a) (PolarPhase.pr b) x := by
  funext i
  rw [Pi.mul_apply]
  unfold StressInverse.cap Geo.rod PolarPhase.pr
  rw [Real.log_exp, Real.log_exp]
  fin_cases i <;> rfl

variable [HarmonicTransfer.FarApart] [Material.Farm] [YardLaws]

/-- Workspace annulus facts also hold when tightening the core. -/
theorem annulus_yard {r : ℝ} (hr : r < 8) :
    PolarPhase.Annulus (yard 8) (yard r) where
  region := YardLaws.region _
  ne := YardLaws.nonempty (by norm_num)
  zone := by
    intro x hx
    have h := yard_band (by norm_num) hx
    refine ⟨?_, (norm_hor_le x).trans ((YardLaws.bands.bounded _ h).trans (by tfast))⟩
    rw [← O2.norm_spin]
    exact le_trans (by tfast) (YardLaws.bands.axis _ h)
  height x hx :=
    (norm_le_pi_norm x _).trans
      ((YardLaws.bands.bounded _ (yard_band (by norm_num) hx)).trans (by tfast))
  thick x hx y hy := YardLaws.stable hx <| by
    rw [← dist_eq_norm]
    exact le_trans (Metric.mem_ball.mp hy).le (by tfast)
  core_open := (YardLaws.isClopen _).isOpen.sdiff (YardLaws.isClopen _).isClosed
  inset := YardLaws.margin hr (hr.trans (by norm_num))

end PressureFeedback

end

end OAI.MathematicalPhysics.NavierStokes
