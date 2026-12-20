module
public import OAI.NumberTheory.EllipticRank.Dense.Trim
public import OAI.NumberTheory.EllipticRank.Ambient.Souvenirs
public import OAI.NumberTheory.EllipticRank.Arrow.Home

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Desk
open OAI.NumberTheory.RankCircuits NSA Growth ScaleSeq HX Casting Square
set_option synthInstance.maxSize 4096

attribute [local implicit_reducible] Knobs.prod Knobs.pi

/-- Bundle core raw systems and signed souvenirs. Used to assemble the flux request;
applying Flux needs the geometry setup too. -/
structure Roost extends Playhouse where
  piece : Showpiece toPlayhouse
  ready : piece.Ready
  t : Souvenirs toPlayhouse
  signed : piece.Signed t

/-- Budget for bit lists. -/
@[trop_unfold] abbrev notches := SlackN 630000000
/-- Mesh parameter for looking at slots in the guards. -/
@[trop_unfold] abbrev rowCount := EjN 18

namespace Roost
variable (z : Roost)

/-- High solo. -/
abbrev H := z.piece.plates .high .solo
/-- Middle chorus. -/
abbrev M := z.piece.plates .mid .big

/-- Digit-system hypotheses available at every view and rack. -/
abbrev marquee (v r) : Marquee (z.piece.plates v r) where
  roomy := rfl
  grid := z.piece.grid v r
  W := StageSize.rolls
  canopy := z.ready.canopy v r
  hall := z.roofZone v r
  top := Obj.Whole.le (z.home v r)
  table _ := rfl

abbrev upper := z.marquee .high .solo
abbrev lit := z.marquee .mid .big

lemma log_volume : hlog (hcard z.M.L) ≤ Slack 640000000 := by
  have p : (0:ℝˢ) < hcard z.M.L := by trop
  rw [← hlog_Cloud]

  have h : (hcard z.M.L:ℝˢ) ≤ Cloud 640000000 := z.size.lanes
  standardize with h p
  exact Real.log_le_log p h

lemma degree : hlog z.M.k.dg ≤ (notches:ℝˢ) * hlog 2 := by
  have h : StageSize.U.Mod (hlog z.M.k.dg) := z.size.log_dg
  trop [hlog_two]

lemma depth_mod : (SlackS 630000000).Mod z.M.depth := by
  trop [z.M.toParams.depth_bound,z.log_volume,z.degree,hlog_two]

lemma slot_bound : z.M.slotCap < z.M.bar := by trop

lemma ports_mod : (EjS 14).Mod z.M.ports := by
  have b : z.M.bar = StageSize.R.v := z.size.bar
  trop [z.M.toParams.ports_bounds]

private lemma pocket : (SlackS 630000000).Pocket := by
  have m : logHorizonCore ≤ hlog horizonH := by
    have p : 0 < horizonH := by trop
    have h := horizonH_bounds.1
    standardize with h p
    simpa using Real.log_le_log (Real.exp_pos _) h
  constructor
  trop [Slack_horizon_gap (by decide : 0 < 630000000),logHorizonCore_pos]

/-- Cross-view reusable Galois numbering. -/
def ribbon : z.M.Ribbon := (z.M.windup z.degree).choose

lemma rig : z.lit.Rig z.ribbon notches rowCount := by
  have := pocket
  have g : (SlackS 630000000) ≤ z.M.G := by change _ ≤ EjS 17; trop
  refine ⟨?_,⟨?_,Rigging.polar g (by trop),Rigging.runner g z.depth_mod⟩,
    (z.M.windup z.degree).choose_spec,?_⟩
  · have : (0:ℝˢ) < notches := by trop
    exact_mod_cast this
  · have p : (0:ℝˢ) < StageSize.rolls := by trop
    apply z.M.notch_span p
    have e : z.M.n = QN 1000000000 := z.size.n
    rw [e]
    change hlog (Q _) + _ + hlog (Q _) ≤ _
    trop [hlog_two]
  · change 1 ≺ₐ[(EjS 17).v] (rowCount:ℝˢ); trop

abbrev Guards := z.H.Guards notches rowCount

lemma guards_small : (EjS 18).Small z.Guards :=
  z.M.guardTrim (by trop) (by trop) (by trop [z.depth_mod]) (by trop [z.ports_mod])

/-- Guard endomorphisms for the flux request. -/
def guard : z.Guards → (z.H.V 1 ⟶ₕ z.H.V 1) :=
  z.upper.alarm z.ribbon notches rowCount

/-- Same recipe at middle chorus. -/
def shadow : z.Guards → (z.M.V 1 ⟶ₕ z.M.V 1) :=
  z.lit.alarm z.ribbon notches rowCount

@[legal] lemma legal_guard : Legal z.guard := by unfold guard; legal

/-- Dense guard guarantee at middle chorus. -/
lemma play (U : (z.M.V 1).Sub) (level : z.M.height U.zone = 0)
    (cue : ∀ a, (z.shadow a).image U ≤ U) : z.lit.Attuned U :=
  z.lit.play z.rig level cue

end Roost
end OAI.NumberTheory.EllipticRank.Desk
