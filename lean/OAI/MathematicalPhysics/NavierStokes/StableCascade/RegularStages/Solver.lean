module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.PortObservation.PortObservationStage
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.AmbientField.Report
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.WakeConstruction.Receipt
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.CapsuleExposureLaw
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.RegularStages.ActivationMemory
import OAI.Analysis.AsymptoticField.Tropical.Trop.Tactic
import OAI.Analysis.AsymptoticField.Ultrametric

/-!
# Solving the model slot game

Paper IV GM and GL: from the stage laws we get a `Running` game.

* Compile the game with water emissions cut.
* Close the loop to get local solvability.
* Check the clock (delivery and cavity) with water emissions cut,
  then restore feedback using preservation of equality.
* Assembly (in particular paying for each stage).
-/

open OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.MathematicalPhysics.NavierStokes.Restart OAI.Tactic
open scoped OAI.Analysis.NormEstimates OAI.Analysis.VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

/-! ## Compiling

The net is just the declaration of `Calls`, plugged in at inputs
`head, tides`. We automate the routine proof of compilation:

* pointwise use of a structure is tested on its fields;
* any stage prices extend to checks of all calls
  (using that calls access only earlier results);
* dry evaluation from any input works, by creating the transcript in
  field order.
-/

namespace StableCascade.RegularStages.Solver

meta section
open Lean Meta Elab Tactic

namespace Compile

/-- Inspecting a `Calls` proposition: the declared calls and evidence
that each call occurs in the net (`Uses` proofs are just projections). -/
structure Call where
  index : Nat
  A : Expr
  B : Expr
  stage : Expr
  input : Expr
  output : Expr
  uses : Expr

def callsOf (callsType : Expr) : MetaM (Array Call) := do
  let type ← whnf callsType
  unless type.isAppOf ``Calls do throwError "expected Calls"
  withLocalDeclD `R (← inferType type.appArg!) fun R =>
  withLocalDeclD `h (mkApp type.appFn! R) fun h => do
    let count := (getStructureFields (← getEnv) ``Calls).size
    (Array.range count).mapM fun i => do
      let proof := mkProj ``Calls i h
      let #[A, B, stage, input, output] := (← inferType proof).getAppArgs
        | throwError "expected call"
      return { index := i, A, B, stage, input, output, uses := ← mkLambdaFVars #[R, h] proof }

/-- Wire syntax is just previous fields, pairs, and dotted projections,
with abbreviations. Interpret it over an array indexed by Film fields,
in terms of supplied pairing and projection operations. -/
partial def wire (pair l r : Name) (xs : Array Expr) (e : Expr) : MetaM Expr := do
  let e := e.headBeta.consumeMData
  if e.isAppOf ``Dot.pair then
    mkAppM pair #[← wire pair l r xs e.appFn!.appArg!, ← wire pair l r xs e.appArg!]
  else if e.isAppOf ``Dot.l then
    mkAppM l #[← wire pair l r xs e.appArg!]
  else if e.isAppOf ``Dot.r then
    mkAppM r #[← wire pair l r xs e.appArg!]
  else if let .proj _ i _ := e then
    let some x := xs[i]? | throwError "wire depends on later field"
    return x
  else
    let some e ← unfoldDefinition? e | throwError "not a wire: {e}"
    wire pair l r xs e

def inputWire (pair l r : Name) (xs : Array Expr) (call : Call) : MetaM Expr := do
  let t ← whnf (← inferType call.input)
  withLocalDeclD `film t.bindingDomain! fun f =>
    wire pair l r xs (mkApp call.input f)

/-- Solve the pointwise goal `Calls m R` by passing occurrence proofs
to the hypothesis once for each field. -/
scoped elab "use_calls " h:ident : tactic => withMainContext do
  let t ← whnf (← getMainTarget)
  let k := mkFVar (← getFVarId h)
  let fields := (← callsOf t).map fun c => mkApp6 k c.A c.B c.stage c.input c.output c.uses
  let proof := mkAppN (mkAppN (mkConst ``Calls.mk) t.getAppArgs) fields
  (← getMainGoal).assignIfDefEq proof

/-- Build the dry witness by evaluating the stage calls in order.
Let-bind the output of each call, so the final proof can simply use
definitional equality everywhere. -/
def dry (goal x : Expr) : MetaM Expr := do
  -- goal is ∃ f, dry m f ∧ input f = x
  let W ← whnf goal.appFn!.appArg!
  let body := goal.appArg!
  let calls ← withLocalDeclD `film W fun f => do
    let t ← whnf (mkApp body f)
    callsOf t.appFn!.appArg!
  let rec visit (fields : Array Expr) : List Call → MetaM Expr
    | c :: cs => do
      let input ← inputWire ``Dot.pair ``Dot.l ``Dot.r fields c
      let output ← mkAppM ``Arrow.run #[c.stage, input]
      withLetDecl `y (← inferType output) output fun y => do
        let proof ← visit (fields.push y) cs
        mkLetFVars #[y] proof
    | [] => do
      let f := mkAppN (mkAppN (mkConst ``Film.mk) W.getAppArgs) fields
      let andType ← whnf (mkApp body f)
      let t ← whnf andType.appFn!.appArg!
      let checks ← (fields.extract 2).mapM mkEqRefl
      let dryProof := mkAppN (mkAppN (mkConst ``Calls.mk) t.getAppArgs) checks
      let both := mkApp2 (mkAppN (mkConst ``And.intro) andType.getAppArgs)
        dryProof (← mkEqRefl x)
      return mkApp4 (mkConst ``Exists.intro [Level.one]) W body f both
  visit #[← mkAppM ``Dot.l #[x], ← mkAppM ``Dot.r #[x]] calls.toList

scoped elab "run_calls " x:ident : tactic => withMainContext do
  let proof ← dry (← whnf (← getMainTarget)) (mkFVar (← getFVarId x))
  (← getMainGoal).assignIfDefEq proof

/-- Build checks by forward propagation of responses. Depths computed
from previous fields need only fit within D. -/
def checks (goal start prices D : Expr) : MetaM Expr := do
  let mut wires := #[← mkAppM ``StageNetwork.Responds.l #[start], ← mkAppM ``StageNetwork.Responds.r #[start]]
  let mut checked := #[]
  for c in ← callsOf goal do
    let reply ← inputWire ``StageNetwork.Responds.pair ``StageNetwork.Responds.l ``StageNetwork.Responds.r wires c
    let #[s, W, X, n, L, d', _, _] := (← inferType reply).getAppArgs
      | throwError "expected response"
    let d ← reduce d'
    let args := #[s, W, X, c.A, c.B, n, L, d, c.input, c.output, c.stage]
    let check := mkApp3 (mkAppN (mkConst ``StageNetwork.check) args) c.uses reply
      (mkProj ``Calls c.index prices)
    wires := wires.push (mkApp (mkAppN (mkConst ``StageNetwork.Checked.out) args) check)
    let fits ← mkDecideProof (← mkAppM ``LE.le #[d, D])
    checked := checked.push (← mkAppM ``StageNetwork.Checked.mono #[check, fits])
  return mkAppN (mkAppN (mkConst ``Calls.mk) goal.getAppArgs) checked

scoped elab "check_calls " start:ident prices:ident d:num : tactic => withMainContext do
  let proof ← checks (← whnf (← getMainTarget))
    (mkFVar (← getFVarId start)) (mkFVar (← getFVarId prices)) (toExpr d.getNat)
  (← getMainGoal).assignIfDefEq proof

end Compile

end

noncomputable section
open Analysis.AsymptoticField CapsuleExposure Set
open scoped FastCol

-- Price allowances for going from the individual stages to the whole game.
abbrev priedFee [Params] := stageFee ^ (100 + 1)

section
variable [Params] [HarmonicTransfer.FarApart]

lemma stage_one : 1 ≤ stageFee := by trop []
lemma stage_loop : stageFee ≤ loopFee := by trop []
lemma pried_loop : priedFee ≤ loopFee := by trop []
lemma solve_game : priedFee * loopFee ^ 2 ≤ gameFee := by trop []

omit [HarmonicTransfer.FarApart] in
lemma loop_inv : loopFee⁻¹ ≤ (1 : ℝ) / 2 := by
  rw [one_div]
  apply inv_anti₀ (by norm_num)
  exact (show (2 : ℝ) ≤ (1 : ℝ) + 1 by norm_num).trans
    ((Real.add_one_le_exp 1).trans (Real.exp_le_exp.mpr (Budget.one_le_vp _)))
end

section feedback
variable [Scale] [Params] [Width] [Activation.Screens]
  [Tests.Instrument] [FrameRegistration.Ops] [AmbientField.StageMaps]
    [CascadeTransport.Express] [CascadeTransport.Fleet]
  [CapsuleExposure.Gates] [WakeConstruction.Palette] [Activation.Engine] [PortObservation.Op]

abbrev Prices (m : Mode) := Calls m (fun f _ _ => f.Reg stageFee)

noncomputable def pried (m : Mode) : StageNetwork (Head ×ₚ Tides) Film where
  input f := ⦗f.head, f.tides⦘
  calls := Calls m

open scoped Compile in
theorem build [HarmonicTransfer.FarApart] {m : Mode} (prices : Prices m) :
    (pried m).Compiled stageFee 100 := by
  refine ⟨stage_one, ?_, ?_, ?_⟩
  · intro R step
    use_calls step
  · intro x
    run_calls x
  · have start := (pried m).start stage_one
    check_calls start prices 100

theorem film_ext (m : Mode) {f g : Film} (h : f.head = g.head) (k : f.tides = g.tides)
    (same : Calls m (fun _ _ q => q f = q g)) :
    f = g := by
  cases f
  cases g
  cases same
  congr 1

/-! ## Water wall feedback

We now close the game. All the spill to be fed back is multiplied
by visibility. Before that multiplier, already the game (with tides
as inputs) certifies this output bounded and regular. The loop criterion
thus gives a local solution exposing all stages.
-/

def faint (x : Head.X) : Prop := ‖x.1.1‖ ≤ (loopFee ^ 2)⁻¹

noncomputable def closedGame (m : Mode) : Script Head Film :=
  (pried m).script.close faint Film.sendTides

theorem closedGame_eq (m) : closedGame m = game m := by
  refine Script.ext rfl fun f => ?_
  exact ⟨fun h => ⟨h.1, h.2.1, h.2.2⟩, fun h => ⟨h.toCalls, h.small, h.feedback⟩⟩

abbrev Pried (m : Mode) (f : Film) :=
  Calls m (fun g a b => g.At (a f) (b f))

noncomputable def base (f : Film) : Dot Tides.X :=
  ⦗f.splash0.l, f.splash1.l, f.splash2.l⦘

theorem factor {m} {f} (h : Pried m f) :
    f.sendTides.val = f.vis.val • (base f).val ∧ ‖(base f).val‖ ≤ stageFee := by
  have aux {A} {s w} (h : (scaleVis (A ×ₚ Fax)).At ⦗f.vis, s⦘ w) :
      w.l.val = f.vis.val • s.l.val ∧ ‖s.l.val‖ ≤ stageFee := by
    have b : max ‖f.vis.val‖ ‖s.val‖ ≤ stageFee := h.ok
    exact ⟨congrArg Prod.fst h.val.symm, (norm_fst_le s.val).trans (max_le_iff.mp b).2⟩
  obtain ⟨e, b⟩ := aux h.wet0
  obtain ⟨e', b'⟩ := aux h.wet1
  obtain ⟨e'', b''⟩ := aux h.wet2
  exact ⟨Prod.ext e (Prod.ext e' e''), max_le b (max_le b' b'')⟩

variable [HarmonicTransfer.FarApart] {m : Mode} (p : Prices m)
include p

theorem loop : (pried m).script.Loop faint Film.sendTides loopFee := by
  have o := (build p).exposed
  have hb : (pried m).script.Exposed Tides base loopFee :=
    (o.splash0.l.pair (o.splash1.l.pair o.splash2.l)).mono pried_loop
  have hw : (pried m).script.Exposed Tides Film.sendTides loopFee :=
    (o.wet0.l.pair (o.wet1.l.pair o.wet2.l)).mono pried_loop
  -- Read the factorization as a statement about output functions.
  let s := (pried m).script
  have eq {z} (hz : s.Enabled z) :
      (s.tap Tides Film.sendTides).out z = z.1.1.1 • (s.tap Tides base).out z ∧
        ‖(s.tap Tides base).out z‖ ≤ stageFee := by
    obtain ⟨f, hf, rfl⟩ := hz
    rw [(hw.hit hf).val, (hb.hit hf).val]
    exact factor hf

  refine ⟨hw, hw.reg, ?_, ?_, ?_⟩
  · intro x y hx hy
    exact um_stay hx ((norm_fst_le (y.1 - x.1)).trans ((norm_fst_le (y - x)).trans hy))
  · intro x w hx hw'
    rw [(eq hw').1, norm_smul]
    unfold faint at hx
    trop [hx, (eq hw').2, stage_loop]
  · intro x u w hx hu hwu
    have dist : ‖(x, w) - (x, u)‖ = ‖w - u‖ := by
      rw [← dist_eq_norm, dist_prod_same_left, dist_eq_norm]
    have near := hb.reg.lip hu (dist.trans_le hwu)
    rw [dist] at near
    rw [(eq hu).1, (eq (hw.reg.safe hu (dist.trans_le hwu))).1, ← smul_sub, norm_smul]
    apply le_trans _ (mul_le_mul_of_nonneg_right loop_inv (norm_nonneg _))
    unfold faint at hx
    trop [hx, near]

theorem offer {A t} (h : (pried m).script.Exposed A t priedFee) :
    Offered m A t := by
  unfold Offered
  rw [← closedGame_eq]
  exact ((loop p).transfer h).mono solve_game

theorem offer_input :
    Offered m (Head ×ₚ Tides) (pried m).input :=
  offer p (build p).expose_input

theorem offered : Calls m (fun {_ B} _ _ b => Offered m B b) :=
  (build p).pointwise _ (fun _ _ _ u => offer p ((build p).expose_out u))

theorem give : Offered m Port Film.give := by
  have h := offered p
  exact h.beam.l.pair ((h.beam.r.pair h.pose.l.l.l.r).pair h.issue.l)

theorem unique {f g} (hf : Valid m f) (hg : Valid m g) (he : f.head = g.head) : f = g := by
  refine film_ext m he ((offer_input p).r.eq hf hg he) ?_
  exact (build p).pointwise _ (fun _ _ _ u =>
    (u _ (offered p)).eq hf hg he)

end feedback

/-! ## Clock

We compare base plays, not slope plays: only track equality of
the relevant values or prefixes of values. For each of two comparisons,
work on plays of the open game, checking that the relation on the water
channels is preserved — just what's needed for passing to the feedback.
Both proofs use the arrival and Minus computation (`at_minus`).
For the history ports being supplied, the computation factors through
Pose data and report traces on the appropriate prefix.
-/

section
variable {X Y : Type}

def Same (x y : Dot X) : Prop := x.val = y.val

lemma Same.eq {x y : Dot X} (h : Same x y) : x.val = y.val := h

lemma Same.pair {x x' : Dot X} {y y' : Dot Y} (a : Same x x') (b : Same y y') :
    Same ⦗x, y⦘ ⦗x', y'⦘ := Prod.ext a b

lemma Same.l {x y : Dot (X × Y)} (h : Same x y) : Same x.l y.l :=
  show x.val.1 = y.val.1 from congrArg Prod.fst h

lemma Same.r {x y : Dot (X × Y)} (h : Same x y) : Same x.r y.r :=
  congrArg Prod.snd h

lemma same [Scale] {A B : VS} {f : A ⇝ B} {x y x' y'}
    (hx : f.At x y) (hx' : f.At x' y') (h : Same x x') :
    Same y y' :=
  hx.val_eq hx' h

lemma same_tied [Scale] {A B C : VS} {g : A ×ₚ B ⇝ C} {x x' y y' z z'}
    (hx : g.At ⦗x, y⦘ z) (hx' : g.At ⦗x', y'⦘ z') (hy : Same y y')
    (f : ∀ p, g.Ok (x.val, p) → g.Ok (x'.val, p) → g.out (x.val, p) = g.out (x'.val, p)) :
    Same z z' := by
  have h : g.Ok (x.val, y'.val) := by rw [← hy.eq]; exact hx.ok
  unfold Same
  rw [← hx.val, ← hx'.val]
  change g.out (x.val, y.val) = _
  rw [hy.eq]
  exact f _ h hx'.ok

end

local infixr:65 " +| " => Same.pair

section
variable [Scale] [Params] [Width] [Activation.Screens] {f g : Film}

structure Prefix (s : Hyper ℝ) (f g : Film) : Prop where
  last : s ≤ Age.last
  pose : FrameRegistration.Through s f.gear.val g.gear.val
  main : EqOn (SmTime.trace f.main.val) (SmTime.trace g.main.val) (Ico 0 s)
  side : EqOn (SmTime.trace f.other.val) (SmTime.trace g.other.val) (Ico 0 s)

open PortObservation in
lemma Prefix.focus {s} (h : Prefix s f g) {t} (ht : t ∈ Ico 0 s) :
    focus f.beamIn.val t = focus g.beamIn.val t := by
  let build (n : FrameRegistration.NoteAt 𝓡 FrameRegistration.FieldsAt)
    (j : PortJet) (b : PacketField) :
      Negative :=
    ((anglesOfNote n, n.2.2.1), (n.1.1, j), b)
  have e := congr (congrArg₂ build (h.pose.note ht) (h.pose.singular ht)) (h.main ht)
  exact e

end

section clock

variable [Scale] [Params] [Width] [Activation.Screens]
  [Tests.Instrument] [FrameRegistration.Ops] [AmbientField.StageMaps]
    [CascadeTransport.Express] [CascadeTransport.Fleet]
  [Gates] [WakeConstruction.Palette] [Activation.Engine] [PortObservation.Op]
  {m : Mode} {f g : Film} (hf : Pried m f) (hg : Pried m g)

structure MinusEq (f g : Film) : Prop where
  air0 : Same f.air0 g.air0
  wet0 : Same f.wet0 g.wet0
  fog : Same f.fog g.fog
  enter : Same f.enter g.enter
  flash : Same f.flash g.flash
  exit : Same f.exit g.exit
  tray : Same f.tray g.tray
  lit : Same f.lit g.lit
  y : Same f.y g.y
  minus : Same f.minus g.minus

include hf hg in
theorem at_minus (vis : Same f.vis g.vis) (packet : Same f.packet g.packet)
    (early : Same f.pose.r.l g.pose.r.l) (tide : Same f.tides.l g.tides.l) :
    MinusEq f g := by
  have air := early.r +| tide
  have fog := same hf.fog hg.fog (early.l +| vis)
  have splash := same hf.splash0 hg.splash0 (air +| packet.r.r)
  have wet := same hf.wet0 hg.wet0 (vis +| splash)
  have land := same hf.land hg.land (air +| packet)
  have enter := same hf.enter hg.enter (fog +| land.r.r)
  have l := same hf.surveyL hg.surveyL (fog +| enter +| land.l.l)
  have e := same hf.surveyE hg.surveyE (fog +| enter +| land.l.r.l)
  have d := same hf.surveyD hg.surveyD (fog +| enter +| land.l.r.r)
  have flash := same hf.flash hg.flash (fog +| l +| e +| d)
  have mic := same hf.micRead hg.micRead (fog +| enter +| flash +| land.r.l)
  have tray := same hf.tray hg.tray (fog +| flash)
  have dial := same hf.dial hg.dial (fog +| flash)
  have lit := same hf.lit hg.lit (tray.l.l +| dial.l)
  have y := same hf.y hg.y (lit +| tray.r.l +| mic)
  have pigment := same hf.pigment hg.pigment lit
  have ex := same hf.exit hg.exit (fog +| pigment)
  have minus := same hf.minus hg.minus (enter +| flash +| ex.l)
  exact ⟨air, wet, fog, enter, flash, ex, tray, lit, y, minus⟩

section
variable [FrameRegistration.Score] [PortObservation.Op.Law]
include hf hg

lemma throughJ {s} (h : Prefix s f g) :
    ThroughJ s f.give.val.2.1 g.give.val.2.1 := by
  constructor
  · intro t ht
    have live : t ∈ Age.life := ⟨ht.1, ht.2.trans_le h.last⟩
    have side : PortObservation.sideTape f.beamIn.val t =
      PortObservation.sideTape g.beamIn.val t := h.side ht
    change f.beam.val.2 t = g.beam.val.2 t
    rw [(PortObservation.Op.Law.read hf.beam).j live, (PortObservation.Op.Law.read hg.beam).j live,
      h.focus ht, side]
  · intro _ hs
    exact congrArg (Prod.fst ∘ Prod.snd) (h.pose.slotting hs)
  · intro _ hs
    exact congrArg (Prod.snd ∘ Prod.snd) (h.pose.slotting hs)

lemma throughK {t} (last : t ≤ Age.last) (h : Prefix (Age.dn t) f g)
    (w : EqOn f.w.val g.w.val (Ico 0 t)) :
    EqOn f.give.val.1 g.give.val.1 (Ico 0 t) := by
  intro s hs
  have live : s ∈ Age.life := ⟨hs.1, hs.2.trans_le last⟩
  have dn : Age.dn s ∈ Ico 0 (Age.dn t) :=
    ⟨zero_le_one.trans ((Age.good.dn_lifespan _).mpr live).1, Age.good.dn_strict hs.2⟩
  have warp : PortObservation.childWarp f.beamIn.val s =
    PortObservation.childWarp g.beamIn.val s := w hs
  change f.beam.val.1 s = g.beam.val.1 s
  rw [(PortObservation.Op.Law.read hf.beam).k live, (PortObservation.Op.Law.read hg.beam).k live,
    h.focus dn, warp]

end

/-! ### With water emissions cut: delivery -/

section delivery

include hf hg

theorem delivery [CascadeTransport.FleetLaw] [FrameRegistration.Score]
    [FrameRegistration.Stage] [Aura.Clipped] [Aura.Coda]
    [Activation.Pace] [PortObservation.Op.Law]
    (h : DeliveryInput f.head.val g.head.val) (tide : Same f.tides.l g.tides.l) :
    Delivery f g ∧ Same f.sendTides.l g.sendTides.l := by
  have p := FrameRegistration.Stage.delivery hf.pose.ok hg.pose.ok h.k
  rw [hf.pose.val, hg.pose.val] at p
  have d := at_minus hf hg h.vis h.packet p.early tide
  refine ⟨⟨d.air0, d.fog, d.enter, d.flash, d.lit, d.y, throughJ hf hg ?_⟩, d.wet0.l⟩
  refine ⟨le_trans (by norm_num) Age.good.one_lt_last.le, p.through, ?_, ?_⟩
  · intro t ht
    have idle : t ∉ Ico 0.130 Age.last := fun h => (ht.2.trans (by norm_num)).not_ge h.1
    rw [((Calls.mainStitch hf).idle idle).1, ((Calls.mainStitch hg).idle idle).1]
  · intro t ht
    have hs : t ∉ Leg.sail.active := by
      rw [Leg.sail_active]
      exact fun h => ht.2.not_ge h.1
    have hi : t ∉ Leg.issue.active := by
      rw [Leg.issue_active]
      exact fun h => (ht.2.trans (by norm_num)).not_ge h.1
    rw [Calls.side hf hs hi, Calls.side hg hs hi, d.minus.eq, d.wet0.r.eq]

end delivery

/-! ### With water emissions cut: through issue and into cavity -/

section cavity

include hf hg

structure ToMain (f g : Film) : Prop extends MinusEq f g where
  pass : Same f.pass g.pass
  land2 : Same f.land2 g.land2
  wet1 : Same f.wet1 g.wet1

lemma sail (vis : Same f.vis g.vis) (packet : Same f.packet g.packet)
    (phase : Same f.pose.r g.pose.r) (tide : Same f.tides g.tides) :
    ToMain f g := by
  have h := at_minus hf hg vis packet phase.l tide.l
  have seed : Same f.mintIn g.mintIn := h.fog +| h.flash +| h.exit.l
  have books := same hf.mintL hg.mintL seed +| same hf.mintE hg.mintE seed +|
    same hf.mintD hg.mintD seed
  have side := (books +| same hf.mintMic hg.mintMic seed +| h.exit.r) +|
    same hf.mintQ hg.mintQ seed
  have direct := (same hf.mintE2 hg.mintE2 seed +| same hf.mintD2 hg.mintD2 seed) +|
    same hf.mintA hg.mintA seed +| same hf.mintSeed hg.mintSeed seed
  have air1 := phase.r.l +| tide.r.l.l
  have airM := phase.r.l +| tide.r.l.r
  have sail := same hf.pass hg.pass (air1 +| side)
  have land := same hf.land2 hg.land2 (airM +| direct)
  have splash := same hf.splash1 hg.splash1 (air1 +| h.exit.r)
  exact ⟨h, sail, land, same hf.wet1 hg.wet1 (vis +| splash)⟩

lemma main_prefix [Activation.Pace] {s : Hyper ℝ} (h : ToMain f g)
    (power : Same f.power g.power) (u : Same f.u g.u)
    (sky : Same f.sky g.sky) (env : AmbientField.Through s f.air.val.2 g.air.val.2) :
    EqOn (SmTime.trace f.main.val) (SmTime.trace g.main.val) (Ico 0 s) := by
  have v := same hf.v hg.v (h.lit +| h.tray.r.r +| power +| u)
  have enter := same hf.enter2 hg.enter2 (sky +| h.land2.r.r)
  have e := same hf.surveyE2 hg.surveyE2 (sky +| enter +| h.land2.l.l)
  have d := same hf.surveyD2 hg.surveyD2 (sky +| enter +| h.land2.l.r)
  have flash := same hf.flash2 hg.flash2 (sky +| e +| d)
  have analog := same hf.analog hg.analog (sky +| enter +| flash +| h.land2.r.l)
  have dial := same hf.dial2 hg.dial2 (sky +| flash)
  have z := same hf.z hg.z (dial.l +| analog +| v)
  have wand := same hf.wand hg.wand (sky +| flash)
  have brush := same hf.brush hg.brush (sky +| wand +| z)
  have burn := Activation.Pace.causal_val hf.burn.ok hg.burn.ok brush.r.eq env
  rw [hf.burn.val, hg.burn.val] at burn
  intro t ht
  rw [report_val hf.main, report_val hg.main, enter.eq, flash.eq, brush.l.eq, burn ht]

lemma issuing [CascadeTransport.FleetLaw] (h : ToMain f g) (vis : Same f.vis g.vis)
    (tie : CascadeTransport.Tie f.air2.val g.air2.val) :
    Same f.issue g.issue ∧ Same f.wet2 g.wet2 := by
  have a := same_tied hf.issue hg.issue h.pass (fun _ p q => CascadeTransport.ship2_tie p q tie)
  have b := same_tied hf.splash2 hg.splash2 h.pass.l.r.r
    (fun _ p q => CascadeTransport.FleetLaw.tie_splash p q tie)
  exact ⟨a, same hf.wet2 hg.wet2 (vis +| b)⟩

variable [FrameRegistration.Score] [PortObservation.Op.Law] [FrameRegistration.Stage]
  [Activation.Pace] [AmbientField.Stage] [CascadeTransport.FleetLaw]

theorem cavity {t} (ht : t ∈ Icc 0 Age.last) (c : CavityInput t f.head.val g.head.val)
    (tide : Same f.tides g.tides) :
    ThroughPort t (Age.dn t) f.give.val g.give.val ∧ Same f.sendTides g.sendTides := by
  have hs : Age.dn t ∈ Icc 1 Age.last := by
    simpa only [IV.Age.Clock.dn_zero,
      Age.good.dn_last] using Age.good.dn_strict.monotone.mapsTo_Icc ht
  have sw : Same f.head.l g.head.l := c.switch
  have lv : Same f.head.r.l g.head.r.l := c.levers

  have pose : FrameRegistration.Issue (Age.dn t) f.pose.val g.pose.val := by
    rw [← hf.pose.val, ← hg.pose.val]
    refine FrameRegistration.Stage.issue hf.pose.ok hg.pose.ok hs c.port.k
      ?_ ?_ (same hf.offset hg.offset lv.l)
    all_goals simp only [Age.good.up_dn]
    · exact c.port.j.d
    · exact c.port.j.j
  have phase : Same f.pose.r g.pose.r := pose.phase
  have air := AmbientField.Stage.issue hf.air.ok hg.air.ok hs pose.feed tide.r.r.r.eq
  rw [hf.air.val, hg.air.val] at air
  have h := sail hf hg sw.l c.port.packet phase tide
  have through := main_prefix hf hg h sw.r lv.r air.1 air.2
  have tie : CascadeTransport.Tie f.air2.val g.air2.val :=
    ⟨phase.r.r.eq, fun ht => through.mono (Ico_subset_Ico le_rfl hs.1) ht, tide.r.r.l.eq⟩
  obtain ⟨packet, wet⟩ := issuing hf hg h sw.l tie
  have other := same hf.other hg.other (h.minus +| h.wet0.r +| h.wet1.r +| wet.r)
  have pre : Prefix (Age.dn t) f g :=
    ⟨hs.2, pose.through, through, by rw [other.eq]; exact fun _ _ => rfl⟩
  exact ⟨⟨throughK hf hg ht.2 pre c.port.j.w, throughJ hf hg pre, packet.l.eq⟩,
    h.wet0.l +| h.wet1.l +| wet.l⟩

end cavity

/-! ### Restore feedback -/

lemma on_closed (a : Valid m f) :
    (closedGame m).Valid f := by
  rw [closedGame_eq]
  exact a

variable [HarmonicTransfer.FarApart]

lemma pass_clock (prices : Prices m)
    (P : Head.X → Head.X → Prop) (Q : Film → Film → Prop)
    {X : Type} [TopologicalSpace X] [T2Space X]
    (see : Tides.X → X) (cont : Continuous see)
    (a : Valid m f) (b : Valid m g)
    (step : ∀ f g, Pried m f → Pried m g → P f.head.val g.head.val →
      see f.tides.val = see g.tides.val →
      Q f g ∧ see f.sendTides.val = see g.sendTides.val)
    (p : P f.head.val g.head.val) : Q f g := by
  refine (step _ _ a.toCalls b.toCalls p ?_).1
  refine (loop prices).rel (on_closed a) (on_closed b) (R := fun x y => see x = see y)
    (isClosed_eq (cont.comp continuous_fst) (cont.comp continuous_snd)) rfl ?_
  intro f' g' hf hg ef eg e
  change f'.head.val = f.head.val at ef
  change g'.head.val = g.head.val at eg
  exact (step _ _ hf hg (by rw [ef, eg]; exact p) e).2

end clock

/-! ## Assembly

Price each stage using its own laws. Together with the clock
laws already used in `delivery` and `cavity`, this supplies the
premises for local solvability and both clock comparisons.
-/

section prices
variable [Scale] [Params]

open Arrow in
theorem reg_report3 : report3.Reg 1 := by
  refine reg_congr ((reg_fst.plus reg_snd.fst).plus reg_snd.snd) ?_ rfl rfl
  exact fun _ => ⟨fun _ => by trivial, fun _ => trivial⟩

open Arrow in
theorem reg_report4 : report4.Reg 1 := by
  refine reg_congr (((reg_fst.plus reg_snd.fst).plus reg_snd.snd.fst).plus
    reg_snd.snd.snd) ?_ rfl rfl
  exact fun _ => ⟨fun _ => by trivial, fun _ => trivial⟩

variable [HarmonicTransfer.FarApart]

lemma pay_gate {A B : VS} {f : A ⇝ B} (hf : Allowance f) : f.Reg stageFee :=
  hf.reg.mono (by trop [])

end prices

section
wvariable HarmonicTransfer.FarApart Tests.Priced FrameRegistration.Stage AmbientField.Stage
  CascadeTransport.ExpressLaw CascadeTransport.FleetLaw CapsuleExposure.Regular
    WakeConstruction.Cheap Activation.Pace PortObservation.Op.Law
  ControllerOperation.HookRating

theorem prices (m : Mode) : Prices m := by
  have one := stage_one
  have cost : Budget.fee 929.39 ≤ stageFee := by trop []
  have trip : Budget.fee 929.35 ≤ stageFee := by trop []
  have hooks := ControllerOperation.HookRating.bill
  exact {
    offset := Arrow.reg_clm _ one Tests.ni_offset (Tests.norm_offset.trans one)
    pose := FrameRegistration.Stage.reg.mono (by trop [])
    fog := AmbientField.Stage.minusReg
    air := AmbientField.Stage.mainReg
    land := CascadeTransport.dispatch0.reg.mono trip
    splash0 := CascadeTransport.FleetLaw.splash0.reg.mono cost
    wet0 := Arrow.reg_smul one
    enter := pay_gate (Regular.enter _)
    surveyL := pay_gate (Regular.survey ..)
    surveyE := pay_gate (Regular.survey ..)
    surveyD := pay_gate (Regular.survey ..)
    flash := pay_gate (Regular.flash ..)
    micRead := pay_gate (Regular.read ..)
    tray := pay_gate (Regular.tray _)
    dial := pay_gate (Regular.dial ..)
    lit := (hooks.choice _).mono one
    pigment := hooks.emits.mono one
    y := hooks.senses.mono cost
    v := hooks.drives.mono cost
    exit := pay_gate Regular.expose
    minus := reg_report3.mono one
    mintL := pay_gate (Regular.mint ..)
    mintE := pay_gate (Regular.mint ..)
    mintD := pay_gate (Regular.mint ..)
    mintMic := pay_gate (Regular.mint ..)
    mintQ := pay_gate (Regular.mint ..)
    mintE2 := pay_gate (Regular.mint ..)
    mintD2 := pay_gate (Regular.mint ..)
    mintA := pay_gate (Regular.mint ..)
    mintSeed := pay_gate (Regular.mint ..)
    pass := CascadeTransport.dispatch1.reg.mono trip
    land2 := CascadeTransport.dispatchM.reg.mono trip
    splash1 := CascadeTransport.FleetLaw.splash1.reg.mono cost
    wet1 := Arrow.reg_smul one
    enter2 := pay_gate (Regular.enter _)
    surveyE2 := pay_gate (Regular.survey ..)
    surveyD2 := pay_gate (Regular.survey ..)
    flash2 := pay_gate (Regular.flash ..)
    analog := pay_gate (Regular.read ..)
    tray2 := pay_gate (Regular.tray _)
    dial2 := pay_gate (Regular.dial ..)
    wand := pay_gate (Regular.wand _)
    meter := hooks.meters.mono cost
    z := (hooks.lights _).mono cost
    brush := WakeConstruction.Cheap.reg.mono (by trop [])
    burn := Activation.Pace.reg.mono (by trop [])
    main := reg_report4.mono one
    issue := CascadeTransport.dispatch2.reg.mono trip
    splash2 := CascadeTransport.FleetLaw.splash2.reg.mono cost
    wet2 := Arrow.reg_smul one
    other := reg_report4.mono one
    beam := PortObservation.Op.Law.reg
  }

end

public theorem stepRunning : WStep
    (HarmonicTransfer.FarApart Tests.Priced FrameRegistration.Stage AmbientField.Stage
    CascadeTransport.ExpressLaw CascadeTransport.FleetLaw CapsuleExposure.Regular
      WakeConstruction.Cheap Activation.Pace PortObservation.Op.Law
    ControllerOperation.HookRating Aura.Clipped Aura.Coda) (: Running) := by
  filter_upwards
  intros
  refine ⟨prices, fun m => (offer_input (prices m)).l, fun m => (offer_input (prices m)).r,
    fun m => offered (prices m), fun m => give (prices m), unique (prices _), ?_, ?_⟩
  · intro _ _ _ a b
    exact pass_clock (prices _) DeliveryInput Delivery Prod.fst continuous_fst a b
      (fun _ _ hf hg => delivery hf hg)
  · intro _ _ _ a b t ht
    exact pass_clock (prices _) (CavityInput t)
      (fun f g => ThroughPort t (Age.dn t) f.give.val g.give.val)
      id continuous_id a b
      (fun _ _ hf hg => cavity hf hg ht)

end

end StableCascade.RegularStages.Solver

end OAI.MathematicalPhysics.NavierStokes
