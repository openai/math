module

public import OAI.NumberTheory.Langlands.LatticeModifications.Place.Podium.Arm
public import OAI.NumberTheory.Langlands.CloudTurn
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.RX.Report

/-!
# Active output by exposure

A console on a generic horizontal stock means every active cut can be
viewed as the amplification of some bare cut (maybe after changing an
auxiliary index). Thus a recipe reading bare cuts in one year gives
a recipe reading active cuts there, via the chosen exposure.

We output directly to Era armor. We take an *arbitrary* recipe at raw
width: applications lag (G/H), vertical actual (Age FFV). Unlike D's
active ingress '`ink`', no specialization assumption needed.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.RX

open scoped Ac
open LatticeModifications Showroom WireSys Diagonal

variable [Wires.ExtensionKit.{0,0}] [GenericKit.{0}]
variable {B : Backdrop} [QLinear B.N] {S : Store.{0}} {J : ChartBook S}
variable {M : PackOn J B.N} {G : WireSys B.N} {A : Stock B.N.op S}

abbrev shields (d : Place.Podium B) (w : {x : ℝ // 0 < x}) :=
  (d.armor.port w).sys.pull d.wire

variable (d : Place.Podium B) (w : {x : ℝ // 0 < x})

def gird : (Day d.emb w.property).op.Emb (shields d w) :=
  letI := d.minusQ; d.A.armorTurn w d.emb

omit [GenericKit] in
theorem gird_surjective : (gird d w).Surjective :=
  letI := d.minusQ; d.A.armorTurn_surjective w d.emb

def unfasten : (shields d w).Emb (Day d.emb w.property).op :=
  (gird d w).inv (gird_surjective d w)

variable (h : d.R.Full) (k : d.R.door.Knob d.emb M) (g : Console M.op G.op A)

/-- Raw pickup function supplies FG readings of bare cuts. -/
abbrev Pickup (d : Place.Podium B) (G : WireSys B.N) :=
  ∀ {X}, G.pred X → (Drum d.R d.emb).pred X

abbrev settle (h : d.R.Full) {X} (p : (Drum d.R d.emb).pred X) :
    (Wing d.R d.emb).pred X := enter _ _ p (visible_all _ _ h p)

variable (f : Pickup d G) {X : B.N.op}

def outcome (h : d.R.Full) (k : d.R.door.Knob d.emb M) (g : Console M.op G.op A)
    (f : Pickup d G) (x : A.sys.pred X) : (Day d.emb w.property).op.pred X :=
  (Day d.emb w.property).toOp X.unop <|
    report g (k.amp w.property)
      (fun p => (lower d.R d.emb w.property).sp (settle d h (f p))) x

/-- After exposure, a bare pickup reads active cuts as well, in armor. -/
def output (x : A.sys.pred X) : (shields d w).pred X :=
  gird d w (outcome d w h k g f x)

omit [GenericKit] in
theorem unfasten_gird (x : (Day d.emb w.property).op.pred X) :
    unfasten d w (gird d w x) = x :=
  Emb.inv_app ..

omit [GenericKit] in
theorem gird_unfasten (x : (shields d w).pred X) :
    gird d w (unfasten d w x) = x :=
  Emb.app_inv ..

theorem output_blank {Y : B.N} (p : G.pred Y) :
    output d w h k g f (blank g p) =
      gird d w ((Day d.emb w.property).toOp Y (strike d.R d.emb w.property (f p))) := by
  erw [output, outcome]
  refine congrArg (gird d w).app ?_
  apply congrArg ((Day d.emb w.property).toOp Y)
  refine (report_blank g (k.amp w.property)
    (fun p => (lower d.R d.emb w.property).sp (settle d h (f p))) p).trans ?_
  rw [k.base]
  rfl

abbrev unlace (x : (shields d w).pred X) : Sb (d.A.op.W.eval w (d.emb.op X)) :=
  letI := d.minusQ
  (d.A.op.armorCompare w).sb (X := d.emb.op X) x

omit [GenericKit] in
theorem unlace_gird {Y : B.N} (p : (Day d.emb w.property).pred Y) :
    unlace d w (gird d w ((Day d.emb w.property).toOp Y p)) =
      (p : Sb (d.A.W.eval w (d.emb Y))).op :=
  letI := d.minusQ
  d.A.armorCompare_turnCut w p

abbrev downlink (p : (Day d.emb w.property).pred X.unop) :=
  (p : Sb (d.A.W.eval w (d.emb X.unop))).op

theorem unlace_output (x : A.sys.pred X) :
    unlace d w (output d w h k g f x) =
      g.expose
        (fun p => downlink d w (X := X) ((k.amp w.property).base
          ((lower d.R d.emb w.property).sp (settle d h (f ((G.toOp X.unop).symm p))))))
        (fun i p => downlink d w (X := X) ((k.amp w.property).close i
          ((lower d.R d.emb w.property).sp
            (settle d h (f ((G.toOp (M.bat i ⊗ₒ X.unop)).symm p))))))
        x := by
  erw [output, outcome]
  refine (unlace_gird d w _).trans ?_
  erw [report, Console.expose, Console.expose]
  split <;> rfl

def settleEmb (h : d.R.Full) : (Drum d.R d.emb).Emb (Wing d.R d.emb) :=
  (unveil d.R d.emb).inv (fun {_} p => ⟨settle d h p, rfl⟩)

omit [QLinear B.N] in
theorem settleEmb_apply {Y} (p : (Drum d.R d.emb).pred Y) :
    settleEmb d h p = settle d h p :=
  (unveil d.R d.emb).injective (Emb.app_inv ..)

theorem output_eq_answer (hk : k.Firm) (σ : G.Spec (Wing d.R d.emb))
    (he : ∀ {Y} (p : G.pred Y), f p = unveil d.R d.emb (σ.sp p)) (x : A.sys.pred X) :
    output d w h k g f x =
      gird d w ((answerSpec k g σ w.property).sp x) := by
  have ef : (fun {Y} p => settle d h (f (X := Y) p)) = @σ.sp := by
    funext Y p
    exact (unveil d.R d.emb).injective (he p)
  refine congrArg (gird d w).app ?_
  change (Day d.emb w.property).toOp X.unop
    ((mark g hk (fun p => settle d h (f p)) w.property).hot x) = _
  rw [ef]
  erw [mark_eq_postmark]
  exact ((Day d.emb w.property).toOp X.unop).apply_symm_apply _

end OAI.NumberTheory.Langlands.ArithmeticShtukas.RX
