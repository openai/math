module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.RX.Wing
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.Console
public import OAI.NumberTheory.Langlands.Low.Door.Knob
public import OAI.NumberTheory.Langlands.Opp

/-! Answer an input via a scene knob or the actual knob. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.RX

open scoped Ac
open Filter Topology WireSys Display Showroom Low Diagonal

variable {K : Ac.{0}} [Tensor K]
variable {H : Store.{0}} {J : ChartBook H} {M : PackOn J K}
variable {P : WireSys K} {A : Stock K.op H}

/-- Coupon of a positively-oriented chart cut (on the negative stock). -/
def shut (g : Console M.op P.op A) (i : J.Chart)
    {X} (p : P.pred (M.bat i ⊗ₒ X)) : A.sys.pred X.op :=
  g.amp.close i (P.toOp _ p)

/-- Empty coupon. -/
def blank (g : Console M.op P.op A) {X} (p : P.pred X) : A.sys.pred X.op :=
  g.amp.base (P.toOp _ p)

theorem eventually_shut (g : Console M.op P.op A) {X : K} (x : A.sys.pred X.op) :
    ∀ᶠ i in J.tails, ∃ p, shut g i p = x :=
  g.full.eventually_close x

theorem dist_shut (g : Console M.op P.op A) (i) {X} (p q : P.pred (M.bat i ⊗ₒ X)) :
    dist (shut g i p) (shut g i q) = dist p q :=
  ((g.amp.hide i).dist_app ..).trans (P.dist_toOp p q)

variable [Wires.ExtensionKit.{0,0}] [GenericKit.{0}]
variable {B : Cloud} [B.Central] [LengthComplete B.C] {r : Stage B}
variable {G : TFun K B.N} (k : r.door.Knob G M)
variable (g : Console M.op P.op A) (f : P.Spec (Wing r G))
variable {d : ℝ} (hd : 0 < d) {X : K}

def answerSpec (hd : 0 < d) : A.sys.Spec (Day G hd).op :=
  g.full.liftSpec (k.amp hd).op ((lower r G hd).comp f).op

def answer (hd : 0 < d) (x : A.sys.pred X.op) : (Day G hd).pred X :=
  ((Day G hd).toOp _).symm ((answerSpec k g f hd).sp x)

theorem answer_shut (i) (p : P.pred (M.bat i ⊗ₒ X)) :
    answer k g f hd (shut g i p) = (k.amp hd).close i ((lower r G hd).sp (f.sp p)) := by
  unfold answer shut answerSpec
  rw [Amplifier.liftSpec_close]
  rfl

theorem answer_blank (p : P.pred X) :
    answer k g f hd (blank g p) = (raise r G hd).sp (f.sp p) := by
  have e : answer k g f hd (blank g p) = (k.amp hd).base ((lower r G hd).sp (f.sp p)) := by
    unfold answer answerSpec blank
    rw [Amplifier.liftSpec_base]
    rfl
  rw [e, k.base]; rfl

theorem decode_answer {i a} (hb : k.Decoder i X a)
    (p : P.pred (M.bat i ⊗ₒ X)) :
    answer k g f hd (shut g i p) =
      (B.W.coeff a d).push ((raise r G hd).sp (f.sp p)) :=
  (answer_shut ..).trans (hb.decode ..)

omit [GenericKit] [LengthComplete B.C] in
theorem knob_dances :
    (k.amp hd).op.Dances k.ρ (fun Y => (B.R.controller d).storage (G Y.unop)) where
  support i p := (k.dances hd).support i p
  equiv hm X p := by
    obtain ⟨q,rfl⟩ := ((Deck r G hd).toOp (M.bat _ ⊗ₒ X.unop)).surjective p
    erw [← M.relocate_op _ hm q]
    exact (k.dances hd).equiv hm q

theorem answer_move (m) (x : A.sys.pred X.op) :
    answer k g f hd ((A.ctrl.storage X.op).move m x) =
      ((B.R.controller d).storage (G X)).move (k.ρ.move m) (answer k g f hd x) :=
  Amplifier.liftSpec_move g.full ((lower r G hd).comp f).op g.dances (knob_dances k hd) _ _

theorem answer_support {j} {x : A.sys.pred X.op} (hx : (A.ctrl.storage X.op).Supports j x) :
    ((B.R.controller d).storage (G X)).Supports (k.ρ.region j) (answer k g f hd x) :=
  Amplifier.liftSpec_support g.full ((lower r G hd).comp f).op g.dances (knob_dances k hd) hx

end OAI.NumberTheory.Langlands.ArithmeticShtukas.RX
