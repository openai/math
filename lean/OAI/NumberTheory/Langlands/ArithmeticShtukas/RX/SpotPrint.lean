module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.RX.Spot
public import OAI.NumberTheory.Langlands.ArmDial
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Showroom.EP
import OAI.NumberTheory.Langlands.UFrame.BlendWindow

/-! Print of a visible cut; static detection. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.RX

open CategoryTheory.Langlands

open scoped Ac
open Filter Topology WireSys Display Showroom Low

variable [Wires.ExtensionKit.{0,0}] [GenericKit.{0}]
variable [Serre.Available.{0}] [Brew] [Blend]
variable {I L : Type} {B : Cloud} [B.Central] {D : DiskChart} {V : UFrame L}
variable {S : Slots B D V} {a : Band D} {U : UFrame I}
variable {R : Rig S a U} {P : Pod B D}
variable {r : Stage B} (T : Scene R r)
variable {K : Ac.{0}} [Tensor K] (G : TFun K B.N)
variable {d : ℝ}

local notation "DG" => diag U G
local notation "Here" => Drum r G

variable {X : K}

/-- Static inclusion from the bank. -/
def pipe (R : Rig S a U) (G : TFun K B.N) (hd : 0 < d) : (Bank U G hd).Emb (Eye R G hd) :=
  Emb.pull (R.staticEmb hd) _

omit [GenericKit] [B.Central] in
theorem plug_pipe (R : Rig S a U) (G : TFun K B.N) (hd : 0 < d) (p : (Day G hd).pred X) :
    R.plug hd G p = pipe R G hd ((samples U G hd).cls fun _ => p) :=
  congrArg R.static.sub (U.bdiag_sub B d _ p)

omit [GenericKit] in
theorem aim_pipe (h : R.Holds P) (hd : 0 < d) (z : a.Ends I) (p : (Bank U G hd).pred X) :
    (aim h G hd z).sp (pipe R G hd p) = p :=
  ep_static_sub h _ _

omit [GenericKit] in
theorem aim_plug (h : R.Holds P) (hd : 0 < d) (z : a.Ends I) (p : (Day G hd).pred X) :
    (aim h G hd z).sp (R.plug hd G p) = (samples U G hd).cls fun _ => p :=
  by rw [plug_pipe, aim_pipe]

omit [GenericKit] in
theorem pipe_print (h : R.Holds P) (hd : 0 < d) (p : I → (Day G hd).pred X) :
    R.Print (X := G X) (pipe R G hd ((samples U G hd).cls p)) (p ∘ Prod.fst) := by
  refine (ambient_static_sub h (U.bsub _ d ((DG) X) p)).trans ?_
  rw [U.tint_bsub]
  simp only [a.g.bdiag_sub]
  rfl

omit [GenericKit] in
theorem plug_print (h : R.Holds P) (hd : 0 < d) (p : (Day G hd).pred X) :
    R.Print (X := G X) (R.plug hd G p) (fun _ => p) := by
  rw [plug_pipe]
  exact pipe_print G h hd (fun _ => p)

theorem box_pair (hd : 0 < d) (p : I × D.Pt → (Here).pred X) (q : (Eye R G hd).pred X) :
    T.act.door.Pair hd (X := (DG) X) (genRed d (box T G p)) q ↔
    R.Print (X := G X) q (fun j => strike r G hd (p j)) := by
  unfold box
  rw [T.double.genRed_genStitch]
  exact T.double_pair ..

variable [LengthComplete R.actor.C]

theorem box_print (hd : 0 < d) (p : I × D.Pt → (Here).pred X)
    (hp : (visible T.act DG).mem (box T G p)) :
    R.Print (X := G X) (strike T.act DG hd (box T G p)) (fun j => strike r G hd (p j)) :=
  (box_pair ..).mp (T.act.door.pair_openSpec hd (enter _ _ _ hp))

omit [LengthComplete R.actor.C] in
theorem box_const_pair (h : R.Holds P) (hd : 0 < d) (p : (Here).pred X) :
    T.act.door.Pair hd (X := (DG) X) (genRed d (box T G fun _ => p))
      (R.plug hd G (strike r G hd p)) :=
  (box_pair T G hd (fun _ => p) _).mpr (plug_print G h hd (strike r G hd p))

omit [LengthComplete R.actor.C] in
theorem strike_box_const (h : R.Holds P) (hd : 0 < d) (p : (Here).pred X) :
    strike T.act DG hd (box T G fun _ => p) = R.plug hd G (strike r G hd p) :=
  (box_const_pair T G h hd p).cut

theorem spot_const (h : R.Holds P) (p : (Here).pred X) :
    Spot T G h (box T G fun _ => p) (fun _ => p) where
  mem _ hd := ⟨_, box_const_pair T G h hd p⟩
  read hd _ := by rw [strike_box_const _ _ h, aim_plug]

end OAI.NumberTheory.Langlands.ArithmeticShtukas.RX
