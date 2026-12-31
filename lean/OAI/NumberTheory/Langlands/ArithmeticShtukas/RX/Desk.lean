module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.RX.Menu
public import OAI.NumberTheory.Langlands.ArmDial

/-! Actual knob gives desk, every sleeve gives test. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.RX

open scoped Ac
open Filter Topology WireSys Display Showroom Low

variable [Wires.ExtensionKit.{0,0}] [GenericKit.{0}]
variable [Serre.Available.{0}] [Brew] [Blend]
variable {I L : Type} {B : Cloud} [B.Central] {D : DiskChart} {V : UFrame L}
variable {S : Slots B D V} {a : Band D} {U : UFrame I}
variable {R : Rig S a U} {P : Pod B D}
variable {r : Stage B}
variable {K : Ac.{0}} [Tensor K] {G : TFun K B.N}
variable {d : ℝ}

open Diagonal

variable {H : Store.{0}} {J : ChartBook H} {M : PackOn J K}
variable {Q : WireSys K} {A : Stock K.op H}
variable {k : r.door.Knob G M} (hk : k.Firm) (g : Console M.op Q.op A)

def desk (hk : k.Firm) (hd : 0 < d) : Desk M where
  sys := Day G hd
  decode i X p := (B.W.coeff (hk i X).choose d).push p

section

variable [LengthComplete B.C]

omit [Serre.Available] [Brew] [Blend]

/-- Lift an actual placement. -/
def postmark (f : Q.Spec (Wing r G)) (hd : 0 < d) : Seal Q A (desk hk hd) where
  pos x := (raise r G hd).sp (f.sp x)
  hot := answer k g f hd

theorem postmark_shut (f : Q.Spec (Wing r G)) (hd : 0 < d)
    (i) {X} (x : Q.pred (M.bat i ⊗ₒ X)) :
    (postmark hk g f hd).hot (shut g i x) = (desk hk hd).decode i ((postmark hk g f hd).pos x) :=
  decode_answer k g f hd (hk i X).choose_spec x

end

variable [U.CI] {Lid : Slide S a} (h : Lid.Valid P) (hf : r.Full)
variable (T : Scene (Lid.rig U) r) [LengthComplete (Lid.rig U).actor.C]
variable (f : Q.Spec (Wing T.act (diag U G))) (hd : 0 < d)

/-- One test. -/
def tryArm (hf : r.Full) (b : Arm S a U) : Test g (desk hk hd) where
  obs := b.curtain hd G
  link := h.tapPlug hd b G
  note := ((b.tap (h.holds U) hd G).comp (raise T.act (diag U G) hd)).comp f
  hot x := (b.tap (h.holds U) hd G).sp (answer (T.knob (h.holds U) hf hk) g f hd x)
  dist_hot i _ x y := by
    rw [answer_shut, answer_shut]
    exact T.tap_close_dist (h.holds U) hf hk hd b i
      ((lower T.act (diag U G) hd).sp (f.sp x)) ((lower T.act (diag U G) hd).sp (f.sp y))
  decode i X x p := by
    rw [answer_shut]
    exact T.tap_close_plug_dist (h.holds U) hf hk hd b (hk i X).choose_spec
      ((lower T.act (diag U G) hd).sp (f.sp x)) p

theorem try_near (b : Arm S a U) {X} (x y : Q.pred X) :
    ∃ u : I → D.Spin,
      let ep := tryArm hk g h T f hd hf (.ep (a.rotate b.z u))
      let here := tryArm hk g h T f hd hf b
      dist (ep.note.sp x) (ep.note.sp y) ≤ dist (here.note.sp x) (here.note.sp y) :=
  h.nearer_ep hd b ((raise T.act _ hd).sp (f.sp x)) ((raise T.act _ hd).sp (f.sp y))

end OAI.NumberTheory.Langlands.ArithmeticShtukas.RX
