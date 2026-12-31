module

public import OAI.NumberTheory.Langlands.ThroughOp
public import OAI.NumberTheory.Langlands.Cloud.CloudCompare
public import OAI.NumberTheory.Langlands.WireSys.OpBasic
import OAI.NumberTheory.Langlands.ThroughTransverse
import OAI.NumberTheory.Langlands.Length.LengthBasic

/-!
# Passing from cloud to opposite armor

When a width is tested in the opposite direction, a through-window cut
in the positive cloud determines canonically an opposite cut for the
negative armor. Indeed this is a wire isomorphism after taking the opposite
of the positive wire system.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open scoped Ac

set_option autoImplicit false

namespace WireSys

universe u

/-- Identity embedding comparing one pull and two pulls. -/
def seqPullEmb {K N M : Ac.{u}} [Tensor K] [Tensor N] [Tensor M]
    (S : WireSys M) (F : TFun K N) (G : TFun N M) :
    ((S.pull G).pull F).Emb (S.pull (F.seq G)) where
  toHom := (Emb.id ((S.pull G).pull F)).toHom
  app_cyl _ _ _ := (S.toPP.map_seq _ _ _).symm
  rk_app _ := rfl

end WireSys

namespace Cloud

variable (A : Cloud) [A.Central] [Abel A.C.op] [Wires.ExtensionKit.{0,0}]
  (d : {x : ℝ // 0 < x})

/-- The isomorphism comparing opposite windows. -/
def turnRaw :
    (A.R.port d.property).sys.op.Emb (A.op.R.port d.property).sys where
  app {X} p := Sb.op (X := A.W.eval d X.unop) p
  app_top := Sb.op_bot _
  app_bot := Sb.op_top _
  app_inf _ _ := Sb.op_sup ..
  app_sup _ _ := Sb.op_inf ..
  app_map f p := Sb.op_pull ((A.W.eval d).map f.unop) p
  app_pre f p := Sb.op_push ((A.W.eval d).map f.unop) p
  app_cyl Y X p := by exact (A.R.cyl_op p Y.unop).symm
  rk_app {X} p := by
    let x := A.W.eval d X.unop
    change (len A.C.op).sb (Sb.op (X := x) p) / d =
      (len A.C).sb (⊤ : Sb x) / d - (len A.C).sb (p : Sb x) / d
    erw [len_sb_op, Length.sb_top, sub_div]

theorem turnRaw_surjective : (A.turnRaw d).Surjective := by
  intro X p
  exact ⟨Sb.unop (U := (A.W.eval d X.unop).op) p, Sb.op_unop p⟩

variable [QLinear A.op.C]
  {K : Ac.{0}} [Tensor K] (G : TFun K A.N)

/-- Wire functor to the opposite armor. -/
abbrev turnWire : TFun K.op A.op.armor.B.N :=
  G.op.seq A.op.armorInner.incl

/-- Embedding to the opposite armor. -/
def armorTurn :
    ((A.R.port d.property).sys.pull G).op.Emb
      ((A.op.armor.port d).sys.pull (A.turnWire G)) :=
  let i := (A.op.armorCompare d).symm (A.op.armorCompare_surjective d)
  ((A.op.armor.port d).sys.seqPullEmb _ _).comp
    (((i.comp (A.turnRaw d)).pull G.op).comp ((A.R.port d.property).sys.pullOp G))

variable {Y : A.N}

/-- Opposite cut, narrowed. -/
def turnCut (p : Sb (A.W.eval d Y)) :
    Sb ((A.op.armor.eye d).eval (A.op.armorInner.incl Y.op)) :=
  ((A.op.armorCompare d).symm (A.op.armorCompare_surjective d)).sb p.op

theorem armorTurn_apply {X : K} (p : ((A.R.port d.property).sys.pull G).pred X) :
    A.armorTurn d G (((A.R.port d.property).sys.pull G).toOp X p) =
      A.turnCut d (Y := G X) p := rfl

lemma armorCompare_turnCut (p : Sb (A.W.eval d Y)) :
    (A.op.armorCompare d).sb (X := Y.op) (A.turnCut d p) = p.op :=
  (A.op.armorCompare d).sb_symm _ _

lemma move_turnCut (p : Sb (A.W.eval d Y)) (m : A.S.Move) :
    ((A.op.armor.ctrl d).storage _).move m (A.turnCut d p) =
      A.turnCut d (((A.R.controller d).storage _).move m p) := by
  apply (A.op.armorCompare d).sb_injective (X := Y.op)
  refine (A.op.armorCompare_run d _ m).trans ?_
  rw [armorCompare_turnCut, armorCompare_turnCut]
  exact A.R.moveSb_op p m

lemma supports_turnCut (p : Sb (A.W.eval d Y)) (r : A.S.Region)
    (h : (A.R.controller d).Supports r p) :
    (A.op.armor.ctrl d).Supports r (A.turnCut d p) := by
  intro m n hmn
  erw [move_turnCut, move_turnCut]
  exact congrArg (A.turnCut d) (h hmn)

theorem turnCut_surjective : Function.Surjective (A.turnCut d (Y := Y)) := by
  intro p
  refine ⟨Sb.unop (U := (A.W.eval d Y).op) ((A.op.armorCompare d).sb p), ?_⟩
  exact (A.op.armorCompare d).sb_injective (X := Y.op)
    ((A.armorCompare_turnCut d _).trans (Sb.op_unop _))

theorem armorTurn_surjective : (A.armorTurn d G).Surjective :=
  fun X => A.turnCut_surjective d (Y := G X.unop)

end Cloud
end OAI.NumberTheory.Langlands
