module

public import OAI.NumberTheory.Langlands.Cloud.Emb.EmbExtension
public import OAI.NumberTheory.Langlands.UFrame.BrewWindow
public import OAI.NumberTheory.Langlands.Wires.RunPort
public import OAI.NumberTheory.Langlands.WireSys.Over
public import OAI.NumberTheory.Langlands.WireSys.UL

/-!
# Wire systems at brew ports
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands
open scoped Ac

namespace Cloud.Emb

variable {A B : Cloud} (e : A.Emb B) [Wires.ExtensionKit.{0,0}]
variable {K : Ac.{0}} [Tensor K] {d : ℝ}

/-- Restrict a cloud embedding to one window, keeping sides explicit
about wires. -/
def windowOver (hd : 0 < d) :
    (A.R.port hd).sys.EmbOver e.F (B.R.port hd).sys where
  toOver := e.pp d
  rk_app p := congrArg (· / d) (e.sb_sub p)
  app_cyl Y _ p := e.sub_cyl Y p

/-- Restrict one window to wires given by `G`, mapped up by `e`. -/
def windowEmb (hd : 0 < d) (G : TFun K A.N) :
    ((A.R.port hd).sys.pull G).Emb ((B.R.port hd).sys.pull (G.seq e.F)) :=
  (((A.R.port hd).sys.pullEmb G).seq (e.windowOver hd)).toEmb

end Cloud.Emb

namespace UFrame

variable [Serre.Available.{0}] [Brew]
variable {K : Ac.{0}} [Tensor K]
variable {I : Type} (U : UFrame I) (B : Cloud) {d : ℝ}

local notation "A" => U.brew fun _ => B

/-- Push by a constant arrow. -/
theorem bconst_bsub_push (d : ℝ) {X Y} (f : Mor X Y)
    (p : I → Sb (B.W.eval d X)) :
    U.bsub _ d (U.bconst B Y) (fun i => ((B.W.eval d).map f).push (p i)) =
      (((A).W.eval d).map ((U.bconst B).map f)).push (U.bsub _ d (U.bconst B X) p) := by
  rw [← U.bedge_map]
  exact U.bsub_push _ d d (U.bconst B X) (U.bconst B Y) (fun _ => (B.W.eval d).map f) p

theorem bconst_bsub_pull (d : ℝ) {X Y} (f : Mor X Y)
    (p : I → Sb (B.W.eval d Y)) :
    U.bsub _ d (U.bconst B X) (fun i => ((B.W.eval d).map f).pull (p i)) =
      (((A).W.eval d).map ((U.bconst B).map f)).pull (U.bsub _ d (U.bconst B Y) p) := by
  rw [← U.bedge_map]
  exact U.bsub_pull _ d d (U.bconst B X) (U.bconst B Y) (fun _ => (B.W.eval d).map f) p

variable [Wires.ExtensionKit.{0,0}]

/-- Ultralimit, on ports on fixed wires. -/
def brewUL (hd : 0 < d) (G : TFun K B.N) :
    WireSys.UL U (fun _ => (B.R.port hd).sys.pull G)
      (((A).R.port hd).sys.pull (G.seq (U.bconst B))) where
  cls {X} p := U.bsub _ d (U.bconst B (G X)) p
  surj {X} := U.bsub_surjective _ d (U.bconst B (G X))
  tendsto_len {X} p := (U.bsub_len _ d (U.bconst B (G X)) p).div_const d
  cls_bot {X} := U.bsub_bot _ d (U.bconst B (G X))
  cls_top {X} := U.bsub_top _ d (U.bconst B (G X))
  cls_sup {X} := U.bsub_sup _ d (U.bconst B (G X))
  cls_inf {X} := U.bsub_inf _ d (U.bconst B (G X))
  cls_map f := U.bconst_bsub_push B d (G.map f)
  cls_pre f := U.bconst_bsub_pull B d (G.map f)
  cls_cyl Y X p := by
    refine (U.bconst_bsub_push B d (G.mul X Y).hom
      (fun i => B.R.cyl (G Y) (p i))).trans ?_
    change _ = (((A).W.eval d).map
        (aid _ ≫ₐ (U.bconst B).map (G.mul X Y).hom)).push _
    rw [Mor.aid_seq]
    exact congrArg _ (U.bsub_cyl _ d (U.bconst B (G X)) p (U.bconst B (G Y)))

end UFrame
end OAI.NumberTheory.Langlands
