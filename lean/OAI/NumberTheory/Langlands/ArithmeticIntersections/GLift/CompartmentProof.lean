module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.GLift.CompartmentAPI
public import OAI.Combinatorics.Langlands.FlagLayerTheorem.FlagLayerAPI
public import OAI.NumberTheory.Langlands.EN.Joint
public import OAI.NumberTheory.Langlands.LMS.JAPI
public import OAI.NumberTheory.Langlands.Arrows.AtlasPrism
public import OAI.NumberTheory.Langlands.LMS.Convolution
import OAI.NumberTheory.Langlands.ArithmeticIntersections.GLift.GLiftMix
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.SetupReceipt
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.SetupWindow
import OAI.NumberTheory.Langlands.Search.Postage.LocalPostage
import OAI.NumberTheory.Langlands.Search.PairHeadClosure

/-!
# Post sky emitter compartments via arithmetic Gaussian lifts
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.GLift

open Combinatorics.Langlands

open EN Arrows Arith Search

attribute [local instance] pairHead

section

variable {K : LabelKit} {R : Arith} [HaveSun] [Full R]
  {N : Sky K R} (G : GLift N) [G.Good]
  (t : PosReal) {V : Type} (p : V → R.Place)

theorem postage (conv : LMS.ConvolutionAPI.{0}) (B : ALab K)
    (hc : Pairwise (fun i j => (p i).Coprime (p j))) :
    Postage (N.world p) B (R.setup p) (G.row t B.lab) t.val
      (fun q x => (G.world p t).site q x) where
  wt := rfl
  zero := (G.gen t).map_zero _
  solar v x := (G.solar t (p v) x).symm
  height x := G.height t x
  optimizer hs z := G.mapsMin p hc t hs z
  mix := G.mixes conv t B.lab
  closed_dist v _ _ _ _ := (G.loc t (p v)).dist_sq _ _

end

public theorem compartmentAPI_of [LMS.JTheory.{0}] [FlagLayerTheorem.{0}]
    [AtlasPrismTheorem] [EmJointTheorem] (conv : LMS.ConvolutionAPI.{0}) :
    CompartmentAPI where
  postActual _ _ _ {K R} _ _ {N} _ G _ {P hr} g X {Λ} hΛ hX := by
    have hm : 0 < den (Sb (g.gen X)) := hX.trans_eq (Sb.rk_top _).symm
    let t : PosReal := ⟨(den (Sb (g.gen X)) * Λ ^ 2)⁻¹, by positivity⟩
    let A := G.row t (P.label X).lab
    have hd : A.dim = 1 := G.dim t _
    have ha : A.bdl.Neutral := G.neutral t _
    refine ⟨t, Postage.map g.genState (fun x => A.toScore (G.gen t x)), ?_, Postage.map_val _ _⟩
    intro V p hc hs _ hp B w U
    have hdegree : U.degree X = ((N.world p).flagDegree g X).degree :=
      (N.world p).degree_eq (hp := hp) (w := w)
    rw [hdegree]
    have pay := G.postage t p conv (P.label X) hc
    have receipt := setup_receipt hs ha hd
    exact ⟨pay.basic g receipt hΛ hm rfl, fun v Q =>
      ⟨_, pay.plus (w := w) (hp := hp) (i := g) receipt Q
        (setup_window p v hd) hΛ hm rfl⟩⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.GLift
