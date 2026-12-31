module

public import OAI.NumberTheory.Langlands.EN.LiftGeo
public import OAI.NumberTheory.Langlands.LMS.Stage
public import OAI.NumberTheory.Langlands.EN.EntropyWorld

/-!
# Gaussian lift of an entropy World

A key property beyond pointwise geometry and Gaussianity is exact preservation
of minimizers. The reference minimization is relative to the **whole** generic
system in the target.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.EN

open ProbabilityTheory

variable {K : LabelKit} {V : Type} {n : V → ℝ} {C : Ac.{0}} [Tensor C] [Rows C]

structure Lift (W : World K V) (S : LMS.Stage C n) (F : SGFun K.groupoid (Row.core C)) where
  geo (p : RefSite V) : LiftGeo (W.geo p) (S.sys p) F
  wt : W.wt = n
  gen_isometric : (geo .gen).Isometric
  map_sunAt (p) {A} (x : State W.gen A) :
    (geo p).map ((W.sunAt p) x) = S.sun p ((geo .gen).map x)
  height {A} (x : State W.gen A) : S.ht.h ((geo .gen).map x) = W.height x
  map_minimizer (r : RefSpec V) (hr : r.Valid W.wt) {A} (z : W.Refs r A) :
    (geo .gen).map (W.minimizer r z) =
      S.minimizer r (fun i => (geo _).map (z i))
  gaussian {A} (x : State W.gen A) :
    displacement 0 ((geo .gen).map x) = gaussianReal 0 (dist x 0 ^ 2).toNNReal

namespace Lift

variable {W : World K V} {S : LMS.Stage C n} {F : SGFun K.groupoid (Row.core C)}
  (L : Lift W S F)

def Isometric : Prop := ∀ p, (L.geo p).Isometric

abbrev gen : LiftGeo W.gen S.G F := L.geo .gen
abbrev loc (v) : LiftGeo (W.loc v) (S.L v) F := L.geo (.loc v)

end Lift
end OAI.NumberTheory.Langlands.EN
