module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Box.CapturesG.Lifts
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Dress.ResAccess

/-!
# Dressed restriction: local formulas
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

open P2 SharedCat

open _root_.CategoryTheory CategoryTheory Log Filter

variable {C : Context} {g : Glass C.R} {W : WX C}
variable {x y : W.Box}

lemma Dress.Valid.push_res (g : Glass C.R) {X Y : Dress C}
    (hx : X.Valid) (hy : Y.Valid) (h : X.cell.Refines Y.cell) :
    g.push.map (X.res Y) = (PlayG.res C g).arrow X Y := by
  rw [Dress.res_arrow]
  exact ResPlay.push (g := .clear _) g hx hy h

namespace WX.Box
namespace SeesG
variable {X Y : Dress C} {i : W.α}

/-- Formula for cell restriction. -/
lemma send_res (hx : x.Sees i X) (hy : y.Sees i Y) (r : x.Refines y) :
    hx.send hy r.hom = X.res Y :=
  (ResPlay.send hx hy r).trans (X.res_arrow Y).symm

lemma send_resG (hx : x.SeesG g i X) (hy : y.SeesG g i Y) (r : x.Refines y) :
    hx.send hy (r.sendsG g).hom = g.push.map (X.res Y) :=
  (ResPlay.send hx hy r).trans (hx.valid.push_res g hy.valid (hx.refines hy r)).symm

/-- Generalization for restrictions known to work. -/
lemma send_res_of_works (hx : x.Sees i X) (hy : y.Sees i Y) (r : x.Sends y)
    (h : (PlayG.res C (.clear _)).Works X.cell Y.cell) :
    hx.send hy r.hom = X.res Y :=
  (h.arrow hx hy (PlayG.runs_res r _)).trans (X.res_arrow Y).symm

end SeesG


namespace CapturesG
variable {X Y : W.α → Dress C}

lemma lifts_res (hx : x.Captures X) (hy : y.Captures Y) (r : x.Refines y) :
    hx.Lifts hy r.hom (fun i => (X i).res (Y i)) :=
  fun _ => SeesG.send_res _ _ r

lemma lifts_resG (hx : x.CapturesG g X) (hy : y.CapturesG g Y) (r : x.Refines y) :
    hx.Lifts hy (r.sendsG g).hom (fun i => g.push.map ((X i).res (Y i))) :=
  fun _ => SeesG.send_resG _ _ r

lemma lifts_res_of_works (hx : x.Captures X) (hy : y.Captures Y) (r : x.Sends y)
    (h : ∀ i, (PlayG.res C (.clear _)).Works (X i).cell (Y i).cell) :
    hx.Lifts hy r.hom (fun i => (X i).res (Y i)) :=
  fun i => SeesG.send_res_of_works _ _ r (h i)

end CapturesG
end WX.Box
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
