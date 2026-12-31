module

public import OAI.NumberTheory.Langlands.Low.Door.Recenter
import OAI.NumberTheory.Langlands.Wires.Lattice

/-! # Door with centered wires -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.Cloud
open scoped Ac

variable [Wires.ExtensionKit.{0,0}] (A : Cloud)
  {d : ℝ} {X : A.center.N} (p : Sb (A.center.W.eval d X))

lemma center_move (m) :
    A.center.R.moveSb m p = A.R.moveSb (X := A.decenter X) m p := by
  obtain ⟨f,rfl⟩ := A.center.W.column p
  rw [A.center.R.moveSb_range]
  exact (A.R.moveSb_range (X := A.decenter X) (Y := A.decenter X) m
    (d := d) (A.center.W.coeff f d)).symm

lemma center_supports (r) :
    A.center.R.SupportsSb r p ↔ A.R.SupportsSb (X := A.decenter X) r p := by
  constructor <;> intro h m n hn
  · exact (A.center_move p _).symm.trans ((h hn).trans (A.center_move p _))
  · exact (A.center_move p _).trans ((h hn).trans (A.center_move p _).symm)

lemma center_cyl (Y : A.center.N) :
    A.center.R.cyl Y p = A.R.cyl (X := A.decenter X) (A.decenter Y) p := by
  obtain ⟨f,rfl⟩ := A.center.W.column p
  rw [A.center.R.cyl_range]
  exact (A.R.cyl_range (X := A.decenter X) (Y := A.decenter X) (A.decenter Y)
    (d := d) (A.center.W.coeff f d)).symm

end OAI.NumberTheory.Langlands.Cloud

namespace OAI.NumberTheory.Langlands.Low.Door

open CategoryTheory.Langlands
open scoped Ac

variable [Wires.ExtensionKit.{0,0}] {A : Cloud} [A.Central]
  {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LocalCore C]
  [SemTensor C] [TailTensor C] [Subsingleton (Eval C)] {F : TFun A.N (FB C)}
  {d : ℝ}

variable (L : Door A F) {X Y : A.N}

lemma recenter_graph (p : Mor (win d (F X)) (win d (F Y))) :
    (eval L.recenter d).graphSb (X := A.intoCenter.F X) (Y := A.intoCenter.F Y) p =
      (eval F d).graphSb p := by
  have e {X Y} (f : Mor X Y) :
      (eval L.recenter d).map (A.intoCenter.F.map f) = (eval F d).map f :=
    congrArg (win d).map (L.lift.wire f)
  erw [AF.graphSb_eq_range,AF.graphSb_eq_range,← e,← e]
  rfl

def center (L : Door A F) : Door A.center L.recenter where
  Pair hd X := L.Pair hd (X := A.decenter X)
  free_iff hd X a := (A.center_supports a _).trans (L.free_iff hd _)
  size h := L.size h
  top hd X := L.top hd (A.decenter X)
  bot hd X := L.bot hd (A.decenter X)
  sup h k := L.sup h k
  inf h k := L.inf h k
  push f h := (L.arrow_decode f _).push h
  pull f h := (L.arrow_decode f _).pull h
  cyl Y h := by rw [A.center_cyl]; exact L.cyl (A.decenter Y) h
  down_push hc le h := L.down_push hc le h
  down_pull le h := L.down_pull le h
  tau_graph {d} hd s X := by
    have e := L.recenter_graph (d := d) (X := A.decenter X) (Y := A.decenter X) (tau s _)
    erw [e]
    exact L.tau_graph hd s (A.decenter X)
  product {d hd T X Y} f _ _ _ _ h k l :=
    L.product (T := A.decenter T) (X := A.decenter X) (Y := A.decenter Y) f h k l

end OAI.NumberTheory.Langlands.Low.Door
