module

public import OAI.NumberTheory.Langlands.AR.Series
public import OAI.NumberTheory.Langlands.AR.Overlay
public import OAI.NumberTheory.Langlands.ULPlan.BundleWin
public import OAI.NumberTheory.Langlands.ULPlan.Complete

/-!
# Limit row realizations
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.AR.Series

variable {I J : Type} {n : I → ℝ} (s : Series n J) [Serre.Available.{0}]

@[instance_reducible]
def gen : AF s.rows.cat s.genPlan.cat :=
  s.genPlan.bundle (fun i => (s.eval i).seq (s.R i).gen) s.gen_ok

@[instance_reducible]
def win (v : I) : AF s.rows.cat (Win (s.locPlan v).cat) :=
  (s.locPlan v).bundleWin (fun i => (s.eval i).seq ((s.R i).win v))
    (fun X => s.loc_ok X v)

@[simp] theorem gen_rep (X : s.rows.cat) (i : J) :
    (s.gen X).rep i = (s.R i).gen (s.eval i X) := rfl

@[simp] theorem win_rep (v : I) (X : s.rows.cat) (a b : ℝ) (i : J) :
    (s.win v X a b).rep i = (s.R i).win v (s.eval i X) a b := rfl

theorem gen_map {X Y} (f : Mor X Y) :
    s.gen.map f = s.genPlan.map _ _ (fun i => (s.R i).gen.map ((s.eval i).map f)) := rfl

theorem win_map (v : I) {X Y} (f : Mor X Y) (a b : ℝ) :
    ((s.win v).map f).seg a b =
      (s.locPlan v).map _ _ (fun i => (((s.R i).win v).map ((s.eval i).map f)).seg a b) := rfl

theorem win_ch (v : I) (X : s.rows.cat) (a b c d : ℝ) :
    (s.win v X).ch a b c d =
      (s.locPlan v).map _ _ (fun i => ((s.R i).win v (s.eval i X)).ch a b c d) := rfl

theorem gen_bipIso (X Y : s.rows.cat) :
    s.gen.bipIso X Y =
      s.genPlan.iso _ _ (fun i => (s.R i).gen.bipIso (s.eval i X) (s.eval i Y)) :=
  s.genPlan.bundle_bipIso (fun i => (s.eval i).seq (s.R i).gen) s.gen_ok X Y

/-- Space of possible ultralimit arithmetic structures on this carrier. -/
abbrev Cap := Overlay n s.gen s.win

end OAI.NumberTheory.Langlands.AR.Series
