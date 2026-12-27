module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Jazz.Grid

/-!
# Vacuum extension on grid

The nominal endpoint bells extend positives by a vacuum
and apply a forward map (spectator port), both read on
ordinary depths and then sampled along grid. We need also
the deep version, using the same depth as the stellar
calculation, projected at the end.
-/

@[expose] public noncomputable section

set_option maxHeartbeats 20000

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Jazz.Trill

open _root_.CategoryTheory CategoryTheory P3.Vol Motion _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Jazz.Grid Log

variable {C : Type*} [Category C] [Preadditive C] [Linear ℝ C]
  [CostCat C] [CostLinear ℝ C] {W : C}
  {s t z : Region W} {V : t.Vacuum Motion.Place.cost}
  {p : Motion.Place → End W} (a : s.Adds V z p)


abbrev full (d : Rise u) (X : PCat s.stage) :=
  (prec s).obj ((point s).obj X) d

abbrev peel (d : Rise u) (X : PCat s.stage) :
    full d X ⟶ full high X :=
  (prec s).π _ _ high

abbrev gridVac (V : t.Vacuum Motion.Place.cost) :=
  (forward _).obj V.softD

abbrev kR := k a.joint
abbrev kL := k a.joint.swap


include a in
omit [CostLinear ℝ C] in
lemma staticPad : s.Adds (V.pull Prod.fst len_cost.poly) z (fun i => p i.1) :=
  a.pull Prod.fst len_cost.poly


@[instance_reducible]
def rightUnit (d : Rise u) (X : PCat s.stage) :
    Proj.Relabel ((kR a).obj (full d X) (gridVac V))
      (full d (a.extend.obj X)) :=
  (staticPad a).unitPM (prec s) (prec t) (prec z) (kR a) _ d

@[instance_reducible]
def leftUnit (d : Rise u) (X : PCat s.stage) :
    Proj.Relabel ((kL a).obj (gridVac V) (full d X))
      (full d (a.extend.obj X)) :=
  ((kL a).braid (kR a) ..).trans (rightUnit a d X)

variable (X : PCat s.stage) (d : Rise u)

private lemma sampleR :
    (forward z).map (a.unitSoft X).hom = (rightUnit a high X).hom :=
  (a.unitSoft X).pull_hom (changeAhead z).re

private lemma sampleL :
    (forward z).map (a.leftSoft X).hom = (leftUnit a high X).hom :=
  (a.leftSoft X).pull_hom (changeAhead z).re


private lemma unitR :
    (kR a).map (peel d X) (𝟙 _) ≫ (rightUnit a high X).hom =
      (rightUnit a d X).hom ≫ peel d (a.extend.obj X) := by
  have h := (staticPad a).unitPM_natural (prec s) (prec t) (prec z) (kR a)
    (X := (point s).obj X) (prec s).ok_id
    (by rw [CategoryTheory.Functor.map_id]; exact (prec z).ok_id)
    d high
  rw [Precision.cut_id] at h
  refine h.trans (congrArg (_ ≫ ·) ?_)
  exact (Precision.cut_congr ((staticPad a).extend.map_id _)).trans ((prec z).cut_id ..)

private lemma unitL :
    (kL a).map (𝟙 _) (peel d X) ≫ (leftUnit a high X).hom =
      (leftUnit a d X).hom ≫ peel d (a.extend.obj X) := by
  rw [leftUnit,leftUnit,← Proj.Relabel.hom_comp,← Proj.Relabel.hom_comp,
    Kronecker.braid_natural_assoc,unitR,Category.assoc]



variable {X} {Z : PCat z.stage} {f : a.extend.obj X ⟶ Z} (m : Forward f)

def portCut :=
  (prec z).cut d d ((point z).map f) ((stable z (m.map _)).ok)

/-- Nominal bell at right spectator. -/
def right :
    (kR a).obj (upper s X) (gridVac V) ⟶ upper z Z :=
  (forward z).map ((a.unitSoft X).hom ≫ z.read m)

/-- Nominal bell at left spectator. -/
def left :
    (kL a).obj (gridVac V) (upper s X) ⟶ upper z Z :=
  (forward z).map ((a.leftSoft X).hom ≫ z.read m)


lemma stripR (h : high ≤ d) :
    ((rightUnit a d X).hom ≫ portCut a d m) ≫ peel d Z =
      (kR a).map (peel d X) (𝟙 _) ≫ right a m := by
  have hp : portCut a d m ≫ peel d Z =
      peel d (a.extend.obj X) ≫ (forward z).map (z.read m) := project z m h
  erw [right,(forward z).map_comp,sampleR,Category.assoc,hp,
    ← Category.assoc ((rightUnit a d X).hom),← unitR,Category.assoc]



lemma stripL (h : high ≤ d) :
    (((kL a).braid (kR a) _ _).hom ≫ (rightUnit a d X).hom ≫ portCut a d m) ≫ peel d Z =
      (kL a).map (𝟙 _) (peel d X) ≫ left a m := by
  rw [← Category.assoc _ ((rightUnit a d X).hom),Proj.Relabel.hom_comp]
  have hp : portCut a d m ≫ peel d Z =
      peel d (a.extend.obj X) ≫ (forward z).map (z.read m) := project z m h
  erw [left,(forward z).map_comp,sampleL,Category.assoc,hp,
    ← Category.assoc ((leftUnit a d X).hom),← unitL,Category.assoc]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Jazz.Trill
