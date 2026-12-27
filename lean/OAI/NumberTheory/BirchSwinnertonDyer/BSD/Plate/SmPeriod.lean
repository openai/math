module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sm
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Stage.StageLC
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.CTPer
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.EvCells

/-!
# Period comparison via smooth forms

Zigzag of comparisons: smooth global forms and singular cochains
each map into their Godement derived sections. Both receive maps from
the constant sheaf. These maps are quasi-isomorphisms on manifolds.
We obtain comparisons on diagrams.

This file defines the route `Sm.period` between smooth-form Godement
cohomology and singular. Also constructs the route from global smooth
forms; exposed via GlobPer.
-/

public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

universe v v' v'' u u' u''

namespace BSD.Plate

open Function TopologicalSpace Sing Theory

theorem StageCat.space_metrizable (X : StageCat) : MetrizableSpace (space.obj X) :=
  X.stage.metrizableSpace

theorem StageCat.space_slc (X : StageCat) : StronglyLocallyContractibleSpace (space.obj X) :=
  letI : OpenLC (space.obj X) := X.stage.openLC
  inferInstance

namespace Sm

theorem unit_bijective (D : Dia StageCat) : Bijective (unit.ev D) := by
  apply unit.ev_bijective
  intro i
  exact unit_qi _

theorem fromGlob_bijective (D : Dia StageCat) : Bijective (fromGlob.ev D) := by
  apply fromGlob.ev_bijective
  intro i
  exact fromGlob_qi _

theorem unit_route_bijective : unit.route.Bijective := unit_bijective

private lemma unit_route_bar :
    unit.route.Square unit.route
      ((CS.coeff (starRingEnd ℂ).toAddMonoidHom).pre StageCat.space) bar := by
  apply Route.Square.route
  intro X x
  exact congrArg (fun f => f.app X x) unit_bar.symm

private noncomputable opaque kit :
    {p // p = (CS.toBetti StageCat.space StageCat.space_metrizable ℂ).comp
      (unit.route.inverse unit_route_bijective)} :=
  ⟨_, rfl⟩

/-- Smooth Godement to Betti. -/
def period : Sm.Route ((Sing ℂ).pre StageCat.space) :=
  kit.1

lemma period_eq :
    period = (CS.toBetti StageCat.space StageCat.space_metrizable ℂ).comp
      (unit.route.inverse unit_route_bijective) :=
  kit.2

theorem period_bijective : period.Bijective := by
  rw [period_eq]
  exact (CS.toBetti_bijective _ _ _ StageCat.space_slc).comp
    unit_route_bijective.inverse

theorem period_linear : period.Linear ℂ := by
  rw [period_eq]
  exact (CS.toBetti_linear _ _ _ _).comp (unit_linear.route.inverse _)

theorem period_bar :
    period.Square period bar
      ((tCoeff (starRingEnd ℂ).toAddMonoidHom).pre StageCat.space) := by
  rw [period_eq]
  exact (CS.toBetti_coeff _ _ _).comp (unit_route_bar.inverse _ _)

theorem period_cup :
    Sm.cup.Transport ((tCup ℂ).pre StageCat.space) period period period := by
  rw [period_eq]
  exact (CS.toBetti_cup _ _ _).comp (Sm.unit_cup.route.inverse _ _ _)

theorem period_unit (D : Dia StageCat) (x) :
    period.ev D (unit.ev D x) =
      (D.metrizable_map _ StageCat.space_metrizable).ctPer ℂ x := by
  rw [period_eq, Route.comp_ev, ← Hom.route_ev, Route.inverse_apply]
  rfl

end Sm

namespace Dia

/-- Smooth Godement to Betti. -/
abbrev smPer (D : Dia StageCat) :
    (D.ev Sm).Hom ((D.map StageCat.space).B ℂ) :=
  Sm.period.ev D

lemma smPer_bijective (D : Dia StageCat) : Bijective D.smPer :=
  Sm.period_bijective D

lemma smPer_linear (D : Dia StageCat) : D.smPer.Linear ℂ :=
  Sm.period_linear D

lemma smPer_natural {D E : Dia StageCat} {k : ℤ} (f : D.Hom E k) (x) :
    D.smPer (f.ev Sm x) =
      (f.map StageCat.space).B ℂ (E.smPer x) :=
  Sm.period.natural f x

lemma smPer_bar (D : Dia StageCat) (x) :
    D.smPer (Sm.bar.ev D x) =
      (D.map StageCat.space).extB (starRingEnd ℂ) (D.smPer x) :=
  Sm.period_bar D x

lemma smPer_unit (D : Dia StageCat) (x) :
    D.smPer (Sm.unit.ev D x) =
      (D.metrizable_map _ StageCat.space_metrizable).ctPer ℂ x :=
  Sm.period_unit D x

lemma smPer_cup (D E : Dia StageCat) (x y) :
    (D.tensor E).smPer (Sm.cup.ev D E x y) =
      D.cupAlong E StageCat.space ℂ (D.smPer x) (E.smPer y) :=
  Sm.period_cup D E x y

end Dia

namespace Stage

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  (M : Stage X) (N : Stage Y)

/-- Smooth Godement to Betti. -/
abbrev smPer : M.deRham.RΓ.H.Hom (Betti X ℂ) :=
  Sm.period.vertex (.of M)

lemma smPer_bijective : Bijective M.smPer :=
  Sm.period_bijective (.of (.of M))

lemma smPer_linear : M.smPer.Linear ℂ :=
  Sm.period_linear (.of (.of M))

lemma smPer_pull {f : X → Y} (hf : M.Smooth N f) (x) :
    M.smPer ((M.deRhamPull N hf).RΓ.H x) = bPull hf.continuous ℂ (N.smPer x) :=
  Sm.period.vertex_natural hf.hom x

lemma smPer_bar (x) :
    M.smPer (M.deRhamBar.RΓ.H x) =
      bCoeff X (starRingEnd ℂ).toAddMonoidHom (M.smPer x) :=
  Sm.period_bar (.of (.of M)) x

lemma smPer_unit (x) :
    letI := M.metrizableSpace
    M.smPer (M.deRhamUnit.RΓ.H x) = CS.period X ℂ x :=
  Sm.period_unit (.of (.of M)) x

lemma smPer_cup (x y) :
    M.smPer (M.deRhamCup.RΓ.H x y) =
      bCup X ℂ (M.smPer x) (M.smPer y) :=
  Sm.period_cup.vertex (.of M) x y

end Stage

namespace Glob

/-!
Here prepare the implementation for the small API GlobPer.
-/

private noncomputable opaque kit :
    {p // p = Sm.period.comp Sm.fromGlob.route} :=
  ⟨_, rfl⟩

/-- Implementation for GlobPer. -/
def actual : Glob.Route ((Sing ℂ).pre StageCat.space) :=
  kit.1

lemma actual_eq : actual = Sm.period.comp Sm.fromGlob.route :=
  kit.2

lemma actual_bijective : actual.Bijective := by
  rw [actual_eq]
  exact Sm.period_bijective.comp Sm.fromGlob_bijective

lemma actual_linear : actual.Linear ℂ := by
  rw [actual_eq]
  exact Sm.period_linear.comp Sm.fromGlob_linear.route

lemma actual_bar :
    actual.Square actual Glob.bar
      ((tCoeff (starRingEnd ℂ).toAddMonoidHom).pre StageCat.space) := by
  rw [actual_eq]
  apply Sm.period_bar.comp
  apply Route.Square.route
  intro X x
  exact congrArg (fun f => f.app X x) Sm.fromGlob_bar

lemma actual_cup :
    Glob.cup.Transport ((tCup ℂ).pre StageCat.space) actual actual actual := by
  rw [actual_eq]
  exact Sm.period_cup.comp Sm.fromGlob_cup.route

end Glob
end BSD.Plate

end OAI.NumberTheory.BirchSwinnertonDyer
