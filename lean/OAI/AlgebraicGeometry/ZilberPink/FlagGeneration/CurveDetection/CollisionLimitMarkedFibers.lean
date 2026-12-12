module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.CollisionGeometry
public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.BettiLifting
public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.MarkedMap
import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.Evaluation

/-!
# Simple connectivity of marked fibers
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open Matrix

namespace CollisionLimit

open LineCohomology Transport

variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
  {ι : Type} [Fintype ι] {B : BoundaryPair E ι} {G : Geometry B} {D : CollisionGeometry G}

open Polynomial

def pilot (G : Geometry B) : G.Choice where
  openBase := pass G.open.base
  lift := pass G.interior.incl

lemma lift_over (G : Geometry B) : G.toStrip.Over G.open B.loc (pilot G).lift.toHom :=
  G.toStrip.shrink_over ..

lemma good_open (G : Geometry B) (p : B.U.Pt) (z) :
    G.open.Good p z ↔ G.toStrip.Good (B.loc.pt p) z :=
  G.toStrip.shrink_good ..

lemma wet (p : B.U.Pt) : ¬ Geometry.Edge (B.loc.pt p) := by
  change B.coord _ none ≠ 0
  rw [B.coord_loc]
  exact ((B.good_open _).mp (B.open.good_coord p)).2

lemma dry (p : B.D.Pt) : Geometry.Edge (B.base.pt p) :=
  congrFun (B.coord_base p) none

lemma crisp (h : G.Good) : Crisp G.open (G.d+1) where
  monic := h.monic.map _
  degree := (h.monic.natDegree_map _).trans h.degree
  simple p c := by
    rw [Geometry.open,G.toStrip.shrink_eval]
    intro e
    exact h.simple (B.loc.pt p) c e (fun k => wet p k.1)

lemma pilot_good [CocycleExtension] (h : G.Good) : (pilot G).Good :=
  ⟨rfl, rfl, (CocycleExtension.crisp (crisp h)).2 _ rfl⟩

abbrev LimitFiber (D : CollisionGeometry G) := D.cove.out.total.H

def proj (D : CollisionGeometry G) : Pass (LimitFiber D) B.D :=
  pass D.cove.out.base

lemma dry_good (h : D.Good) (p : B.D.Pt) (z) :
    D.cove.out.Good p z ↔ G.toStrip.Good (B.base.pt p) z := by
  rw [h.wind p _ (by rw [B.coord_base]; rfl),B.coord_base,
    show splice _ (0:ℂ) none = 0 from rfl,mul_zero]
  exact (and_iff_left_of_imp (fun k => ((D.cove.good ..).mp k).1)).symm

lemma cold_crisp (h : D.Good) : Crisp D.cove.out D.cove.out.poly.natDegree := by
  -- as In.Wake
  refine ⟨h.monic,rfl,fun p z e => ?_⟩
  unfold Plain.Strip.eval
  rw [derivative_map]
  exact (sep_iff _).mp h.sep p z e

lemma galleries [CocycleExtension] (h : D.Good) : SimplyConnectedFibers (proj D) :=
  (CocycleExtension.crisp (cold_crisp h)).2 _ rfl
