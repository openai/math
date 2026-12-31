module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Cohom.Film
public import OAI.NumberTheory.Langlands.STFun.SubFrame
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.Optic

/-!
# Transfer through a capacity-preserving realization
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Cohom

open scoped Ac Topology ENNReal
open CategoryTheory.Langlands.Arrow CategoryTheory.Langlands.Prolongation Filter

open ArithmeticIntersections Arith

variable
  {H : Ac.{0}} [Abel H] [Measured H] [Tensor H] [TensorMeasured H]
  {R : Arith}
  {i : TFun H R.C} {t : CohomTape H}
  {S : Arith}
  {P : PrimePlaces S} {r : ℝ} {a : Tape P r}
  {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
  {l : a.Label G} {F : Filter (Profile G)}

structure Capture (i : TFun H R.C) (t : CohomTape H)
    (l : a.Label G) (F : Filter (Profile G)) where
  neutral (X) : NeutralObj (i X)
  rank (X) : R.rk (i X) = len H X
  exact : i.Exact
  dense : i.SubquotDense

  id (p) {u} (hu : 0 < u) : t.rad p hu hu = aid _
  trans (p) {u v w} (hu : 0 < u) (h : u ≤ v) (h' : v ≤ w) :
    t.rad p hu (hu.trans_le h) ≫ₐ t.rad p _ ((hu.trans_le h).trans_le h') =
      t.rad p hu ((hu.trans_le h).trans_le h')
  comm (p q) {u v w z} (hu : 0 < u) (h : u ≤ v) (h' : u ≤ w)
      (hz : 0 < z) (he : u+z=v+w) :
    t.rad p hu (hu.trans_le h) ≫ₐ t.rad q _ hz =
      t.rad q hu (hu.trans_le h') ≫ₐ t.rad p _ hz
  monic (p) {u v} (hu : 0 < u) (h : u ≤ v) : (t.rad p hu (hu.trans_le h)).Monic

  optic : l.Optic F
  mult : a.mult = 1
  uses (p) : p ∈ a.uses
  φ : TFun R.C S.C
  preserves : φ.Exact
  capacity (w Y) : S.capacity w (φ Y) = R.capacity w Y
  rankφ (Y) : S.rk (φ Y) = R.rk Y
  uncharged (X) : NeutralObj (φ (i X))

  width {w} (hw : 0 < w) : IsoA (φ (i (t.T hw))) (a.T w).obj
  commutes (p) {u v} (hu : 0 < u) (hv : 0 < v) (h : u ≤ v) :
    φ.map (i.map (t.rad p hu hv)) ≫ₐ (width hv).hom =
      (width hu).hom ≫ₐ a.radT p u v

namespace Capture

variable (c : Capture i t l F)

abbrev J := i.seq c.φ

def slit {w} (hw : 0 < w) (X : H) :
    IsoA (c.J (t.T hw ⊗ₒ X)) ((a.T w).obj ⊗ₒ c.J X) :=
  c.J.mulFrame (c.width hw) (.refl _)

def piece {w} (hw : 0 < w) {X} (U : Sb (t.T hw ⊗ₒ X)) :
    Sb ((a.T w).obj ⊗ₒ c.J X) :=
  c.J.atSub (c.slit hw X) U

def aim {X} (w) (M : Sb (i X)) : Sb ((a.T w).obj ⊗ₒ c.J X) :=
  l.source.eye F w (c.φ.sub M)

end Capture
end OAI.NumberTheory.Langlands.FundamentalCurve.Cohom
