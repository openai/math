module

public import OAI.AlgebraicGeometry.ZilberPink.AG.QMorph
import OAI.NumberTheory.Transcendence.PeriodRelations.Varieties.Product

/-!
# Realizing schemes as varieties

Use `points`, `qpoints` for the identifications, and `onPts`/`qonPts` (possibly
specify domains explicitly) to realize SFT morphisms.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.AG

open CategoryTheory _root_.AlgebraicGeometry Topology Set
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic

/-- Point type for a scheme. -/
def Space (A : SchFT ℂ) : Type := A.ratPt

instance (A : SchFT ℂ) [_root_.AlgebraicGeometry.IsReduced A.X] : Var (Space A) :=
  show Var A.ratPt from
    { model := A
      points := Equiv.refl A.ratPt
      hol_points := fun _ => regAt_id
      hol_points_symm := fun _ => regAt_id }

/-- Point type for a scheme over qbar. -/
def QSpace (A : SchFT qbar) : Type :=
  Space (A.baseChange (Sp.map (algebraMap qbar ℂ)))

theorem reduced_baseChange {K L : Type} [Field K] [Field L] [PerfectField K]
    (A : SchFT K) [_root_.AlgebraicGeometry.IsReduced A.X] (σ : Sp L ⟶ Sp K) :
    _root_.AlgebraicGeometry.IsReduced (A.baseChange σ).X :=
  OAI.NumberTheory.Transcendence.PeriodRelations.Varieties.red_prod A σ

variable (A : SchFT qbar) [_root_.AlgebraicGeometry.IsReduced A.X]

instance : Var (QSpace A) :=
  have := reduced_baseChange A (Sp.map (algebraMap qbar ℂ))
  inferInstanceAs (Var (Space _))

instance : QForm (QSpace A) where
  qmodel := A
  qcart := A.cart _

end OAI.AlgebraicGeometry.ZilberPink.AG
