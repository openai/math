module

public import OAI.NumberTheory.Langlands.AG.EOCharge
public import OAI.NumberTheory.Langlands.AG.GD.Thins
public import OAI.NumberTheory.Langlands.AG.GD.Approximate
public import OAI.NumberTheory.Langlands.AG.GD.Action.ActionPull
public import OAI.NumberTheory.Langlands.AG.ChartedDefs

/-!
# Calibration criterion
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace OAI.NumberTheory.Langlands.AG


open Space

variable {k : Type} [Field k]
variable (p : ℕ) [Fact p.Prime] [ZeroCast k p] [PerfectRing k p]

/-- A charted space with smooth atlas. -/
structure SmoothAtlas (Y : Space k) : Prop where
  charted : Charted Y
  atlas : ∃ (B : CommAlgCat.{0} k) (u : Spec B ⟶ Y) (_ : PerfectLocal p (Spec B)) (d : ℕ),
    Etale u ∧ Function.Surjective (ptMap u) ∧ SmoothModel p (Spec B) d

variable [ChowBM k] [Biv (Space k)] [ChowCharge k]

namespace EO

variable {X Y E : Space k} {G : GD X} {H : GD Y}

/-- Desired pro-isomorphism conclusion. -/
structure Calibrates {s : Set X.Pt} {t : Set Y.Pt} {f : Y ⟶ X}
    (a : GD.Map H G f) (e : ptMap f ⁻¹' s = t) : Prop where
  finiteParts (α : EO G s) : FiniteParts (pull a e α)
  lift (α : EO G s) : ∃ x, charge x = pull a e α
  kernel (x : WK s G.steps) (h : charge x = 0) : WK.pullG a e.subset x = 0

structure Calibrated (G : GD X) (s : Set X.Pt) : Prop where
  finiteParts (α : EO G s) : FiniteParts α
  bijective : Function.Bijective (charge (G := G) (s := s))

/-- Input for the calibration criterion: calibration after any free smooth pullback. -/
def CalibratedOnFree {π : E ⟶ X} (P : G.Action π) (s : Set E.Pt) : Prop :=
  ∀ ⦃U : Space k⦄ ⦃I : GD U⦄ ⦃u : U ⟶ X⦄ (b : GD.Map I G u),
    I.Free p → Calibrated (P.pull b).gd (ptMap (pb.fst π u) ⁻¹' s)

end EO

variable (k)
class EOCalibrationAPI : Prop where
  criterion (p : ℕ) [Fact p.Prime] [ZeroCast k p] [PerfectRing k p]
    {X Y E : Space k} {G : GD X} {H : GD Y}
    {π : E ⟶ X} {P : G.Action π} {s : Set E.Pt} (hs : IsClosed s)
    (h : EO.CalibratedOnFree p P s)
    (hX : PerfectQP X) (hG : PerfectQP G.arr)
    (hY : SmoothAtlas p Y) (hH : Charted H.arr) (flat : Flat H.src)
    (M : EQC G) (r n : ℕ) (hr : M.val.HasRank r)
    (free : GD.FreeSmooth p M n) (free2 : GD.FreeSmooth p M (n+n))
    {f : Y ⟶ E} (a : GD.Map H P.gd f) {t : Set Y.Pt} (e : ptMap f ⁻¹' s = t)
    (thin : H.Thins t)
    (span : ((EQC.pull (H.restrictMap (Y.red t).ι)).obj
      ((EQC.pull (a.trans P.map)).obj M)).Spans n) :
    EO.Calibrates a e

end OAI.NumberTheory.Langlands.AG
