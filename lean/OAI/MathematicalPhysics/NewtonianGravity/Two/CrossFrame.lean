module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.CrossDefs
public import OAI.MathematicalPhysics.NewtonianGravity.Pair.Plane

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Two

/-- A pair of matrices (east then north). -/
abbrev FrmLin := (Pair →L[ℝ] Pair) × (Pair →L[ℝ] Pair)

/-- Ambient frame variables: planar center, east matrix, north matrix. -/
abbrev Frm := Pair × FrmLin

/-- Both determinants one. -/
def FrmLin.Good (A : FrmLin) : Prop := A.1.det = 1 ∧ A.2.det = 1

namespace Frm

/-- Frame constraint. -/
def Good (p : Frm) : Prop := p.2.Good

/-- A compact set of frames. -/
def ballSet (r M : ℝ) : Set Frm := {p | p.Good ∧ ‖p.1‖ ≤ r ∧ ‖p.2‖ ≤ M}

theorem isClosed_good : IsClosed {p : Frm | p.Good} :=
  (isClosed_eq (ContinuousLinearMap.continuous_det.comp continuous_snd.fst)
    continuous_const).inter
    (isClosed_eq (ContinuousLinearMap.continuous_det.comp continuous_snd.snd)
      continuous_const)

theorem isCompact_ballSet (r M : ℝ) : IsCompact (ballSet r M) := by
  have ball (E : Type) [NormedAddCommGroup E] [ProperSpace E] (c : ℝ) :
      IsCompact {x : E | ‖x‖ ≤ c} := by
    simpa only [Metric.closedBall, dist_zero_right] using isCompact_closedBall (0 : E) c
  exact ((ball Pair r).prod (ball FrmLin M)).inter_left isClosed_good

/-- Crossed coordinates for a frame and two bindings. -/
def pt (p : Frm) (b : Pair) : Port 3 := ((p.1, 0), b)

end Frm

namespace FrmLin

open ContinuousLinearMap

/-- Diagonal blocks of an endomorphism of the full center. -/
def restrict : (Center 3 →L[ℝ] Center 3) →L[ℝ] FrmLin :=
  let post := compL ℝ Pair (Center 3) Pair
  let pre := (compL ℝ Pair (Center 3) (Center 3)).flip
  ((post (fst ..)).comp (pre (inl ..))).prod ((post (snd ..)).comp (pre (inr ..)))

theorem east (B : Center 3 →L[ℝ] Center 3) (v : Pair) :
    (restrict B).1 v = (B (v, 0)).1 := rfl

theorem north (B : Center 3 →L[ℝ] Center 3) (v : Pair) :
    (restrict B).2 v = (B (0, v)).2 := rfl

end FrmLin

/-- Pushed frame at fixed exterior bindings. -/
def Cross.push (F : Cross 3) (p : Frm) (b : Pair) : Frm :=
  ((F (p.pt b)).1.1, FrmLin.restrict (F.block (p.pt b)) * p.2)

open ContinuousLinearMap
open scoped OAI.MathematicalPhysics.NewtonianGravity.Pair

/-!
## Opt-in instance cache for frames

Use `open scoped OAI.MathematicalPhysics.NewtonianGravity.Pair OAI.MathematicalPhysics.NewtonianGravity.Two.FrameCache`. Definitionally equal to standard instances.
-/

namespace FrameCache

cache_space (priority := 1001) FrmLin

scoped instance (priority := 1001) matRing : Ring FrmLin := inferInstance
scoped instance (priority := 1001) : Semiring FrmLin := matRing.toSemiring
scoped instance (priority := 1001) : Mul FrmLin := matRing.toMul
scoped instance (priority := 1001) : One FrmLin := matRing.toOne
scoped instance (priority := 1001) : Monoid FrmLin := matRing.toMonoid
scoped instance (priority := 1001) : Algebra ℝ FrmLin := inferInstance

cache_space (priority := 1001) Frm

end FrameCache

open scoped FrameCache

namespace FrmLin

variable (A B : FrmLin)

/-- Pairwise adjugate. -/
def adj : FrmLin →L[ℝ] FrmLin :=
  Pair.adj.prodMap Pair.adj

theorem adj_def : adj A = (Pair.adj A.1, Pair.adj A.2) := rfl

theorem good_one : Good 1 :=
  ⟨Pair.det_one, Pair.det_one⟩

theorem Good.mul {A B : FrmLin} (ha : Good A) (hb : Good B) : Good (A * B) := by
  have h {a b : Pair.End} (h : a.det = 1) (h' : b.det = 1) : (a * b).det = 1 := by
    rw [Pair.det_mul, h, h', one_mul]
  exact ⟨h ha.1 hb.1, h ha.2 hb.2⟩

theorem Good.adj {A : FrmLin} (ha : Good A) : Good (adj A) :=
  ⟨(Pair.det_adj _).trans ha.1, (Pair.det_adj _).trans ha.2⟩

theorem Good.adj_mul {A : FrmLin} (ha : Good A) : FrmLin.adj A * A = 1 :=
  Prod.ext (Pair.adj_mul_cancel ha.1) (Pair.adj_mul_cancel ha.2)

theorem Good.mul_adj {A : FrmLin} (ha : Good A) : A * FrmLin.adj A = 1 :=
  Prod.ext (Pair.mul_adj_cancel ha.1) (Pair.mul_adj_cancel ha.2)

/-- Block diagonal endomorphism on the full center. -/
def full : FrmLin →L[ℝ] (Center 3 →L[ℝ] Center 3) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun p => p.1.prodMap p.2
      map_add' := fun _ _ => ContinuousLinearMap.ext fun _ => rfl
      map_smul' := fun _ _ => ContinuousLinearMap.ext fun _ => rfl }

theorem full_apply (x : Center 3) : full A x = (A.1 x.1, A.2 x.2) := rfl

theorem full_one : full 1 = 1 :=
  ContinuousLinearMap.ext fun _ => rfl

theorem full_mul : full (A * B) = full A * full B :=
  ContinuousLinearMap.ext fun _ => rfl

theorem restrict_full : restrict (full A) = A :=
  Prod.ext (ContinuousLinearMap.ext fun _ => rfl) (ContinuousLinearMap.ext fun _ => rfl)

/-- Block diagonality. -/
def IsDiag (C : Center 3 →L[ℝ] Center 3) : Prop := full (restrict C) = C

theorem isDiag_full : IsDiag (full A) := congrArg full (restrict_full A)

variable {C D : Center 3 →L[ℝ] Center 3}

theorem IsDiag.restrict_mul (hc : IsDiag C) (hd : IsDiag D) :
    restrict (C * D) = restrict C * restrict D := by
  rw [← hc, ← hd, ← full_mul, restrict_full, restrict_full, restrict_full]

theorem IsDiag.mul (hc : IsDiag C) (hd : IsDiag D) : IsDiag (C * D) := by
  rw [← hc, ← hd, ← full_mul]
  exact isDiag_full _

theorem isDiag_of_cross_zero (hc : ∀ x, (C (x, 0)).2 = 0)
    (hd : ∀ x, (C (0, x)).1 = 0) : IsDiag C := by
  refine ContinuousLinearMap.ext ?_
  rintro ⟨x, y⟩
  rw [full_apply, east, north]
  dsimp only
  have hc' : C (x, y) = C (x, 0) + C (0, y) := by rw [← map_add, Prod.mk_add_mk, add_zero, zero_add]
  rw [hc']
  refine Prod.ext ?_ ?_
  · exact ((congrArg (_ + ·) (hd _)).trans (add_zero _)).symm
  · exact ((congrArg (· + _) (hc _)).trans (zero_add _)).symm

/-- A symplectic map preserving the plane has no off-diagonal blocks. -/
theorem diag_of_planar (h : Symp.Preserves (centerForm 3) (centerForm 3) C)
    (hc : ∀ x, (C (x, 0)).2 = 0) : IsDiag C ∧ (restrict C).Good := by
  have eq (a b : Pair × Pair) :
      Pair.area (C a).1 (C b).1 + Pair.area (C a).2 (C b).2
      = Pair.area a.1 b.1 + Pair.area a.2 b.2 := by
    have f := Symp.prodForm_apply Pair.area Pair.area
    exact (f (C a) (C b)).symm.trans ((h a b).trans (f a b))
  let P := (restrict C).1
  have he : P.det = 1 := (Pair.preserves_iff P).mp fun a b => by
    change Pair.area (C (a, 0)).1 (C (b, 0)).1 = Pair.area a b
    simpa only [hc, map_zero, add_zero] using eq (a, 0) (b, 0)
  have hn (x : Pair) : (C (0, x)).1 = 0 := by
    refine Pair.area_ext fun y => ?_
    let v := Pair.adj P y
    have hv : (C (v, 0)).1 = y :=
      congrArg (fun g : Pair.End => g y) (Pair.mul_adj_cancel he)
    simpa only [hv, hc, map_zero, zero_apply, add_zero] using eq (0, x) (v, 0)
  refine ⟨isDiag_of_cross_zero hc hn, he, (Pair.preserves_iff _).mp fun a b => ?_⟩
  change Pair.area (C (0, a)).2 (C (0, b)).2 = Pair.area a b
  simpa only [hn, map_zero, zero_add] using eq (0, a) (0, b)

end FrmLin

end OAI.MathematicalPhysics.NewtonianGravity.Two
