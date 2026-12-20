module
public import OAI.NumberTheory.BSD.C05.TensorWall.Cast
public import OAI.NumberTheory.BSD.C05.TensorWall.Basic
import OAI.NumberTheory.BSD.C04.Herm.Basic
import OAI.NumberTheory.BSD.C04.Herm.Det
import OAI.NumberTheory.BSD.C04.Herm.Block

/-!
# Rational restriction

If a wall system accepts real parameters (widths and thicknesses), one can
restrict to rational ones.
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD
open ShaFiniteness ShaFiniteness.Stage ShaFiniteness.Stage.Obj

variable {C : Stage}

namespace WallAct

variable {ι : Type*} {X : Herm ι ℝ → C.Obj}

theorem rat_cast {A B : Herm ι ℚ} (p : WallPos ι ℚ) :
    A.cast ℝ + (WallPos.cast ℝ p).weight = B.cast ℝ ↔ A + p.weight = B := by
  rw [WallPos.weight_cast, ← Herm.cast_add, (Herm.cast_injective ℝ).eq_iff]

/-- Restriction of wall action to rational data. -/
def rat (D : WallAct WallPos.weight X) :
    WallAct WallPos.weight (fun A : Herm ι ℚ => X (A.cast ℝ)) where
  op p := {
    deg := p.weight
    run A B := (D (WallPos.cast ℝ p)).run (A.cast ℝ) (B.cast ℝ)
    off h := GOp.off _ (by rwa [D.deg, Ne, rat_cast])
  }
  deg _ := rfl
  zero := by
    symm
    refine GOp.ext_on (map_zero WallPos.weight).symm ?_
    intro A B h
    rw [GOp.deg_one, add_zero] at h
    subst B
    rw [GOp.run_one]
    dsimp only
    rw [map_zero, D.zero, GOp.run_one]
  add p q := by
    refine GOp.ext ((map_add WallPos.weight p q).trans (add_comm ..)) ?_
    funext A B
    rw [GOp.run_mul_right _ _ rfl]
    dsimp only
    rw [map_add, D.add]
    exact GOp.run_mul_right _ _ (by rw [D.deg, rat_cast]) _

variable (D : WallAct WallPos.weight X)

theorem rat_run (p : WallPos ι ℚ) (A B : Herm ι ℚ) :
    (D.rat p).run A B = (D (WallPos.cast ℝ p)).run (A.cast ℝ) (B.cast ℝ) := rfl

theorem rat_range (p : WallPos ι ℚ) (A : Herm ι ℚ) :
    (D.rat p).range A = (D (WallPos.cast ℝ p)).range (A.cast ℝ) := by
  rw [GOp.range, D.rat_run, ← GOp.range_eq]
  rw [D.deg, rat_cast, D.rat.deg, sub_add_cancel]

theorem rat_single_range (a : Wall ι) (s : Thick ℚ) (A : Herm ι ℚ) :
    (D.rat.single a s).range A = (D.single a (Thick.cast ℝ s)).range (A.cast ℝ) := by
  rw [single, D.rat_range, WallPos.cast_single, single]

theorem rat_triangleAt_iff (A : Herm ι ℚ) (y z : ι) :
    D.rat.TriangleAt A y z ↔ D.TriangleAt (A.cast ℝ) y z := by
  simp only [TriangleAt, D.rat_single_range, Thick.cast_self]

end WallAct

theorem Herm.reindex_cast_rat {ι κ : Type*} {e : ι ≃ κ} {A : Herm ι ℚ} {B : Herm κ ℚ}
    (h : A.reindex e = B) :
    (A.cast ℝ).reindex e = B.cast ℝ := congrArg (Herm.cast ℝ) h

theorem Herm.block_cast_rat {ι κ : Type*} {A : Herm ι ℚ} {B : Herm κ ℚ} {S}
    (h : A.block B = S) :
    (A.cast ℝ).block (B.cast ℝ) = S.cast ℝ :=
  (Herm.cast_block ..).symm.trans (congrArg (Herm.cast ℝ) h)

theorem WallAct.Cover.rat {ι : Type*} {X : Herm ι ℝ → C.Obj} {D : WallAct WallPos.weight X}
    (h : D.Cover) : D.rat.Cover := by
  intro a b e A s t hA
  rw [GOp.Cover, D.rat_single_range, D.rat_single_range]
  apply h e
  have hs : ((s.val + t.val) • a.sq ℚ).cast ℝ =
      ((Thick.cast ℝ s).val + (Thick.cast ℝ t).val) • a.sq ℝ := by
    rw [Thick.val_cast, Thick.val_cast, ← Rat.cast_add]
    exact Herm.changeAdd_smul_sq (algebraMap ℚ ℝ).toAddMonoidHom ..
  rw [← hs, ← Herm.cast_sub]
  exact hA.cast ℝ

variable {c : ℝ}

/-- Restrict a wall system to rational data. -/
@[implicit_reducible] def WallSys.rat {ι : Type*} [Finite ι] (W : WallSys ι ℝ C c) : WallSys ι ℚ C c where
  obj A := W.obj (A.cast ℝ)
  D := W.D.rat
  vol A := by rw [W.vol, Herm.delta_cast]; rfl
  cover := W.cover.rat

variable {ι κ : Type} [Finite ι] [Finite κ]

namespace SymWall

variable (W : SymWall ℝ C c)

/-- Restrict a symmetric system to rational data. -/
@[implicit_reducible] def rat : SymWall ℚ C c where
  sys α := (W.sys α).rat
  reindex e := fun h => W.reindex e (Herm.reindex_cast_rat h)
  reindex_id _ h := W.reindex_id _ (Herm.reindex_cast_rat h)
  reindex_trans e f := fun he hf h => W.reindex_trans e f
    (Herm.reindex_cast_rat he) (Herm.reindex_cast_rat hf) (Herm.reindex_cast_rat h)
  reindex_nat e p := fun h h' ha => by
    have t := W.reindex_nat e (WallPos.cast ℝ p)
      (Herm.reindex_cast_rat h) (Herm.reindex_cast_rat h') ((WallAct.rat_cast p).mpr ha)
    rw [← WallPos.cast_pad] at t
    exact t

theorem rat_obj (A : Herm ι ℚ) : W.rat.obj A = W.obj (A.cast ℝ) := rfl

theorem rat_wall (p : WallPos ι ℚ) (A B : Herm ι ℚ) :
    (W.rat.D p).run A B = (W.D (WallPos.cast ℝ p)).run (A.cast ℝ) (B.cast ℝ) := rfl

theorem rat_reindex (e : ι ≃ κ) {A : Herm ι ℚ} {B : Herm κ ℚ} (h : A.reindex e = B) :
    W.rat.reindex e h = W.reindex e (Herm.reindex_cast_rat h) := rfl

end SymWall

namespace TensorWall

variable [C.Tensor] (W : TensorWall ℝ C)

/-- Restrict a tensor system to rational data. -/
@[implicit_reducible] def rat : TensorWall ℚ C where
  toSymWall := W.toSymWall.rat
  unit := W.unitAt ((0 : Herm Empty ℚ).cast ℝ)
  split h := W.split (Herm.block_cast_rat h)
  split_nat p q := fun h h' ha hb => by
    have t := W.split_nat (WallPos.cast ℝ p) (WallPos.cast ℝ q)
      (Herm.block_cast_rat h) (Herm.block_cast_rat h')
      ((WallAct.rat_cast p).mpr ha) ((WallAct.rat_cast q).mpr hb)
    rw [← WallPos.cast_pad, ← WallPos.cast_pad, ← map_add] at t
    exact t
  split_reindex e f := fun h h' ha hb hs => W.split_reindex e f
    (Herm.block_cast_rat h) (Herm.block_cast_rat h')
    (Herm.reindex_cast_rat ha) (Herm.reindex_cast_rat hb) (Herm.reindex_cast_rat hs)
  assoc h₁ h₂ hl ht he := W.assoc (Herm.block_cast_rat h₁) (Herm.block_cast_rat h₂)
    (Herm.block_cast_rat hl) (Herm.block_cast_rat ht) (Herm.reindex_cast_rat he)
  braid h h' he := W.braid (Herm.block_cast_rat h) (Herm.block_cast_rat h')
    (Herm.reindex_cast_rat he)
  unitLeft h he := W.unitLeftAt (Herm.block_cast_rat h) (Herm.reindex_cast_rat he)
  unitRight h he := W.unitRightAt (Herm.block_cast_rat h) (Herm.reindex_cast_rat he)

theorem rat_toSymWall : W.rat.toSymWall = W.toSymWall.rat := rfl

theorem rat_obj (A : Herm ι ℚ) : W.rat.obj A = W.obj (A.cast ℝ) := rfl

theorem rat_wall (p : WallPos ι ℚ) (A B : Herm ι ℚ) :
    (W.rat.D p).run A B = (W.D (WallPos.cast ℝ p)).run (A.cast ℝ) (B.cast ℝ) := rfl

theorem rat_reindex (e : ι ≃ κ) {A : Herm ι ℚ} {B : Herm κ ℚ} (h : A.reindex e = B) :
    W.rat.reindex e h = W.reindex e (Herm.reindex_cast_rat h) := rfl

theorem rat_unit : W.rat.unit = W.unitAt ((0 : Herm Empty ℚ).cast ℝ) := rfl

theorem rat_split {A : Herm ι ℚ} {B : Herm κ ℚ} {S} (h : A.block B = S) :
    W.rat.split h = W.split (Herm.block_cast_rat h) := rfl

theorem rat_triangle_iff : W.rat.Triangle ↔ W.Triangle := by
  let α := Fin 2
  change (W.sys α).D.rat.TriangleAt _ _ _ ↔ (W.sys α).D.TriangleAt _ _ _
  have h : (Herm.diag (fun _ : α => (4 : ℚ))).cast ℝ = Herm.diag fun _ => 4 := by
    rw [Herm.cast_diag]
    simp only [Function.comp_def, map_ofNat]
  rw [WallAct.rat_triangleAt_iff, h]

theorem Triangle.rat {W : TensorWall ℝ C} (h : W.Triangle) : W.rat.Triangle :=
  W.rat_triangle_iff.mpr h

variable {W} {C' : Stage} [C'.Tensor] {V : TensorWall ℝ C'}
  {F : AddFun C C'} [F.Monoidal]

/-- A link restricts to a link for rational data. -/
def Link.rat (l : W.Link F V) : W.rat.Link F V.rat where
  app A := l.app (A.cast ℝ)
  rel_wall p _ _ := l.rel_wall (WallPos.cast ℝ p) _ _
  rel_reindex e := fun h => l.rel_reindex e (Herm.reindex_cast_rat h)
  rel_unit := l.rel_unitAt _
  rel_split h := l.rel_split (Herm.block_cast_rat h)

theorem Link.rat_app (l : W.Link F V) (A : Herm ι ℚ) :
    l.rat.app A = l.app (A.cast ℝ) := rfl

end TensorWall

end OAI.NumberTheory.BSD
