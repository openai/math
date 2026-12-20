module

public import OAI.NumberTheory.BSD.C05.Grid.Diag.Basic
public import OAI.NumberTheory.BSD.C05.Mark.Basic
public import OAI.NumberTheory.BSD.C05.Grid.Pair.WallLift
import Mathlib.Algebra.Order.Star.Real

/-!
# Lifting diagram labels and reframing diagrams

For the axes change, allow arbitrary rational embeddings,
separately in each color. This gives operations

* `a.lift e`, lift a label along an embedding;
* `a.pad i`, along an inclusion;
* `s.joinLbl a b`, along a split of axes.

A `Reframe` encodes a change of width and face compatible with
such an embedding. A typical use is fixing extra widths and
faces on independent axes. This gives reindexing of diagrams
(`d.reframe r`), with regularity properties.

See Diag.Freeze for specific reframings associated to a split.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.C05

variable {M : MarkAlg}
variable {ι κ σ : Bool → Type} [∀ b, Finite (ι b)] [∀ b, Finite (κ b)] [∀ b, Finite (σ b)]

/-! ## Labels -/

namespace FLbl

def lift (a : FLbl M ι) (e : DEmb ι κ) : FLbl M κ where
  walls := a.walls.lift e
  mark := a.mark.lift (e true)

variable (a b : FLbl M ι) (e : DEmb ι κ)

@[simp] theorem walls_lift : (a.lift e).walls = a.walls.lift e := rfl
@[simp] theorem mark_lift : (a.lift e).mark = a.mark.lift (e true) := rfl

@[simp] theorem lift_one : (1 : FLbl M ι).lift e = 1 :=
  FLbl.ext (DWallPos.lift_zero e) (MarkAlg.Lbl.one_lift _)

theorem lift_mul : (a * b).lift e = a.lift e * b.lift e := by
  apply FLbl.ext
  · simp [DWallPos.lift_add]
  · simp [MarkAlg.Lbl.mul_lift]

@[simp] theorem lift_id : a.lift (.id ι) = a :=
  FLbl.ext (DWallPos.lift_id _) (MarkAlg.Lbl.lift_id _)

theorem lift_lift (d : DEmb κ σ) : (a.lift e).lift d = a.lift (d.comp e) :=
  FLbl.ext (DWallPos.lift_lift ..) (MarkAlg.Lbl.lift_lift ..)

private theorem cast_lift_aux {α β : Type} [Finite α] (A : Herm α ℚ) (d : QEmb α β) :
    (A.lift d).cast ℝ = (A.cast ℝ).lift d := by
  cases nonempty_fintype α
  ext i j
  simp [Herm.lift, Matrix.mul_apply, QEmb.M_apply]

@[simp] theorem deg_lift : (a.lift e).deg = a.deg.lift e := by
  unfold deg
  rw [walls_lift, mark_lift, DWallPos.weight_lift, MarkAlg.Lbl.wt_lift,
    cast_lift_aux, DWidth.lift_add, DWidth.lift_single]

theorem lift_ofWalls (p : DWallPos ι) :
    (ofWalls p : FLbl M ι).lift e = ofWalls (p.lift e) :=
  FLbl.ext rfl (MarkAlg.Lbl.one_lift _)

theorem lift_ofMark (x : M.Lbl (ι true)) :
    (ofMark x : FLbl M ι).lift e = ofMark (x.lift (e true)) :=
  FLbl.ext (DWallPos.lift_zero e) rfl

@[simp] theorem lift_scalar (r : Kalg) :
    (scalar r : FLbl M ι).lift e = scalar r := by
  unfold scalar
  rw [lift_ofMark, MarkAlg.Lbl.scalar_lift]

theorem lift_wall (w : DWall ι) (t : ℝ) :
    (wall w t : FLbl M ι).lift e = wall (w.push e) (t * w.ratio e) := by
  unfold wall
  rw [lift_ofWalls, DWall.lift_single]

theorem Pencil.lift {a b : FLbl M ι} (h : a.Pencil b) :
    (a.lift e).Pencil (b.lift e) := by
  cases h with
  | wall h ht hu =>
    rw [lift_wall, lift_wall]
    exact .wall (h.push e) (mul_pos ht (DWall.ratio_cast_pos _ _))
      (mul_pos hu (DWall.ratio_cast_pos _ _))
  | mark h =>
    rw [lift_ofMark, lift_ofMark]
    exact .mark (h.lift _)

theorem lift_symm (e : DIso ι κ) :
    (a.lift e.toEmb).lift e.symm.toEmb = a := by
  rw [lift_lift, ← DIso.comp_toEmb, DIso.symm_comp, DIso.id_toEmb, lift_id]

/-- Lift along an inclusion. -/
def pad (a : FLbl M ι) (i : DInc ι κ) : FLbl M κ :=
  a.lift i.toEmb

variable (i : DInc ι κ)

theorem lift_pad : a.lift i.toEmb = a.pad i := rfl

@[simp] theorem walls_pad : (a.pad i).walls = a.walls.pad i := DWallPos.lift_pad _ _
@[simp] theorem mark_pad : (a.pad i).mark = a.mark.pad (i true) := rfl
@[simp] theorem pad_one : (1 : FLbl M ι).pad i = 1 := lift_one _
@[simp] theorem pad_refl : a.pad (.refl ι) = a := lift_id a

theorem pad_mul : (a * b).pad i = a.pad i * b.pad i := lift_mul ..

@[simp] theorem deg_pad : (a.pad i).deg = a.deg.pad i := by
  rw [pad, deg_lift, DWidth.lift_pad]

theorem pad_pad (j : DInc κ σ) :
    (a.pad i).pad j = a.pad (i.trans j) := by
  rw [pad, pad, pad, lift_lift, DInc.trans_toEmb]

theorem pad_ofWalls (p : DWallPos ι) :
    (ofWalls p : FLbl M ι).pad i = ofWalls (p.pad i) := by
  rw [pad, lift_ofWalls, DWallPos.lift_pad]

theorem pad_ofMark (x : M.Lbl (ι true)) :
    (ofMark x : FLbl M ι).pad i = ofMark (x.pad (i true)) :=
  lift_ofMark ..

@[simp] theorem pad_scalar (r : Kalg) :
    (scalar r : FLbl M ι).pad i = scalar r :=
  lift_scalar ..

theorem pad_wall (w : DWall ι) (t : ℝ) :
    (wall w t : FLbl M ι).pad i = wall (w.pad i) t := by
  rw [wall, pad_ofWalls, DWall.pad_single]
  rfl

theorem Pencil.pad {a b : FLbl M ι} (h : a.Pencil b) :
    (a.pad i).Pencil (b.pad i) :=
  h.lift _

/-- Label lift, packaged. -/
def liftHom (e : DEmb ι κ) : FLbl M ι →* FLbl M κ where
  toFun x := x.lift e
  map_one' := lift_one e
  map_mul' x y := lift_mul x y e

@[simp] theorem liftHom_apply : liftHom e a = a.lift e := rfl

theorem Pencil.symm {a b : FLbl M ι} (h : a.Pencil b) : b.Pencil a := by
  cases h with
  | wall h ht hu => exact .wall h.symm hu ht
  | mark h => exact .mark h.symm

theorem Pencil.deg_nonneg_left {a b : FLbl M ι} (h : a.Pencil b) : 0 ≤ a.deg := by
  cases h with
  | @wall w w' t u _ ht _ =>
    rw [deg_wall _ ht.le]
    intro c
    rw [Pi.smul_apply, Pi.zero_apply, Herm.nonneg_iff, Herm.mat_smul]
    exact (Herm.nonneg_iff.mp (w.cost_nonneg c)).smul ht.le
  | mark h =>
    cases nonempty_fintype (ι true)
    rw [deg_ofMark]
    apply DWidth.single_nonneg
    obtain ⟨t, v, ht, _, he⟩ := h.2
    have hf : (t • Herm.outer v).cast ℝ = (t : ℝ) • Herm.outer (fun i => (v i : ℝ)) := by
      ext
      rw [Herm.cast_apply, Herm.smul_apply, Herm.smul_apply, Herm.outer_apply, Herm.outer_apply]
      simp
    rw [he, hf, Herm.nonneg_iff,
      Herm.mat_smul, Herm.mat_outer]
    exact (Matrix.posSemidef_vecMulVec_self_star _).smul
      (by simpa using ht.le)

theorem Pencil.deg_nonneg_right {a b : FLbl M ι} (h : a.Pencil b) : 0 ≤ b.deg :=
  h.symm.deg_nonneg_left

end FLbl

namespace DIso

/-- Product label on a split of axes. -/
def joinLbl (s : DSplit ι κ σ) (a : FLbl M ι) (b : FLbl M κ) : FLbl M σ :=
  (a.lift s.left) * (b.lift s.right)

variable (s : DSplit ι κ σ) (a a' : FLbl M ι) (b b' : FLbl M κ)

@[simp] theorem deg_joinLbl :
    (s.joinLbl a b).deg = s.joinWidth a.deg b.deg := by
  rw [joinLbl, FLbl.deg_mul, FLbl.deg_lift, FLbl.deg_lift]
  rfl

theorem joinLbl_mul :
    s.joinLbl (a * a') (b * b') = s.joinLbl a b * s.joinLbl a' b' := by
  rw [joinLbl, FLbl.lift_mul, FLbl.lift_mul]
  exact mul_mul_mul_comm ..

theorem joinLbl_one_left : s.joinLbl 1 b = b.lift s.right := by
  rw [joinLbl, FLbl.lift_one, one_mul]

theorem joinLbl_one_right : s.joinLbl a 1 = a.lift s.left := by
  rw [joinLbl, FLbl.lift_one, mul_one]

@[simp] theorem joinLbl_one : s.joinLbl 1 1 = (1 : FLbl M σ) := by
  rw [joinLbl_one_left, FLbl.lift_one]

end DIso

/-! ## Reframing -/

/-- Transform faces and widths in a manner compatible with one axis embedding.
For compatibility of faces with the embedding see `Valid`. -/
@[ext] structure Reframe {ι κ : Bool → Type} [∀ b, Finite (ι b)] [∀ b, Finite (κ b)]
    (ok : DFace ι → Prop) (ok' : DFace κ → Prop) where
  emb : DEmb ι κ
  face : {f // ok f} → {g // ok' g}
  width : DWidth ι → DWidth κ
  width_add (W T) : width (W + T) = width W + T.lift emb
  mono : Monotone face

variable {ok : DFace ι → Prop} {ok' : DFace κ → Prop}

namespace Reframe

variable (r : Reframe ok ok')

structure Valid : Prop where
  thick (f : {f // ok f}) (w : DWall ι) : 0 < f.val.thick w →
    (r.face f).val.thick (w.push r.emb) = f.val.thick w * w.ratio r.emb
  cuts (f g : {f // ok f}) {w t} : f.val.Cuts g.val w t →
    (r.face f).val.Cuts (r.face g).val (w.push r.emb) (t * w.ratio r.emb)

theorem width_eq (W) : r.width W = r.width 0 + W.lift r.emb := by
  rw [← r.width_add, zero_add]

theorem width_injective : Function.Injective r.width := by
  intro U V h
  rw [r.width_eq U, r.width_eq V] at h
  exact DWidth.lift_injective r.emb (add_left_cancel h)

theorem step_iff (a : FLbl M ι) (U V) :
    r.width U + (a.lift r.emb).deg = r.width V ↔ U + a.deg = V := by
  rw [FLbl.deg_lift, ← r.width_add, r.width_injective.eq_iff]

@[implicit_reducible] def shape (M : MarkAlg) :
    (FShape M ι ok).Hom (FShape M κ ok') where
  vtx x := ⟨r.face x.face, r.width x.width⟩
  lbl := FLbl.liftHom r.emb
  has h := ⟨r.mono h.1, (r.step_iff ..).mpr h.2⟩

end Reframe

namespace Rep

open ShaFiniteness ShaFiniteness.Stage

variable {C : Stage} (d : Diagram M κ ok' C)

/-- Reindex along a reframing. -/
@[implicit_reducible] def reframe (r : Reframe ok ok') : Diagram M ι ok C :=
  d.pre (r.shape M)

variable (r : Reframe ok ok')

theorem cell_reframe (f) (U) :
    (d.reframe r).cell f U = d.cell (r.face f) (r.width U) := rfl

theorem res_reframe {f g} (h : f ≤ g) (U) :
    (d.reframe r).res h U = d.res (r.mono h) (r.width U) :=
  d.map_eq (FLbl.lift_one _)

theorem op_run_reframe (f) (a) (U V) :
    ((d.reframe r).op f a).run U V =
      (d.op (r.face f) (a.lift r.emb)).run (r.width U) (r.width V) := by
  by_cases h : U + a.deg = V
  · rw [op_run _ _ _ h, op_run _ _ _ ((r.step_iff ..).mpr h)]
    rfl
  · rw [GOp.off _ h, GOp.off _ ((r.step_iff ..).not.mpr h)]

theorem op_pullback_reframe (f) (a) :
    GOp.Pullback (X := d.cell (r.face f)) r.width ((d.reframe r).op f a) (d.op (r.face f) (a.lift r.emb)) where
  step h := (r.step_iff ..).mpr h
  run := d.op_run_reframe r f a

variable {d}

theorem Pencils.reframe (hd : d.Pencils) : (d.reframe r).Pencils := by
  intro f a b h
  exact (hd (r.face f) (h.lift r.emb)).of_pullbacks (q := r.width)
    (d.op_pullback_reframe r f a) (d.op_pullback_reframe r f b)
    ((d.reframe r).op_commute f a b)

variable {r} {k : C.Scalars Kalg}

theorem Rels.reframe (hd : d.Rels k) (hr : r.Valid) :
    (d.reframe r).Rels k where
  add f a b c h U V := by
    rw [op_run_reframe, op_run_reframe, op_run_reframe,
      FLbl.lift_ofMark, FLbl.lift_ofMark, FLbl.lift_ofMark]
    exact hd.add _ (h.lift _) _ _
  scalar f x U := by
    rw [op_run_reframe, FLbl.lift_scalar]
    exact hd.scalar ..
  zero f w t ht h U V := by
    rw [op_run_reframe, FLbl.lift_wall]
    apply hd.zero
    · rw [hr.thick _ _ ht]
      exact mul_pos ht (w.ratio_cast_pos _)
    · rw [hr.thick _ _ ht]
      exact mul_le_mul_of_nonneg_right h (w.ratio_cast_pos _).le

theorem Cutting.reframe (hd : d.Cutting) (hr : r.Valid) :
    (d.reframe r).Cutting := by
  intro f g w t hc U V h
  rw [op_run_reframe, FLbl.lift_wall, res_reframe]
  have hc' := hr.cuts _ _ hc
  have hs := (r.step_iff (FLbl.wall w t : FLbl M ι) U V).mpr
    (by rw [FLbl.deg_wall _ hc.pos.le, h])
  rw [FLbl.lift_wall, FLbl.deg_wall _ hc'.pos.le] at hs
  exact hd _ _ hc' hs

theorem Reg.reframe (hd : d.Reg k) (hr : r.Valid) :
    (d.reframe r).Reg k where
  rels := hd.rels.reframe hr
  pencil := hd.pencil.reframe _
  cut := hd.cut.reframe hr

theorem reframe_reframe {ok'' : DFace σ → Prop} (d : Diagram M σ ok'' C)
    (r : Reframe ok' ok'') (q : Reframe ok ok') (p : Reframe ok ok'')
    (he : r.emb.comp q.emb = p.emb)
    (hf : ∀ f, r.face (q.face f) = p.face f)
    (hw : ∀ W, r.width (q.width W) = p.width W) :
    (d.reframe r).reframe q = d.reframe p := by
  change d.pre ((r.shape M).comp (q.shape M)) = d.pre (p.shape M)
  apply congrArg d.pre
  apply Shape.Hom.ext
  · funext i
    exact FVtx.ext (hf _) (hw _)
  · apply MonoidHom.ext
    intro a
    change (a.lift q.emb).lift r.emb = a.lift p.emb
    rw [FLbl.lift_lift, he]

end Rep

end OAI.NumberTheory.BSD.C05
