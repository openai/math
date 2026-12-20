module

public import OAI.NumberTheory.BSD.Cat.Arrow.Rank
public import OAI.NumberTheory.BSD.Cat.Compose
public import OAI.NumberTheory.BSD.Cat.FunDefs
import OAI.NumberTheory.RankCircuits.Cash.Field

/-!
# Exactness defects

For a row (three-term complex, shape 0 → 1 → 2), define defects using
the lengths of homology. `Row.LExact.ldefect_le` and `Row.Short.defect_le`
are quantitative three-by-three lemmas controlling how (left-)exactness
of rows passes to kernels and quotients respectively. Used to work
stagewise even with rows of unbounded lengths.
-/

@[expose] public section
noncomputable section

open OAI.NumberTheory.HeckeWeil.AR Function

namespace OAI.NumberTheory.ShaFiniteness.Stage

/-- Three-term complex. -/
structure Row (C : Stage) where
  X : C.Obj
  Y : C.Obj
  Z : C.Obj
  f : X ⟶ₒ Y
  g : Y ⟶ₒ Z
  zero : g ∘ₒ f = 0

namespace Row
open Obj

variable {C : Stage} (R : Row C)

theorem relation : R.f.range ≤ R.g.ker := by
  intro x hx
  obtain ⟨y,rfl⟩ := Hom.mem_range.mp hx
  exact Hom.mem_ker.mpr (DFunLike.congr_fun R.zero y)

/-- Lengths of homology groups, degrees 0, 1, 2 respectively. -/
def h0 : ℝ := R.X.vol - R.f.rk
def h1 : ℝ := R.Y.vol - R.g.rk - R.f.rk
def h2 : ℝ := R.Z.vol - R.g.rk
def euler : ℝ := R.X.vol - R.Y.vol + R.Z.vol

/-- Defect of left exactness. -/
def ldefect : ℝ := R.h0 + R.h1

/-- Defect of short exactness. -/
def defect : ℝ := R.ldefect + R.h2

theorem h1_eq : R.h1 = gap R.g.ker R.f.range := by
  rw [gap_of_ge R.relation, Hom.len_ker_eq_sub]; rfl

theorem h0_nonneg : 0 ≤ R.h0 := sub_nonneg.mpr R.f.rk_le_src
theorem h1_nonneg : 0 ≤ R.h1 := by rw [h1_eq]; exact gap_nonneg ..
theorem h2_nonneg : 0 ≤ R.h2 := sub_nonneg.mpr R.g.rk_le_tgt
theorem ldefect_nonneg : 0 ≤ R.ldefect := add_nonneg R.h0_nonneg R.h1_nonneg
theorem defect_nonneg : 0 ≤ R.defect := add_nonneg R.ldefect_nonneg R.h2_nonneg

theorem ldefect_le_defect : R.ldefect ≤ R.defect :=
  le_add_of_nonneg_right R.h2_nonneg

theorem euler_eq : R.euler = R.h0 - R.h1 + R.h2 := by
  cash unfold [euler, h0, h1, h2]

theorem h0_zero (he : Injective R.f) : R.h0 = 0 :=
  sub_eq_zero.mpr (Hom.rk_of_injective he).symm

theorem h1_zero (he : R.f.Exact R.g) : R.h1 = 0 := by
  rw [R.h1_eq]; exact gap_of_le (le_of_eq he.symm)

theorem h2_zero (he : Surjective R.g) : R.h2 = 0 :=
  sub_eq_zero.mpr (Hom.rk_of_surjective he).symm

theorem ldefect_zero (he : R.f.LExact R.g) : R.ldefect = 0 := by
  rw [ldefect, R.h0_zero he.1, R.h1_zero he.2, add_zero]

theorem defect_zero (he : R.f.Short R.g) : R.defect = 0 := by
  rw [defect, R.ldefect_zero ⟨he.1, he.2.1⟩, R.h2_zero he.2.2, add_zero]

theorem defect_eq_euler (he : R.f.LExact R.g) : R.defect = R.euler := by
  rw [defect, R.euler_eq, R.ldefect_zero he, R.h0_zero he.1, R.h1_zero he.2, sub_zero]

section Strict
variable [C.Strict]

theorem h0_eq_zero : R.h0 = 0 ↔ Injective R.f := by
  rw [h0, sub_eq_zero, eq_comm, Hom.rk_eq_src]

theorem h1_eq_zero : R.h1 = 0 ↔ R.f.Exact R.g := by
  refine ⟨?_, R.h1_zero⟩
  rw [h1_eq, gap_eq_zero]
  exact le_antisymm R.relation

theorem h2_eq_zero : R.h2 = 0 ↔ Surjective R.g := by
  rw [h2, sub_eq_zero, eq_comm, Hom.rk_eq_tgt]

theorem ldefect_eq_zero : R.ldefect = 0 ↔ R.f.LExact R.g := by
  rw [ldefect, add_eq_zero_iff_of_nonneg R.h0_nonneg R.h1_nonneg, h0_eq_zero, h1_eq_zero]
  rfl

theorem defect_eq_zero : R.defect = 0 ↔ R.f.Short R.g := by
  rw [defect, add_eq_zero_iff_of_nonneg R.ldefect_nonneg R.h2_nonneg,
    ldefect_eq_zero, h2_eq_zero, Hom.LExact, and_assoc]
  rfl

end Strict

section prod
variable (S : Row C)

@[implicit_reducible] def prod : Row C where
  X := R.X ×ₒ S.X
  Y := R.Y ×ₒ S.Y
  Z := R.Z ×ₒ S.Z
  f := R.f.prodMap S.f
  g := R.g.prodMap S.g
  zero := by
    change (R.g ∘ₒ R.f).prodMap (S.g ∘ₒ S.f) = 0
    rw [R.zero, S.zero]; rfl

@[simp] theorem h0_prod : (R.prod S).h0 = R.h0 + S.h0 := by
  simp only [h0, prod, vol_prod, Hom.rk_prodMap]
  cash

@[simp] theorem h1_prod : (R.prod S).h1 = R.h1 + S.h1 := by
  simp only [h1, prod, vol_prod, Hom.rk_prodMap]
  cash

@[simp] theorem h2_prod : (R.prod S).h2 = R.h2 + S.h2 := by
  simp only [h2, prod, vol_prod, Hom.rk_prodMap]
  cash

@[simp] theorem euler_prod : (R.prod S).euler = R.euler + S.euler := by
  simp only [euler, prod, vol_prod]
  cash

@[simp] theorem ldefect_prod : (R.prod S).ldefect = R.ldefect + S.ldefect := by
  rw [ldefect, h0_prod, h1_prod, add_add_add_comm]
  rfl

@[simp] theorem defect_prod : (R.prod S).defect = R.defect + S.defect := by
  rw [defect, ldefect_prod, h2_prod, add_add_add_comm]
  rfl

end prod

/-- Vertical morphism of rows. -/
structure Vert (S : Row C) where
  x : R.X ⟶ₒ S.X
  y : R.Y ⟶ₒ S.Y
  z : R.Z ⟶ₒ S.Z
  left : y ∘ₒ R.f = S.f ∘ₒ x
  right : z ∘ₒ R.g = S.g ∘ₒ y

variable {R} {S T : Row C}

theorem Vert.h0_le (α : R.Vert S) (hx : Injective α.x) : R.h0 ≤ S.h0 := by
  have e := S.f.le_rk_comp α.x
  rw [Hom.rk_of_injective hx, ← α.left] at e
  cash only [e, α.y.rk_comp_le_right R.f] unfold [h0]

theorem Vert.h2_le (α : R.Vert S) (hz : Surjective α.z) : S.h2 ≤ R.h2 := by
  have e := α.z.le_rk_comp R.g
  rw [Hom.rk_of_surjective hz, α.right] at e
  cash only [e, S.g.rk_comp_le_left α.y] unfold [h2]

structure Iso (α : R.Vert S) : Prop where
  x : Bijective α.x
  y : Bijective α.y
  z : Bijective α.z

namespace Iso
variable {α : R.Vert S}

theorem f (h : Iso α) : R.f.rk = S.f.rk := by
  rw [← Hom.rk_comp_of_injective h.y.1, α.left, Hom.rk_comp_of_surjective _ h.x.2]

theorem g (h : Iso α) : R.g.rk = S.g.rk := by
  rw [← Hom.rk_comp_of_injective h.z.1, α.right, Hom.rk_comp_of_surjective _ h.y.2]

theorem h0 (h : Iso α) : R.h0 = S.h0 := by
  rw [Row.h0, Hom.vol_eq h.x, h.f]; rfl

theorem h1 (h : Iso α) : R.h1 = S.h1 := by
  rw [Row.h1, Hom.vol_eq h.y, h.g, h.f]; rfl

theorem h2 (h : Iso α) : R.h2 = S.h2 := by
  rw [Row.h2, Hom.vol_eq h.z, h.g]; rfl

theorem ldefect (h : Iso α) : R.ldefect = S.ldefect := by
  rw [Row.ldefect, h.h0, h.h1]; rfl

theorem defect (h : Iso α) : R.defect = S.defect := by
  rw [Row.defect, h.ldefect, h.h2]; rfl

theorem euler (h : Iso α) : R.euler = S.euler := by
  rw [R.euler_eq, S.euler_eq, h.h0, h.h1, h.h2]

end Iso

structure LExact (α : R.Vert S) (β : S.Vert T) : Prop where
  x : α.x.LExact β.x
  y : α.y.LExact β.y
  z : α.z.LExact β.z

structure Short (α : R.Vert S) (β : S.Vert T) : Prop where
  x : α.x.Short β.x
  y : α.y.Short β.y
  z : α.z.Short β.z

variable {α : R.Vert S} {β : S.Vert T}

/-- The relative degree-zero cycles length (coming from lifts ignoring cycles upstairs). -/
def rel (β : S.Vert T) : ℝ := β.x.rk - (T.f ∘ₒ β.x).rk

theorem rel_le : rel β ≤ T.h0 := by
  cash only [T.f.le_rk_comp β.x] unfold [rel, h0]

theorem rel_eq (hb : Surjective β.x) : rel β = T.h0 := by
  rw [rel, Hom.rk_of_surjective hb, Hom.rk_comp_of_surjective _ hb]; rfl

private theorem rank_lex {X Y Z : C.Obj} {a : X ⟶ₒ Y} {b : Y ⟶ₒ Z}
    (h : a.LExact b) : b.rk = Y.vol - X.vol := by
  rw [b.rk_eq_sub, ← h.2, ← Hom.rk_of_injective h.1]; rfl

/-- Bookkeeping: length of the image of H¹(R) in H¹(S). -/
theorem LExact.image (h : LExact α β) :
    gap (S.g.ker ⊓ β.y.ker) S.f.range = S.h0 + R.h1 - R.h0 - rel β := by
  have e : (S.g ∘ₒ α.y).rk = R.g.rk := by
    rw [← α.right, Hom.rk_comp_of_injective h.z.1]
  rw [Hom.rk_comp_gap, gap, ← Hom.rk_eq, Hom.rk_of_injective h.y.1,
    h.y.2, inf_comm] at e
  rw [rel, rank_lex h.x, ← β.left, Hom.rk_comp_gap]
  rw [gap, inf_assoc, inf_eq_right.mpr (inf_le_right.trans S.relation), inf_comm β.y.ker,
    gap, ← Hom.rk_eq]
  cash only [e] unfold [h0, h1]

theorem LExact.h1_le (h : LExact α β) : R.h1 ≤ S.h1 + T.h0 := by
  have t : gap (S.g.ker ⊓ β.y.ker) S.f.range ≤ S.h1 := by
    rw [S.h1_eq]; exact gap_mono_left inf_le_left _
  rw [h.image] at t
  cash only [t, α.h0_le h.x.1, rel_le (β := β)]

/-- Left exactness passes approximately to kernels of morphisms.
Rows R → S → T, columns left exact. -/
theorem LExact.ldefect_le (h : LExact α β) : R.ldefect ≤ S.ldefect + T.ldefect := by
  cash only [α.h0_le h.x.1, h.h1_le, T.h1_nonneg] unfold [ldefect]

theorem LExact.ker_lexact [C.Strict] (h : LExact α β)
    (hs : S.f.LExact S.g) (ht : T.f.LExact T.g) : R.f.LExact R.g := by
  rw [← R.ldefect_eq_zero]
  cash only [h.ldefect_le, S.ldefect_zero hs, T.ldefect_zero ht, R.ldefect_nonneg]

theorem Short.lex (h : Short α β) : LExact α β :=
  ⟨⟨h.x.1, h.x.2.1⟩, ⟨h.y.1, h.y.2.1⟩, ⟨h.z.1, h.z.2.1⟩⟩

theorem Short.euler_sum (h : Short α β) : S.euler = R.euler + T.euler := by
  have x := rank_lex h.lex.x
  have y := rank_lex h.lex.y
  have z := rank_lex h.lex.z
  rw [Hom.rk_of_surjective h.x.2.2] at x
  rw [Hom.rk_of_surjective h.y.2.2] at y
  rw [Hom.rk_of_surjective h.z.2.2] at z
  cash only [x, y, z] unfold [euler]

theorem Short.h0_le (h : Short α β) : T.h0 ≤ S.h0 + R.h1 - R.h0 := by
  rw [← rel_eq h.x.2.2, ← sub_nonneg, ← h.lex.image]
  exact gap_nonneg ..

theorem Short.h1_le (h : Short α β) : T.h1 ≤ S.h1 + R.h2 := by
  cash only [R.euler_eq, S.euler_eq, T.euler_eq, h.euler_sum, h.h0_le, β.h2_le h.z.2.2]

/-- Short exactness passes approximately to quotients.
Rows R → S → T, columns short exact. -/
theorem Short.defect_le (h : Short α β) : T.defect ≤ R.defect + S.defect := by
  cash only [h.h0_le, h.h1_le, β.h2_le h.z.2.2, R.h0_nonneg] unfold [defect, ldefect]

theorem Short.quot_short [C.Strict] (h : Short α β)
    (hr : R.f.Short R.g) (hs : S.f.Short S.g) : T.f.Short T.g := by
  rw [← T.defect_eq_zero]
  cash only [h.defect_le, R.defect_zero hr, S.defect_zero hs, T.defect_nonneg]

end Row
end OAI.NumberTheory.ShaFiniteness.Stage
