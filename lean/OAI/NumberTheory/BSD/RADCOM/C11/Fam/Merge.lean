module
public import OAI.NumberTheory.BSD.RADCOM.C11.Fam.Maps
import OAI.NumberTheory.BSD.RADCOM.C11.Fam.Eval
import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Basic
import OAI.NumberTheory.BSD.RADCOM.Cat.HomExtra

/-!
# Line joins

The natural comparison for split lines. The points' algebras
needn't tensor to a single algebra: join data suffices.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C11.Op.Joins

open AG Sheet CategoryTheory
open Sheet.Arr

variable {k : Type} [Field k] {X Y Z : Space k}
variable {C : Sheet} [C.Linear k] [C.Tensor] {W V T : C.Ob}
variable {P : Op W X} {Q : Op V Y} {R : Op T Z} {l : Z ⟶ X} {r : Z ⟶ Y}
variable {f : C.Arr} (j : P.Joins Q R l r f)

/-- Canonical identification of evaluations on split lines. -/
def mergeLine (s : P.aff.Fn) (t : Q.aff.Fn) (u : R.aff.Fn) : C.Arr :=
  (R.val (j.left.comap s * j.right.comap t) u 1).arr ⊚ f

variable {L L' : Line X} {M M' : Line Y}
variable {s s' : P.aff.Fn} {t t' : Q.aff.Fn} {u u' : R.aff.Fn}

theorem merge_lframe (hs : P.LFrame L s) (ht : Q.LFrame M t) :
    R.LFrame (L.pull l + M.pull r) (j.left.comap s * j.right.comap t) := by
  change Line.Frame _ _
  rw [Line.pull_add]
  exact (j.left.lframe hs).mul (j.right.lframe ht)

theorem mergeLine_on :
    j.mergeLine s t u :ₒ W * V ⟶ T :=
  (R.val ..).on.comp j.on

@[simp] theorem src_mergeLine : (j.mergeLine s t u).src = W * V := j.mergeLine_on.src
@[simp] theorem tgt_mergeLine : (j.mergeLine s t u).tgt = T := j.mergeLine_on.tgt

theorem mergeLine_of_eq (hu : R.LFrame (L.pull l + M.pull r) u)
    (he : j.left.comap s * j.right.comap t = u) :
    j.mergeLine s t u = f := by
  rw [mergeLine, he, R.val_one hu, Ob.Hom.arr_one, id_comp j.on.tgt]

theorem mergeLine_zero : j.mergeLine 1 1 1 = f :=
  j.mergeLine_of_eq (L := 0) (M := 0)
    (by simpa using R.lframe_one) (by simp)

theorem iso_mergeLine (hs : P.LFrame L s) (ht : Q.LFrame M t)
    (hu : R.LFrame (L.pull l + M.pull r) u) :
    (j.mergeLine s t u).Iso := by
  exact ((Ob.Hom.isUnit_iff_iso _).mp
    (R.val_change_unit (j.merge_lframe hs ht) hu)).comp j.iso (by simp [j.on.tgt])

theorem natural (a : P.A) (b : Q.A) :
    f ⊚ ((P.act a).arr * (Q.act b).arr) =
      (R.act (j.left.φ a * j.right.φ b)).arr ⊚ f := by
  rw [map_mul, Ob.Hom.arr_mul, comp_assoc, ← j.natural_right,
    ← comp_assoc, ← j.natural_left, comp_assoc, ← comp_mul_comp (by simp) (by simp)]
  simp

theorem natural_val (hs : P.LFrame L s) (ht : Q.LFrame M t)
    (hs' : P.LFrame L' s') (ht' : Q.LFrame M' t')
    {x : X.Fn} {y : Y.Fn} (hx : x ∈ (L'-L).sects) (hy : y ∈ (M'-M).sects) :
    (R.val (j.left.comap s * j.right.comap t)
        (j.left.comap s' * j.right.comap t') (l.comap x * r.comap y)).arr ⊚ f =
      f ⊚ ((P.val s s' x).arr * (Q.val t t' y).arr) := by
  have hx' := Line.comap_mem _ l hx
  have hy' := Line.comap_mem _ r hy
  rw [Line.pull_sub] at hx' hy'
  rw [val, R.readVal_prod (j.left.lframe hs) (j.left.lframe hs')
    (j.right.lframe ht) (j.right.lframe ht') hx' hy',
    j.left.readVal hs hs' hx, j.right.readVal ht ht' hy]
  exact (j.natural _ _).symm

theorem natural_mergeLine (hs : P.LFrame L s) (ht : Q.LFrame M t)
    (hu : R.LFrame (L.pull l + M.pull r) u)
    (hs' : P.LFrame L' s') (ht' : Q.LFrame M' t')
    (hu' : R.LFrame (L'.pull l + M'.pull r) u')
    {x : X.Fn} {y : Y.Fn} (hx : x ∈ (L'-L).sects) (hy : y ∈ (M'-M).sects) :
    (R.val u u' (l.comap x * r.comap y)).arr ⊚ j.mergeLine s t u =
      j.mergeLine s' t' u' ⊚ ((P.val s s' x).arr * (Q.val t t' y).arr) := by
  have hxy : l.comap x * r.comap y ∈
      (L'.pull l + M'.pull r - (L.pull l + M.pull r)).sects := by
    rw [add_sub_add_comm, ← Line.pull_sub, ← Line.pull_sub]
    exact Line.mul_mem (Line.comap_mem _ l hx) (Line.comap_mem _ r hy)
  have hm := j.merge_lframe hs ht
  have hm' := j.merge_lframe hs' ht'
  rw [mergeLine, mergeLine, ← comp_assoc, comp_assoc _ f,
    ← j.natural_val hs ht hs' ht' hx hy, ← comp_assoc, ← Ob.Hom.arr_mul,
    ← Ob.Hom.arr_mul, ← R.val_mul hm hu hu' (by rw [sub_self]; exact Line.one_mem) hxy,
    ← R.val_mul hm hm' hu' hxy (by rw [sub_self]; exact Line.one_mem)]
  simp

end OAI.NumberTheory.BSD.RADCOM.C11.Op.Joins
