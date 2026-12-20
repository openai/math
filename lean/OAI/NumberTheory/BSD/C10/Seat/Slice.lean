module

public import OAI.NumberTheory.BSD.Cat.Grid.DegDefs
public import OAI.NumberTheory.BSD.Prob.Crop.Basic
import OAI.NumberTheory.BSD.Cat.Grid.Slice
import Mathlib.Tactic.LinearCombination

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.Rect

open HeckeWeil.AR

variable {L M P L' M' P' : Type*} [RankLat L] [RankLat M] [RankLat P]
  [RankLat L'] [RankLat M'] [RankLat P']

/-- `R.PairFolio S f g h`: `S` is a sliced subrectangle of `R`. -/
structure PairFolio (R : Rect L M P) (S : Rect L' M' P') (f : L' → L) (g : M' → M)
    (h : P' → P) : Prop where
  lhs : Folio f
  rhs : Folio g
  joint : Folio h
  bot : h ⊥ = R.corner (f ⊥) (f ⊤) (g ⊥) (g ⊤)
  box (x y) : h (S.box x y) = h ⊥ ⊔ R.box (f x) (g y)

variable {R : Rect L M P} {S : Rect L' M' P'}
  {f : L' → L} {g : M' → M} {h : P' → P}
  {a x : L'} {b y : M'}

namespace PairFolio

variable (q : R.PairFolio S f g h)
include q

lemma corner (a x b y) :
    h (S.corner a x b y) = h ⊥ ⊔ R.corner (f a) (f x) (g b) (g y) := by
  rw [Rect.corner, q.joint.sup, q.box, q.box, sup_sup_sup_comm, sup_idem, Rect.corner]

lemma cross (x y) :
    h (S.cross x y) = R.corner (f x) (f ⊤) (g y) (g ⊤) := by
  rw [← corner_top_top, q.corner, q.bot,
      sup_eq_right.mpr (R.corner_mono (q.lhs.lo x) le_rfl (q.rhs.lo y) le_rfl)]

lemma left (x) :
    h (S.left x) = R.corner (f x) (f ⊤) (g ⊥) (g ⊤) := by
  simpa using q.cross x ⊥

lemma right (y) :
    h (S.right y) = R.corner (f ⊥) (f ⊤) (g y) (g ⊤) := by
  simpa using q.cross ⊥ y

lemma top : h ⊤ = R.box (f ⊤) (g ⊤) := by
  simpa [q.bot, sup_eq_right.mpr (R.corner_le_box (q.lhs.lo ⊤) (q.rhs.lo ⊤))]
    using q.box ⊤ ⊤

lemma diamond_inf (hx : a ≤ x) (hy : b ≤ y) :
    R.box (f x) (g y) ⊓ h (S.corner a x b y) = R.corner (f a) (f x) (g b) (g y) := by
  rw [q.corner, ← inf_sup_assoc_of_le _ (R.corner_le_box (q.lhs.mono hx) (q.rhs.mono hy)),
      q.bot, R.box_inf_corner (q.lhs.lo x) (q.lhs.hi x) (q.rhs.lo y) (q.rhs.hi y)]
  exact sup_eq_right.mpr (R.corner_mono (q.lhs.lo a) le_rfl (q.rhs.lo b) le_rfl)

lemma diamond_sup (hx : a ≤ x) (hy : b ≤ y) :
    R.box (f x) (g y) ⊔ h (S.corner a x b y) = h (S.box x y) := by
  rw [q.corner, sup_left_comm,
      sup_eq_left.mpr (R.corner_le_box (q.lhs.mono hx) (q.rhs.mono hy)), q.box]

end PairFolio

namespace Grid

variable {D : Degree L} {E : Degree M} {F : Degree P}
  {D' : Degree L'} {E' : Degree M'} {F' : Degree P'}
  {s t : ℝ}

/-- Claim: degree of the joint cell relative to its two sides. -/
private def Leibniz (D : Degree L) (E : Degree M) (F : Degree P)
    (a x : L) (b y : M) (U V : P) : Prop :=
  F.d V - F.d U = (D.d x - D.d a) * (len y - len b) + (len x - len a) * (E.d y - E.d b)

private lemma leibniz_iff (cd : D.Crops f D' s) (ce : E.Crops g E' t)
    (cf : F.Crops h F' (s+t)) {U V}
    (ha : D'.reg a) (hx : D'.reg x) (hb : E'.reg b) (hy : E'.reg y)
    (hu : F'.reg U) (hv : F'.reg V)
    (len_eq : len V - len U = (len x - len a) * (len y - len b)) :
    Leibniz D' E' F' a x b y U V ↔ Leibniz D E F (f a) (f x) (g b) (g y) (h U) (h V) := by
  unfold Leibniz
  rw [cd.d_sub hx ha, ce.d_sub hy hb, cf.d_sub hv hu, cd.len_sub, ce.len_sub, len_eq]
  -- cancel out shifts
  constructor <;> intro H <;> linear_combination H

lemma crops (grid : R.Grid D E F) (q : R.PairFolio S f g h) (cd : D.Crops f D' s)
    (ce : E.Crops g E' t) (cf : F.Crops h F' (s+t)) : S.Grid D' E' F' := by
  have reg {x y} (hx : D'.reg x) (hy : E'.reg y) : F'.reg (S.box x y) := by
    rw [← cf.reg_iff, q.box]
    exact F.reg_sup cf.reg_bot (grid.reg_box (cd.reg hx) (ce.reg hy))
  have pay {x y} (hx : D'.reg x) (hy : E'.reg y) :
      F'.d (S.box x y) = D'.d x * len y + len x * E'.d y := by
    have lb : Leibniz D' E' F' ⊥ x ⊥ y ⊥ (S.box x y) := by
      rw [leibniz_iff cd ce cf D'.reg_bot hx E'.reg_bot hy F'.reg_bot (reg hx hy) (by simp)]
      unfold Leibniz
      rw [q.box, q.bot, grid.d_box_add_corner (cd.lo x) (cd.hi x) (ce.lo y) (ce.hi y)
        cd.reg_bot (cd.reg hx) cd.reg_top ce.reg_bot (ce.reg hy) ce.reg_top]
      exact grid.d_box_sub_corner (cd.lo x) (ce.lo y) cd.reg_bot (cd.reg hx) ce.reg_bot (ce.reg hy)
    simpa [Leibniz] using lb
  refine ⟨reg, pay, ?_⟩
  intro x y hx hy
  have regC : F'.reg (S.cross x y) := by
    rw [← cf.reg_iff, q.cross]
    exact grid.reg_corner (cd.reg hx) cd.reg_top (ce.reg hy) ce.reg_top
  have lenC : len (⊤ : P') - len (S.cross x y) =
      (len (⊤ : L') - len x) * (len (⊤ : M') - len y) := by
    simpa using S.len_box_sub_corner (le_top (a := x)) (le_top (a := y))
  have lb : Leibniz D' E' F' x ⊤ y ⊤ (S.cross x y) ⊤ := by
    rw [leibniz_iff cd ce cf hx D'.reg_top hy E'.reg_top regC F'.reg_top lenC, q.cross, q.top]
    exact grid.d_box_sub_corner (cd.hi x) (ce.hi y) (cd.reg hx) cd.reg_top (ce.reg hy) ce.reg_top
  rw [← S.box_top_right, ← S.box_top_left, pay hx E'.reg_top, pay D'.reg_top hy, pay hx hy]
  unfold Leibniz at lb
  have dt := pay D'.reg_top E'.reg_top
  rw [show S.box ⊤ ⊤ = ⊤ by simp] at dt
  rw [dt] at lb
  linear_combination -lb

lemma crops_diamond (grid : R.Grid D E F) (q : R.PairFolio S f g h) (cd : D.Crops f D' s)
    (ce : E.Crops g E' t) (cf : F.Crops h F' (s+t))
    (ax : a ≤ x) (by' : b ≤ y)
    (ha : D'.reg a) (hx : D'.reg x) (hb : E'.reg b) (hy : E'.reg y) :
    F.d (R.box (f x) (g y)) - F.d (R.corner (f a) (f x) (g b) (g y)) =
      F.d (h (S.box x y)) - F.d (h (S.corner a x b y)) := by
  rw [grid.d_box_sub_corner (cd.mono ax) (ce.mono by')
    (cd.reg ha) (cd.reg hx) (ce.reg hb) (ce.reg hy)]
  have grid' := grid.crops q cd ce cf
  symm
  apply (leibniz_iff cd ce cf ha hx hb hy (grid'.reg_corner ha hx hb hy)
    (grid'.reg_box hx hy) (S.len_box_sub_corner ax by')).mp
  exact grid'.d_box_sub_corner ax by' ha hx hb hy

end Grid
end OAI.NumberTheory.BSD.Rect
