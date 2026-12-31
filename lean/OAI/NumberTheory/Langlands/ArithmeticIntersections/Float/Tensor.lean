module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Render.Rank
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Float.Paint
public import OAI.ArithmeticGeometry.Langlands.DenomCat.DC.Tensor
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Render.Mixed.Intermix

/-!
# Tensor on invariant cuts
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Float

open scoped Ac

open ArithmeticGeometry.Langlands.DenomCat DC Render

variable {C : Ac.{0}} [Tensor C] {S : WireSys C} {r : Admits C}
  (h : Float S r) {X X' Y Y' Z : DC r}

/-- The action on cells uses the pictured map, given aligned denominators. -/
theorem push {i : IsoA X.den Y.den} {f : Mor X Y} {k}
    (e : Picture i f k) (p) :
    (h.frame.map f p).val = S.map k p.val := by
  rw [e.unique (spec i f)]
  exact h.frame.pic_map i f p

theorem pull {i : IsoA X.den Y.den} {f : Mor X Y} {k}
    (e : Picture i f k) (p) :
    (h.frame.pre f p).val = S.pre k p.val := by
  rw [e.unique (spec i f)]
  exact h.frame.pic_pre i f p

private theorem mixed (f : Mor X X') (g : Mor Y Y') :
    Mixed f.crossing g.crossing (f ⊗ₐ g).crossing := by
  rw [cross_mul, Mixed, beside, Mor.seq_assoc, Mor.seq_assoc, IsoA.inv_hom, Mor.seq_aid]

private theorem iso (X : DC r) : (aid X).crossing.IsIso :=
  cross_iso (.refl X)

/-- Cylinder cuts stay invariant since the spectator swaps are shuffled. -/
def cyl (Y : DC r) {X} (p : h.frame.Cell X) : h.frame.Cell (X ⊗ₒ Y) where
  val := S.ten.cyl Y.num p.val
  fixed := by exact (mixed (aid X) (aid Y)).map (iso Y) p.fixed

private theorem map (f : Mor X X') (Y : DC r) (p) :
    h.cyl Y (h.frame.map f p) = h.frame.map (f ▷ₐ Y) (h.cyl Y p) := by
  apply Cell.ext
  apply h.frame.pad_inj (X ⊗ₒ Y)
  rw [← h.frame.cross_map]
  exact ((mixed f (aid Y)).map (iso Y) (h.frame.cross_map f p)).symm

private theorem pre (f : Mor X X') (Y : DC r) (p) :
    h.cyl Y (h.frame.pre f p) = h.frame.pre (f ▷ₐ Y) (h.cyl Y p) := by
  apply Cell.ext
  apply h.frame.pad_inj (X' ⊗ₒ Y)
  rw [← h.frame.cross_pre]
  exact ((mixed f (aid Y)).pre (iso Y) (h.frame.cross_pre f p)).symm

private theorem nat (g : Mor Y Y') (p) :
    h.frame.map (X ◁ₐ g) (h.cyl Y p) ≤ h.cyl Y' p := by
  change (h.frame.map _ _).val ≤ _
  rw [← h.frame.pad_le (X ⊗ₒ Y), ← h.frame.cross_map]
  exact (mixed (aid X) g).map_le p.fixed

def wire : WireSys (DC r) where
  toRankPP := h.frame.system
  ten := {
    cyl := h.cyl
    cyl_top Y {X} := Cell.ext (S.ten.cyl_top (X := X.num) Y.num)
    cyl_bot Y {X} := Cell.ext (S.ten.cyl_bot (X := X.num) Y.num)
    cyl_sup Y {_} p q := Cell.ext (S.ten.cyl_sup Y.num (Cell.val p) (Cell.val q))
    cyl_inf Y {_} p q := Cell.ext (S.ten.cyl_inf Y.num (Cell.val p) (Cell.val q))
    cyl_map Y {_ _} f p := by exact h.map f Y p
    cyl_pre Y {_ _} f p := by exact h.pre f Y p
    cyl_nat g p := by exact h.nat g p
    cyl_assoc {X} p Y Z := Cell.ext ((h.push (picture_assoc X Y Z) _).trans
      (S.ten.cyl_assoc (Cell.val p) Y.num Z.num))
    cyl_unit {X} p := Cell.ext ((h.push (picture_right X) _).trans
      (S.ten.cyl_unit (Cell.val p)))
  }
  len_unit := S.len_unit
  len_cyl Y {_} p := S.len_cyl Y.num (Cell.val p)

instance [S.Complete] : h.wire.Complete :=
  inferInstanceAs h.frame.system.Complete

theorem lcyl (X) (q : h.wire.pred Y) :
    Cell.val (h.wire.ten.lcyl X q) = S.ten.lcyl X.num (Cell.val q) :=
  h.push (picture_braid Y X) _

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Float
