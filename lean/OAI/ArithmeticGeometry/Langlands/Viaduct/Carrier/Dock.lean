module

public import OAI.ArithmeticGeometry.Langlands.Viaduct.Carrier.Window
public import OAI.ArithmeticGeometry.Langlands.Viaduct.Carrier.Crate
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.WindowCylinder
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization.WindowRectangle

/-!
# Specialization follows carton scales
-/

@[expose] public section
noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.Viaduct.Carrier

open NumberTheory.Langlands

open ArithmeticIntersections Arith Filter
open scoped Ac _root_.Topology

variable {R : Arith} {V T : R.Bundle}

section
variable (P : PrimePlaces R) (p : Nat.Primes) (d : ℝ)

/-- Local specialized joint corank. -/
def shut (x y : V.Cut) : ℝ :=
  gap ⊤ (down P p d x ⊔ down P p d y)

private lemma debt_pull {X Y : R.C} [IsTorsion X] [IsTorsion Y]
    {f : Mor X Y} (hf : f.Epic) (U : Sb X) (Z : Sb Y) (h : f.push U ≤ Z) :
    gap ⊤ Z ≤ gap ⊤ U := by
  have e : gap ⊤ Z = gap ⊤ (f.pull Z) := by
    rw [gap_eq, gap_eq, top_sup_eq, top_sup_eq, ← f.pull_top,
      rk_sb, rk_sb, rk_sb, rk_sb, R.deg_pull_of_epic hf, R.deg_pull_of_epic hf]
    ring
  rw [e, gap_eq, gap_eq, top_sup_eq, top_sup_eq]
  exact sub_le_sub_left (rk_mono (Mor.push_le_iff.mp h)) _

private lemma deg_left_sub (V : R.Bundle) {Y : R.C} [IsTorsion Y] (Z : Sb Y) :
    R.deg ((tLeft V.obj).sub Z).obj = V.rank * R.deg Z.obj := by
  rw [AF.sub, R.deg_range_of_monic ((R.exact_left _).map_monic Z.incl_monic),
    V.rank_eq_rk]
  change R.deg (V.obj ⊗ₒ Z.obj) = _
  rw [R.deg_tensor]
  simp

end

variable {P : PrimePlaces R}
  (hv : P.Valid) (p : Nat.Primes) (d : ℝ)
include hv

lemma shut_epic {x y : V.Cut} {s t : T.Cut}
    (f : Mor V.obj T.obj) (hf : f.Epic)
    (hx : (V.map T f).push x ≤ s) (hy : (V.map T f).push y ≤ t) :
    shut P p d s t ≤ shut P p d x y := by
  have := hv.spec (Set.mem_univ p)
  apply debt_pull (((P.place p).reduce_rightExact (-d) 0).map_epic hf)
  rw [Mor.push_sup]
  exact sup_le_sup ((P.spec p).push_sp_le _ _ _ _ _ hx) ((P.spec p).push_sp_le _ _ _ _ _ hy)

lemma down_top : down P p d (⊤ : V.Cut) = ⊤ := by
  have := hv.spec (Set.mem_univ p)
  exact (P.spec p).sp_top ..

variable (V)

private lemma north_down (s : T.Cut) :
    down P p d (north V s) =
      (tAssoc V.obj T.obj ((P.place p).window (-d) 0)).inv.push ((tLeft V.obj).sub (down P p d s)) := by
  have := hv.spec (Set.mem_univ p)
  rw [← tile_north]
  exact (P.spec p).sp_top_tensor ..

private lemma north2 (s t : T.Cut) :
    rk (down P p d (north V s) ⊔ down P p d (north V t)) =
      V.rank * rk (down P p d s ⊔ down P p d t) := by
  rw [rk_sb, rk_sb, north_down V hv, north_down V hv,
    ← Mor.push_sup, ← (R.exact_left _).sub_sup, R.deg_push_of_monic (IsoA.inv_monic _)]
  exact deg_left_sub ..

private lemma north1 (s : T.Cut) :
    rk (down P p d (north V s)) = V.rank * rk (down P p d s) := by
  simpa using north2 V hv p d s s

lemma down_gap_north (s t : T.Cut) :
    gap (down P p d (north V s)) (down P p d (north V t)) =
      V.rank * gap (down P p d s) (down P p d t) := by
  rw [gap_eq, gap_eq, north2 V hv, north1 V hv, mul_sub]

lemma shut_north (s t : T.Cut) :
    shut P p d (north V s) (north V t) = V.rank * shut P p d s t := by
  have e := north1 V hv p d (⊤ : T.Cut)
  rw [north_top, down_top hv, down_top hv] at e
  rw [shut, shut, gap_eq, gap_eq, top_sup_eq, top_sup_eq, north2 V hv, e, mul_sub]

variable {V}

private lemma swap_le (x y : V.Cut) (s t : T.Cut) :
    shut P p d (tile s x) (tile t y) ≤ shut P p d (tile x s) (tile y t) := by
  apply shut_epic hv p d (tBraid V.obj T.obj).hom (IsoA.hom_epic _)
  all_goals rewrite [Bundle.map_tBraid_hom, tile, tile, Sb.braid_push_tensor]
  all_goals exact le_rfl

lemma shut_east (x y : V.Cut) (T : R.Bundle) :
    shut P p d (east T x) (east T y) = T.rank * shut P p d x y := by
  rw [← shut_north T hv, ← tile_east, ← tile_east, ← tile_north, ← tile_north]
  exact (swap_le hv ..).antisymm (swap_le hv ..)

lemma down_crate (x : V.Cut) (s : T.Cut) :
    down P p d (crate x s) = down P p d (east T x) ⊔ down P p d (north V s) := by
  have := hv.spec (Set.mem_univ p)
  rw [crate, ← tile_east, ← tile_north]
  exact (P.spec p).sp_cross ..

omit hv in
private lemma ferry (x : V.Cut) {s : T.Cut} (h : T.Rational s) :
    ((V.tensor T).map (V.tensor h.quotBundle)
      (aid V.obj ⊗ₐ (T.sat s).proj)).push (crate x s) ≤ east h.quotBundle x := by
  have e : s.proj.push s = ⊥ := le_bot_iff.mp (Mor.push_le_iff.mpr (by simp))
  rw [Bundle.map_tensor, Bundle.map_aid, h.quotBundle_map,
    crate_eq, ← tile_east, Mor.push_sup, tile, tile, tile,
    Sb.push_tensor, Sb.push_tensor, e, Sb.tensor_bot, sup_bot_eq, Mor.aid_push]
  exact Sb.tensor_mono le_rfl le_top

lemma shut_crate (x y : V.Cut) {s : T.Cut} (hs : Paid s) :
    slack s * shut P p d x y ≤ shut P p d (crate x s) (crate y s) := by
  change T.Rational s at hs
  have e : slack s = hs.quotBundle.rank := by
    rw [slack, sub_eq_iff_eq_add']
    exact R.rank_exact s.short
  rw [e, ← shut_east hv]
  apply shut_epic hv p d _ _ (ferry x hs) (ferry y hs)
  exact (R.exact_left V.obj).map_epic (T.sat s).proj_epic

end OAI.ArithmeticGeometry.Langlands.Viaduct.Carrier
