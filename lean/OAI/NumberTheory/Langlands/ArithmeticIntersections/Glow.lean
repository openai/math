module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Mega.Window
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Lat.Expand
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization.Strip
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Cut.CutPocket
import Mathlib.Tactic.LinearCombination

/-! # Read lattice pairing in any sufficiently large window -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

namespace Arith.Specialization

variable {R : Arith} {v : R.Place} (s : Specialization v) [s.Good]
    {A : R.Bundle} {x : v.Lat A} (U : A.Cut) {a b c d : ℝ}

/-- Widening a window containing a lattice does not change the
length formula for its pairing with an observed cut. -/
theorem strip_widen (h : x.Between a b) (ha : c ≤ a) (hb : b ≤ d) :
    Ranked.rk (s.strip a b A U ⊓ x) - a * (A.rank - R.rank U.obj) =
      Ranked.rk (s.strip c d A U ⊓ x) - c * (A.rank - R.rank U.obj) := by
  have e : s.strip c d A U ⊓ x = s.strip c b A U ⊓ x := by
    rw [← s.strip_inf_scalar (ha.trans h.le) hb, inf_assoc,
      inf_eq_right.mpr h.hi]
  rw [e]
  have g : s.strip a b A U ⊔ x = s.strip c b A U ⊔ x := by
    rw [← s.strip_sup_scalar ha h.le, sup_assoc, sup_eq_right.mpr h.lo]
  have h₁ := Ranked.rk_sup_add_rk_inf (s.strip a b A U) x
  have h₂ := Ranked.rk_sup_add_rk_inf (s.strip c b A U) x
  rw [g, s.rank_strip, min_eq_left h.le, width,
    max_eq_left (sub_nonneg.mpr h.le)] at h₁
  rw [s.rank_strip, min_eq_left (ha.trans h.le), width,
    max_eq_left (sub_nonneg.mpr (ha.trans h.le))] at h₂
  linear_combination h₁ - h₂

end Arith.Specialization

namespace Packet.Mega

open Arith
open Arith.Place

variable {R : Arith} {W : Wires R} (M : Mega W) [M.Quality]
    {v : M.S.Place} (s : Specialization v) [s.Good]
    {a b : ℝ} {L : v.Lat M.hub}
    {d : Mat} (e : Packet.Frame d) (p : M.space.pred d)

theorem glow_place :
    M.glow s a b L (Cut.place e p) =
      Cut.place e ((M.window s a b).sp p ⊓
        (M.window s a b).dst.block (Mat.byCoord d) (fun _ => L.peek a b)) := by
  rw [glow, Obs.cut_place]
  exact Cut.tensor_pocket (S := (M.window s a b).dst) e _ (L.peek ..)

theorem glow_read (h : L.Between a b) :
    (M.glow s a b L (Cut.place e p)).rk =
      Ranked.rk (s.strip a b (M.hub.array d) (M.hub.arrayCut d (M.rep p)) ⊓ L.expand d) -
        (M.hub.array d).rank * a := by
  erw [glow_place, Cut.rk_place, Specialization.strip, h.expand_grow,
    ← grow_inf, rank_grow, min_eq_left h.le, add_sub_cancel_left]
  rfl

theorem rank_rep_array :
    M.S.rank (Sb.obj (M.hub.arrayCut d (M.rep p))) = M.space.len p :=
  M.quality.len_rep p

private theorem read_add (h : L.Between a b) :
    (M.glow s a b L (Cut.place e p)).rk + a * (Cut.place e p).rk =
      Ranked.rk (s.strip a b (M.hub.array d) (M.hub.arrayCut d (M.rep p)) ⊓ L.expand d) -
        a * ((M.hub.array d).rank - M.S.rank (Sb.obj (M.hub.arrayCut d (M.rep p)))) := by
  rw [Cut.rk_place, M.rank_rep_array, M.glow_read s e p h]
  ring

/-- Length reading on a typed array, in a window covering the lattice. -/
theorem J_place (h : L.Between a b) :
    M.J s L (Cut.place e p) =
      Ranked.rk (s.strip a b (M.hub.array d) (M.hub.arrayCut d (M.rep p)) ⊓ L.expand d) -
        a * ((M.hub.array d).rank - M.S.rank (Sb.obj (M.hub.arrayCut d (M.rep p)))) := by
  rw [J, M.read_add s e p L.between_peekBounds]
  exact (s.strip_widen _ (L.between_peekBounds.expand d)
    (min_le_left _ a) (le_max_left _ b)).trans
      (s.strip_widen _ (h.expand d) (min_le_right ..) (le_max_right ..)).symm

theorem J_glow (h : L.Between a b) (X : Cut M.space) :
    M.J s L X = (M.glow s a b L X).rk + a * X.rk := by
  obtain ⟨_,e,p,rfl⟩ := X.exists_place
  rw [M.read_add s e p h, M.J_place s e p h]

@[simp] theorem J_scalar (X : Cut M.space) :
    M.J s (v.scalarLat _ a) X = a * X.rk := by
  obtain ⟨d,e,p,rfl⟩ := X.exists_place
  rw [M.J_place s e p (Lat.between_scalar le_rfl le_rfl), Cut.rk_place,
    Lat.expand_scalar, inf_eq_left.mpr (s.strip_upper a a _ _),
    s.rank_strip, min_self, M.rank_rep_array, Arith.width, sub_self, max_self]
  ring

theorem rk_floor {h : ℝ} (ha : a ≤ h) (hb : h ≤ b) (X : Cut M.space) :
    (M.floor s a b h X).rk = (h - a) * X.rk := by
  have k := M.J_glow s (Lat.between_scalar ha hb) X
  rw [M.J_scalar] at k
  rw [sub_mul, k, add_sub_cancel_right]
  rfl

theorem floor_le_cut_iff {h : ℝ} (ha : a ≤ h) (hb : h ≤ b)
    (X Y : Cut M.space) :
    M.floor s a b h X ≤ (M.window s a b).cut Y ↔
      (M.window s a h).cut X ≤ (M.window s a h).cut Y := by
  obtain ⟨d,e,p,q,rfl,rfl⟩ := X.exists_joint Y
  rw [floor, glow_place, Obs.cut_place, Obs.cut_place, Obs.cut_place,
    Cut.place_le_place, Cut.place_le_place]
  let A := M.hub.array d
  let P : A.Cut := M.hub.arrayCut d (M.rep p)
  let Q : A.Cut := M.hub.arrayCut d (M.rep q)
  let y : Sb (v.reduce a b A.obj) :=
    (v.pane a b M.hub).block (Mat.byCoord d) (fun _ => (v.scalarLat M.hub h).peek a b)
  have hy : v.grow a b A y = v.scalarLat A h :=
    ((Lat.between_scalar ha hb).expand_grow d).symm.trans (Lat.expand_scalar ..)
  change s.sp a b A P ⊓ y ≤ s.sp a b A Q ↔ s.sp a h A P ≤ s.sp a h A Q
  rw [← v.grow_le_grow a b A, ← v.grow_le_grow a h A, grow_inf, hy]
  change s.strip a b A P ⊓ v.scalarLat A h ≤ s.strip a b A Q ↔
    s.strip a h A P ≤ s.strip a h A Q
  rw [← s.strip_inf_scalar ha hb, ← s.strip_inf_scalar ha hb, le_inf_iff]
  exact ⟨fun H => ⟨H, inf_le_right⟩, And.left⟩

end Packet.Mega
end OAI.NumberTheory.Langlands.ArithmeticIntersections
