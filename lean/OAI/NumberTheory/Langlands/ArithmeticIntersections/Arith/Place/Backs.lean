module

public import OAI.NumberTheory.Langlands.SSQWin
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.SharpRange
import OAI.CategoryTheory.Langlands.TensorBiadditivity
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Locality

/-! # Backing by bounded duration -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place

open CategoryTheory.Langlands

open scoped Ac

variable {R : Arith} (v : R.Place)
variable {X Y X' Y' : R.C}

/-- The image contains the tail. -/
def Backs (f : Mor X Y) (d : ℝ) : Prop :=
  (v.lower (-d) Y).range ≤ f.range

variable {v} {f : Mor X Y} {g : Mor X' Y'} {d : ℝ}

lemma Backs.desc (h : v.Backs f d) {a : Mor X X'} {b : Mor Y Y'}
    (hb : b.Epic) (e : f ≫ₐ b = a ≫ₐ g) : v.Backs g d := by
  have he := (v.shift_exact (-d)).map_epic hb
  unfold Backs
  rw [← Mor.push_top, ← he.range, ← Mor.range_seq, v.lower_nat, Mor.range_seq]
  refine (b.push_mono h).trans ?_
  rw [← Mor.range_seq, e, Mor.range_seq]
  exact Mor.push_le_range ..

lemma VanishesTo.desc (h : v.VanishesTo f d) {a : Mor X X'} {b : Mor Y Y'}
    (ha : a.Epic) (e : f ≫ₐ b = a ≫ₐ g) : v.VanishesTo g d := by
  intro x y le ht
  rw [← ((v.reduce_rightExact ..).map_epic ha).cancel, ← AF.map_seq, ← e,
    AF.map_seq, h le ht, Mor.zero_seq, Mor.seq_zero]

lemma Backs.left (A : R.Bundle) (h : v.Backs f d) :
    v.Backs (A.obj ◁ₐ f) d := by
  unfold Backs
  rw [v.lower_tensor, Mor.range_seq, (tAssoc ..).hom_epic.range, Mor.push_top]
  have z := (tLeft A.obj).sub_mono h
  rw [(R.exact_left _).sub_range,(R.exact_left _).sub_range] at z
  exact z

lemma VanishesTo.left (A : R.Bundle) (h : v.VanishesTo f d) :
    v.VanishesTo (A.obj ◁ₐ f) d := by
  intro x y le ht
  apply (tAssoc A.obj Y (v.window x y)).hom_monic.cancel.mp
  have z := h le ht
  rw [reduce_map] at z
  rw [reduce_map, tAssoc_nat, z, tMap_zero, Mor.seq_zero, Mor.zero_seq]

section
variable {A B C D : R.Bundle} {p : SSQ A C} {q : SSQ B D}
variable {i : Mor A.obj B.obj} {j : Mor C.obj D.obj}

lemma VanishesTo.square (h : v.VanishesTo i d) (s : p.obj.Square q.obj i j) :
    v.VanishesTo j d := by
  intro x y le ht
  have z := s.win v x y
  rw [h le ht] at z
  exact z.unique (Sq.square_zero ..)

lemma Backs.square (h : v.Backs i d) (s : p.obj.Square q.obj i j)
    (e : i.pull q.obj.hi = p.obj.hi) : v.Backs j d := by
  obtain ⟨k,hk,f⟩ := s.middle
  suffices z : v.Backs k d from z.desc q.epic f.symm
  unfold Backs
  rw [p.obj_hi,q.obj_hi] at e
  apply q.sat.monic.push_le_push.mp
  rw [← Mor.range_seq, ← v.lower_nat, ← Mor.range_seq _ q.i, ← hk,
    Mor.range_seq p.i, ← e, Mor.push_pull]
  refine le_inf ?_ ?_
  · rw [v.lower_nat, Mor.range_seq]
    exact Mor.push_le_range ..
  · rw [Mor.range_seq]
    exact (Mor.push_le_range ..).trans h

end

lemma Backs.generic (h : v.Backs f d) (hd : 0 ≤ d) : (R.η.map f).Epic := by
  have i : (R.η.map (v.lower (-d) Y)).IsIso := by
    rw [lower,R.η.map_seq]
    exact (v.isIso_generic_trans (neg_nonpos.mpr hd) Y).seq (R.η.map_isIso (IsoA.hom_isIso _))
  rw [Mor.epic_iff_range]
  apply top_unique
  rw [← i.epic.range, ← R.exact.sub_range, ← R.exact.sub_range]
  exact R.η.sub_mono h

lemma Backs.isIso (h : v.Backs f d) (hd : 0 ≤ d) (hr : R.rk X = R.rk Y) :
    (R.η.map f).IsIso := by
  have e := h.generic hd
  exact ((len_faithful _).monic_of_rk (((Langlands.len _).rk_epic e).trans hr.symm)).isIso e

variable [IsBundle X] [IsBundle Y]

lemma Backs.captures (h : v.Backs f d) (hd : 0 ≤ d) (hr : R.rk X = R.rk Y) :
    v.CapturesLoss f d :=
  (v.capturesLoss_iff_range (h.isIso hd hr) hd).mpr h

lemma Backs.sharp (h : v.Backs f d) (hd : 0 ≤ d) (hr : R.rk X = R.rk Y) :
    v.Sharp f :=
  (h.captures hd hr).sharp (h.isIso hd hr) hd

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place
