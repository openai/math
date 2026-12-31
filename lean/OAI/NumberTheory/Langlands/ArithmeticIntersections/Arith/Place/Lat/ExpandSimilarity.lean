module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Lat.Expand
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Lat.LatBT
public import OAI.NumberTheory.Langlands.BT.Similarity

/-! # Lattice geometry under array expansion -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Lat

open Packet Mat

variable {R : Arith} {v : R.Place} {A B : R.Bundle}

private theorem len_block {S : RankPP Mat ℝ} (d : Mat) (p : S.pred one) :
    S.len (S.block (byCoord d) (fun _ => p)) = (Fintype.card (Idx d) : ℝ) * S.len p := by
  rw [S.len.block_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

variable {a b : ℝ}

private theorem rk_expand_sub_grow (d : Mat) (p q : (v.pane a b A).pred one) :
    Ranked.rk ((v.grow a b A p).expand d) - Ranked.rk ((v.grow a b A q).expand d) =
      (Fintype.card (Idx d) : ℝ) * (Ranked.rk (v.grow a b A p) - Ranked.rk (v.grow a b A q)) := by
  erw [expand_grow, expand_grow, rank_grow, rank_grow, rank_grow, rank_grow,
    add_sub_add_left_eq_sub, add_sub_add_left_eq_sub, mul_sub]
  exact congrArg₂ (· - ·) (len_block d p) (len_block d q)

theorem rk_expand_sub (x y : v.Lat A) (d : Mat) :
    Ranked.rk (x.expand d) - Ranked.rk (y.expand d) =
      (Fintype.card (Idx d) : ℝ) * (Ranked.rk x - Ranked.rk y) := by
  obtain ⟨a,b,h,k⟩ := x.exists_between_pair y
  rw [← h.grow_peek, ← k.grow_peek]
  exact rk_expand_sub_grow d _ _

private theorem expand_sup_grow (d : Mat) (p q : (v.pane a b A).pred one) :
    (v.grow a b A p ⊔ v.grow a b A q).expand d =
      (v.grow a b A p).expand d ⊔ (v.grow a b A q).expand d := by
  erw [← grow_sup, expand_grow, expand_grow, expand_grow, ← grow_sup]
  exact congrArg (v.grow a b (A.array d))
    ((v.pane a b A).block_sup (byCoord d) (fun _ => p) (fun _ => q))

theorem expand_sup (x y : v.Lat A) (d : Mat) :
    (x ⊔ y).expand d = x.expand d ⊔ y.expand d := by
  obtain ⟨a,b,h,k⟩ := x.exists_between_pair y
  rw [← h.grow_peek, ← k.grow_peek]
  exact expand_sup_grow d _ _

theorem Admits.shift {x : v.Lat A} {y : v.Lat B} {f : Mor A.inB B.inB}
    (h : x.Admits y f) (t : ℝ) : (BT.shift x t).Admits (BT.shift y t) f := by
  rw [Admits, form_shift, form_shift]
  exact Form.Integral.shift v h le_rfl

theorem Expands.shift {d : Mat} {x : v.Lat A} {y : v.Lat (A.array d)}
    (h : x.Expands y) (t : ℝ) : (BT.shift x t).Expands (BT.shift y t) :=
  ⟨fun i => (h.pr i).shift t, fun i => (h.iota i).shift t⟩

theorem expand_shift (x : v.Lat A) (d : Mat) (t : ℝ) :
    (BT.shift x t).expand d = BT.shift (x.expand d) t :=
  (expands _ _).unique ((x.expands d).shift t)

@[simp] theorem expand_zero (d : Mat) :
    (0 : v.Lat A).expand d = 0 := by
  simpa [scalarLat_eq] using (expand_scalar (A := A) (v := v) (b := 0) d)

@[simp] theorem rk_expand (x : v.Lat A) (d : Mat) :
    Ranked.rk (x.expand d) = (Fintype.card (Idx d) : ℝ) * Ranked.rk x := by
  simpa using rk_expand_sub x 0 d

theorem similarity_expand (d : Mat) :
    BT.Similarity (fun x : v.Lat A => x.expand d) (Fintype.card (Idx d) : ℝ) :=
  .of_sup (Nat.cast_nonneg _)
    (fun x => x.expand_shift d)
    (fun x y => x.expand_sup y d)
    (fun x y => x.rk_expand_sub y d)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Lat
