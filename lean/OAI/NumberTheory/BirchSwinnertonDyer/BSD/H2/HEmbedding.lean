module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.Embedding
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.MaxDefs

/-!
# Embedding systems with heights

The defining requirement on the height is the inequality. But equality
follows by maximality.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory MonoidalCategory
open scoped NNReal
open _root_.Filter Filter Topology
namespace BSD.H2
open CAT

variable {P : Places} {G H K : Rig}
variable {c : ℝ} {A B : G}

theorem Raw.Embedding.map_test {X : Raw G} {Y : Raw H}
    {F : G ⥤ H} [F.Additive] [F.Braided] (f : X.Embedding Y F c)
    (m : Test A) :
    f.map (m.eval X) = ((m.rescale c).map F).eval Y :=
  m.naturality F c f.map f.map_zero f.map_shift f.map_act f.map_blk f.map_ten

namespace System.Embedding

variable {S : System P G} {T : System P H} (f : S.Embedding T c)

theorem pos (f : S.Embedding T c) : 0 < c := f.gen.pos

@[simp] theorem J_map (x : S.gen.pt A) (v) (z : (S.loc v).pt A) :
    (T.solar _ v).J (f.gen.map x) ((f.loc v).map z) = c ^ 2 * (S.solar A v).J x z := by
  have eq (t) : T.solar _ v (scale t (f.gen.map x)) =
      (f.loc v).map (S.solar A v (scale t x)) := by simp
  apply le_antisymm
  · apply Solar.J_le _ _ _ (c ^ 2 * (dist 0 z ^ 2 / 2))
    intro t ht
    rw [eq, Raw.Embedding.pair_map, mul_left_comm t, ← mul_add]
    exact mul_le_mul_of_nonneg_left ((S.solar A v).pair_le_J ht x z) (sq_nonneg _)
  · apply Solar.le_J _ _ _ 0
    intro t ht
    rw [add_zero, eq, Raw.Embedding.pair_map, mul_left_comm t]
    exact mul_le_mul_of_nonneg_left ((S.solar A v).J_le_pair ht x z) (sq_nonneg _)

@[simp] theorem defect_map (v) (x y : S.gen.pt A) :
    (T.solar _ v).defect (f.gen.map x) (f.gen.map y) =
      c ^ 2 * (S.solar A v).defect x y := by
  rw [Solar.defect, Solar.defect, T.solar_apply, ← f.map_R, J_map, Raw.Embedding.pair_map,
    ← mul_sub]
  rfl

@[simp] theorem Q_map (u) (x y : S.gen.pt A) :
    T.Q u (f.gen.map x) (f.gen.map y) = c ^ 2 * S.Q u x y := by
  simp only [Q, defect_map, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm ..

theorem Jsum_map (u) (z : ∀ v, (S.loc v).pt A) (x : S.gen.pt A) :
    Jsum P.weight (T.solar _) u (fun v => (f.loc v).map (z v)) (f.gen.map x) =
      c ^ 2 * Jsum P.weight (S.solar A) u z x := by
  simp only [Jsum, J_map, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm ..

end System.Embedding

namespace HSystem

structure Embedding (S : HSystem P G) (T : HSystem P H) (c : ℝ)
    extends System.Embedding S.toSystem T.toSystem c where
  h_le {A : G} (x : S.gen.pt A) : T.h (gen.map x) ≤ (c ^ 2).toNNReal • S.h x

namespace Embedding

variable {S : HSystem P G} {T : HSystem P H} (f : S.Embedding T c)

include f in
theorem sq_ne : (c ^ 2).toNNReal ≠ 0 :=
  (Real.toNNReal_pos.mpr (pow_pos f.pos _)).ne'

@[simp] theorem h_map (x : S.gen.pt A) : T.h (f.gen.map x) = (c ^ 2).toNNReal • S.h x := by
  apply S.minimal_scaled _ f.sq_ne (fun x => T.h (f.gen.map x)) f.h_le
  · intros; simp
  · intro u B y m
    rw [Cost.nn_smul_coe (sq_nonneg c), ← f.Q_map, f.gen.map_test]
    exact T.maximal.bound ..

theorem h_map_finite (x : S.gen.pt A) : T.h (f.gen.map x) ≠ ⊤ ↔ S.h x ≠ ⊤ := by
  rw [h_map, ne_eq, Cost.smul_eq_top]
  simp [f.sq_ne]

theorem h_map_zero (x : S.gen.pt A) : T.h (f.gen.map x) = 0 ↔ S.h x = 0 := by
  rw [h_map, le_antisymm_iff, ← smul_zero (c ^ 2).toNNReal]
  rw [Cost.smul_le_iff f.sq_ne, Cost.smul_le_iff f.sq_ne, ← le_antisymm_iff, smul_zero]

theorem aug_map (u) (z : ∀ v, (S.loc v).pt A) (x : S.gen.pt A) :
    aug P.weight (T.solar _) T.h u (fun v => (f.loc v).map (z v)) (f.gen.map x) =
      (c ^ 2).toNNReal • aug P.weight (S.solar A) S.h u z x := by
  rw [aug, aug, h_map, f.Jsum_map, smul_add, Cost.nn_smul_coe (sq_nonneg c), mul_neg]

theorem expense_map (u) (z : ∀ v, (S.loc v).pt A) (y x : S.gen.pt A) :
    expense P.weight (T.solar _) T.h u (fun v => (f.loc v).map (z v)) (f.gen.map y)
        (f.gen.map x) = (c ^ 2).toNNReal • expense P.weight (S.solar A) S.h u z y x := by
  rw [expense, expense, aug_map, f.gen.pair_map, smul_add, Cost.nn_smul_coe (sq_nonneg c), mul_neg]

theorem expenses_map {ι : Type*} [Fintype ι] (u) (z : ∀ v, (S.loc v).pt A)
    (y : ι → S.gen.pt A) (x : S.gen.pt A) :
    expenses P.weight (T.solar _) T.h u (fun v => (f.loc v).map (z v))
        (fun i => f.gen.map (y i)) (f.gen.map x) =
      (c ^ 2).toNNReal • expenses P.weight (S.solar A) S.h u z y x := by
  rw [expenses, expenses, aug_map, smul_add, Cost.nn_smul_coe (sq_nonneg c),
    mul_neg, Finset.mul_sum]
  simp only [f.gen.pair_map]

abbrev refl (S : HSystem P G) : S.Embedding S 1 where
  toEmbedding := .refl _
  h_le x := by
    change S.h x ≤ _
    simp

abbrev trans {U : HSystem P K} {d s : ℝ} (g : T.Embedding U d) (h : s = d * c) :
    S.Embedding U s where
  toEmbedding := f.toEmbedding.trans g.toEmbedding h
  h_le x := by
    change U.h (g.gen.map (f.gen.map x)) ≤ _
    rw [h_map, h_map, h, mul_pow, Real.toNNReal_mul (sq_nonneg _), mul_smul]

end Embedding
end HSystem
end BSD.H2

end OAI.NumberTheory.BirchSwinnertonDyer
