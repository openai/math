module

public import OAI.NumberTheory.Langlands.BT.Similarity
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Lat.LatStructure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Lat.LatOperations
import OAI.NumberTheory.Langlands.AcBasic

/-!
# Similarities on bounded lattices

Tensoring on one side, and transport along bundle isomorphisms.
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Lat

variable {R : Arith} {v : R.Place} {A B : R.Bundle} {X Y : R.B}

theorem tensor_similarity_left (y : v.Lat B) :
    BT.Similarity (fun x : v.Lat A => x.tensor y) B.rank :=
  BT.Similarity.of_sup (R.rank_nonneg _) (fun x => shift_tensor x y) (fun x z => sup_tensor x z y)
    (fun x z => by
      rw [rank_tensor, rank_tensor, add_sub_add_left_eq_sub, ← sub_mul, mul_comm])

theorem tensor_similarity_right (x : v.Lat A) :
    BT.Similarity (fun y : v.Lat B => x.tensor y) A.rank :=
  BT.Similarity.of_sup (R.rank_nonneg _) (tensor_shift x) (tensor_sup x)
    (fun y z => by rw [rank_tensor, rank_tensor, add_sub_add_right_eq_sub, ← mul_sub])

theorem act_similarity (e : IsoA X Y) :
    BT.Similarity (act (v := v) e) 1 := by
  have hl : Function.LeftInverse (act (v := v) e.symm) (act e) :=
    fun x => by rw [← act_trans, IsoA.self_trans_symm, act_refl]
  have hr : Function.RightInverse (act (v := v) e.symm) (act e) :=
    fun x => by rw [← act_trans, IsoA.symm_trans_self, act_refl]
  let f : v.Lat (R.asBundle X) ≃o v.Lat (R.asBundle Y) :=
    ⟨⟨act e, act e.symm, hl, hr⟩, fun {x y} =>
      ⟨fun h => (hl x).symm.le.trans ((act_mono e.symm h).trans (hl y).le), fun h => act_mono e h⟩⟩
  exact BT.Similarity.of_sup zero_le_one (fun x => act_shift x e) (fun _ _ => f.map_sup ..)
    (fun _ _ => by rw [rank_act, rank_act, one_mul])

theorem scalarBound_all (x y : v.Lat A) : IsScalarBound x y := by
  have h (z : v.Lat A) : IsScalarBound 0 z := by
    obtain ⟨a, b, ⟨hl, _⟩, hu, _⟩ := z.exists_bounds z
    refine ⟨max (-a) b, (shift_mono le_rfl ?_).trans hl, hu.trans (shift_mono le_rfl (le_max_right ..))⟩
    exact neg_le.mpr (le_max_left ..)
  exact (h x).symm.trans (h y)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Lat
