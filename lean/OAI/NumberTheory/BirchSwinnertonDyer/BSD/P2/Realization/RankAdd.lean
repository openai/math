module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.IntRectRank

/-!
# Additivity of realized rank
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory CategoryTheory.Limits

namespace BSD.P2.Realization

open P3.Vol Log

variable (R : Realization)
variable {X Y Z : Raw R.A}

lemma rankA_add_orthogonal (p q : X ⟶ X)
    (hp : p ≫ p = p) (hq : q ≫ q = q) (qp : q ≫ p = 0) :
    R.rankA.raw (p + q) = R.rankA.raw p + R.rankA.raw q := by
  simp only [rankA_raw, Lat.rank_eq, Functor.map_add, Lat.add_arch]
  apply Ban.arrowRank_add_orthogonal (R.evalLat.obj X).finite
  · rw [← Lat.comp_arch, ← Functor.map_comp, hp]
  · rw [← Lat.comp_arch, ← Functor.map_comp, hq]
  · rw [← Lat.comp_arch, ← Functor.map_comp, qp, Functor.map_zero, Lat.zero_arch]

lemma rankA_nsmul {n : ℕ} (hn : n ≠ 0) (f : X ⟶ Y) :
    R.rankA.raw (n • f) = R.rankA.raw f := by
  simp only [rankA_raw, Lat.rank_eq, Functor.map_nsmul, Lat.nsmul_arch]
  let a := (n : ℝ) • 𝟙 (R.evalLat.obj Y).arch
  let b := (n : ℝ)⁻¹ • 𝟙 (R.evalLat.obj Y).arch
  have e : a ≫ b = 𝟙 _ := by
    rw [Linear.smul_comp, Category.id_comp, ← mul_smul, mul_inv_cancel₀ (by exact_mod_cast hn), one_smul]
  simpa [a, Nat.cast_smul_eq_nsmul] using Ban.arrowRank_post_retract (R.evalLat.obj X).finite
    (R.evalLat.map f).arch a b e

lemma rankA_le_source (f : X ⟶ Y) : R.rankA.raw f ≤ R.rankA.mat X.proj := by
  simpa using! R.rankA.raw_comp_le_left (𝟙 X) f

lemma rankA_le_target (f : X ⟶ Y) : R.rankA.raw f ≤ R.rankA.mat Y.proj := by
  simpa using! R.rankA.raw_comp_le_right f (𝟙 Y)

lemma rankA_le_of_scaled_retract {n : ℕ} (hn : n ≠ 0)
    (f : X ⟶ Y) (g : Y ⟶ X) (fg : f ≫ g = n • 𝟙 _) :
    R.rankA.mat X.proj ≤ R.rankA.mat Y.proj := by
  change R.rankA.raw (𝟙 X) ≤ _
  rw [← R.rankA_nsmul hn, ← fg]
  exact (R.rankA.raw_comp_le_left f g).trans (R.rankA_le_target _)

lemma rankA_le_of_retract
    (f : X ⟶ Y) (g : Y ⟶ X) (fg : f ≫ g = 𝟙 _) :
    R.rankA.mat X.proj ≤ R.rankA.mat Y.proj :=
  R.rankA_le_of_scaled_retract one_ne_zero f g (by rw [fg, one_smul])

lemma rankA_eq_of_iso (e : X ≅ Y) :
    R.rankA.mat X.proj = R.rankA.mat Y.proj :=
  le_antisymm (R.rankA_le_of_retract _ _ e.hom_inv_id)
    (R.rankA_le_of_retract _ _ e.inv_hom_id)

lemma rankA_retract (i : X ⟶ Y) (p : Y ⟶ X) (ip : i ≫ p = 𝟙 _) :
    R.rankA.raw (p ≫ i) = R.rankA.mat X.proj := by
  rw [R.rankA.raw_retract_right _ _ ip]
  simpa using! R.rankA.raw_retract_left _ _ ip (𝟙 X)

lemma rankA_binary
    (i : X ⟶ Y) (p : Y ⟶ X)
    (j : Z ⟶ Y) (q : Y ⟶ Z)
    (ip : i ≫ p = 𝟙 _) (jq : j ≫ q = 𝟙 _)
    (iq : i ≫ q = 0) (h : p ≫ i + q ≫ j = 𝟙 Y) :
    R.rankA.mat Y.proj = R.rankA.mat X.proj + R.rankA.mat Z.proj := by
  change R.rankA.raw (𝟙 Y) = _
  rw [← h, add_comm, R.rankA_add_orthogonal, R.rankA_retract i p ip, R.rankA_retract j q jq,
    add_comm]
  · rw [Category.assoc, ← Category.assoc j, jq, Category.id_comp]
  · rw [Category.assoc, ← Category.assoc i, ip, Category.id_comp]
  · rw [Category.assoc, ← Category.assoc i, iq, zero_comp, comp_zero]

lemma rankA_sum_orthogonal {ι : Type*}
    (p : ι → (X ⟶ X)) (hp : ∀ i, p i ≫ p i = p i)
    (orth : Pairwise fun i j => p i ≫ p j = 0)
    (s : Finset ι) :
    R.rankA.raw (∑ i ∈ s, p i) = ∑ i ∈ s, R.rankA.raw (p i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi, R.rankA_add_orthogonal, ih]
      · exact hp _
      · rw [Preadditive.sum_comp]
        refine Finset.sum_congr rfl fun j hj => ?_
        rw [Preadditive.comp_sum, Finset.sum_eq_single_of_mem _ hj (fun k _ h => orth h.symm), hp]
      · rw [Preadditive.sum_comp]
        exact Finset.sum_eq_zero fun j hj => orth (ne_of_mem_of_not_mem hj hi)

lemma rankA_direct_sum {ι : Type*} [Fintype ι] {F : ι → Raw R.A}
    (e : ∀ i, F i ⟶ X) (r : ∀ i, X ⟶ F i)
    (er : ∀ i, e i ≫ r i = 𝟙 _)
    (orth : Pairwise fun i j => e i ≫ r j = 0)
    (sum : ∑ i, r i ≫ e i = 𝟙 _) :
    R.rankA.mat X.proj = ∑ i, R.rankA.mat (F i).proj := by
  change R.rankA.raw (𝟙 X) = _
  rw [← sum, R.rankA_sum_orthogonal]
  · exact Finset.sum_congr rfl (fun i _ => R.rankA_retract _ _ (er i))
  · intro i
    rw [Category.assoc, ← Category.assoc (e i), er, Category.id_comp]
  · intro i j h
    rw [Category.assoc, ← Category.assoc (e i), orth h, zero_comp, comp_zero]

end BSD.P2.Realization

end OAI.NumberTheory.BirchSwinnertonDyer
