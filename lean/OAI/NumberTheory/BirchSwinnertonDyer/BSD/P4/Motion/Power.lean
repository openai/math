module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Motion.Spectator
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Motion.Letters


@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits
open BSD.P2
namespace BSD.P4.Motion

variable {I P : Type} [AddCommGroup P] [Lattice P] [Mass P ℝ]
  [Rect.Flexible P] [IsOrderedAddMonoid P]

variable {C : Type*} [Category* C] [Preadditive C]
  [HasFiniteBiproducts C] [HasBinaryBiproducts C]

-- Uniform API assumptions.

open Pos

namespace Binder

open Function

private noncomputable def group (I J : Type) [Finite I] [Finite J] (X : C) :
    (⨁ fun _ : I × J => X) ≅ ⨁ fun _ : I => ⨁ fun _ : J => X where
  hom := biproduct.lift fun i => biproduct.lift fun j => biproduct.π _ (i, j)
  inv := biproduct.lift fun p => biproduct.π _ p.1 ≫ biproduct.π _ p.2
  hom_inv_id := by
    apply biproduct.hom_ext
    simp
  inv_hom_id := by
    apply biproduct.hom_ext
    intro
    apply biproduct.hom_ext
    simp

variable [Fintype I] {F : Page I P → C} (s : Binder F)
include s

theorem copies {x y} (n : I → ℕ) (h : ∀ i, wt (x i) = n i * wt (y i)) :
    Nonempty (F x ≅ ⨁ fun _ : Fin (∏ i, n i) => F y) := by
  classical
  suffices ∀ S : Finset I, Nonempty (F (fun i => if i ∈ S then x i else y i) ≅
      ⨁ fun _ : Fin (∏ i ∈ S, n i) => F y) by simpa using this .univ
  intro S
  induction S using Finset.induction_on with
  | empty =>
      simp only [Finset.prod_empty, Finset.notMem_empty, ↓reduceIte]
      exact ⟨(biproductUniqueIso (fun _ : Fin 1 => F y)).symm⟩
  | @insert i S hi ih =>
      rw [Finset.prod_insert hi]
      let z : Page I P := fun j => if j ∈ S then x j else y j
      have t : update z i (x i) = fun j => if j ∈ insert i S then x j else y j := by
        funext j
        by_cases e : j = i <;> simp [e, z]
      have u : update z i (y i) = z := by
        funext j
        by_cases e : j = i <;> simp [e, z, hi]
      have g := (s.atAxis z i).copies _ (h i)
      simp only [Function.comp_apply, t, u] at g
      exact ⟨g.some ≪≫ biproduct.mapIso (fun _ => ih.some) ≪≫
        (group ..).symm ≪≫ biproduct.reindex finProdFinEquiv (fun _ => F y)⟩

theorem rational {x y} (p q : I → ℕ) (hq : ∀ i, 0 < q i)
    (h : ∀ i, wt (x i) = (p i / (q i : ℝ)) * wt (y i)) :
    Nonempty ((⨁ fun _ : Fin (∏ i, q i) => F x) ≅
      ⨁ fun _ : Fin (∏ i, p i) => F y) := by
  choose z hz using fun i => exists_wt P
    (mul_pos (Nat.cast_pos.mpr (hq i)) (show 0 < wt (x i) from (x i).2))
  have k (i) : wt (z i) = p i * wt (y i) := by
    rw [hz, h, ← mul_assoc, mul_div_cancel₀ _ (Nat.cast_pos.mpr (hq i)).ne']
  exact ⟨(s.copies q hz).some.symm ≪≫ (s.copies p k).some⟩

end Binder

/-! ### Irrational widths -/

namespace Strip

variable (L : C → ℝ) (nn : ∀ X, 0 ≤ L X)
  (isoL : ∀ {X Y} (_ : X ≅ Y), L X = L Y)
  (addL : ∀ X Y, L (X ⊞ Y) = L X + L Y)
  {F : Pos P → C} (s : Strip F)

include isoL addL in
private lemma copiesL (X : C) (n : ℕ) (hn : 1 ≤ n) :
    L (⨁ fun _ : Fin n => X) = n * L X := by
  induction n, hn using Nat.le_induction with
  | base =>
      rw [isoL (biproductUniqueIso (fun _ : Fin 1 => X)), Nat.cast_one, one_mul]
  | succ n _ ih =>
      rw [isoL ((biproduct.reindex finSumFinEquiv (fun _ => X)).symm ≪≫
        powerSum X (Fin n) (Fin 1)), addL, ih,
        isoL (biproductUniqueIso (fun _ : Fin 1 => X)), Nat.cast_succ, add_mul, one_mul]

include s nn isoL addL

private lemma ltL {x y} (h : wt x < wt y) : L (F x) ≤ L (F y) := by
  obtain ⟨z, hz⟩ := exists_wt P (sub_pos.mpr h)
  rw [isoL (s.add (show wt y = wt x + wt z by rw [hz, add_sub_cancel])).some, addL]
  exact le_add_of_nonneg_right (nn _)

private lemma cross (x y : Pos P) : wt y * L (F x) ≤ wt x * L (F y) := by
  by_contra! h
  have hx : 0 < wt x := x.2
  have hy : 0 < wt y := y.2
  have hp : 0 < L (F x) :=
    pos_of_mul_pos_right ((mul_nonneg hx.le (nn _)).trans_lt h) hy.le
  have g : L (F y) / L (F x) < wt y / wt x := by
    rwa [div_lt_div_iff₀ hp hx, mul_comm (L _)]
  obtain ⟨m, n, hm, hn, a, b⟩ : ∃ m n : ℕ, 0 < m ∧ 0 < n ∧
      L (F y) / L (F x) < (m : ℝ) / n ∧ (m : ℝ) / n < wt y / wt x := by
    obtain ⟨q, h₁, h₂⟩ := exists_rat_btwn g
    have hq := Rat.num_pos.mpr (Rat.cast_pos.mp
      ((div_nonneg (nn _) (nn _)).trans_lt h₁))
    refine ⟨q.num.toNat, q.den, by omega, q.den_pos, ?_⟩
    rw [← Int.cast_natCast, Int.toNat_of_nonneg hq.le, ← Rat.cast_def]
    exact ⟨h₁, h₂⟩
  rw [div_lt_div_iff₀ hp (Nat.cast_pos.mpr hn), mul_comm (L _)] at a
  rw [div_lt_div_iff₀ (Nat.cast_pos.mpr hn) hx, mul_comm (wt y)] at b
  obtain ⟨u, hu⟩ := exists_wt P (mul_pos (Nat.cast_pos.mpr hm) hx)
  obtain ⟨v, hv⟩ := exists_wt P (mul_pos (Nat.cast_pos.mpr hn) hy)
  have k := s.ltL L nn isoL addL (show wt u < wt v by rwa [hu, hv])
  rw [isoL (s.copies m hu).some, isoL (s.copies n hv).some,
    copiesL L isoL addL _ m hm, copiesL L isoL addL _ n hn] at k
  exact a.not_ge k

theorem scaling {x y} {r : ℝ} (h : wt x = r * wt y) : L (F x) = r * L (F y) := by
  have e := le_antisymm (s.cross L nn isoL addL x y) (s.cross L nn isoL addL y x)
  rw [h, mul_comm r, mul_assoc] at e
  exact mul_left_cancel₀ y.2.ne' e

end Strip

namespace Binder

open Function

theorem scaling [Fintype I] {F : Page I P → C} (s : Binder F)
    (L : C → ℝ) (nn : ∀ X, 0 ≤ L X)
    (isoL : ∀ {X Y} (_ : X ≅ Y), L X = L Y)
    (addL : ∀ X Y, L (X ⊞ Y) = L X + L Y)
    {x y} (r : I → ℝ) (h : ∀ i, wt (x i) = r i * wt (y i)) :
    L (F x) = (∏ i, r i) * L (F y) := by
  classical
  suffices ∀ S : Finset I, L (F (fun i => if i ∈ S then x i else y i)) =
      (∏ i ∈ S, r i) * L (F y) by simpa using this .univ
  intro S
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
      rw [Finset.prod_insert hi, mul_assoc, ← ih]
      let z : Page I P := fun j => if j ∈ S then x j else y j
      have t : update z i (x i) = fun j => if j ∈ insert i S then x j else y j := by
        funext j
        by_cases e : j = i <;> simp [e, z]
      have u : update z i (y i) = z := by
        funext j
        by_cases e : j = i <;> simp [e, z, hi]
      simpa only [Function.comp_apply, t, u] using (s.atAxis z i).scaling L nn isoL addL (h i)

end Binder

end BSD.P4.Motion

end OAI.NumberTheory.BirchSwinnertonDyer
