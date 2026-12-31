module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Pad.Rest

/-!
# Single-axis volume algebra
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Y

open Pad

variable {P : Type} [AddCommGroup P] [Lattice P] [Module ℝ P]
variable (A : Chart P) (w : Widths)

variable (d : Cost P) (x : ℕ) (p : P)

lemma width_nonneg {p : P} (hp : 0 ≤ p) : 0 ≤ A.width p := by simpa using A.mono hp

lemma wide_add :
    A.wide w (.inl x) (d + poi x p) = A.wide w (.inl x) d + A.width p := by
  rw [Chart.wide_add, Chart.gw_poi, ite_eq_left rfl]

lemma wide_sub :
    A.wide w (.inl x) (d - poi x p) = A.wide w (.inl x) d - A.width p := by
  rw [sub_eq_add_neg, ← map_neg, wide_add, map_neg, sub_eq_add_neg]

lemma wide_add_ne (d : Cost P) {x y : ℕ} (hne : x ≠ y) (p : P) :
    A.wide w (.inl x) (d + poi y p) = A.wide w (.inl x) d := by
  rw [Chart.wide_add, Chart.gw_poi, ite_eq_right (by simpa using hne), add_zero]

lemma wide_sub_ne (d : Cost P) {x y : ℕ} (hne : x ≠ y) (p : P) :
    A.wide w (.inl x) (d - poi y p) = A.wide w (.inl x) d := by
  rw [sub_eq_add_neg, ← map_neg, wide_add_ne _ _ _ hne]

lemma vol :
    A.vol w d = A.rest w {.inl x} d * max (A.wide w (.inl x) d) 0 := by
  simpa only [Finset.prod_singleton] using A.vol_eq_rest w {.inl x} d

lemma vol_add :
    A.vol w (d + poi x p) = A.rest w {.inl x} d * max (A.wide w (.inl x) d + A.width p) 0 := by
  rw [vol _ _ _ x, wide_add, Chart.rest_add _ _ (on_poi (Finset.mem_singleton_self _) p)]

lemma vol_sub :
    A.vol w (d - poi x p) = A.rest w {.inl x} d * max (A.wide w (.inl x) d - A.width p) 0 := by
  rw [sub_eq_add_neg, ← map_neg, vol_add, map_neg, sub_eq_add_neg]

variable {A w d x p}

lemma vol_add_scale {s : ℝ} (hs : 0 ≤ s)
    (hp : A.width p = (s - 1) * A.wide w (.inl x) d) :
    A.vol w (d + poi x p) = s * A.vol w d := by
  rw [vol_add, vol _ _ _ x, mul_left_comm, mul_max_of_nonneg _ _ hs, mul_zero, hp]
  rw [sub_mul, one_mul, add_sub_cancel]

lemma vol_sub_scale {s : ℝ} (hs : 0 ≤ s)
    (hp : A.width p = (1 - s) * A.wide w (.inl x) d) :
    A.vol w (d - poi x p) = s * A.vol w d := by
  rw [sub_eq_add_neg, ← map_neg]
  exact vol_add_scale hs (by rw [map_neg, hp, ← neg_mul, neg_sub])

end OAI.NumberTheory.Langlands.BlochKato.TP.Y
