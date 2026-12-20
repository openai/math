module
public import OAI.NumberTheory.HeckeWeil.G.Clock
public import OAI.NumberTheory.HeckeWeil.G.Stack

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.HeckeWeil.G

/-! # Clock combinatorics

An average bound for permutations of a common clock yields
the bound on arbitrary scores on finitely many marks, as long as
the quantity is lower bounded (for wraparound indices) and
invariant under simultaneous scalar shift.

We add one cyclic coordinate at a time to the clock.
-/

open OAI.NumberTheory.HeckeWeil.AR Finset
open scoped BigOperators

namespace Unwrap

variable {M : Type} {f : (M → ℝ) → ℝ}

def Holds (f : (M → ℝ) → ℝ) (d : M → ℝ) : Prop :=
  ∀ (I : Slots) (e : M → Equiv.Perm I) (x : I → ℝ),
    ∑ i : I, f (fun m => x (e m i) + d m) ≤ 0

variable {b : ℝ} (lo : ∀ y, b ≤ f y) (shift : ∀ y t, f (fun m => y m + t) = f y)
include lo shift

private lemma one {d d' : M → ℝ} (m₀ : M) (hd : ∀ m, m ≠ m₀ → d m = d' m)
    (h : Holds f d) : Holds f d' := by
  classical
  intro I e x
  let y (i : I) (m : M) := x (e m i) + d' m
  change ∑ i, f (y i) ≤ 0
  by_contra! positive
  obtain ⟨n, hn⟩ := exists_nat_gt ((-(∑ _ : I, b)) / ∑ i, f (y i))
  let a := d' m₀ - d m₀
  let J := Slots.of (Fin (n + 1) × I)
  let E (m : M) : Equiv.Perm J :=
    Equiv.prodCongr (if m = m₀ then finRotate (n + 1) else Equiv.refl _) (e m)
  let X (p : J) := x p.2 + p.1.val * a
  have key (j : Fin n) (i : I) : f (fun m => X (E m (j.castSucc, i)) + d m) = f (y i) := by
    rw [← shift (y i) (j.val * a)]
    congr 1
    funext m
    change x (e m i) + (((if m = m₀ then finRotate (n + 1) else Equiv.refl _) j.castSucc).val : ℝ)
      * a + d m = x (e m i) + d' m + _
    split
    · subst m
      rw [Fin.castSucc_mk, finRotate_of_lt j.isLt]
      simp only [a, Nat.cast_add, Nat.cast_one]
      ring
    · rename_i ne
      rw [hd m ne, Equiv.refl_apply, Fin.val_castSucc]
      ring
  have hh := h J E X
  rw [Fintype.sum_prod_type, Fin.sum_univ_castSucc] at hh
  simp only [key, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hh
  rw [div_lt_iff₀ positive, neg_lt_iff_pos_add] at hn
  exact hn.not_ge ((add_le_add le_rfl (sum_le_sum fun _ _ => lo _)).trans hh)

lemma finish [Fintype M] (h : Holds f 0) (d : M → ℝ) : f d ≤ 0 := by
  classical
  have recu (s : Finset M) : Holds f (fun m => if m ∈ s then d m else 0) := by
    induction s using Finset.induction with
    | empty => simpa using! h
    | @insert m _ _ ih => exact one lo shift m (by intros; simp [*]) ih
  have hh : Holds f d := by simpa using recu univ
  simpa [Slots.of] using hh (Slots.of Unit) (fun _ => Equiv.refl _) (fun _ => 0)

end Unwrap

namespace Clocked

variable {F : Frame} [Copies F] {W : Web F} [Lat W] [Conic W] [Blocks W]
variable {A : F} {D y : W A}

/-- Unwrap an averaged upper bound. -/
lemma unwrap (h : Clocked D y) {f : W A → ℝ} (hf : Continuous f)
    (hs : ∀ x t, f (shift x t) = f x) {b c : ℝ} (lo : ∀ x, b ≤ f x)
    (bound : ∀ (I : Slots) (g : F.copy I ▣ A ⟶ᵍ F.copy I ▣ A)
        (z : I → ℝ) (p : I → W A),
      g ▷ᵍ (0 ⊗ᵍ y) = (0 ⊗ᵍ y) →
      g ▷ᵍ stack I (fun i => anchor (z i)) = stack I p →
      𝔼 i, f (p i) ≤ c)
    {t : ℝ} (ht : 0 ≤ t) : f (dil t D) ≤ c := by
  refine (isClosed_le hf continuous_const).closure_subset ?_
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨M, fin, p, d, hp, dp, k⟩ := h t ht ε hε
  refine ⟨p d, show f (p d) ≤ c from sub_nonpos.mp ?_, by rwa [dist_comm]⟩
  refine Unwrap.finish (f := fun u => f (p u) - c)
    (fun u => sub_le_sub (lo _) le_rfl) (by intros; rw [hp, hs]) ?_ d
  intro I e x
  obtain ⟨g, gy, gp⟩ := k I e x
  have a := bound I g x _ gy gp
  rw [Fintype.expect_eq_sum_div_card, div_le_iff₀ (Nat.cast_pos.mpr Fintype.card_pos),
    mul_comm c] at a
  simpa [sum_sub_distrib, sub_nonpos] using a

end OAI.NumberTheory.HeckeWeil.G.Clocked
