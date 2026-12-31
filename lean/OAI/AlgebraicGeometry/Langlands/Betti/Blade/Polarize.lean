module

public import OAI.AlgebraicGeometry.Langlands.Betti.Blade.Diag

/-!
Polarization recovers a mixed (1,1)-form.
-/

@[expose] public section
noncomputable section
namespace OAI.AlgebraicGeometry.Langlands.Betti

namespace Blade
open scoped ComplexConjugate ContDiff
open Complex (I)
variable {n m : ℕ}

/-- A product of dz and db. -/
inductive LetterProduct : ℕ → ℕ → Blade n → Prop
| one : LetterProduct 0 0 1
| z {p q a} (i) (h : LetterProduct p q a) : LetterProduct (p+1) q (dz i * a)
| b {p q a} (i) (h : LetterProduct p q a) : LetterProduct p (q+1) (db i * a)

lemma induction_product {P : Blade n → Prop}
    (prod : ∀ p q a, LetterProduct p q a → P a)
    (add : ∀ a b, P a → P b → P (a+b))
    (smul : ∀ (r : ℂ) a, P a → P (r • a)) (a : Blade n) : P a := by
  suffices h : ∀ b : Blade n,
      (∀ p q c, LetterProduct p q c → P (b*c)) → P (b*a) by
    simpa using h 1 (by simpa)
  induction a using induction_z with
  | one => exact fun b hb => hb _ _ _ .one
  | add _ _ h g =>
    intro b hb
    rw [mul_add]
    exact add _ _ (h b hb) (g b hb)
  | smul _ _ h =>
    intro b hb
    rw [mul_smul_comm]
    exact smul _ _ (h b hb)
  | dz i _ h =>
    intro b hb
    rw [← mul_assoc]
    refine h _ (fun _ _ c hc => ?_)
    rw [mul_assoc]
    exact hb _ _ _ (.z i hc)
  | db i _ h =>
    intro b hb
    rw [← mul_assoc]
    refine h _ (fun _ _ c hc => ?_)
    rw [mul_assoc]
    exact hb _ _ _ (.b i hc)

lemma LetterProduct.paint_eq {p q} {a : Blade n} (ha : LetterProduct p q a)
    (f : ℕ → ℕ → ℂ) :
    paint f a = f p q • a := by
  induction ha generalizing f with
  | one => exact paint_one _
  | z _ _ h => rw [paint_dz_mul, h, mul_smul_comm]
  | b _ _ h => rw [paint_db_mul, h, mul_smul_comm]

@[elab_as_elim]
lemma induction_mixed {P : Blade n → Prop}
    (zero : P 0) (atom : ∀ i j, P (tile i j))
    (add : ∀ a b, P a → P b → P (a+b))
    (smul : ∀ (r : ℂ) a, P a → P (r • a))
    (a : Blade n) (ha : a ∈ mixed n) : P a := by
  let f : ℕ → ℕ → ℂ := fun p q => if p = 1 ∧ q = 1 then 1 else 0
  suffices h : ∀ a : Blade n, P (paint f a) by
    have e := h a
    rwa [paint_eq_of_mem_band (r := 1) ha (fun _ _ h => ite_eq_left h), one_smul] at e
  intro c
  induction c using induction_product with
  | add _ _ h g =>
    rw [map_add]; exact add _ _ h g
  | smul _ _ h =>
    rw [map_smul]; exact smul _ _ h
  | prod p q c h =>
    rw [h.paint_eq]
    unfold f
    split
    · rename_i hpq
      obtain ⟨rfl,rfl⟩ := hpq
      rw [one_smul]
      cases h with
      | z i h =>
        cases h with | b j h =>
          cases h
          rw [mul_one]
          simpa [tile, smul_smul] using smul (-I) _ (atom i j)
      | b j h =>
        cases h with | z i h =>
          cases h
          rw [mul_one, db_mul, flip_dz, neg_mul]
          simpa [tile, smul_smul] using smul I _ (atom i j)
    · rwa [zero_smul]

/-- Polarized pairing, linear in the second vector. -/
def pair (u v : V n) : Blade n →ₗ[ℂ] ℂ :=
  (2 : ℂ)⁻¹ • ((diag (u+v) - diag u - diag v) +
    I • (diag (I • u + v) - diag u - diag v))

lemma pair_apply (u v : V n) (a) : pair u v a =
    (2 : ℂ)⁻¹ * ((diag (u+v) a - diag u a - diag v a) +
      I * (diag (I • u + v) a - diag u a - diag v a)) := rfl

lemma pair_pull (L : V m →L[ℂ] V n) (u v : V m) (a) :
    pair u v (cPull L a) = pair (L u) (L v) a := by
  simp only [pair_apply, diag_pull, map_add, map_smul]

lemma pair_tile (u v : V n) (i j) :
    pair u v (tile i j) = v i * conj (u j) := by
  simp only [pair_apply, diag_tile, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    map_add, map_mul, Complex.conj_I]
  linear_combination
    (u i * conj (v j) - v i * conj (u j) - I * u i * conj (u j)) / 2 * Complex.I_mul_I

lemma recover (a : Blade n) (ha : a ∈ mixed n) :
    ∑ i, ∑ j, pair (unitVec j) (unitVec i) a • tile i j = a := by
  refine induction_mixed ?_ ?_ ?_ ?_ a ha
  · simp
  · intro i j
    simp [pair_tile, unitVec, Pi.single_apply, apply_ite, @eq_comm _ i, @eq_comm _ j]
  · intro _ _ h g
    simp only [map_add, add_smul, Finset.sum_add_distrib, h, g]
  · intro _ _ h
    simp only [map_smul, smul_assoc, ← Finset.smul_sum, h]

lemma pair_euclid_unitVec (i j : Fin n) :
    pair (unitVec i) (unitVec j) (euclid n) = if i = j then 1 else 0 := by
  change pair _ _ (∑ k, tile k k) = _
  simp [pair_tile, unitVec, Pi.single_apply, apply_ite]

lemma diag_paint (f : ℕ → ℕ → ℂ) (v : V n) (a) :
    diag v (paint f a) = f 1 1 * diag v a := by
  simp only [diag_apply, cPull, ← paint_pull, top_paint]

lemma exists_mixed (a : Blade n) :
    ∃ b ∈ mixed n, (∀ v, diag v b = diag v a) ∧ ∀ u v, pair u v b = pair u v a := by
  let f : ℕ → ℕ → ℂ := fun p q => if p = 1 ∧ q = 1 then 1 else 0
  have h v : diag v (paint f a) = diag v a := by simp [diag_paint, f]
  refine ⟨_, paint_mem_band (band_univ a) ?_, h, fun u v => by simp only [pair_apply, h]⟩
  simp [f]

lemma pair_expansion (u v : V n) (a) : pair u v a =
    ∑ i, ∑ j, pair (unitVec j) (unitVec i) a * (v i * conj (u j)) := by
  obtain ⟨b,hb,_,h⟩ := exists_mixed a
  conv_lhs => rw [← h, ← recover b hb]
  simp only [map_sum, map_smul, pair_tile, smul_eq_mul, h]

lemma pair_self (v : V n) (a) : pair v v a = diag v a := by
  rw [pair_expansion]
  obtain ⟨b,hb,g,h⟩ := exists_mixed a
  conv_rhs => rw [← g, ← recover b hb]
  simp only [map_sum, map_smul, diag_tile, smul_eq_mul, h]

lemma pair_add (u v w : V n) (a) :
    pair u (v+w) a = pair u v a + pair u w a := by
  rw [pair_expansion, pair_expansion u v, pair_expansion u w]
  simp only [Pi.add_apply, add_mul, mul_add, Finset.sum_add_distrib]

lemma pair_sub (u v w : V n) (a) :
    pair u (v-w) a = pair u v a - pair u w a := by
  rw [eq_sub_iff_add_eq, ← pair_add, sub_add_cancel]

lemma pair_smul (u : V n) (r : ℂ) (v) (a) :
    pair u (r • v) a = r * pair u v a := by
  rw [pair_expansion, pair_expansion u v]
  simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  rw [mul_assoc r, mul_left_comm _ r]

lemma pair_zero (u : V n) (a) : pair u 0 a = 0 := by
  rw [← sub_self u, pair_sub, sub_self]

lemma cc_tile (i j : Fin n) : cc (tile i j) = tile j i := by
  rw [tile, tile, cc_smul, map_mul, cc_dz, cc_db, db_mul, flip_dz, neg_mul]
  simp

lemma pair_cc (u v : V n) (a) : pair u v (cc a) = conj (pair v u a) := by
  obtain ⟨b,hb,g,h⟩ := exists_mixed a
  have e : pair u v (cc b) = pair u v (cc a) := by simp only [pair_apply, diag_cc, g]
  rw [← e, ← h, ← recover b hb]
  simp only [map_sum, cc_smul, map_smul, cc_tile, pair_tile, smul_eq_mul, map_mul,
    RingHomCompTriple.comp_apply, RingHom.id_apply]
  simp [mul_comm]

lemma Positive.pair_conj {a : Blade n} (ha : Positive a) (u v) :
    conj (pair u v a) = pair v u a := by rw [← pair_cc, ha.real]

lemma pair_smul_left (r : ℂ) (u v : V n) (a) :
    pair (r • u) v a = conj r * pair u v a := by
  rw [← cc_cc a, pair_cc, pair_cc u v (cc a), pair_smul, map_mul]

lemma pair_sub_left (u v w : V n) (a) :
    pair (u - v) w a = pair u w a - pair v w a := by
  rw [← cc_cc a, pair_cc, pair_cc u w (cc a), pair_cc v w (cc a), pair_sub, map_sub]

lemma cdPair {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x : E} {u v : E → V n} {a : E → Blade n}
    (hu : ContDiffAt ℝ ∞ u x) (hv : ContDiffAt ℝ ∞ v x) (ha : ContDiffAt ℝ ∞ a x) :
    ContDiffAt ℝ ∞ (fun y => pair (u y) (v y) (a y)) x := by
  simp only [pair_apply]
  have h := cdDiag hu ha
  have g := cdDiag hv ha
  exact contDiffAt_const.mul ((((cdDiag (hu.add hv) ha).sub h).sub g).add
    (contDiffAt_const.mul (((cdDiag (((contDiffAt_const (c := I)).smul hu).add hv) ha).sub h).sub g)))

end Blade
end OAI.AlgebraicGeometry.Langlands.Betti
