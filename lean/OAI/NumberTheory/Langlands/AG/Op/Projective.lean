module

public import OAI.NumberTheory.Langlands.AG.Expansion
public import OAI.NumberTheory.Langlands.AG.Op.ProjLaw
import Mathlib.LinearAlgebra.Lagrange

/-!
# Interpolation expansion

Given a projective bundle basis, compute the expansion at points where
the hyperplane class takes distinct values.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.AG
open CategoryTheory

variable {C : Type 1} [Category.{1} C] [BM C] [Biv C] [Limits.HasPullbacks C]
  {X Y T : C} {f : Y ⟶ X} {g : X ⟶ T} {k : Y ⟶ T}
  {K : Type*} [Field K] {φ : A T →+* K}
  {ξ : A Y} {r : ℕ}

namespace Op

lemma capOut_scale (rg : BRep k) (u : A T) (a : Op k) :
    capOut ξ k (scale u a) = scale u (capOut ξ k a) :=
  (scale_thenAs (.id _) rg (Category.id_comp k) u a ξ).symm

lemma get_scale (pf : BProper f) (rg : BRep g) (e : f ≫ g = k)
    (i : ℕ) (u : A T) (a : Op k) :
    bundleGet ξ e i (scale u a) = scale u (bundleGet ξ e i a) := by
  change (capOut (ξ ^ i) k (scale u a)).post _ e = _
  subst e
  rw [capOut_scale (pf.rep.comp rg), ← scale_post pf rg]
  rfl

lemma put_zero (rf : BRep f) (rg : BRep g) (e : f ≫ g = k)
    (a : Op g) (u : Op f) :
    bundlePut u ξ e 0 a = a.thenAs u e := by
  change (a.thenAs u e).thenAs (ξ ^ 0) _ = _
  subst e
  rw [pow_zero, A.one_def, thenAs_unit _ (rf.comp rg)]

lemma ProjLaw.get_top {u : Op f} (h : ProjLaw u ξ (r+1)) (rg : BRep g)
    (e : f ≫ g = k) (a : Op g) :
    bundleGet ξ e r (a.thenAs u e) = a := by
  simpa [put_zero h.proper.rep rg] using (h.ops rg e).pair (show r+0<r+1 by omega) a

variable {I : Type*} [Fintype I]

/-- To prove expansion it is enough to lift it to a projective bundle,
expanding further in each fiber. -/
lemma ProjLaw.descendExpansion {u : Op f} (h : ProjLaw u ξ (r+1)) (rg : BRep g)
    (e : f ≫ g = k)
    {a : Op g} {s : I → (T ⟶ X)} {p : ∀ i, s i ≫ g = 𝟙 T} {c : I → K}
    {J : I → Type*} [∀ i, Fintype (J i)]
    {t : ∀ i, J i → (T ⟶ Y)} {q : ∀ i j, t i j ≫ k = 𝟙 T}
    {d : ∀ i, J i → K}
    (fiber : ∀ i, Expansion φ ((point (s i) (p i)).thenAs u e) (t i) (q i) (d i))
    (total : Expansion φ (a.thenAs u e) (fun v : Sigma J => t v.1 v.2)
      (fun _ => q ..) (fun v => c v.1 * d v.1 v.2)) :
    Expansion φ a s p c := by
  intro l hl
  let π := bundleGet ξ e r
  have lift : ∀ x : Op g, π (x.thenAs u e) = x := h.get_top rg e
  rw [← lift a, total.map π (get_scale h.proper rg e _) l hl, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← lift (point (s i) _), (fiber i).map π (get_scale h.proper rg e _) l hl,
    Finset.mul_sum]
  simp only [mul_assoc]

private lemma put_scale (rk : BRep k) (u : Op k) (j : ℕ) (x : A T) :
    bundlePut u ξ (Category.comp_id k) j x = scale x (capOut (ξ^j) k u) :=
  capOut_scale rk _ _

variable {u : Op k}

lemma ProjLaw.expansion_of_get (h : ProjLaw u ξ r)
    {a : Op k} {s : I → (T ⟶ Y)} {e : ∀ i, s i ≫ k = 𝟙 T} {c : I → K}
    (mom : ∀ i < r, φ (bundleGet ξ (Category.comp_id k) i a) =
      ∑ j, c j * φ (bundleGet ξ (Category.comp_id k) i (point (s j) (e j)))) :
    Expansion φ a s e c := by
  let put := bundlePut u ξ (Category.comp_id k)
  let get := bundleGet ξ (Category.comp_id k)
  have b : TriangularBasis r put get := h.ops (.id _) _
  intro l hl
  suffices aux : ∀ m ≤ r, (∀ j < m, ∀ x, l (put j x) = 0) →
      l a = ∑ j, c j * l (point (s j) (e j)) from aux 0 (by omega) (by simp)
  intro m hm
  induction hm using Nat.decreasingInduction generalizing l with
  | self =>
    intro hx
    have hz (x : Op k) : l x = 0 := by
      obtain ⟨d,rfl⟩ := b.spanning x
      rw [map_sum]
      exact Finset.sum_eq_zero fun i hi => hx i (Finset.mem_range.mp hi) _
    simp [hz]
  | @of_succ m hm ih =>
    intro hx
    let i := r - (m+1)
    let v := l (capOut (ξ^m) k u)
    let l' : Op k →+ K := {
      toFun x := l x - φ (get i x) * v
      map_zero' := by simp
      map_add' := by intros; rw [map_add, map_add, map_add, add_mul, add_sub_add_comm]
    }
    have aux := ih l' (by
      intro r x
      change l _ - φ (get i _) * v = φ r * (l _ - φ (get i _) * v)
      rw [hl,get_scale h.proper (.id _),scale_coh,map_mul,mul_sub,mul_assoc]) (by
        intro j hj x
        change l _ - φ (get i _) * v = 0
        rw [b.pair (by unfold i; omega)]
        split
        · have : j = m := by unfold i at *; omega
          subst j
          rw [put_scale h.proper.rep, hl]; exact sub_self _
        · rw [hx _ (by unfold i at *; omega), map_zero, zero_mul, sub_self])
    change l a - φ (get i a) * v =
      ∑ j, c j * (l (point (s j) _) - φ (get i _) * v) at aux
    rw [mom _ (by unfold i; omega)] at aux
    simp only [Finset.sum_mul, mul_sub, mul_assoc, Finset.sum_sub_distrib] at aux
    exact sub_left_inj.mp aux

variable [ProperCancel C]

lemma get_point (pk : BProper k) (i : ℕ) (s : T ⟶ Y) (e : s ≫ k = 𝟙 T) :
    bundleGet ξ (Category.comp_id k) i (point s e) = (A.pull s ξ) ^ i := by
  change ((point s e).thenAs (ξ^i) _).post k (Category.comp_id k) = _
  rw [point_scale pk.rep, ← scale_post pk (.id _),
    point_post pk (.id _) _ _ _ (by simpa using e),
    point_congr (et := Category.id_comp _) e, point_id]
  change scale _ (1 : A T) = _
  rw [scale_coh, mul_one, map_pow]

lemma ProjLaw.expansion [DecidableEq I] (h : ProjLaw u ξ (Fintype.card I))
    {s : I → (T ⟶ Y)} {e : ∀ i, s i ≫ k = 𝟙 T}
    {z : I → K} (hz : Function.Injective z) (hx : ∀ i, φ (A.pull (s i) ξ) = z i) :
    Expansion φ u s e (fun i => (∏ j ∈ Finset.univ.erase i, (z i - z j))⁻¹) := by
  apply h.expansion_of_get
  intro i hi
  have d := (h.ops (.id _) (Category.comp_id k)).pair
    (show i+0 < Fintype.card I by omega) (unit T)
  rw [put_zero h.proper.rep (.id _), unit_thenAs _ h.proper.rep] at d
  rw [d]
  have L := Lagrange.coeff_eq_sum (s := Finset.univ) hz.injOn (P := Polynomial.X ^ i)
    (by rw [Polynomial.degree_X_pow, Finset.card_univ]; exact_mod_cast hi)
  simp only [get_point h.proper, map_pow, hx, ← div_eq_inv_mul]
  simp only [Finset.card_univ, Polynomial.coeff_X_pow, Polynomial.eval_pow,
    Polynomial.eval_X] at L
  rw [← L]
  split
  · rw [ite_eq_left (by omega)]
    exact map_one φ
  · rw [ite_eq_right (by omega)]
    exact map_zero φ

end Op

end OAI.NumberTheory.Langlands.AG
