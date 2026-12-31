module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Literal.Lagrange

/-!
# Lagrange bounds for clustered nodes

Equally spaced nodes suffer at most exponential loss within their cluster
by the p-adic factorial bound; all factors outside the cluster are integral.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Literal

open Filter Topology

namespace Cluster

variable {p : ℕ} [Fact p.Prime] {k : ℕ}

private def W (p : ℕ) [Fact p.Prime] (j : Fin k) :=
  ‖((j.val+1 : ℕ) : Cp p)‖⁻¹

private lemma W_one (j : Fin k) : 1 ≤ W p j :=
  (one_le_inv₀ (norm_pos_iff.mpr (Nat.cast_ne_zero (R := Cp p) |>.mpr
    (Nat.succ_ne_zero j.val)))).mpr (IsUltrametricDist.norm_natCast_le_one _ _)

private lemma prod_W : ∏ j : Fin k, W p j ≤ (p : ℝ)^k := by
  unfold W
  rw [Fin.prod_univ_eq_prod_range (fun j => ‖((j+1 : ℕ) : Cp p)‖⁻¹),
    Finset.prod_inv_distrib, ← norm_prod, ← Nat.cast_prod, ← Nat.factorial_eq_prod_range_add_one,
    ← map_natCast (algebraMap ℚ_[p] (Cp p)), norm_algebraMap',
    Padic.norm_eq_zpow_neg_valuation (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)),
    Padic.valuation_natCast, zpow_neg, zpow_natCast, inv_inv]
  exact pow_le_pow_right₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt.le)
    (padicValNat_factorial_le p k)

private lemma W_eq [NeZero k] {i j : Fin k} (h : j < i) :
    ‖(i.val : Cp p) - j.val‖⁻¹ = W p (i - j - 1) := by
  rw [W, Fin.val_sub_one_of_ne_zero (sub_ne_zero.mpr h.ne'), Fin.sub_val_of_le h.le,
    Nat.sub_add_cancel (by omega), Nat.cast_sub (show j.val ≤ i.val from h.le)]

private lemma W_pair [NeZero k] {i j : Fin k} (h : j ≠ i) :
    ‖(i.val : Cp p) - j.val‖⁻¹ ≤ W p (i-j-1) * W p (j-i-1) := by
  rcases lt_or_gt_of_ne h with hj|hj
  · rw [W_eq hj]
    exact le_mul_of_one_le_right (zero_le_one.trans (W_one _)) (W_one _)
  · rw [norm_sub_rev,W_eq hj]
    exact le_mul_of_one_le_left (zero_le_one.trans (W_one _)) (W_one _)

/-- Equally spaced cluster. -/
def node (a b : Cp p) (j : Fin k) := a + b * j.val

variable {a b : Cp p}

lemma node_inj (hb : 0 < ‖b‖) : Function.Injective (node a b : Fin k → Cp p) := by
  intro i j he
  exact Fin.ext (Nat.cast_injective (R := Cp p)
    (mul_left_cancel₀ (norm_pos_iff.mp hb) (add_left_cancel he)))

lemma close (a b : Cp p) (i : Fin k) : dist (node a b i) a ≤ ‖b‖ := by
  rw [node,dist_eq_norm,add_sub_cancel_left]
  exact Ultra.right le_rfl (IsUltrametricDist.norm_natCast_le_one _ _)

lemma node_mem {E : Subfield (Cp p)} (ha : a ∈ E) (hb : b ∈ E) (i : Fin k) :
    node a b i ∈ E := E.add_mem ha (E.mul_mem hb (natCast_mem _ _))

def rate (b : Cp p) := ‖b‖⁻¹ * ((p : ℝ)*p)

lemma one_le_rate (hb : 0 < ‖b‖) (h : ‖b‖ ≤ 1) : 1 ≤ rate b := by
  have hp : (1:ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  exact one_le_mul_of_one_le_of_one_le ((one_le_inv₀ hb).mpr h)
    (one_le_mul_of_one_le_of_one_le hp hp)

lemma node_bound (ha : ‖a‖ ≤ 1) (hb : 0 < ‖b‖) (h : ‖b‖ ≤ 1)
    (i : Fin k) {x : Cp p} (hx : ‖x‖ ≤ 1) :
    ‖(cardPoly (node a b) i).eval x‖ ≤ rate b ^ k := by
  have : NeZero k := ⟨by have := i.isLt; omega⟩
  let u := (Equiv.subLeft i).trans (Equiv.subRight 1)
  let v := (Equiv.subRight i).trans (Equiv.subRight 1)
  let f j := ‖b‖⁻¹ * (W p (u j) * W p (v j))
  have hf j : 1 ≤ f j :=
    one_le_mul_of_one_le_of_one_le ((one_le_inv₀ hb).mpr h)
      (one_le_mul_of_one_le_of_one_le (W_one _) (W_one _))
  rw [norm_cardPoly]
  calc
    _ ≤ ∏ j ∈ Finset.univ.erase i, f j := by
      refine Finset.prod_le_prod₀ (fun _ _ => by positivity) (fun j hj => ?_)
      have dx : dist x (node a b j) ≤ 1 := by
        rw [dist_eq_norm]
        exact Ultra.sub hx (Ultra.via ((close a b j).trans h) ha)
      refine (mul_le_of_le_one_right (by positivity) dx).trans ?_
      rw [node,node,dist_add_left,dist_eq_norm,← mul_sub,norm_mul,mul_inv]
      exact mul_le_mul_of_nonneg_left (W_pair (Finset.mem_erase.mp hj).1) (by positivity)
    _ ≤ ∏ j, f j :=
      Finset.prod_le_prod_of_subset_of_one_le₀ (Finset.erase_subset _ _)
        (fun j _ => zero_le_one.trans (hf j)) (fun j _ _ => hf j)
    _ ≤ _ := by
      unfold f rate
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        Finset.prod_mul_distrib, u.prod_comp, v.prod_comp, mul_pow, mul_pow]
      have hn : 0 ≤ ∏ j : Fin k, W p j :=
        Finset.prod_nonneg (fun _ _ => zero_le_one.trans (W_one _))
      exact mul_le_mul_of_nonneg_left (mul_le_mul prod_W prod_W hn (by positivity))
        (by positivity)

/-- External factors cost nothing for a packet on a smaller disk. -/
lemma cluster_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    (v : ι → Cp p) {s : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) (hv : ∀ j, ‖v j‖ ≤ s)
    {g : Fin k → ι} (hg : Function.Injective g)
    (ha : ‖a‖ ≤ 1) (hb : 0 < ‖b‖) (h : ‖b‖ ≤ 1)
    (he : ∀ j, v (g j) = node a b j)
    (i : Fin k) (sep : ∀ j ∉ Set.range g, s ≤ dist (v (g i)) (v j))
    {x : Cp p} (hx : ‖x‖ ≤ s) : ‖(cardPoly v (g i)).eval x‖ ≤ rate b ^ k := by
  have sub : (Finset.univ.erase i).image g ⊆ Finset.univ.erase (g i) := by
    intro _ hj
    obtain ⟨j,hj',rfl⟩ := Finset.mem_image.mp hj
    exact Finset.mem_erase.mpr ⟨hg.ne (Finset.mem_erase.mp hj').1,Finset.mem_univ _⟩
  rw [norm_cardPoly,← Finset.prod_sdiff sub, Finset.prod_image hg.injOn]
  simp only [he, ← norm_cardPoly]
  refine (mul_le_of_le_one_left (norm_nonneg _) ?_).trans
    (node_bound ha hb h i (hx.trans hs1))
  refine Finset.prod_le_one₀ (fun _ _ => by positivity) (fun j hj => ?_)
  obtain ⟨hj,hn⟩ := Finset.mem_sdiff.mp hj
  have hd := sep j (by
    rintro ⟨z,rfl⟩
    apply hn
    exact Finset.mem_image_of_mem g (Finset.mem_erase.mpr ⟨fun he =>
      (Finset.mem_erase.mp hj).1 (congrArg g he),Finset.mem_univ _⟩))
  rw [← he, inv_mul_le_iff₀ (hs.trans_le hd), mul_one]
  exact le_trans (by rw [dist_eq_norm]; exact Ultra.sub hx (hv j)) hd

end Cluster

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Literal
