module

public import OAI.NumberTheory.BSD.RADCOM.C11.Sec.Scalar.Basic

/-!
# Uniformizing the finite pay bound

For fixed H and finite J, the pay is a near-upper bound for all
twists two degrees higher after enlarging J, uniformly in twist and Y.
This lets us handle deck summands without paying a two-degree error,
avoiding an extra amplification.

Proof: a midpoint inequality on pay in the twist variable by two boosts.
Combine with the pay monotonicity for a fixed lattice of twists differing
by divisors to contract the uniform error by a factor two.
-/

public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C11

open C11EC Sheet SectCode OAI.NumberTheory.HeckeWeil.AR

private lemma Twist.Step.slide {H G : Twist} {D} (h : H.Step G D) :
    G.Step (G - H + G) D where
  deg := by rw [deg_add, deg_sub, h.deg]; omega
  code := by rw [L_add, add_sub_cancel_right, L_sub]; exact h.code

namespace Grid

variable {C : Sheet} [C.Linear KB] [C.Reg] [C.Length] [C.Complete] {V : C.Ob}
  {I Λ : Type} [Fintype I] [Fintype Λ] [CodeFacts]
  (g : Grid V I Λ) (A : Atlas I Λ) (x : I → ℤ)
  {H G : Twist}

local notation "p" => g.pay A x
local notation "S" => g.sec A x

lemma pay_mid (h : H.deg + 2 ≤ G.deg) (J : Finset Γ) (Y) :
    2 * p G J Y ≤ p H J Y + p (G - H + G) J Y := by
  classical
  obtain ⟨D,hD,d⟩ := Twist.step_avoid h J
  obtain ⟨E,hE,de⟩ := Twist.step_avoid h (D ∪ J)
  obtain ⟨ed,e⟩ := Finset.disjoint_union_right.mp de
  let K := G - H + G
  let Z := (S K).via J Y
  let X (D : Finset Γ) := Z ⊓ (S K).via D ⊥
  have l {D} (h : H.Step G D) : len ((S G).via J Y) ≤ len (X D) := by
    obtain ⟨W,hw,l,m,o,-⟩ := g.step_cut A x h.slide ((S G).via_le_full J Y)
    rw [← l]
    exact len_mono (le_inf ((via_iff hw).mpr fun t ht ↦ (m t).trans ((S G).valAt_via_le _ _ ht))
      ((via_iff hw).mpr fun _ ht ↦ (o _ ht).le))
  have z : X D ⊓ X E ≤ Z := inf_le_left.trans inf_le_left
  have both : X D ⊓ X E ≤ (S K).via (↑(D ∪ E)) ⊥ := by
    rw [Finset.coe_union, via_union]
    exact inf_le_inf inf_le_right inf_le_right
  obtain ⟨W,hw,lw,o⟩ := g.step_divide A x (hD.trans hE.slide ed.symm) both
  have dis := Finset.disjoint_union_right.mpr ⟨d.symm,e.symm⟩
  have hit : W ≤ (S H).via J Y := by
    refine (via_iff hw).mpr fun t ht ↦ ?_
    rw [o t (Finset.disjoint_left.mp dis ht)]
    exact ((S K).valAt_mono z t).trans ((S K).valAt_via_le _ _ ht)
  have join : X D ⊔ X E ≤ Z := sup_le inf_le_left inf_le_left
  simp only [pay, Twist.deg_add, Twist.deg_sub, Int.cast_add, Int.cast_sub]
  linarith only [l hD, l hE, len_val (X D) (X E), len_mono hit, len_mono join, lw]

private lemma pay_two (h : G.deg = H.deg + 2) (J : Finset Γ) (Y) :
    p G J Y ≤ p H J Y + 2 * len V.full := by
  obtain ⟨D,hD,d⟩ := Twist.step_avoid h.ge J
  obtain ⟨W,hw,l,o⟩ := g.step_cost A x hD ((S G).via_le_full J Y)
  have hit : W ≤ (S H).via J Y :=
    (via_iff hw).mpr fun t ht ↦
      (o t (Finset.disjoint_left.mp d.symm ht)).trans ((S G).valAt_via_le _ _ ht)
  have le : len ((S G).via J Y) ≤ len ((S H).via J Y) + ∑ _ ∈ D, len V.full :=
    l.trans (add_le_add (len_mono hit) (Finset.sum_le_sum fun _ _ ↦ len_mono (valAt_le_full ..)))
  have c : D.card = 2 := by have := hD.deg; omega
  rw [Finset.sum_const, c, two_smul] at le
  rw [pay, pay, h, Int.cast_add, Int.cast_ofNat]
  linarith only [le, Cut.len_nonneg Y]

lemma pay_uniform (H) (J : Finset Γ) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : Finset Γ, ∀ G : Twist, G.deg = H.deg + 2 →
      ∀ Y, p G K Y ≤ p H J Y + ε := by
  classical
  have aux (n : ℕ) : ∃ K : Finset Γ, J ⊆ K ∧ ∀ G : Twist, G.deg = H.deg + 2 →
      ∀ Y, p G K Y ≤ p H J Y + 2 * len V.full / 2^n := by
    induction n with
    | zero =>
      rw [pow_zero, div_one]
      exact ⟨J, le_rfl, fun G hG Y ↦ g.pay_two A x hG J Y⟩
    | succ n ih =>
      obtain ⟨K,hK,l⟩ := ih
      obtain ⟨D,d,c⟩ := K.finite_toSet.infinite_compl.exists_subset_card_eq 2
      have sub : J ⊆ K ∪ D := hK.trans Finset.subset_union_left
      refine ⟨K ∪ D, sub, fun G hG Y ↦ ?_⟩
      let L := G - H + G
      have deg : (L - Twist.divisor D).deg = H.deg + 2 := by simp [L, hG, c]
      have lo : p L (↑(K ∪ D)) Y ≤ p H J Y + 2 * len V.full / 2^n :=
        (g.pay_step A x (L.divisor_step D) (Set.disjoint_left.mpr d)
          Finset.subset_union_right Finset.subset_union_left Y).trans (l _ deg Y)
      rw [pow_succ, ← div_div]
      linarith only [lo, g.pay_mid A x hG.ge (K ∪ D) Y,
        g.pay_anti A x H (Finset.coe_subset.mpr sub) Y]
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (2 * len V.full / ε) one_lt_two
  obtain ⟨K,-,h⟩ := aux n
  exact ⟨K,fun _ e _ ↦ (h _ e _).trans (add_le_add le_rfl
    ((div_le_iff₀' (by positivity)).mpr ((div_lt_iff₀ hε).mp hn).le))⟩

end Grid
end OAI.NumberTheory.BSD.RADCOM.C11
