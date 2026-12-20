module

public import Mathlib.Data.Set.Card
public import Mathlib.RingTheory.LocalRing.Basic
public import OAI.AlgebraicGeometry.Resolution.Graded.Center.CharacterLift
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.ZMod
import Mathlib.RingTheory.LocalRing.MaximalIdeal.Defs

/-!
# Generators over the Frobenius image

A Cartier expansion uses exponents divisible by the characteristic `p` outside a
small index set `P`. To reduce the number of generators over the Frobenius image,
first express every character using active exponents supported modulo `p` on `P`.
For an active entry, divide its expansion by the entry. Some resulting monomial is
a unit and thus uses only active coordinates. Active characters span the lattice.

Choose a minimal subset `B` of the active indices in `P` that still suffices modulo
`p`. Its size is at least the lattice rank. Minimality forces any representation of
zero supported modulo `p` on `B` to vanish modulo `p`.

Use the resulting representations of the basis characters to normalize the generators.
For indices in `B` the normalized generators are already `p`-th powers. Those in
`P \ B` suffice to generate the local ring over its `p`-th powers.
-/

open OAI.RingTheory

namespace OAI.AlgebraicGeometry.Resolution.Graded.Center.Coordinates

open Cox

variable {k K J T : Type*} [Field k] [Field K] [Algebra k K]
variable [Fintype J] [Fintype T]
variable {F : Coordinates K J T} {s P : Set J} {p : ℕ} {R : Subalgebra k K}

omit [Fintype T] in
private lemma cert_scale (hcert : F.CartierExpansion k p s P)
    (M : Submodule k K) (j : J) (b : J → ℤ)
    (h : ∀ a, Admissible a s → F.weight a = F.degree j →
      (∀ i ∉ P, (p : ℤ) ∣ a i) → F.monomial (a - b) ∈ M) :
    F.coord j / F.monomial b ∈ M := by
  refine Submodule.span_induction (p := fun y _ => y / F.monomial b ∈ M) ?_ ?_ ?_ ?_ (hcert j)
  · rintro _ ⟨a, ha, hw, hd, rfl⟩
    rw [← monomial_sub]
    exact h a ha hw hd
  · rw [zero_div]
    exact M.zero_mem
  · intro _ _ _ _ hx hy
    rw [add_div]
    exact M.add_mem hx hy
  · intro c _ _ hx
    rw [smul_div_assoc]
    exact M.smul_mem c hx

-- Each active character can be realised using only active indices (mod p on exponents).
omit [Fintype T] in
private lemma active_rep [IsLocalRing R] (hsat : F.Saturated s R)
    (hcert : F.CartierExpansion k p s P)
    {j : J} (hj : j ∈ s) :
    ∃ a, SupportedOn a s ∧ F.weight a = F.degree j ∧ ∀ i ∉ P, (p : ℤ) ∣ a i := by
  by_contra hn
  let M : Submodule k K :=
    ((IsLocalRing.maximalIdeal R).restrictScalars k).map R.val.toLinearMap
  have h : (1 : K) ∉ M := by
    rintro ⟨x, hx, he⟩
    have hx' : x = 1 := Subtype.ext he
    exact hx (hx'.symm ▸ isUnit_one)
  apply h
  rw [← div_self (F.ne_zero j)]
  have he : F.coord j / F.coord j = F.coord j / F.monomial (unit j) := by rw [monomial_unit]
  rw [he]
  apply cert_scale hcert
  intro a ha hw hd
  have happ (i : J) (hi : i ∉ s) : (a - unit j) i = a i := by
    rw [Pi.sub_apply, unit_supported hj i hi, sub_zero]
  have ha' : Admissible (a - unit j) s := fun i hi => (happ i hi).symm ▸ ha i hi
  have hw' : F.weight (a - unit j) = 0 := by rw [weight_sub, hw, weight_unit, sub_self]
  refine ⟨⟨_, hsat.mem _ ha' hw'⟩, ?_, rfl⟩
  intro hu
  obtain ⟨y, hy⟩ := isUnit_iff_exists_inv.mp hu
  have hinv : (y : K) = (F.monomial (a - unit j))⁻¹ :=
    eq_inv_of_mul_eq_one_right (congrArg Subtype.val hy)
  have hs := hsat.inv _ ha' hw' (hinv ▸ y.property)
  exact hn ⟨a, fun i hi => (happ i hi).symm.trans (hs i hi), hw, hd⟩

/-- Can represent all characters, with exponents supported on B modulo p. -/
private def SpansMod (F : Coordinates K J T) (s : Set J) (p : ℕ) (B : Set J) : Prop :=
  ∀ c, ∃ a, SupportedOn a s ∧ F.weight a = c ∧
    ∀ i ∉ B, (a i : ZMod p) = 0

private lemma spansMod_inter [IsLocalRing R] (hf : F.CharacterLift s)
    (hsat : F.Saturated s R) (hcert : F.CartierExpansion k p s P) :
    SpansMod F s p (P ∩ s) := by
  choose! r hr hw hd using fun j (hj : j ∈ s) => active_rep hsat hcert hj
  intro c
  let a := hf.lift c
  have hw' : F.weight a = c := hf.weight_lift c
  have hs' : SupportedOn a s := hf.lift_supported c
  refine ⟨∑ j, a j • r j, ?_, ?_, ?_⟩
  · intro i hi
    rw [Finset.sum_apply]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [Pi.smul_apply]
    by_cases hj : j ∈ s
    · rw [hr j hj i hi, smul_zero]
    · rw [hs' j hj, zero_smul]
  · change dot (dot a r) F.degree = _
    rw [dot_assoc]
    change dot a (fun j => F.weight (r j)) = _
    refine Eq.trans ?_ hw'
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : j ∈ s
    · exact congrArg (a j • ·) (hw j hj)
    · rw [hs' j hj, zero_smul, zero_smul]
  · intro i hi
    rw [Finset.sum_apply, Int.cast_sum]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [Pi.smul_apply]
    by_cases hj : j ∈ s
    · by_cases hi' : i ∈ s
      · rw [smul_eq_mul, Int.cast_mul,
          (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (hd j hj i (fun h => hi ⟨h, hi'⟩)),
          mul_zero]
      · rw [hr j hj i hi', smul_zero, Int.cast_zero]
    · rw [hs' j hj, zero_smul, Int.cast_zero]

variable [Fact p.Prime] {B : Set J}

-- Minimality rules out a weight-zero relation supported on B modulo p.
omit [Fintype T] in
private lemma minimal_zero (hm : Minimal (SpansMod F s p) B)
    {e : J → ℤ} (hs : SupportedOn e s) (hw : F.weight e = 0)
    (hd : ∀ i ∉ B, (e i : ZMod p) = 0) (i : J) :
    (p : ℤ) ∣ e i := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  by_contra hi
  have hiB : i ∈ B := by_contra fun h => hi (hd i h)
  have hnot : ¬ SpansMod F s p (B \ {i}) :=
    fun h => (hm.2 h Set.sdiff_subset hiB).2 rfl
  apply hnot
  intro c
  obtain ⟨a, hs', hw', hd'⟩ := hm.1 c
  obtain ⟨z, hz⟩ := ZMod.intCast_surjective ((a i : ZMod p) / (e i : ZMod p))
  refine ⟨a - z • e, ?_, ?_, ?_⟩
  · intro j hj
    rw [Pi.sub_apply, hs' j hj, Pi.smul_apply, hs j hj, smul_zero, sub_zero]
  · rw [weight_sub, hw', weight_smul, hw, smul_zero, sub_zero]
  · intro j hj
    rw [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Int.cast_sub, Int.cast_mul]
    by_cases h : j = i
    · rw [h, hz, div_mul_cancel₀ _ hi, sub_self]
    · have hj' : j ∉ B := fun hj' => hj ⟨hj', h⟩
      rw [hd' j hj', hd j hj', mul_zero, sub_self]

private lemma minimal_lift (hm : Minimal (SpansMod F s p) B) (hB : B ⊆ s) :
    ∃ g : F.CharacterLift s, ∀ j ∈ B, ∀ i, (p : ℤ) ∣ g.exponent j i := by
  choose r hs hw hd using fun t => hm.1 (unit t)
  let g : F.CharacterLift s := ⟨r, hs, hw⟩
  refine ⟨g, fun j hj => minimal_zero hm
    ((g.exponent_supported_iff j).mpr (hB hj)) (g.weight_exponent j) ?_⟩
  intro i hi
  rw [CharacterLift.exponent, Pi.sub_apply, Int.cast_sub, unit_supported hj i hi, Int.cast_zero,
    sub_eq_zero, CharacterLift.lift, dot, Finset.sum_apply, Int.cast_sum]
  refine (Finset.sum_eq_zero fun t _ => ?_).symm
  rw [Pi.smul_apply, smul_eq_mul, Int.cast_mul]
  exact mul_eq_zero_of_right _ (hd t i hi)

private lemma card_le_of_spansMod (hf : SpansMod F s p B) : Fintype.card T ≤ B.ncard := by
  classical
  choose a _ hw hd using fun c : T → ZMod p => hf (fun t => (c t).cast)
  have h : Function.Injective (fun c (i : B) => (a c i : ZMod p)) := by
    intro c c' h
    have hh (i : J) : (a c i : ZMod p) = (a c' i : ZMod p) := by
      by_cases hi : i ∈ B
      · exact congrFun h ⟨i, hi⟩
      · rw [hd c i hi, hd c' i hi]
    have he (c : T → ZMod p) (t : T) : c t = (F.weight (a c) t : ZMod p) := by
      rw [hw]
      exact (ZMod.intCast_zmod_cast _).symm
    funext t
    rw [he c t, he c' t]
    simp only [weight_apply, Int.cast_sum, Int.cast_mul, hh]
  have := Fintype.card_le_of_injective _ h
  rw [Fintype.card_fun, Fintype.card_fun, ZMod.card,
    Nat.pow_le_pow_iff_right (Fact.out : p.Prime).one_lt] at this
  rwa [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]

-- In the adjusted gauge, pivot exponents are divisible by p. Pivot values
-- can be omitted when generating over p-th powers.
private lemma generates_sdiff (g : F.CharacterLift s)
    (hsat : F.Saturated s R) (hcert : F.CartierExpansion k p s P)
    (hd : ∀ j ∈ B, ∀ i, (p : ℤ) ∣ g.exponent j i) :
    g.Generates p R (P \ B) := by
  intro U hU hp hQ
  have hpos := (Fact.out : p.Prime).pos
  have inv (x : K) (hx : x ∈ U) (hi : x⁻¹ ∈ R) : x⁻¹ ∈ U := by
    by_cases h : x = 0
    · rw [h, inv_zero]
      exact U.zero_mem
    have := U.mul_mem (hp _ hi) (U.pow_mem hx (p - 1))
    rwa [inv_pow, pow_sub₀ x h hpos, inv_mul_cancel_left₀ (pow_ne_zero _ h), pow_one] at this
  have prod (a : J → ℤ) (ha : Admissible a s)
      (hd : ∀ i, g.invariant i ∈ U ∨ (p : ℤ) ∣ a i) : ∏ i, g.invariant i ^ a i ∈ U := by
    refine U.prod_mem fun i _ => ?_
    have hneg (hi : a i < 0) : (g.invariant i)⁻¹ ∈ R :=
      (g.inv_invariant_mem_iff hsat i).mpr (by_contra fun h => hi.not_ge (ha i h))
    rcases hd i with h | ⟨n, hn⟩
    · exact zpow_mem_of_inv_mem h (fun hi => inv _ h (hneg hi))
    · rw [hn, zpow_mul', zpow_natCast]
      refine hp _ (zpow_mem_of_inv_mem (g.invariant_mem hsat i) fun hi => hneg ?_)
      rw [hn]
      exact mul_neg_of_pos_of_neg (Int.natCast_pos.mpr hpos) hi
  have invariant_mem_of_mem (j) (hj : j ∈ P) : g.invariant j ∈ U := by
    by_cases h : j ∈ B
    · rw [CharacterLift.invariant, g.monomial_eq_prod (g.weight_exponent j)]
      exact prod _ (g.exponent_admissible j) fun i => Or.inr (hd j h i)
    · exact hQ j ⟨hj, h⟩
  have all (j) : g.invariant j ∈ U := by
    rw [g.invariant_eq]
    refine cert_scale hcert U.toSubmodule _ _ ?_
    intro a ha hw hd'
    rw [monomial_sub, ← hw, ← g.prod_invariant]
    refine prod _ ha (fun i => ?_)
    by_cases hi : i ∈ P
    · exact Or.inl (invariant_mem_of_mem i hi)
    · exact Or.inr (hd' i hi)
  refine hsat.generates U hU inv (fun a ha hw => ?_)
  rw [g.monomial_eq_prod hw]
  exact prod _ ha fun i => Or.inl (all i)

/-- Choose a character lift to eliminate at least `|T|` active indices.
Nonactive indices can all be retained (in particular any required
boundary coordinates). -/
public theorem exists_frobenius_generators [IsLocalRing R]
    (hfull : F.CharacterLift s) (hsat : F.Saturated s R) (hcert : F.CartierExpansion k p s P) :
    ∃ (g : F.CharacterLift s) (Q : Set J), P \ s ⊆ Q ∧
      Q.ncard + Fintype.card T ≤ P.ncard ∧ g.Generates p R Q := by
  let S : Set (Set J) := {B | SpansMod F s p B ∧ B ⊆ P ∩ s}
  obtain ⟨B, ⟨hf, hB⟩, hm⟩ := S.toFinite.exists_minimal
    ⟨P ∩ s, spansMod_inter hfull hsat hcert, Set.Subset.rfl⟩
  have hm' : Minimal (SpansMod F s p) B :=
    ⟨hf, fun _ hf' hB' => hm ⟨hf', le_trans hB' hB⟩ hB'⟩
  obtain ⟨g, hd⟩ := minimal_lift hm' (hB.trans Set.inter_subset_right)
  refine ⟨g, P \ B, fun _ hi => ⟨hi.1, fun h => hi.2 (hB h).2⟩, ?_, generates_sdiff g hsat hcert hd⟩
  calc
    _ ≤ (P \ B).ncard + B.ncard := Nat.add_le_add_left (card_le_of_spansMod hf) _
    _ = _ := Set.ncard_sdiff_add_ncard_of_subset (hB.trans Set.inter_subset_left)

end OAI.AlgebraicGeometry.Resolution.Graded.Center.Coordinates
