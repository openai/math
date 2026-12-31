module

public import OAI.NumberTheory.Langlands.Digit.DAExact
public import OAI.NumberTheory.Langlands.Digit.DA.Cyclic
public import OAI.NumberTheory.Langlands.Digit.Shift

/-!
# The standard localization embedding for digit modules
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.Digit


open Function

lemma exact_range_quotient {D E : Type} [AddCommGroup D] [AddCommGroup E] (f : D →+ E) :
    Exact f (QuotientAddGroup.mk' f.range) :=
  fun x => QuotientAddGroup.eq_zero_iff x

lemma exists_prime_subgroup (p : ℕ) [Fact p.Prime]
    (D : Type) [AddCommGroup D] [Finite D] (h : p ∣ Nat.card D) :
    ∃ f : ZMod p →+ D, Injective f := by
  obtain ⟨x, hx⟩ := exists_prime_addOrderOf_dvd_card' p h
  let g : ℤ →+ D := (LinearMap.toSpanSingleton ℤ D x).toAddMonoidHom
  have hg (n : ℤ) : g n = 0 ↔ (p : ℤ) ∣ n := by
    rw [← hx, addOrderOf_dvd_iff_zsmul_eq_zero]
    rfl
  exact ⟨ZMod.lift p ⟨g, (hg _).mpr dvd_rfl⟩, (ZMod.lift_injective _).mpr fun n hn =>
    (CharP.intCast_eq_zero_iff _ p n).mpr ((hg n).mp hn)⟩

lemma PPower.induction (p : ℕ) [Fact p.Prime]
    (P : ∀ D : Type, [AddCommGroup D] → [Finite D] → [PPower p D] → Prop)
    (D : Type) [AddCommGroup D] [Finite D] [PPower p D]
    (zero : ∀ (D : Type) [AddCommGroup D] [Finite D] [PPower p D] [Subsingleton D], P D)
    (succ : ∀ (D : Type) [AddCommGroup D] [Finite D] [PPower p D]
      (E : Type) [AddCommGroup E] [Finite E] [PPower p E]
      (f : ZMod p →+ D) (g : D →+ E), Injective f → Exact f g → Surjective g →
        Nat.card D = Nat.card E * p → P E → P D) : P D := by
  obtain ⟨n, hn⟩ := PPower.card p D
  induction n generalizing D with
  | zero =>
    rw [pow_zero, Nat.card_eq_one_iff_unique] at hn
    have := hn.1
    exact zero D
  | succ n ih =>
    rw [pow_succ] at hn
    obtain ⟨f, hf⟩ := exists_prime_subgroup p D (hn.symm ▸ dvd_mul_left ..)
    have hc : Nat.card f.range = p :=
      (Nat.card_congr (Equiv.ofInjective f hf).symm).trans (Nat.card_zmod p)
    have hm := f.range.card_eq_card_quotient_mul_card_addSubgroup
    rw [hc] at hm
    exact succ D (D ⧸ f.range) f _ hf (exact_range_quotient f)
      (QuotientAddGroup.mk'_surjective _) hm
      (ih _ (Nat.eq_of_mul_eq_mul_right (Fact.out : p.Prime).pos (hm.symm.trans hn)))

instance (n : ℕ) : PPower n (ZMod n) := by
  exact ⟨1, fun x => by rw [pow_one, nsmul_eq_mul, ZMod.natCast_self, zero_mul]⟩

namespace DA

open ArithmeticGeometry.Langlands

variable (p : ℕ) [Fact p.Prime]
variable (D E : Type) [AddCommGroup D] [AddCommGroup E]

instance [Subsingleton D] : Subsingleton (DA p D) := by
  have h (x : DA p D) : x = 0 := by
    induction x using DA.induction_on with
    | smul a d => rw [Subsingleton.elim d 0, map_zero, smul_zero]
    | add x y hx hy => rw [hx, hy, add_zero]
  exact ⟨fun x y => (h x).trans (h y).symm⟩

variable [Finite E] [PPower p E]

lemma bracket_regular (q : ℚ) : Injective (fun x : DA p E => boxBracket p q • x) := by
  intro x y h
  rw [← sub_eq_zero]
  have hz : boxBracket p q • (x-y) = 0 := by rw [smul_sub, sub_eq_zero]; exact h
  clear h
  generalize x-y = z at *
  revert z
  refine PPower.induction p (fun E _ _ _ ↦ ∀ z : DA p E, boxBracket p q • z = 0 → z = 0)
    E (fun _ _ _ _ _ _ _ ↦ Subsingleton.elim ..) ?_
  intro D _ _ _ F _ _ _ f g hf hfg _ _ ih z hz
  have hg : map p g z = 0 := ih _ (by rw [← map_smul, hz, map_zero])
  obtain ⟨z, rfl⟩ := (map_exact p hfg z).mp hg
  have hb : boxBracket p q • z = 0 :=
    map_injective p hf (by rw [map_smul, hz, map_zero])
  rw [prime_bracket p q hb, map_zero]

lemma inc_injective : Injective (inc p (DA p E)) := by
  intro x y h
  obtain ⟨⟨_, n, rfl⟩, hn⟩ := (IsLocalizedModule.eq_iff_exists (denoms p) _).mp h
  apply bracket_regular p E ((n : ℚ) * 1)
  change boxBracket p _ • x = boxBracket p _ • y
  rw [boxBracket_nat_mul p n zero_le_one]
  exact hn

variable {D E}

omit [Finite E] [PPower p E] in
lemma map_std {f : D →+ E} (hf : Surjective f) :
    (std p _).map (loc p f) = std p _ :=
  Digit.map_std (map_surjective p hf)

lemma comap_std {f : D →+ E} (hf : Injective f) :
    (std p _).comap (loc p f) = std p _ := by
  apply le_antisymm
  · intro x hx
    obtain ⟨y, hy⟩ := hx
    let g := QuotientAddGroup.mk' f.range
    have hfg : Exact f g := exact_range_quotient f
    have hz : map p g y = 0 := by
      apply inc_injective
      rw [← loc_inc, hy, map_zero]
      exact (loc_exact p hfg).apply_apply_eq_zero x
    obtain ⟨x', rfl⟩ := (map_exact p hfg y).mp hz
    exact ⟨x', loc_injective p hf ((loc_inc ..).trans hy)⟩
  · exact Submodule.map_le_iff_le_comap.mp (map_std_le _)

lemma inc_mem_qshift {q : ℚ} (hq : 0 ≤ q) (x : DA p E) :
    inc p _ x ∈ qshift q (std p _) ↔ ∃ y, boxBracket p q • y = x := by
  constructor
  · rintro ⟨_, ⟨y, rfl⟩, h⟩
    exact ⟨y, inc_injective p E (by rw [map_smul, ← qmul_of_nonneg hq]; exact h)⟩
  · rintro ⟨y, rfl⟩
    exact ⟨_, ⟨y, rfl⟩, by rw [qmul_of_nonneg hq, map_smul]⟩

lemma ofCoeff_mem_qshift {q : ℚ} (hq : 0 ≤ q) (k : ℕ) (a : AinfC p) :
    inc p _ (ofCoeff p k a) ∈ qshift q (std p _) ↔ a ∈ boxRect p k q := by
  rw [inc_mem_qshift p hq, boxRect, boxPair, Ideal.mem_span_pair]
  have e (b : AinfC p) : boxBracket p q • ofCoeff p k b = ofCoeff p k (b * boxBracket p q) := by
    rw [← map_smul, smul_eq_mul, mul_comm]
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨b, rfl⟩ := ofCoeff_surjective p k x
    rw [e, eq_comm, ← sub_eq_zero, ← map_sub, ofCoeff_eq_zero] at hx
    obtain ⟨c, hc⟩ := hx
    exact ⟨c, b, by rw [mul_comm c, ← hc, sub_add_cancel]⟩
  · rintro ⟨c, b, rfl⟩
    have hz : ofCoeff p k (c * (p : AinfC p)^k) = 0 :=
      (ofCoeff_eq_zero p k _).mpr (dvd_mul_left ..)
    exact ⟨ofCoeff p k b, by rw [e, map_add, hz, zero_add]⟩

end DA
end OAI.NumberTheory.Langlands.Digit
