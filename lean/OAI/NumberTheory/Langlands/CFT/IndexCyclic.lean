module

public import OAI.NumberTheory.Langlands.CFT.InvariantGen
import OAI.NumberTheory.Langlands.CFT.Surjective
public import OAI.GroupTheory.Langlands.Fredholm
public import OAI.NumberTheory.Langlands.CFT.CohomologyCyclic
public import Mathlib.GroupTheory.SpecificGroups.Cyclic.Basic
import OAI.GroupTheory.Langlands.Fredholm.Difference

/-!
# Index computation for cyclic groups of prime order

Let `M` be a module for `G` of prime order `p`, `B` its invariants.
Write `N : M → B` for norm, `A` for its kernel, `D` for generator-minus-one.
Suppose both `q(B)` and `q(M)` (index ratios for `p`) defined and nonzero.
Automatically `q(M) = q(A) * q(B)`, since the norm image has finite index
in `B`. Moreover the index ratio `r` of `D` on `A` satisfies
`r^(p-1) = q(A)`, by `ratio_diff`.

Now put `h₁ = [A : DM]`, `h₂ = [B : NM]`. Then
`q(B) * h₁ = h₂ * r`. Indeed both index ratios have denominator
`|B[p]|`, and numerators `[B:pB]` and `[A:DA]` respectively.
And `[NM:pB] = [M:A+B] = [DM:DA]`.

In our applications `q(M) * p^(p-1) = q(B)^p`, so `p * r = q(B)`;
thus `h₂ = p * h₁`. Knowing vanishing of H¹ or the upper bound
on `h₂` we get both as well as `h₂ = p`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.CFT

open Function Subgroup GroupTheory.Langlands.Fredholm

variable {G M B : Type} [Group G] [Fintype G] [CommGroup M] [CommGroup B]

/-- Concrete realization of the invariants and norm map. -/
structure NormPair (ρ : Act G M) (i : B →* M) (n : M →* B) : Prop where
  injective : Injective i
  fixed (g : G) (x : B) : ρ g (i x) = i x
  descent (a : M) (h : ∀ g, ρ g a = a) : a ∈ i.range
  norm (a : M) : i (n a) = ∏ g, ρ g a

namespace NormPair

variable {ρ : Act G M} {i : B →* M} {n : M →* B} (t : NormPair ρ i n)
  {s : G} (hs : Generates s) {p : ℕ}

include t

theorem norm_i (x : B) : n (i x) = x ^ Nat.card G := by
  apply t.injective
  rw [t.norm, map_pow]
  simp [t.fixed, Nat.card_eq_fintype_card]

theorem norm_act (g : G) (x : M) : n (ρ g x) = n x := by
  apply t.injective
  simp only [t.norm, ← act_mul]
  exact Equiv.prod_comp (Equiv.mulRight g) (fun h => ρ h x)

include hs in
theorem sym_eq_one (χ : G →* Multiplicative QZ)
    (hχ : (χ s).toAdd = QZ.frac (Nat.card G)) (x : B) :
    symHom ρ χ i t.fixed x = 1 ↔ x ∈ n.range := by
  change symbol ρ χ (i x) _ = 1 ↔ ∃ a, n a = x
  rw [symbol_eq_one ρ hs χ hχ]
  refine exists_congr fun a => ?_
  change (∏ g, ρ g a) = i x ↔ _
  rw [← t.norm, t.injective.eq_iff]

theorem card [IsCyclic G] :
    Nat.card (H2 ρ) = n.range.index := by
  obtain ⟨s, hs⟩ : ∃ s : G, Generates s := IsCyclic.exists_monoid_generator
  obtain ⟨χ, hχ⟩ := exists_char hs
  let f := symHom ρ χ i t.fixed
  have hk : f.ker = n.range := ext (t.sym_eq_one hs χ hχ)
  have hr : f.range = ⊤ := by
    apply f.range_eq_top.mpr
    intro z
    obtain ⟨a, ha, he⟩ := symbol_surjective ρ hs χ hχ z
    obtain ⟨x, rfl⟩ := t.descent a ha
    exact ⟨x, he⟩
  rw [← hk, index_ker, hr, card_top]

theorem pow_range (hc : Nat.card G = p) :
    (powMonoidHom p : B →* B).range = i.range.map n := by
  rw [← MonoidHom.range_comp, ← hc]
  exact congrArg MonoidHom.range (MonoidHom.ext fun x => (t.norm_i x).symm)

theorem index_ne_zero (hc : Nat.card G = p) (hb : powQ p B ≠ 0) :
    n.range.index ≠ 0 := by
  have h := ((ratio_ne_zero _).mp hb).1
  rw [t.pow_range hc, index_map] at h
  exact right_ne_zero_of_mul h

private theorem pow_Q (hc : Nat.card G = p) (hb : powQ p B ≠ 0) :
    powQ p M = powQ p n.ker * powQ p B := by
  have hn := t.index_ne_zero hc hb
  rw [← powQ_subgroup _ hn] at hb ⊢
  refine powQ_exact _ n.ker.subtype n.rangeRestrict n.ker.subtype_injective
    n.rangeRestrict_surjective ?_ (.inr hb)
  simp

variable (D : M →* M) (hd : ∀ a, D a = ρ s a / a)

include hd

private theorem D_n (a : M) : D a ∈ n.ker := by
  rw [MonoidHom.mem_ker, hd, map_div, t.norm_act, div_self']

include hs

private theorem D_ker : D.ker = i.range := by
  ext a
  rw [MonoidHom.mem_ker, hd, div_eq_one]
  constructor
  · intro h
    refine t.descent a (hs.induct (act_one ..) ?_)
    intro g hg
    rw [act_mul, h, hg]
  · rintro ⟨x, rfl⟩
    exact t.fixed ..

private theorem h1 :
    VanH1 ρ ↔ D.range.relIndex n.ker = 1 := by
  rw [relIndex_eq_one, vanH1_iff ρ hs]
  have hn (a) : coeffNorm ρ a = 1 ↔ a ∈ n.ker := by
    change (∏ g, ρ g a) = 1 ↔ n a = 1
    rw [← t.norm, (map_eq_one_iff _ t.injective)]
  constructor
  · intro h a ha
    obtain ⟨b, hb⟩ := h a ((hn _).mpr ha)
    exact ⟨b, (hd b).trans hb.symm⟩
  · intro h a ha
    obtain ⟨b, hb⟩ := h ((hn a).mp ha)
    exact ⟨b, hb.symm.trans (hd b)⟩

private theorem ratio_formula (hc : Nat.card G = p)
    (d : Monoid.End n.ker) (hd' : D.comp n.ker.subtype = n.ker.subtype.comp d) :
    powQ p B * D.range.relIndex n.ker = n.range.index * ratio d := by
  let P : B →* B := powMonoidHom p
  have hP : n.comp i = P := MonoidHom.ext fun x => by rw [MonoidHom.comp_apply, t.norm_i, hc]; rfl
  have hk := t.D_ker hs D hd
  have hr : D.range ≤ n.ker := by
    rintro _ ⟨a, rfl⟩
    exact t.D_n D hd a
  have h : Nat.card P.ker = Nat.card ↥(n.ker ⊓ D.ker) := by
    rw [← hP, card_ker_comp, (MonoidHom.ker_eq_bot_iff _).mpr t.injective, hk, inf_comm]
    simp
  have hj : (map D n.ker).relIndex D.range = (i.range ⊔ n.ker).index := by
    rw [← index_comap, comap_map_eq, hk, sup_comm]
  change ratio P * _ = _
  rw [ratio_of_sub n.ker.subtype n.ker.subtype_injective d D hd', range_subtype, ← h]
  rw [ratio, ← relIndex_mul_relIndex _ _ _ (map_le_range D n.ker) hr, hj, ← hP,
    MonoidHom.range_comp, index_map]
  simp only [Nat.cast_mul]
  rw [div_mul_eq_mul_div, ← mul_div_assoc]
  rw [mul_assoc, mul_left_comm]

private theorem exists_ratio (hc : Nat.card G = p) (hp : Nat.Prime p) :
    ∃ r : ℝ, 0 ≤ r ∧ r ^ (p - 1) = powQ p n.ker ∧
      powQ p B * D.range.relIndex n.ker = n.range.index * r := by
  let u : Monoid.End n.ker :=
    ((ρ s).comp n.ker.subtype).codRestrict n.ker
      (fun a => (t.norm_act s a.val).trans a.property)
  let d : Monoid.End n.ker :=
    (D.comp n.ker.subtype).codRestrict n.ker (fun _ => t.D_n D hd _)
  refine ⟨ratio d, ratio_nonneg _, ratio_diff hp u d (fun a => Subtype.ext (hd a.val)) ?_,
    t.ratio_formula hs D hd hc d rfl⟩
  intro a
  have he (k : ℕ) : n.ker.subtype ((u ^ k) a) = ρ (s ^ k) a.val := by
    induction k with
    | zero => rw [pow_zero, pow_zero, act_one]; rfl
    | succ k ih => rw [pow_succ', pow_succ', act_mul, ← ih]; rfl
  apply n.ker.subtype_injective
  rw [map_prod, map_one, ← hc, Nat.card_eq_fintype_card]
  simp only [he]
  rw [prod_range_generator hs (fun g => ρ g a.val), ← t.norm, show n a.val = 1 from a.property, map_one]

omit hs hd

omit t in
private theorem arith (hp : Nat.Prime p) (r b : ℝ) (hr : 0 ≤ r) (hb : 0 < b)
    (k j : ℕ) (h : b * j = k * r)
    (he : r ^ (p - 1) * b * p ^ (p - 1) = b ^ p) :
    k = p * j := by
  have e : p * r = b := by
    have hp1 : p - 1 ≠ 0 := Nat.sub_ne_zero_of_lt hp.one_lt
    refine pow_left_inj₀ (mul_nonneg (Nat.cast_nonneg p) hr) hb.le hp1 |>.mp ?_
    apply mul_right_cancel₀ hb.ne'
    rw [mul_pow, mul_assoc, mul_comm, he, ← pow_succ, Nat.sub_add_cancel hp.one_lt.le]
  have e' : (k : ℝ) * b = p * j * b := by
    calc (k : ℝ) * b
        = p * (k * r) := by rw [mul_left_comm, e]
      _ = _ := by rw [← h, mul_comm b, mul_assoc]
  exact_mod_cast mul_right_cancel₀ hb.ne' e'

theorem prime_index (hp : Nat.Prime p) (hc : Nat.card G = p)
    (hb : powQ p B ≠ 0)
    (he : powQ p M * p ^ (p - 1) = powQ p B ^ p)
    (h : VanH1 ρ ∨ n.range.index ≤ p) :
    VanH1 ρ ∧ n.range.index = p := by
  have : Fact p.Prime := ⟨hp⟩
  have := isCyclic_of_prime_card hc
  obtain ⟨s, hs⟩ : ∃ s : G, Generates s := IsCyclic.exists_monoid_generator
  let D : M →* M := (show M →* M from ρ s) / MonoidHom.id M
  obtain ⟨r, hr, hq, hend⟩ := t.exists_ratio hs D (fun _ => rfl) hc hp
  rw [t.pow_Q hc hb, ← hq] at he
  have e := arith hp _ _ hr ((powQ_nonneg p B).lt_of_ne hb.symm) _ _ hend he
  have hk := t.index_ne_zero hc hb
  rw [t.h1 hs D (fun _ => rfl)] at h ⊢
  have hj : D.range.relIndex n.ker = 1 := by
    rcases h with h|h
    · exact h
    rw [e] at hk h
    exact le_antisymm ((Nat.mul_le_mul_left_iff hp.pos).mp (by simpa using h))
      (Nat.one_le_iff_ne_zero.mpr (right_ne_zero_of_mul hk))
  exact ⟨hj, e.trans (by rw [hj, mul_one])⟩

end NormPair

/-! ## Cyclic reference fields

Here any cyclic model with enough explicit norm obstructions gives
a compatible invariant on a single group.
-/

variable {T : Type} [Group T] [Finite T]

theorem exists_invariant [IsCyclic T] :
    ∃ χ : T →* Multiplicative QZ, IsInvariant (Nat.card T) χ := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := T)
  have ho : orderOf g = Nat.card T := by
    rw [← Nat.card_zpowers,
      show zpowers g = ⊤ from top_unique fun x _ => hg x, card_top]
  obtain ⟨χ, hχ, -⟩ := exists_invariant_gen Nat.card_pos.ne' (dvd_refl _) g ho
  exact ⟨χ, hχ⟩

theorem IsInvariant.char_zpow {χ : T →* Multiplicative QZ}
    (hχ : IsInvariant (Nat.card T) χ) (ψ : T →* Multiplicative QZ) :
    ∃ k : ℤ, ψ = χ ^ k := by
  let g := invGen (Nat.card T) χ
  obtain ⟨x, hx⟩ := (hχ.mem_range (ψ g)).mpr (by rw [← map_pow, pow_card_eq_one', map_one])
  obtain ⟨k, rfl⟩ := hχ.mem_zpowers Nat.card_pos.ne' x
  have he : ψ g = (χ ^ k) g := by
    rw [← hx, map_zpow]
    simp [g]
  refine ⟨k, MonoidHom.ext fun x => ?_⟩
  obtain ⟨l, rfl⟩ := hχ.mem_zpowers Nat.card_pos.ne' x
  rw [map_zpow, map_zpow, he]

/-- If there is an explicit norm obstruction in a cyclic group
large enough to embed `G`, then this completely determines the
norm group and computes symbols. -/
theorem NormPair.reference {ρ : Act G M} {i : B →* M} {n : M →* B}
    (t : NormPair ρ i n)
    (hb : Nat.card (H2 ρ) ∣ Nat.card G)
    [IsCyclic T] (e : G →* T) (he : Injective e)
    (v : B →* T) (hv : Surjective v) (hn : ∀ x, v (n x) = 1) :
    Surjective e ∧
    (∀ b, v b = 1 ↔ b ∈ n.range) ∧
    ∃ I : H2 ρ →* Multiplicative QZ, IsInvariant (Nat.card G) I ∧
      ∀ (χ : T →* Multiplicative QZ) (b : B),
        I (symHom ρ (χ.comp e) i t.fixed b) = χ (v b) := by
  obtain ⟨χ, hχ⟩ := exists_invariant (T := T)
  have hχ' := IsInvariant.of_injective (I := χ.comp e) (hχ.injective.comp he)
  let P := symHom ρ (χ.comp e) i t.fixed
  have hu (b) : P b = 1 ↔ b ∈ n.range :=
    t.sym_eq_one (hχ'.generates Nat.card_pos.ne') _
      (congrArg Multiplicative.toAdd hχ'.invGen_spec) b
  have surj : Surjective P :=
    symHom_surjective ρ hχ'.injective i t.fixed t.descent
  choose l hl using surj
  have hl' (x b) (h : P b = x) : v (l x) = v b := by
    obtain ⟨y, hy⟩ := (hu (l x / b)).mp (by rw [map_div, hl, h, div_self'])
    rw [← div_eq_one, ← map_div, ← hy, hn]
  let f : H2 ρ →* T := MonoidHom.mk' (fun x => v (l x)) fun x y =>
    (hl' _ (l x * l y) (by rw [map_mul, hl, hl])).trans (map_mul ..)
  have hf (b) : f (P b) = v b := hl' _ _ rfl
  have sf : Surjective f := by
    intro x
    obtain ⟨b, rfl⟩ := hv x
    exact ⟨_, hf b⟩
  have : Finite (H2 ρ) :=
    Nat.finite_of_card_ne_zero (ne_zero_of_dvd_ne_zero Nat.card_pos.ne' hb)
  have h₁ := Nat.le_of_dvd Nat.card_pos hb
  have h₂ := Nat.card_le_card_of_injective e he
  have h₃ := Nat.card_le_card_of_surjective f sf
  have ej := (Nat.bijective_iff_injective_and_card e).mpr ⟨he, by omega⟩
  have fj := (Nat.bijective_iff_surjective_and_card f).mpr ⟨sf, by omega⟩
  refine ⟨ej.surjective, fun b => ?_, χ.comp f, ?_, ?_⟩
  · rw [← hf, map_eq_one_iff _ fj.injective, hu]
  · rw [show Nat.card G = Nat.card (H2 ρ) by omega]
    exact IsInvariant.of_injective (hχ.injective.comp fj.injective)
  · intro ψ b
    obtain ⟨k, rfl⟩ := hχ.char_zpow ψ
    have h : symHom ρ ((χ ^ k).comp e) i t.fixed b = P b ^ k := by
      have he : (χ ^ k).comp e = χ.comp e ^ k := by ext; simp
      rw [he]
      exact map_zpow (charSymbol ρ _ (fun g => t.fixed g b)) _ _
    rw [h, MonoidHom.comp_apply, map_zpow, hf, map_zpow]
    simp

end OAI.NumberTheory.Langlands.CFT
