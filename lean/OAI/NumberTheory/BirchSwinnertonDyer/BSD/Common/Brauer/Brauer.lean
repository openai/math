module
public import OAI.NumberTheory.BirchSwinnertonDyer.Decomposition
public import OAI.NumberTheory.BirchSwinnertonDyer.Representation.CoindCharacter
public import OAI.NumberTheory.BirchSwinnertonDyer.Representation.Induction
public import OAI.NumberTheory.BirchSwinnertonDyer.Representation.Perm
public import Mathlib.GroupTheory.Sylow
import Mathlib.LinearAlgebra.Matrix.Charpoly.FiniteField

/-!
# Brauer induction

For p, g we construct a p-hyperelementary subgroup whose coset count at g
is prime to p. This suffices (together with the elementary fact on inducing
representations of hyperelementary groups) via products of virtual characters.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open Module _root_.Representation Representation
open scoped RepNotation

namespace BSD.Common.Brauer

variable {G : Type} [Group G] [Finite G]

section Irreducible

variable (U : FiniteRep ℂ G)

lemma irreducible_coind [U.ρ.IsIrreducible] (H : Subgroup G)
    (P : Subrepresentation (U.ρ.pull H.subtype))
    (hp : P.toSubmodule ≠ ⊥)
    (hle : H.index * finrank ℂ P.toSubmodule ≤ U.dim) :
    Nonempty (U.ρ ≃ᵣ coind H.subtype P.toRepresentation) := by
  obtain ⟨Q,hQ⟩ := exists_complement P
  let e := P.split Q hQ
  let p := (IntertwiningMap.fst ℂ _ _).comp e.symm.toIntertwiningMap
  have pn : p ≠ 0 := by
    intro he
    apply hp
    apply le_bot_iff.mp
    intro x hx
    have h := DFunLike.congr_fun he (e (⟨x,hx⟩, 0))
    change (e.symm (e _)).1 = 0 at h
    rw [e.symm_apply_apply] at h
    exact congrArg Subtype.val h
  let f := (coindReciprocity H.subtype P.toRepresentation U.ρ).symm p
  have hf := (IsIrreducible.injective_or_eq_zero f).resolve_right
    ((LinearEquiv.map_ne_zero_iff _).mpr pn)
  refine ⟨f.ofBijective ⟨hf, ?_⟩⟩
  change Function.Surjective f.toLinearMap
  rw [← LinearMap.injective_iff_surjective_of_finrank_eq_finrank]
  · exact hf
  · refine le_antisymm (LinearMap.finrank_le_finrank_of_injective hf) ?_
    rw [finrank_coindV _ _ H.subtype_injective, Subgroup.range_subtype]
    exact hle

def Primitive : Prop :=
  ∀ (H : Subgroup G) (V : FiniteRep ℂ H),
    Nonempty (U.ρ ≃ᵣ coind H.subtype V.ρ) → H = ⊤

omit [Finite G] in
lemma irred_nontrivial [U.ρ.IsIrreducible] : Nontrivial U := by
  by_contra! h
  apply bot_ne_top (α := Subrepresentation U.ρ)
  exact Subrepresentation.toSubmodule_injective (Subsingleton.elim ..)

lemma scalar [U.ρ.IsIrreducible] (hprim : Primitive U) (T : End ℂ U)
    (h : ∀ (g : G) (z : ℂ), ∃ w : ℂ, ∀ v ∈ T.eigenspace z, U.ρ g v ∈ T.eigenspace w) :
    ∃ z : ℂ, ∀ v, T v = z • v := by
  classical
  have : Nontrivial U := irred_nontrivial U
  obtain ⟨z,hz⟩ := T.exists_eigenvalue
  let P := T.eigenspace z
  have hp : P ≠ ⊥ := hz
  obtain ⟨x,hx,hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hp
  have hi (g : G) (x : U) : U.ρ g⁻¹ (U.ρ g x) = x := by rw [← End.mul_apply, ← map_mul]; simp
  let H : Subgroup G :=
    { carrier := {g | ∀ v, U.ρ g v ∈ P ↔ v ∈ P}
      one_mem' := by simp
      mul_mem' := fun {g g'} hg hg' v ↦ by rw [map_mul, End.mul_apply, hg, hg']
      inv_mem' := fun {g} hg v ↦ by rw [← hg, ← End.mul_apply, ← map_mul]; simp }
  let S : Subrepresentation (U.ρ.pull H.subtype) :=
    ⟨P, fun g _ ↦ (g.2 _).mpr⟩
  have aux (g : G) : ∃ w : ℂ, ∀ v, U.ρ g v ∈ T.eigenspace w ↔ v ∈ P := by
    obtain ⟨w,hw⟩ := h g z
    obtain ⟨t,ht⟩ := h g⁻¹ w
    have hx' := End.mem_eigenspace_iff.mp (ht _ (hw x hx))
    rw [hi, End.mem_eigenspace_iff.mp hx] at hx'
    obtain rfl : z = t := smul_left_injective ℂ hne hx'
    exact ⟨w,fun v ↦ ⟨fun hv ↦ hi g v ▸ ht _ hv, hw v⟩⟩
  choose w hw using aux
  let f (a : G ⧸ H) := w a.out
  have hf : Function.Injective f := by
    intro a b he
    rw [← Quotient.out_eq a, ← Quotient.out_eq b]
    apply QuotientGroup.eq.mpr
    change w a.out = w b.out at he
    intro v
    rw [← hw a.out, ← End.mul_apply, ← map_mul, mul_inv_cancel_left, he, hw]
  let := Fintype.ofFinite (G ⧸ H)
  have hle : H.index * finrank ℂ P ≤ U.dim :=
    calc
      _ = ∑ _ : G ⧸ H, finrank ℂ P := by simp [Subgroup.index, Nat.card_eq_fintype_card]
      _ ≤ ∑ a, finrank ℂ (T.eigenspace (f a)) := by
        refine Finset.sum_le_sum fun a _ ↦ ?_
        let F : P →ₗ[ℂ] T.eigenspace (f a) := (U.ρ a.out).restrict (fun v ↦ (hw _ v).mpr)
        exact LinearMap.finrank_le_finrank_of_injective (f := F) fun _ _ hxy ↦
          Subtype.ext (Function.LeftInverse.injective (hi _) (congrArg Subtype.val hxy))
      _ ≤ _ := by
        rw [← finrank_directSum]
        exact LinearMap.finrank_le_finrank_of_injective
          (T.eigenspaces_iSupIndep.comp hf).dfinsupp_lsum_injective
  have hH := hprim H (FiniteRep.of S.toRepresentation) (irreducible_coind U H S hp hle)
  let Q : Subrepresentation U.ρ :=
    ⟨P, fun g _ ↦ ((show g ∈ H by simp [hH]) _).mpr⟩
  have he : P = ⊤ := by
    rcases eq_bot_or_eq_top Q with a|a
    · exact (hp (congrArg Subrepresentation.toSubmodule a)).elim
    · exact congrArg Subrepresentation.toSubmodule a
  exact ⟨z,fun v ↦ End.mem_eigenspace_iff.mp (show v ∈ P by simp [he])⟩

@[expose] def scalars : Subgroup G where
  carrier := {g | ∃ z : ℂ, ∀ v, U.ρ g v = z • v}
  one_mem' := ⟨1, by simp⟩
  mul_mem' := by
    rintro a b ⟨z,hz⟩ ⟨w,hw⟩
    exact ⟨z*w,fun v ↦ by rw [map_mul, End.mul_apply, hz, hw, mul_smul]⟩
  inv_mem' := by
    rintro a ⟨z,hz⟩
    refine ⟨z⁻¹,fun v ↦ ?_⟩
    have h : v = z • U.ρ a⁻¹ v := by rw [← hz, ← End.mul_apply, ← map_mul]; simp
    by_cases he : z = 0
    · rw [he, zero_smul] at h; simp [h]
    · exact (inv_smul_smul₀ he _).symm.trans (congrArg _ h.symm)

instance : (scalars U).Normal where
  conj_mem := by
    rintro a ⟨z,hz⟩ b
    refine ⟨z,fun v ↦ ?_⟩
    rw [map_mul, map_mul, End.mul_apply, End.mul_apply, hz, map_smul,
      ← End.mul_apply, ← map_mul]; simp

variable [U.ρ.IsIrreducible]

lemma scalar_of_conjugates (hprim : Primitive U) (x : G)
    (h : ∀ g : G, ∃ n : ℕ, g⁻¹ * x * g * (x^n)⁻¹ ∈ scalars U) :
    x ∈ scalars U := by
  apply scalar U hprim
  intro g z
  obtain ⟨n,c,hc⟩ := h g
  refine ⟨c * z^n, ?_⟩
  intro v hv
  rw [End.mem_eigenspace_iff] at hv ⊢
  have hp (m : ℕ) : U.ρ (x^m) v = z^m • v := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ', map_mul, End.mul_apply, ih, map_smul, hv, ← mul_smul, pow_succ]
  rw [← End.mul_apply, ← map_mul,
    show x * g = g * ((g⁻¹ * x * g * (x^n)⁻¹) * x^n) by group,
    map_mul, End.mul_apply, map_mul, End.mul_apply, hc, hp, map_smul, map_smul, mul_smul]

lemma cyclic_scalar (hprim : Primitive U) (x : G) [h : (Subgroup.zpowers x).Normal] :
    Subgroup.zpowers x ≤ scalars U := by
  rw [Subgroup.zpowers_le]
  apply scalar_of_conjugates U hprim
  intro g
  obtain ⟨n,hn⟩ := mem_powers_iff_mem_zpowers.mpr
    (h.conj_mem' x (Subgroup.mem_zpowers x) g)
  exact ⟨n,by simp [show x^n = _ from hn]⟩

lemma center_scalar (hprim : Primitive U) (y : Subgroup.center (G ⧸ scalars U)) : y = 1 := by
  obtain ⟨x,hx⟩ := QuotientGroup.mk'_surjective (scalars U) y
  apply Subtype.ext
  rw [← hx]
  apply (QuotientGroup.eq_one_iff _).mpr
  apply scalar_of_conjugates U hprim
  intro g
  refine ⟨1, (QuotientGroup.eq_one_iff _).mp ?_⟩
  simp only [pow_one]
  change QuotientGroup.mk' (scalars U) (_ * x⁻¹) = 1
  rw [map_mul, map_mul, map_mul, map_inv, map_inv, hx, (Subgroup.mem_center_iff.mp y.2)]
  group

lemma dim_hyperelementary (hprim : Primitive U) {p : ℕ} [Fact p.Prime]
    (x : G) [h : (Subgroup.zpowers x).Normal]
    (hp : IsPGroup p (G ⧸ Subgroup.zpowers x)) :
    U.dim = 1 := by
  have hc := cyclic_scalar U hprim x
  have hq : IsPGroup p (G ⧸ scalars U) :=
    hp.of_surjective (QuotientGroup.map _ _ (MonoidHom.id G) hc)
      (fun y ↦ by obtain ⟨g,rfl⟩ := QuotientGroup.mk'_surjective _ y; exact ⟨g,rfl⟩)
  have : Subsingleton (G ⧸ scalars U) := by
    by_contra! hn
    have := hq.center_nontrivial
    obtain ⟨y,hy⟩ := exists_ne (1 : Subgroup.center (G ⧸ scalars U))
    exact hy (center_scalar U hprim y)
  have hs (g : G) : g ∈ scalars U :=
    (QuotientGroup.eq_one_iff _).mp (Subsingleton.elim ..)
  have := irred_nontrivial U
  obtain ⟨v,hv⟩ := exists_ne (0 : U)
  let P : Subrepresentation U.ρ := ⟨ℂ ∙ v, fun g y hy ↦ by
    obtain ⟨_,hw⟩ := hs g
    rw [hw]
    exact Submodule.smul_mem _ _ hy⟩
  have hp : ℂ ∙ v = ⊤ := by
    rcases eq_bot_or_eq_top P with a|a
    · exact (hv (Submodule.span_singleton_eq_bot.mp (congrArg Subrepresentation.toSubmodule a))).elim
    · exact congrArg Subrepresentation.toSubmodule a
  rw [FiniteRep.dim, ← finrank_top, ← hp]
  exact finrank_span_singleton hv

end Irreducible

section Perm

open Subgroup

variable (p : ℕ) [hp : Fact p.Prime]

omit hp in
private lemma normalizer_count (x : G) (hx : p.Coprime (orderOf x))
    (H : Subgroup G) (hxH : x ∈ H)
    (hpow : ∀ y ∈ H, ∃ k : ℕ, y^(p^k) ∈ zpowers x) :
    permCount H x * Nat.card H = Nat.card (normalizer (zpowers x : Set G)) := by
  classical
  let := Fintype.ofFinite G
  have he (g : G) :
      g⁻¹ * x * g ∈ H ↔ g ∈ normalizer (zpowers x : Set G) := by
    let φ := MulAut.conj g⁻¹
    rw [show g⁻¹ * x * g = φ x by simp [φ], ← (normalizer _).inv_mem_iff,
      mem_normalizer_iff_map_conj_eq]
    constructor
    · intro h
      apply eq_of_le_of_card_ge
      · rw [map_le_iff_le_comap, zpowers_le]
        obtain ⟨k,hk⟩ := hpow _ h
        apply (zpowers_le.mpr hk)
        change φ x ∈ _
        rw [mem_zpowers_pow_iff, φ.orderOf_eq]
        exact hx.pow_left k
      · exact (card_map_of_injective φ.injective).ge
    · intro h
      exact (zpowers_le.mpr hxH) (h.le ⟨x,mem_zpowers _,rfl⟩)
  rw [card_mul_permCount]
  simp [he, Nat.card_eq_fintype_card, Fintype.card_subtype]

private lemma sylow_preimage (D : Subgroup G) [D.Normal] :
    ∃ H : Subgroup G, D ≤ H ∧ ¬ p ∣ H.index ∧ ∀ y ∈ H, ∃ k : ℕ, y^(p^k) ∈ D := by
  obtain ⟨P⟩ := (inferInstance : Nonempty (Sylow p (G ⧸ D)))
  let P' : Subgroup (G ⧸ D) := P
  let φ := QuotientGroup.mk' D
  refine ⟨P'.comap φ, ?_, ?_, ?_⟩
  · intro x hx
    have h : φ x = 1 := (QuotientGroup.eq_one_iff _).mpr hx
    change φ x ∈ P'
    simp [h]
  · rw [index_comap_of_surjective _ (QuotientGroup.mk'_surjective D)]
    exact P.not_dvd_index
  · intro y hy
    obtain ⟨k,hk⟩ := P.2 ⟨φ y,hy⟩
    refine ⟨k, (QuotientGroup.eq_one_iff _).mp ?_⟩
    change φ _ = _
    rw [map_pow]
    exact congrArg Subtype.val hk

variable (U : FiniteRep ℂ G) [U.ρ.IsIrreducible]

lemma perm_regular (hprim : Primitive U) (hd : U.dim ≠ 1)
    (x : G) (hx : p.Coprime (orderOf x)) :
    ∃ H : Subgroup G, H ≠ ⊤ ∧ ¬ p ∣ permCount H x := by
  let D := zpowers x
  let N := normalizer (D : Set G)
  obtain ⟨R,hR,hpR,hk⟩ := sylow_preimage p (D.subgroupOf N)
  let H := R.map N.subtype
  have hxH : x ∈ H :=
    ⟨⟨x, le_normalizer (mem_zpowers _)⟩, hR (mem_zpowers _),rfl⟩
  have hpow : ∀ y ∈ H, ∃ k : ℕ, y^(p^k) ∈ D := by
    rintro _ ⟨y,hy,rfl⟩
    exact hk y hy
  refine ⟨H, ?_, ?_⟩
  · intro ht
    have hn : D.Normal := by
      apply normalizer_eq_top_iff.mp
      apply top_unique
      rw [← ht]
      rintro _ ⟨y,_,rfl⟩
      exact y.2
    refine hd (dim_hyperelementary U hprim (p := p) x ?_)
    intro y
    obtain ⟨y,rfl⟩ := QuotientGroup.mk'_surjective D y
    obtain ⟨k,hk⟩ := hpow y (by simp [ht])
    exact ⟨k, (map_pow _ _ _).symm.trans ((QuotientGroup.eq_one_iff _).mpr hk)⟩
  · have he : permCount H x = R.index := by
      apply mul_right_cancel₀ (Nat.card_pos (α := H)).ne'
      rw [normalizer_count p x hx H hxH hpow]
      rw [show Nat.card H = Nat.card R from card_map_of_injective N.subtype_injective,
        index_mul_card]
    rwa [he]

lemma exists_perm (hprim : Primitive U) (hd : U.dim ≠ 1) (x : G) :
    ∃ H : Subgroup G, H ≠ ⊤ ∧ ¬ p ∣ permCount H x := by
  induction hx : orderOf x using Nat.strong_induction_on generalizing x with
  | h n ih =>
    subst n
    by_cases h : p ∣ orderOf x
    · obtain ⟨H,hH,hn⟩ := ih (orderOf (x^p))
        (by rw [orderOf_pow_of_dvd hp.out.ne_zero h]; exact Nat.div_lt_self (orderOf_pos _) hp.out.one_lt)
        (x^p) rfl
      refine ⟨H,hH, ?_⟩
      have he : (permCount H (x^p) : ZMod p) = permCount H x := by
        let ρ := perm (ZMod p) H
        rw [← character_perm, ← character_perm, character, character, map_pow]
        generalize ρ x = T
        let b := Module.finBasis (ZMod p) (MonoidAlgebra (ZMod p) (G ⧸ H))
        rw [LinearMap.trace_eq_matrix_trace _ b, LinearMap.trace_eq_matrix_trace _ b,
          ← LinearMap.toMatrix_pow, ZMod.trace_pow_card, ZMod.pow_card]
      rwa [← ZMod.natCast_eq_zero_iff, ← he, ZMod.natCast_eq_zero_iff]
    · exact perm_regular p U hprim hd x (hp.out.coprime_iff_not_dvd.mpr h)

end Perm

private lemma vanish_primitive {A : Type} [AddCommGroup A] (D : (G → ℂ) →+ A)
    (vanish : ∀ (H : Subgroup G), H ≠ ⊤ → ∀ (V : FiniteRep ℂ H),
      D (induceCharacter H.subtype V.character) = 0)
    (U : FiniteRep ℂ G) [U.ρ.IsIrreducible] (hprim : Primitive U) (hd : U.dim ≠ 1) :
    D U.character = 0 := by
  by_contra hne
  obtain ⟨p,hp,hpd⟩ := Nat.exists_prime_and_dvd (show addOrderOf (D U.character) ≠ 1 from
    fun e ↦ hne (by simpa only [e, one_smul] using addOrderOf_nsmul_eq_zero (D U.character)))
  have : Fact p.Prime := ⟨hp⟩
  choose H hH hn using exists_perm p U hprim hd
  let c g := permCount (H g) g
  let π g := FiniteRep.of (perm ℂ (H g))
  have mul (V : FiniteRep ℂ G) (g : G) :
      D (V.character * (π g).character) = 0 := by
    change D (_ * (perm ℂ _).character) = 0
    rw [char_iso (permCoind _ _), character_coind _ _ (H g).subtype_injective,
      ← induceCharacter_mul _ (H g).subtype_injective]
    · let W := FiniteRep.of (Representation.trivial ℂ (H g) ℂ)
      have h : V.character ∘ (H g).subtype * W.character =
          ((V.pull (H g).subtype).tprod W).character := (char_tensor (V.pull (H g).subtype).ρ W.ρ).symm
      exact h.symm ▸ vanish _ (hH g) ((V.pull (H g).subtype).tprod W)
    · intro x y
      simpa using V.ρ.char_conj x y⁻¹
  let a g := (c g : G → ℂ) - (π g).character
  classical
  have key (s : Finset G) (V : FiniteRep ℂ G) :
      D (V.character * ∏ g ∈ s, a g) = (∏ g ∈ s, c g) • D V.character := by
    induction s using Finset.induction_on generalizing V with
    | empty => simp
    | @insert g s hg ih =>
      let W := V.tprod (π g)
      have h : V.character * a g = c g • V.character - W.character := by
        rw [show W.character = _ from char_tensor _ _]
        unfold a
        rw [mul_sub, nsmul_eq_mul, mul_comm V.character (c g)]
      have hw : D W.character = 0 := by
        rw [show W.character = _ from char_tensor _ _]
        exact mul V g
      rw [Finset.prod_insert hg, Finset.prod_insert hg, ← mul_assoc, h,
        sub_mul, smul_mul_assoc, map_sub, map_nsmul, ih, ih, hw, smul_zero, sub_zero, mul_smul]
  let := Fintype.ofFinite G
  have hzero : ∏ g, a g = 0 := by
    funext g
    rw [Finset.prod_apply]
    refine Finset.prod_eq_zero (Finset.mem_univ g) ?_
    exact sub_eq_zero.mpr ((character_perm ℂ _ g).symm)
  have hk := (key Finset.univ U).symm
  rw [hzero, mul_zero, map_zero] at hk
  have hdvd := hpd.trans (addOrderOf_dvd_of_nsmul_eq_zero hk)
  obtain ⟨g,_,hg⟩ := (hp.prime.dvd_finsetProd_iff _).mp hdvd
  exact hn g hg

/-- Brauer induction in vanishing form. -/
theorem induction {A : Type} [AddCommGroup A] (D : (G → ℂ) →+ A)
    (monomial : ∀ (J : Type) [Group J] [Finite J] (ψ : J →* G),
      Function.Injective ψ → ∀ (U : FiniteRep ℂ J), U.dim = 1 →
        D (coind ψ U.ρ).character = 0)
    (U : FiniteRep ℂ G) : D U.character = 0 := by
  induction he : Nat.card G using Nat.strong_induction_on generalizing G with
  | h n ih =>
    subst n
    have vanish (H : Subgroup G) (h : H ≠ ⊤) (V : FiniteRep ℂ H) :
        D (induceCharacter H.subtype V.character) = 0 := by
      have hlt : Nat.card H < Nat.card G := by
        conv_rhs => rw [← Subgroup.card_top]
        exact lt_of_not_ge fun e ↦ h (Subgroup.eq_of_le_of_card_ge le_top e)
      refine ih _ hlt (D.comp (induceCharacter H.subtype).toAddMonoidHom) ?_ V rfl
      intro J _ _ ψ hψ W hd
      change D (induceCharacter H.subtype _) = 0
      rw [← character_coind _ _ H.subtype_injective, char_iso (coindTrans ψ H.subtype W.ρ)]
      exact monomial J _ (H.subtype_injective.comp hψ) W hd
    induction U using FiniteRep.induction with
    | zero U h =>
      rw [show U.character = 0 from character_subsingleton _, map_zero]
    | prod U V W e h₁ h₂ =>
      rw [show W.character = _ from (char_iso e).symm, character_prod, map_add, h₁,h₂, add_zero]
    | irr U h =>
      by_cases hd : U.dim = 1
      · rw [show U.character = _ from (char_iso (coindId _)).symm]
        exact monomial G _ Function.injective_id U hd
      by_cases hp : Primitive U
      · exact vanish_primitive D vanish U hp hd
      unfold Primitive at hp
      push Not at hp
      obtain ⟨H,V,⟨e⟩,hH⟩ := hp
      rw [show U.character = _ from char_iso e, character_coind _ _ H.subtype_injective]
      exact vanish H hH V

/-- Any additive subgroup containing monomial characters contains characters. -/
theorem mem (T : AddSubgroup (G → ℂ))
    (monomial : ∀ (J : Type) [Group J] [Finite J] (ψ : J →* G),
      Function.Injective ψ → ∀ (U : FiniteRep ℂ J), U.dim = 1 →
        (coind ψ U.ρ).character ∈ T)
    (U : FiniteRep ℂ G) : U.character ∈ T := by
  exact (QuotientAddGroup.eq_zero_iff _).mp (induction (QuotientAddGroup.mk' T)
    (fun J _ _ ψ h V hd ↦ (QuotientAddGroup.eq_zero_iff _).mpr (monomial J ψ h V hd)) U)

end BSD.Common.Brauer

end OAI.NumberTheory.BirchSwinnertonDyer
