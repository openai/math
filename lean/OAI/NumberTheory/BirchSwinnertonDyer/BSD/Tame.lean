module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.RamificationAbsolute
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FieldFactor

/-!
# Tame and wild inertia

In a finite Galois extension, inertia acts on the uniformizer line via
a character of kernel the first higher group; Frobenius acts on this
quotient by q-th power. Wild elements have order prime to each ℓ which
is a unit: otherwise an order-ℓ element fixes the sum of a uniformizer
over its powers; this sum is again a uniformizer.

We deduce the absolute statements, including topological cyclicity
modulo wild.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD
open LocalFld WithZero IsLocalRing
open scoped LocalNorm LocalIntAlgebra

variable (F : Type*) [NontriviallyNormedField F] [LocalFld F]

section
variable (E : Type*) [NontriviallyNormedField E] [LocalFld E]
    [NormedAlgebra F E] [FiniteDimensional F E] [IsGalois F E]

private lemma exists_tame (i : E →ₐ[F] AlgebraicClosure F) :
    let f := GalAbs.quotient i (localFrob F)
    ∃ t : localLower F E 0 →* LocalRes E,
      (∀ σ, t σ = 1 ↔ σ.1 ∈ localLower F E 1) ∧
      (∀ σ τ : localLower F E 0, τ.1 * f = f * σ.1 → t τ = t σ ^ Nat.card (LocalRes F)) ∧
      (∀ σ : localLower F E 0, t σ = 1 → ∀ n : ℕ, σ ^ n = 1 →
        (n : LocalRes E) ≠ 0 → σ = 1) := by

  intro f
  obtain ⟨π,hπ⟩ := val_surjective E (exp (-1))
  have hp : π ≠ 0 := fun he ↦ exp_ne_zero (hπ.symm.trans (by simp [he]))
  let := galIntAction F E
  let R := residue (LocalInt E)
  let b (g : Gal(E/F)) : LocalInt E := ⟨g π / π, by
    change ‖_‖ ≤ _
    rw [norm_div,norm_gal_apply,div_self (norm_ne_zero_iff.mpr hp)]⟩
  have bp (g) : (b g : E) * π = g π := div_mul_cancel₀ _ hp
  have bm (g h) : b (g*h) = (g • b h) * b g := by
    apply Subtype.ext
    apply mul_right_cancel₀ hp
    change (b (g*h) : E) * π = g (b h) * (b g : E) * π
    rw [bp, mul_assoc,bp,← map_mul,bp]; rfl
  let I := localLower F E 0
  have rm (g : I) (h) : R (b (g.1*h)) = R (b g.1) * R (b h) := by
    rw [bm,map_mul,mul_comm]
    congr 1

    exact LocalInt.residue_eq.mpr ((mem_localLower_zero ..).mp g.2 _ (b h).2)
  let t : I →* LocalRes E := {
    toFun := fun g ↦ R (b g)
    map_one' := by
      change R (b 1) = _
      rw [show b 1 = 1 from Subtype.ext (div_self hp),map_one]
    map_mul' := fun g _ ↦ rm g _
  }
  refine ⟨t, ?_, ?_, ?_⟩
  · intro σ
    rw [mem_localLower_uniformizer F E _ σ.2 π hπ]
    change R (b σ.1) = 1 ↔ _
    conv_lhs => rw [← map_one R]
    rw [LocalInt.residue_eq, ← LocalInt.mem_maximalIdeal_iff,
      ← pow_one (maximalIdeal _), mem_pow_iff]
    rw [show σ.1 π - π = (((b σ.1 - 1 : LocalInt E) : E)) * π by
      change _ = ((b σ.1 : E) - 1) * π; rw [sub_mul, bp, one_mul]]
    norm_num only [map_mul,hπ,Nat.cast_one,Nat.reduceAdd,Nat.cast_ofNat]
    rw [show (-2 : ℤ) = -1 + -1 from rfl, exp_add,
      mul_le_mul_iff_left₀ (pos_iff_ne_zero.mpr exp_ne_zero)]
  · intro σ τ he
    have hne : R (b f) ≠ 0 := by
      intro hf
      have h : ‖f π / π‖ < 1 := LocalInt.residue_eq_zero.mp hf
      rw [norm_div,norm_gal_apply,div_self (norm_ne_zero_iff.mpr hp)] at h
      exact lt_irrefl _ h
    change R (b τ.1) = R (b σ.1) ^ _
    apply mul_right_cancel₀ hne
    rw [← rm τ,he,bm,map_mul,← map_pow]
    congr 1
    exact LocalInt.residue_eq.mpr (quotient_localFrob F E i _ (b σ.1).2)
  · intro σ hσ n hn hne
    let u := ∑ j ∈ Finset.range n, b (σ ^ j).1
    have hu : R u = n := by
      unfold u
      rw [map_sum]
      change ∑ j ∈ Finset.range n, t (σ ^ j) = _
      simp only [map_pow]
      rw [hσ]
      simp
    have hu' : val E u = 1 := by
      rw [val_eq_one]
      exact le_antisymm u.2 (le_of_not_gt fun h ↦
        hne (hu.symm.trans (LocalInt.residue_eq_zero.mpr h)))
    let x := ∑ j ∈ Finset.range n, (σ ^ j).1 π
    have hx : val E x = exp (-1) := by
      have : x = (u : E) * π := by simp [x,u,Finset.sum_mul,bp]
      rw [this,map_mul,hu',hπ,one_mul]
    have he : σ.1 x - x = 0 := by
      let a (j : ℕ) := (σ ^ j).1 π
      have ha (j) : σ.1 (a j) = a (j+1) := by dsimp only [a]; rw [pow_succ']; rfl
      change σ.1 (∑ j ∈ Finset.range n, a j) - ∑ j ∈ Finset.range n, a j = _
      simp_rw [map_sum,ha,← Finset.sum_sub_distrib]
      rw [Finset.sum_range_sub]
      dsimp only [a]; rw [hn,pow_zero,sub_self]
    apply Subtype.ext
    by_contra h
    have := val_displacement F E σ.1 σ.2 h x hx
    exact exp_ne_zero (this.symm.trans (by simp [he]))

end

private abbrev Lev := FiniteGaloisIntermediateField F (AlgebraicClosure F)

variable {F}

private def Q (L : Lev F) : GalAbs F →ₜ* Gal(L/F) := GalAbs.quotient L.val

private def W (L : Lev F) : Subgroup (GalAbs F) :=
  (localLower F L 1).comap (Q L).toMonoidHom

private lemma anti : Antitone (W (F := F)) := by
  intro L M h
  have hw (L : Lev F) : W L = localWild F ⊔ (Q L).ker := by
    unfold W Q
    rw [← level_map_localWild,Subgroup.comap_map_eq]
  rw [hw,hw]
  refine sup_le_sup_left ?_ _
  intro σ hσ
  rw [Q,GalAbs.quotient_ker_val] at hσ ⊢
  exact IntermediateField.fixingSubgroup_antitone h hσ

private lemma iq (L : Lev F) {σ : GalAbs F} (hσ : σ ∈ localInertia F) :
    Q L σ ∈ localLower F L 0 :=
  (map_localInertia_quotient F L L.val).le ⟨_,hσ,rfl⟩


/-- Any closed subgroup of inertia is topologically cyclic modulo its
intersection with wild inertia. -/
lemma exists_tame_generator (J : Subgroup (GalAbs F)) (hj : J ≤ localInertia F)
    (hc : IsClosed (J : Set (GalAbs F))) :
    ∃ τ ∈ J, ∀ S : Subgroup (GalAbs F), IsClosed (S : Set (GalAbs F)) →
      τ ∈ S → J ⊓ localWild F ≤ S → J ≤ S := by
  let D (L : Lev F) (τ : GalAbs F) := ∀ σ ∈ J, ∃ n : ℕ, (τ ^ n)⁻¹ * σ ∈ W L
  have closed (L) : IsClosed {τ | D L τ} := by
    let d : Set Gal(L/F) :=
      {x | ∀ σ ∈ J, ∃ n : ℕ, (x ^ n)⁻¹ * Q L σ ∈ localLower F L 1}
    have e : {τ | D L τ} = Q L ⁻¹' d := by
      ext τ
      change (∀ σ ∈ J, ∃ n : ℕ, Q L ((τ ^ n)⁻¹ * σ) ∈ localLower F L 1) ↔ _
      simp_rw [map_mul,map_inv,map_pow]; rfl
    rw [e]
    exact (Set.toFinite _).isClosed.preimage (Q L).continuous
  have hex (L : Lev F) : ∃ τ ∈ J, D L τ := by
    obtain ⟨t,hk,-⟩ := exists_tame F L L.val
    let f : J →* localLower F L 0 :=
      ((Q L).toMonoidHom.comp J.subtype).codRestrict _ fun σ ↦ iq L (hj σ.2)
    let u := t.toHomUnits.comp f
    obtain ⟨⟨_,τ,rfl⟩,ht⟩ := IsCyclic.exists_monoid_generator (α := u.range)

    refine ⟨τ,τ.2, fun σ hσ ↦ ?_⟩
    let s : J := ⟨σ,hσ⟩
    obtain ⟨n,hn⟩ := ht ⟨u s, s, rfl⟩
    have he : u ((τ^n)⁻¹ * s) = 1 := by
      rw [map_mul,map_inv,map_pow,inv_mul_eq_one]
      exact congrArg Subtype.val hn
    exact ⟨n,(hk (f ((τ^n)⁻¹ * s))).mp (congrArg Units.val he)⟩
  obtain ⟨τ,hτ⟩ := compact_exists (fun L ↦ (J : Set (GalAbs F)) ∩ {τ | D L τ})
    (fun L ↦ hc.inter (closed L))
    (fun _ _ h _ hx ↦ ⟨hx.1,fun σ hs ↦
      (hx.2 σ hs).imp (fun _ hy ↦ anti h hy)⟩) hex
  refine ⟨τ,(hτ ⊥).1,fun S hS ht hw σ hs ↦ ?_⟩
  have hclosed (L : Lev F) : IsClosed (W L : Set (GalAbs F)) :=
    (Set.toFinite (localLower F L 1 : Set Gal(L/F))).isClosed.preimage (Q L).continuous
  obtain ⟨g,hg⟩ := compact_exists (fun L : Lev F ↦
    ((J : Set (GalAbs F)) ∩ S) ∩ {x | x⁻¹ * σ ∈ W L})
    (fun L ↦ (hc.inter hS).inter
      ((hclosed L).preimage (continuous_id.inv.mul continuous_const)))
    (fun _ _ h _ hx ↦ ⟨hx.1,anti h hx.2⟩)
    (fun L ↦ by
      obtain ⟨n,hn⟩ := (hτ L).2 σ hs
      exact ⟨τ ^ n,⟨J.pow_mem (hτ L).1 _, S.pow_mem ht _⟩,hn⟩)

  rw [← mul_inv_cancel_left g σ]
  exact S.mul_mem (hg ⊥).1.2 (hw ⟨J.mul_mem (J.inv_mem (hg ⊥).1.1) hs,
    (mem_localWild ..).mpr (fun L ↦ (hg L).2)⟩)

lemma commute_mod_wild {σ τ : GalAbs F} (hσ : σ ∈ localInertia F) (hτ : τ ∈ localInertia F) :
    (σ * τ)⁻¹ * (τ * σ) ∈ localWild F := by
  rw [mem_localWild]
  intro L
  obtain ⟨t,hk,-⟩ := exists_tame F L L.val
  let a : localLower F L 0 := ⟨_,iq L hσ⟩
  let b : localLower F L 0 := ⟨_,iq L hτ⟩
  change Q L (_ * _) ∈ _
  rw [map_mul,map_inv,map_mul,map_mul]
  refine (hk ((a*b)⁻¹*(b*a))).mp ?_
  have h : t (b*a) = t (a*b) := by rw [map_mul,map_mul,mul_comm]
  rw [map_mul,h,← map_mul,inv_mul_cancel,map_one]

lemma frob_mul_mod_wild {σ : GalAbs F} (hσ : σ ∈ localInertia F) :
    (σ ^ Nat.card (LocalRes F))⁻¹ * (localFrob F * σ * (localFrob F)⁻¹) ∈ localWild F := by
  rw [mem_localWild]
  intro L
  obtain ⟨t,hk,hf,-⟩ := exists_tame F L L.val
  let g := localFrob F * σ * (localFrob F)⁻¹
  let s : localLower F L 0 := ⟨_,iq L hσ⟩
  have hg : g ∈ localInertia F := Subgroup.Normal.conj_mem inferInstance _ hσ _
  let a : localLower F L 0 := ⟨_,iq L hg⟩
  have he : t a = t s ^ Nat.card (LocalRes F) := hf s a (by
    change Q L g * Q L (localFrob F) = Q L (localFrob F) * Q L σ
    rw [← map_mul,← map_mul, show g * _ = _ from inv_mul_cancel_right ..])
  change Q L (_ * g) ∈ _
  rw [map_mul,map_inv,map_pow]
  refine (hk ((s ^ Nat.card (LocalRes F))⁻¹ * a)).mp ?_
  rw [map_mul,he,← map_pow,← map_mul,inv_mul_cancel,map_one]


/-- Powers prime to ℓ arbitrarily close to identity. -/
lemma exists_pow_wild {ℓ : Nat.Primes} (hℓ : (ℓ.val : LocalRes F) ≠ 0)
    {σ : GalAbs F} (hσ : σ ∈ localWild F) {S : Set (GalAbs F)} (hS : S ∈ nhds 1) :
    ∃ m : ℕ, ‖(m : ℚ_[ℓ.val])‖ = 1 ∧ σ ^ m ∈ S := by
  obtain ⟨L,hL⟩ := GalAbs.exists_quotient_ker_subset hS
  let a : localLower F L 0 := ⟨_,iq L (localWild_le_inertia F hσ)⟩
  refine ⟨orderOf a, ?_, hL ?_⟩
  · obtain ⟨t,hk,-,ht⟩ := exists_tame F L L.val
    have ha : t a = 1 := (hk _).mpr ((mem_localWild ..).mp hσ L)
    have hl : (ℓ.val : LocalRes L) ≠ 0 := by
      rw [← map_natCast (algebraMap (LocalRes F) (LocalRes L))]
      exact (map_ne_zero _).mpr hℓ
    rw [Padic.norm_natCast_eq_one_iff,ℓ.property.coprime_iff_not_dvd]
    rintro ⟨n,hn⟩
    have hm := ht (a ^ n) (by rw [map_pow,ha,one_pow]) ℓ.val
      (by rw [← pow_mul,mul_comm,← hn,pow_orderOf_eq_one]) hl
    have hp := orderOf_pos a
    rw [hn] at hp

    have hn' : 0 < n := Nat.pos_of_mul_pos_left hp
    refine (Nat.le_of_dvd hn' (orderOf_dvd_of_pow_eq_one hm)).not_gt ?_
    rw [hn]
    exact lt_mul_of_one_lt_left hn' ℓ.property.one_lt
  · change Q L (σ ^ _) = 1
    rw [map_pow]
    exact congrArg Subtype.val (pow_orderOf_eq_one a)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD
