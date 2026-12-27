module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.ResidualImage.Bowl
public import Mathlib.LinearAlgebra.ExteriorPower.Basis

/-!
# Fixed-point counts and exterior support
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.ResidualImage

open Module Function

variable {F V : Type} [Field F] [AddCommGroup V] [Module F V]

def FreePart (g : GLV F V) : Prop := ∀ x, g x = x → x = 0

section

variable [FiniteDimensional F V]

lemma low_contract (u : GLV F V → V →ₗ[F] F) (v : V)
    (h : ∀ x, Low 1 (fun g ↦ u g x)) :
    Low 2 (fun g ↦ u g (g v)) := by
  let b := finBasis F V
  have he (g : GLV F V) : u g (g v) = ∑ i, b.coord i (g v) * u g (b i) := by
    conv_lhs => rw [← b.sum_repr (g v)]
    rw [map_sum]
    exact Finset.sum_congr rfl (fun i _ ↦ by rw [map_smul]; rfl)
  simp_rw [he]
  exact Low.sum _ (fun i g ↦ b.coord i (g v) * u g (b i))
    fun _ _ ↦ (Low.entry _ _).mul (h _)

lemma low_pair (e : V →ₗ[F] V →ₗ[F] F) (x y : V) : Low 2 (fun g : GLV F V ↦ e (g x) (g y)) :=
  low_contract (fun g ↦ e (g x)) y (fun v ↦ Low.entry (e.flip v) x)

lemma square (K : Type) [Field K] [Algebra F K]
    (m : GLV F V → F) (z : Fˣ) (g : GLV F V) (hg : ¬ FreePart g)
    (hm : m (scalar F V z * g) = (z : F)^2) : Square K m (scalar F V z * g) := by
  have he : End.HasEigenvalue (scalar F V z * g).toLinearMap z.val := by
    rw [End.hasEigenvalue_iff, End.eigenspace_def]
    intro h
    exact hg fun v hv => LinearMap.ker_eq_bot'.mp h v (by simp [scalar_apply,hv])
  refine ⟨algebraMap F K z.val, ?_, by rw [hm, map_pow]⟩
  exact ((End.hasEigenvalue_iff_isRoot_charpoly ..).mp he).map

lemma freePart_iff (g : GLV F V) :
    FreePart g ↔ LinearMap.det ((1 : End F V) - g.toLinearMap) ≠ 0 := by
  rw [Ne, LinearMap.det_eq_zero_iff_ker_ne_bot, not_ne_iff, LinearMap.ker_eq_bot']
  simp only [FreePart, LinearMap.sub_apply, End.one_apply, sub_eq_zero]
  exact forall_congr' (fun x ↦ imp_congr eq_comm Iff.rfl)

end

lemma map_ker_bound {G A B : Type} [Group G] [Group A] [Group B] [Finite B]
    (U : Subgroup G) (ρ : G →* A) (χ : G →* B) :
    Nat.card (U.map ρ) ≤ Nat.card ((U ⊓ χ.ker).map ρ) * Nat.card B := by
  let J := (U ⊓ χ.ker).map ρ
  have d : J.relIndex (U.map ρ) ∣ Nat.card (U.map χ) := by
    rw [← Subgroup.relIndex_comap, ← Subgroup.relIndex_ker, ← Subgroup.inf_relIndex_right χ.ker]
    apply Subgroup.relIndex_dvd_of_le_left
    rw [inf_comm]
    exact Subgroup.le_comap_map _ _
  rw [← Subgroup.relIndex_bot_left, ← Subgroup.relIndex_mul_relIndex _ J _ bot_le
    (Subgroup.map_mono inf_le_left), Subgroup.relIndex_bot_left]
  exact Nat.mul_le_mul_left _ ((Nat.le_of_dvd Nat.card_pos d).trans (Subgroup.card_le_card_group _))

private lemma sign_code : ∃ s : F → Bool,
    ∀ a b, a^2 = b^2 → s a = s b → a = b := by
  classical
  let r := invFun (fun a : F ↦ a^2)
  have h (a : F) : a = r (a^2) ∨ a = -r (a^2) :=
    sq_eq_sq_iff_eq_or_eq_neg.mp (invFun_eq ⟨a,rfl⟩).symm
  refine ⟨fun a ↦ decide (a = r (a^2)), ?_⟩
  intro a b he hs
  simp only [decide_eq_decide] at hs
  grind

lemma square_count (K : Type) [Field K] [Algebra F K] [FiniteDimensional F V] [Finite F]
    {Γ J : Subgroup (GLV F V)} (hJ : J ≤ Γ)
    (m : GLV F V → F)
    (hm : ∀ (g : J) (z : Fˣ), m (scalar F V z * g.val) = (z : F)^2) :
    {g : J | ¬ FreePart g.val}.ncard * Nat.card (scalars Γ) ≤
      {g : Γ | Square K m g.val}.ncard * 2 := by
  have : Finite (GLV F V) := finite_GL
  obtain ⟨s,hs⟩ := sign_code (F := F)
  let f (g : J) (z : scalars Γ) : Γ :=
    ⟨scalar F V z * g.val, Γ.mul_mem z.property (hJ g.property)⟩
  conv_rhs => rw [show 2 = (Set.univ : Set Bool).ncard by simp]
  rw [← Set.ncard_univ, ← Set.ncard_prod, ← Set.ncard_prod]
  refine Set.ncard_le_ncard_of_injOn (fun p ↦ (f p.1 p.2, s p.2.val.val)) ?_ ?_
  · rintro ⟨g,z⟩ ⟨hg,_⟩
    exact ⟨square K m z g hg (hm g z), trivial⟩
  · rintro ⟨g,z⟩ _ ⟨g',z'⟩ _ he
    obtain ⟨h,h'⟩ := Prod.mk.inj he
    have hval : scalar F V z * g.val = scalar F V z' * g'.val :=
      congrArg Subtype.val h
    obtain rfl : z = z' := by
      refine Subtype.ext (Units.ext (hs _ _ ?_ h'))
      rw [← hm g, ← hm g', hval]
    exact Prod.ext (Subtype.ext (mul_left_cancel hval)) rfl

section

variable {p : ℕ} [Fact p.Prime] [Module (ZMod p) V] [FiniteDimensional (ZMod p) V]
  {C : ℕ} {G : Type} [Group G]
  (U : Subgroup G) (ρ : G →* GLV (ZMod p) V) (χ : G →* (ZMod p)ˣ)

lemma rare_bad {K : Type} [Field K] [Algebra (ZMod p) K]
    (m : GLV (ZMod p) V → ZMod p) (hb : Bright K (U.map ρ) C m)
    (he : ∀ (σ) (z : (ZMod p)ˣ),
      m (scalar (ZMod p) V z * ρ σ) = z.val ^ 2 * (χ σ).val) :
    let J := (U ⊓ χ.ker).map ρ
    p * {g : J | ¬ FreePart g.val}.ncard ≤ 2 * C ^ 3 * Nat.card J := by
  intro J
  let Γ := U.map ρ
  have hJ : J ≤ Γ := Subgroup.map_mono inf_le_left
  have rare := hb.rare
  rw [Nat.card_zmod] at rare
  have hm (g : J) (z : (ZMod p)ˣ) : m (scalar (ZMod p) V z * g.val) = z.val ^ 2 := by
    rcases g with ⟨_,σ,⟨_,hσ⟩,rfl⟩
    change χ σ = 1 at hσ
    simp [he, hσ]
  apply Nat.le_of_mul_le_mul_right _ (Nat.card_pos (α := scalars Γ))
  rw [mul_assoc p]
  calc
    _ ≤ p * ({g : Γ | Square K m g.val}.ncard * 2) :=
        Nat.mul_le_mul_left _ (square_count K hJ _ hm)
    _ ≤ (C^2 * Nat.card Γ) * 2 := by
        rw [← mul_assoc]
        exact Nat.mul_le_mul_right _ rare
    _ ≤ C^2 * (Nat.card J * Nat.card (ZMod p)ˣ) * 2 := by
        gcongr
        exact map_ker_bound U ρ χ
    _ ≤ C^2 * (Nat.card J * (Nat.card (scalars Γ) * C)) * 2 := by
        rw [← (scalars Γ).card_mul_index]
        gcongr
        exact hb.scalar_index
    _ = _ := by ring

omit [FiniteDimensional (ZMod p) V] in
lemma scalar_hit (hb : (scalars (U.map ρ)).index ≤ C) (hp : C+1 < p) :
    ∃ z : (ZMod p)ˣ, z ≠ 1 ∧ ∃ σ ∈ U, ∀ x, ρ σ x = z.val • x := by
  let S := scalars (U.map ρ)
  have h : 1 < Nat.card S := by
    by_contra! h
    have he := S.card_mul_index
    rw [Nat.card_units, Nat.card_zmod] at he
    have hi : S.index ≤ C := hb
    have := mul_le_mul' h hi
    omega
  have := Finite.one_lt_card_iff_nontrivial.mp h
  obtain ⟨z,hz⟩ := exists_ne (1 : S)
  obtain ⟨σ,hσ,he⟩ := (show scalar (ZMod p) V z.val ∈ U.map ρ from z.property)
  exact ⟨z.val, fun h ↦ hz (Subtype.ext h), σ,hσ, fun x ↦ by rw [he, scalar_apply]⟩

lemma free_hit (J : Subgroup (GLV (ZMod p) V))
    (h : p * {g : J | ¬ FreePart g.val}.ncard ≤ C * Nat.card J)
    (hp : C < p) :
    ∃ g ∈ J, FreePart g := by
  by_contra! hne
  have : Finite (GLV (ZMod p) V) := finite_GL
  have he : {g : J | ¬ FreePart g.val} = Set.univ := Set.eq_univ_of_forall fun g ↦ hne g g.property
  rw [he, Set.ncard_univ] at h
  exact hp.not_ge (Nat.le_of_mul_le_mul_right h Nat.card_pos)

end

variable {G : Type} [Group G] [Finite G] [FiniteDimensional F V] {s : Set G}

lemma support_bound (hne : s.Nonempty) (x : G → V) (u : G → V →ₗ[F] F)
    (h : ∀ a b, a*b ∈ s ↔ u a (x b) ≠ 0) :
    Nat.card G ≤ finrank F V * s.ncard := by
  obtain ⟨t,ht,he,hi⟩ := exists_linearIndependent F (Set.range x)
  let : Fintype t := ((Set.finite_range x).subset ht).fintype
  choose g hg using (show ∀ y : t, ∃ b, x b = y.val from fun y ↦ ht y.property)
  have hit (a : G) : ∃ y : t, a * g y ∈ s := by
    by_contra! hn
    have hk : Submodule.span F (Set.range x) ≤ (u a).ker := by
      rw [← he, Submodule.span_le]
      intro y hy
      rw [← show x (g ⟨y,hy⟩) = y from hg _]
      exact not_not.mp ((h _ _).not.mp (hn ⟨y,hy⟩))
    obtain ⟨z,hz⟩ := hne
    exact (h a (a⁻¹ * z)).mp (by simpa)
      (hk (Submodule.subset_span (Set.mem_range_self _)))
  choose y hy using hit
  let f (a : G) : t × s := (y a, ⟨_,hy a⟩)
  have inj : Injective f := by
    intro a b hab
    have he : y a = y b := congrArg Prod.fst hab
    have he' : a * g (y a) = b * g (y b) := congrArg (fun p ↦ p.2.val) hab
    rw [he] at he'
    exact mul_right_cancel he'
  apply (Nat.card_le_card_of_injective f inj).trans
  rw [Nat.card_prod, Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
  exact Nat.mul_le_mul_right _ hi.fintype_card_le_finrank

open exteriorPower in
/-- The support test det(1−a*b), encoded using wedges of graph vectors.
Here we only need representatives 'r', not necessarily a representation. -/
lemma support_blade (hne : s.Nonempty) (r : G → GLV F V)
    (h : ∀ a b, a*b ∈ s ↔ FreePart (r a * r b)) :
    Nat.card G ≤ (2 * finrank F V).choose (finrank F V) * s.ncard := by
  let e := finBasis F V
  let x (b : G) := ιMulti F _ (fun i ↦ (e i, r b (e i)))
  let p (a : G) := LinearMap.fst F V V - (r a).toLinearMap.comp (LinearMap.snd F V V)
  let u (a : G) := alternatingMapLinearEquiv (e.det.compLinearMap (p a))
  rw [two_mul, ← finrank_prod, ← exteriorPower.finrank_eq]
  refine support_bound hne x u (fun a b ↦ ?_)
  rw [h, freePart_iff]
  unfold u x
  rw [alternatingMapLinearEquiv_apply_ιMulti]
  change _ ↔ e.det (⇑((1 : End F V) - (r a * r b).toLinearMap) ∘ e) ≠ 0
  rw [Basis.det_comp, Basis.det_self, mul_one]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.ResidualImage
