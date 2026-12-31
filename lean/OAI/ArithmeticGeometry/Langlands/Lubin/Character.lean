module

public import OAI.ArithmeticGeometry.Langlands.Lubin.Raw
public import OAI.ArithmeticGeometry.Langlands.Lubin.Project
public import OAI.ArithmeticGeometry.Langlands.Lubin.Perfection
public import OAI.NumberTheory.Langlands.LocalReciprocity.Reciprocity
import OAI.NumberTheory.Langlands.DegreeMap
import OAI.NumberTheory.Langlands.PadicIndices
import OAI.NumberTheory.Langlands.LocalFieldFundamentalIdentity
import OAI.ArithmeticGeometry.Langlands.PEmbeddingAlg
import OAI.NumberTheory.Langlands.LocalWeil.Dense

/-!
# Upgrading weak Lubin periods to perfect periods
-/

open OAI.NumberTheory.Langlands

@[expose] public section
set_option autoImplicit false

noncomputable section
namespace OAI.ArithmeticGeometry.Langlands.Lubin

open GroupTheory.Langlands

attribute [local instance] PEmbedding.fintype

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
  {p : ℕ} [Fact p.Prime]

local notation "k" => QpBar p
local notation "S" => Cris p
local notation "f" => resDegree ℚ_[p] K

open Multiplicative AbsGal

theorem degree_pGal (h : (resChar K).val = p) (g : AbsGal K) :
    degree ℚ_[p] (pGal K p h g) = degree K g ^ f :=
  degree_galMap _ (isometry_pClosure K p h).continuous g

theorem res_pos (h : (resChar K).val = p) : 0 < f :=
  (pClosure K p h).base.local_resDegree_pos (isometry_pClosure K p h).continuous

theorem deg_pGal [NeZero (resDegree ℚ_[p] K)] (h : (resChar K).val = p) (g : AbsGal K) :
    deg f (pGal K p h g) = 0 := by
  rw [deg, degree_pGal, toAdd_pow, nsmul_eq_mul, map_mul, map_natCast,
    ZMod.natCast_self, zero_mul]

theorem range_pGal (h : (resChar K).val = p) (g : Gp p) :
    (∃ s, pGal K p h s = g) ↔ ∀ x, g (emb h x) = emb h x :=
  (pClosure K p h).mem_range_iff (finite_pClosure K p h)


theorem target_inv_mul (h : (resChar K).val = p) (g : AbsGal K) (σ : Gp p) :
    target h ((pGal K p h g)⁻¹ * σ) = target h σ := by
  apply Subtype.ext
  ext x
  change σ.symm (pGal K p h g (emb h x)) = σ.symm (emb h x)
  rw [(range_pGal h _).mp ⟨g,rfl⟩]

theorem delta_supported [NeZero (resDegree ℚ_[p] K)] (τ : PEmbedding p K) :
    ∃ r, ∀ σ, deg f σ ≠ r → delta τ σ = 0 := by
  classical
  let h := τ.resChar_eq
  by_cases hx : ∃ s, target h s = τ
  · obtain ⟨s,hs⟩ := hx
    refine ⟨deg f s, fun σ hne => ite_eq_right (fun hσ => hne ?_)⟩
    have H (x) : (σ * s⁻¹) (emb h x) = emb h x := by
      change σ ((target h s).1 x) = _
      rw [hs.trans hσ.symm, target_apply, σ.apply_symm_apply]
    obtain ⟨g,hg⟩ := (range_pGal h _).mpr H
    have := deg_pGal h g
    rwa [hg, deg_mul, deg_inv, ← sub_eq_add_neg, sub_eq_zero] at this
  · exact ⟨0, fun σ _ => ite_eq_right (fun e => hx ⟨σ,e⟩)⟩


omit [LocalFld K] in
theorem eig_norm {τ : PEmbedding p K} {π : Kˣ} {a : k} (ha : a ^ f = τ.1 π) :
    ‖a‖ ^ f = ‖(π : K)‖ := by
  rw [← norm_pow, ha]
  exact τ.2.norm_map_of_map_zero (map_zero _) _

theorem eig_ne_zero {τ : PEmbedding p K} {π : Kˣ} {a : k} (ha : a ^ f = τ.1 π) : a ≠ 0 := by
  have e := eig_norm ha
  rintro rfl
  rw [norm_zero, zero_pow (res_pos τ.resChar_eq).ne'] at e
  exact (norm_ne_zero_iff.mpr π.ne_zero) e.symm

private theorem prod_norm (h : (resChar K).val = p) {π : Kˣ} (hπ : IsUnif (π : K))
    (a : PEmbedding p K → k) (ha : ∀ τ, a τ ^ f = τ.1 π) :
    ‖∏ τ, a τ‖ = ‖(p : k)‖ := by
  let := padicAlgebra p K (h ▸ norm_resChar K)
  apply (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) (res_pos h).ne').mp
  have hn τ := eig_norm (ha τ)
  rw [norm_prod, ← Finset.prod_pow]
  simp only [hn, Finset.prod_const, Finset.card_univ]
  rw [← Nat.card_eq_fintype_card, card_pEmbedding h, absDegree_eq_padic_finrank p,
    ← ramIndex_mul_resDegree, pow_mul, hπ.norm_eq, ← norm_uniformizer_eq,
    norm_uniformizer_padic, ← map_natCast (algebraMap ℚ_[p] k), norm_algebraMap', Padic.norm_p]


private theorem sum_delta (h : (resChar K).val = p) :
    ∑ τ : PEmbedding p K, delta τ = 1 := by
  classical
  ext σ
  rw [Finset.sum_apply]
  have e (τ : PEmbedding p K) : delta τ σ = if target h σ = τ then 1 else 0 := rfl
  simp only [e, Finset.sum_ite_eq, Finset.mem_univ, ite_true, Pi.one_apply]

variable [PeriodRings] [PeriodRingFacts] [RawPeriods]
  {π : Kˣ} (hπ : IsUnif (π : K)) {g : AbsGal K} (hg : artLocal K π = TopAb.mk _ g)

include hπ hg

private theorem upgrade_step (h : (resChar K).val = p) (τ : PEmbedding p K)
    {a : k} (ha : a ^ f = τ.1 π) :
    ∃ y, OnLine a (delta τ) y ∧ IsRegular y ∧ act (pGal K p h g) y = y := by
  have : NeZero f := ⟨(res_pos h).ne'⟩
  obtain ⟨x,hφ,hreg,hint,hfil,hfix⟩ := RawPeriods.exists_raw π hπ g hg τ
  obtain ⟨r,hr⟩ := delta_supported τ
  exact project (eig_ne_zero ha) (by rw [ha]; exact hφ) hreg hint hfil r hr _ (deg_pGal h g) hfix


variable [Lang.HasModels]

theorem upgrade (h : (resChar K).val = p) (τ : PEmbedding p K) :
    ∃ a : k, a ^ f = τ.1 π ∧
      ∃ y, Perfect a (delta τ) y ∧ act (pGal K p h g) y = y := by
  classical
  choose a ha using fun σ : PEmbedding p K => IsAlgClosed.exists_pow_nat_eq (σ.1 π) (res_pos h)
  choose y hy hreg hfix using fun σ => upgrade_step hπ hg h σ (ha σ)
  refine ⟨a τ, ha τ, y τ,
    perfect_all hy ?_ (prod_norm h hπ a ha) (sum_delta h) τ, hfix τ⟩
  have hh (s : Finset (PEmbedding p K)) : IsRegular (∏ σ ∈ s, y σ) := by
    induction s using Finset.induction_on with
    | empty => rw [Finset.prod_empty]; exact isUnit_one.isRegular
    | insert σ s hs ih => rw [Finset.prod_insert hs]; exact (hreg σ).mul ih
  exact (hh _).ne_zero

end OAI.ArithmeticGeometry.Langlands.Lubin
end
end

/-!
# Lubin characters

We know the period is fixed at a single uniformizer. Changing
uniformizer changes the period by a ratio computed by Lang, by
rigidity. Thus we recover the reciprocity formula at every Weil element.
-/

@[expose] public section
set_option autoImplicit false

noncomputable section
namespace OAI.ArithmeticGeometry.Langlands.Lubin
attribute [local instance] PEmbedding.fintype

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
  {p : ℕ} [Fact p.Prime]

local notation "k" => QpBar p
local notation "S" => Cris p
local notation "f" => resDegree ℚ_[p] K

open Multiplicative LocalWeil LocalReciprocity

theorem of_degree_one {k' : Type*} [Field k'] (α : LocalWeil K →* k')
    (a : k') (h : ∀ w, (degree K w).toAdd = 1 → α w = a) (w : LocalWeil K) :
    α w = a ^ (degree K w).toAdd := by
  obtain ⟨s,hs⟩ := surjective_degree K (ofAdd 1)
  replace hs : (degree K s).toAdd = 1 := congrArg toAdd hs
  let n := 1 - (degree K w).toAdd
  have hw : (degree K (w * s^n)).toAdd = 1 := by
    rw [map_mul, map_zpow, toAdd_mul, toAdd_zpow, hs, smul_eq_mul, mul_one]
    exact add_sub_cancel ..
  have ha : a ≠ 0 := by
    rw [← h s hs]
    exact ((Group.isUnit s).map α).ne_zero
  have he := h _ hw
  rw [map_mul, map_zpow, h s hs] at he
  exact mul_right_cancel₀ (zpow_ne_zero n ha) (by
    rw [he, ← zpow_add₀ ha, show (degree K w).toAdd + n = 1 from add_sub_cancel .., zpow_one])



variable [LocalReciprocity] [PeriodRings] [PeriodRingFacts] [Lang.HasModels] [RawPeriods]

private theorem equation (h : (resChar K).val = p) (τ : PEmbedding p K)
    {π : Kˣ} (hπ : IsUnif (π : K)) {a : k} (ha : a^f = τ.1 π)
    {x : S} (hx : Perfect a (delta τ) x)
    (w : LocalWeil K) (hw : (degree K w).toAdd = 1)
    (r : k) (hr : act (pGal K p h (toGalois K w)) x = algebraMap k S r * x) :
    r * τ.1 (classArith K w) = τ.1 π := by
  have hu : IsUnif (classArith K w : K) := by
    rw [← ordHom_classArith] at hw
    change ordInt (classArith K w : K) = 1 at hw
    rw [IsUnif, ← coe_ordInt (classArith K w).ne_zero, hw]
    rfl
  obtain ⟨b,hb,y,hy,hfix⟩ := upgrade hu (artLocal_classArith K w) h τ
  have hn : ‖b‖ = ‖a‖ := by
    apply (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) (res_pos h).ne').mp
    rw [eig_norm hb, eig_norm ha, hu.norm_eq, hπ.norm_eq]
  have hd : AbsGal.degree ℚ_[p] (pGal K p h (toGalois K w)) =
      AbsGal.degree ℚ_[p] (AbsGal.aFrob ℚ_[p] ^ f) := by
    rw [degree_pGal, map_pow, AbsGal.degree_aFrob]
    congr 1
    exact toAdd.injective (by rw [degree_toGalois, hw, Int.cast_one, toAdd_ofAdd])

  rw [hy.compare hx (eig_ne_zero hb) hn _ _ hd 1 r
      (by rw [hfix, map_one, one_mul]) hr,
    one_mul, div_pow, ← ha, ← hb, div_mul_cancel₀ _ (pow_ne_zero _ (eig_ne_zero hb))]

theorem character (h : (resChar K).val = p) (τ : PEmbedding p K)
    {π : Kˣ} (hπ : IsUnif (π : K)) :
    ∃ (χ : AbsGal K →* k) (a : k) (x : S),
      Continuous χ ∧
      a^f = τ.1 π ∧ Perfect a (delta τ) x ∧
      (∀ g, act (pGal K p h g) x = algebraMap k S (χ g) * x) ∧
      ∀ w, χ (toGalois K w) * τ.1 (classArith K w) = τ.1 π ^ (degree K w).toAdd := by
  classical
  obtain ⟨v,rfl⟩ := surjective_classArith K π
  obtain ⟨a,ha,x,hx,-⟩ := upgrade hπ (artLocal_classArith K v) h τ
  have he g σ : delta τ ((pGal K p h g)⁻¹ * σ) = delta τ σ := by
    simp only [delta, target_inv_mul]
  obtain ⟨χ,hc,hχ⟩ := hx.character _ (pClosure K p h).galMap.continuous (eig_ne_zero ha) he
  refine ⟨χ,a,x,hc,ha,hx,hχ,?_⟩
  exact of_degree_one
    (χ.comp (toGalois K).toMonoidHom *
      τ.1.toMonoidHom.comp ((Units.coeHom K).comp (classArith K).toMonoidHom))
    _ (fun w hw => equation h τ hπ ha hx w hw _ (hχ _))

end OAI.ArithmeticGeometry.Langlands.Lubin
