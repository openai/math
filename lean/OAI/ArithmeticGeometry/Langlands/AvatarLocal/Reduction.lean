module

public import OAI.ArithmeticGeometry.Langlands.LocalAvatar.LocalAPI
public import OAI.ArithmeticGeometry.Langlands.UnramifiedComparison.Unramified
public import OAI.NumberTheory.Langlands.InertiaAPI
public import OAI.NumberTheory.Langlands.FRep.LocalBasic
public import OAI.NumberTheory.Langlands.LocalWDAPI
import OAI.ArithmeticGeometry.Langlands.AvatarLocal.Split

/-!
# Reduction of local avatars to Lubin lines
-/

@[expose] public section
set_option autoImplicit false

noncomputable section
namespace OAI.ArithmeticGeometry.Langlands.AvatarLocal

open NumberTheory.Langlands

open FRep Filter Topology LocalWeil

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
  {p : ℕ} [Fact p.Prime]

local notation "k" => QpBar p
local notation "E" => PEmbedding p K
local notation "Rep" => FRep k (AbsGal K)

/-- Label-corrected character. -/
def corr (X : Rep) (a : E → ℤ) (w : LocalWeil K) : k :=
  X.char (toGalois K w) * ∏ᶠ τ : E, (τ.1 (classArith K w)) ^ a τ

variable {X Y : FRep (QpBar p) (AbsGal K)}
  {a b : PEmbedding p K → ℤ}

theorem corr_zero (w : LocalWeil K) : corr X 0 w = X.char (toGalois K w) := by
  let := Fintype.ofFinite E
  simp only [corr, finprod_eq_prod_of_fintype, Pi.zero_apply, zpow_zero, Finset.prod_const_one, mul_one]

theorem corr_tensor (w : LocalWeil K) :
    corr (X.tensor Y) (a+b) w = corr X a w * corr Y b w := by
  let := Fintype.ofFinite E
  have hτ (τ : E) : τ.1 (classArith K w) ≠ 0 := (map_ne_zero _).mpr (Units.ne_zero _)
  simp only [corr, finprod_eq_prod_of_fintype, char_tensor, Pi.mul_apply, Pi.add_apply,
    zpow_add₀ (hτ _), Finset.prod_mul_distrib]
  exact mul_mul_mul_comm ..

theorem corr_dual (h : X.dim = 1) (w : LocalWeil K) :
    corr X.dual (-a) w = (corr X a w)⁻¹ := by
  let := Fintype.ofFinite E
  simp only [corr, finprod_eq_prod_of_fintype, Pi.neg_apply, zpow_neg, Finset.prod_inv_distrib,
    dual_char h, mul_inv]

open Classical in
def single (τ : E) : E → ℤ := fun σ => if σ = τ then 1 else 0

theorem corr_single (τ : E) (w : LocalWeil K) :
    corr X (single τ) w = X.char (toGalois K w) * τ.1 (classArith K w) := by
  let := Fintype.ofFinite E
  rw [corr, finprod_eq_prod_of_fintype, Finset.prod_eq_single τ]
  · simp only [single, ite_true, zpow_one]
  · intro σ _ h
    simp only [single, ite_eq_right h, zpow_zero]
  · exact fun h => (h (Finset.mem_univ _)).elim

variable [PeriodRings] [LocalWDData]

structure Good (X : Rep) (a : E → ℤ) : Prop where
  dim : X.dim = 1
  geo : X.LocalGeometric
  ht (τ : E) : X.localHT τ = {a τ}
  formula (w : LocalWeil K) : X.localWD.r.char w = corr X a w

variable [LocalWDTheory]

theorem Good.wdim (h : Good X a) : X.localWD.r.dim = 1 :=
  h.geo.localWD_dim.trans h.dim

theorem Good.eventually_corr (h : Good X a) :
    ∀ᶠ w in 𝓝 1, corr X a w = 1 := by
  filter_upwards [openKer_iff_eventually.mp X.localWD.openKer] with w hw
  rw [← h.formula, char, hw]
  change LinearMap.trace k _ LinearMap.id = _
  rw [LinearMap.trace_id, show Module.finrank k X.localWD.r = 1 from h.wdim, Nat.cast_one]

variable [GeoAPI]

theorem Good.iso (h : Good X a) (e : X.Iso Y) : Good Y a where
  dim := e.dim.symm.trans h.dim
  geo := e.localGeometric_iff.mp h.geo
  ht τ := by rw [← e.localHT]; exact h.ht τ
  formula w := by
    rw [← (h.geo.localWD_iso (e.localGeometric_iff.mp h.geo) e).r.char,
      h.formula, corr, corr, e.char]

theorem Good.tensor (hx : Good X a) (hy : Good Y b) : Good (X.tensor Y) (a+b) where
  dim := by rw [dim_tensor, hx.dim, hy.dim, mul_one]
  geo := hx.geo.tensor hy.geo
  ht τ := by rw [hx.geo.localHT_tensor hy.geo, hx.ht, hy.ht]; simp
  formula w := by
    rw [(hx.geo.localWD_tensor hy.geo).r.char, WD.r_tensor, char_tensor,
      Pi.mul_apply, hx.formula, hy.formula, corr_tensor]

theorem Good.dual (h : Good X a) : Good X.dual (-a) where
  dim := by rw [dim_dual, h.dim]
  geo := h.geo.dual
  ht τ := by rw [h.geo.localHT_dual, h.ht, Multiset.map_singleton, Pi.neg_apply]
  formula w := by
    rw [h.geo.localWD_dual.r.char, WD.r_dual, dual_char h.wdim, h.formula, corr_dual h.dim]

theorem good_open (h : X.OpenKer) (hd : X.dim = 1) : Good X 0 where
  dim := hd
  geo := h.localGeometric
  ht τ := by rw [h.localHT_eq, hd, Multiset.replicate_one, Pi.zero_apply]
  formula w := by rw [h.localWD_of_openKer.2.char, char_comp, corr_zero]; rfl

theorem exists_good (h : ∀ τ : E, ∃ X, Good X (single τ)) (a : E → ℤ) :
    ∃ X, Good X a := by
  classical
  let := Fintype.ofFinite E
  let H : AddSubgroup (E → ℤ) := {
    carrier := {a | ∃ X, Good X a}
    zero_mem' := ⟨1, good_open openKer_one dim_one⟩
    neg_mem' := by rintro _ ⟨_,hx⟩; exact ⟨_, hx.dual⟩
    add_mem' := by rintro _ _ ⟨_,hx⟩ ⟨_,hy⟩; exact ⟨_, hx.tensor hy⟩
  }
  change a ∈ H
  have e : a = ∑ τ, a τ • single τ := by
    ext σ
    simp only [Finset.sum_apply, Pi.smul_apply, single, mul_ite, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true, smul_eq_mul, mul_one]
  rw [e]
  exact H.sum_mem fun τ _ => H.zsmul_mem (h τ) _

omit [GeoAPI] in
private theorem good_away (hne : (resChar K).val ≠ p) (hd : X.dim = 1)
    (hc : X.IsContinuous) : Good X a := by
  have ha : a = 0 := funext fun τ => (hne τ.resChar_eq).elim
  subst a
  have hg := (localGeometric_iff_of_ne hne).mpr hc
  exact ⟨hd,hg,fun τ => (hne τ.resChar_eq).elim,
    fun w => by rw [corr_zero]; exact hg.localWD_char hne w⟩

variable [UnramifiedComparison]

private theorem zero_step (hp : (resChar K).val = p) (hd : X.dim = 1)
    (hc : X.IsContinuous)
    (he : ∀ᶠ w in 𝓝 1, X.char (toGalois K w) = 1) : Good X 0 := by
  obtain ⟨Y,Z,hy,hz,hu,e⟩ := split hd hc he
  obtain ⟨hg,ht,e',-⟩ := UnramifiedComparison.compare hp hz hu
  have hd' : Y.dim = 1 ∧ Z.dim = 1 := by
    rw [← mul_eq_one, ← dim_tensor, e.dim, hd]
  have h : Good Z 0 := {
    dim := hd'.2
    geo := hg
    ht τ := by rw [ht, hd'.2, Multiset.replicate_one, Pi.zero_apply]
    formula w := by rw [e'.char, char_comp, corr_zero]; rfl
  }
  simpa only [zero_add] using ((good_open hy hd'.1).tensor h).iso e

variable [GeoInertiaAPI]

theorem good_of_or (hs : ∀ τ : E, ∃ X, Good X (single τ)) (hd : X.dim = 1)
    (hc : X.IsContinuous)
    (h : (X.LocalGeometric ∧ ∀ τ, X.localHT τ = {a τ}) ∨
      (∀ᶠ w in 𝓝 1, corr X a w = 1)) : Good X a := by
  by_cases hp : (resChar K).val = p
  swap
  · exact good_away hp hd hc
  obtain ⟨Y,hy⟩ := exists_good hs a
  have ht : Good (X.tensor Y.dual) 0 := by
    have hd' : (X.tensor Y.dual).dim = 1 := by rw [dim_tensor, dim_dual, hd, hy.dim, mul_one]
    have hc' := hc.tensor hy.dual.geo.isContinuous
    apply zero_step hp hd' hc'
    rcases h with ⟨hg,ht⟩ | he
    · apply eventual_of_finite hd' hc'
      apply (hg.tensor hy.dual.geo).finite_inertia hp
      intro τ n hm
      rw [hg.localHT_tensor hy.dual.geo, ht, hy.dual.ht] at hm
      simpa using hm
    · filter_upwards [he, hy.dual.eventually_corr] with w hw hy
      have ht := corr_tensor (X := X) (Y := Y.dual) (a := a) (b := -a) w
      rwa [add_neg_cancel, corr_zero, hw, hy, one_mul] at ht
  simpa only [zero_add] using (ht.tensor hy).iso (cancel hd hy.dim)

theorem localAvatar_of_single
    (hs : ∀ {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
      {p : ℕ} [Fact p.Prime] (τ : PEmbedding p K), ∃ X, Good X (single τ)) :
    LocalAvatar where
  of_eventually hd hc a he := by
    have h := good_of_or (a := a) hs hd hc (.inr he)
    exact ⟨h.geo, h.ht⟩
  formula hd hg _ ht := (good_of_or hs hd hg.isContinuous (.inl ⟨hg,ht⟩)).formula

end OAI.ArithmeticGeometry.Langlands.AvatarLocal
