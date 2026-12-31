module

public import OAI.NumberTheory.Langlands.BZ.ParabolicBasic
public import OAI.NumberTheory.Langlands.MGL.LocalDefs
import OAI.NumberTheory.Langlands.LocalIwasawa
import OAI.NumberTheory.Langlands.MGL.BinaryK

/-!
# Compact model of induced representations
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BZ

open Filter _root_.Topology MGL
variable {K : Type} [NontriviallyNormedField K] [LocalFld K] {a b n : ℕ}

lemma normPow_det_maxK {k : MGL n K} (hk : k ∈ maxK n K) (s : ℂ) :
    LocalChar.normPow K s (det k) = 1 := by
  apply Units.ext
  have hd : (modulus K (det k) : ℝ) = 1 := detNorm_of_mem_maxK hk
  rw [LocalChar.coe_normPow, hd]; simp

lemma deltaHalf_maxK {m : MGL a K × MGL b K}
    (hm : m ∈ (maxK a K).prod (maxK b K)) :
    deltaHalf m = 1 := by
  rw [deltaHalf_apply, normPow_det_maxK hm.1, normPow_det_maxK hm.2, mul_one]

variable (h : a + b = n)

local notation "P" => Blocks.parabolic (Blocks.bin a b h) K
local notation "pr" => proj₂ a b h
local notation "L" => Subgroup.prod (maxK a K) (maxK b K)

lemma proj₂_maxK {p : P} (hp : p.val ∈ maxK n K) : pr p ∈ L :=
  ⟨(Blocks.bin a b h).proj_mem_maxK p hp false,
   (Blocks.bin a b h).proj_mem_maxK p hp true⟩

variable [IsUltrametricDist K] (σ : SmRep (MGL a K × MGL b K))

lemma inflate_ρ_maxK {p : P} (hp : p.val ∈ maxK n K) (v : σ) :
    (inflate h σ).ρ p v = σ.ρ (pr p) v := by
  change (deltaHalf (pr p) : ℂ) • σ.ρ (pr p) v = _
  rw [deltaHalf_maxK (proj₂_maxK h hp), Units.val_one, one_smul]

lemma indEval_maxK_mul {p : P} (hp : p.val ∈ maxK n K)
    (g : MGL n K) (v : ind a b h σ) :
    indEval h σ (p.val * g) v = σ.ρ (pr p) (indEval h σ g v) := by
  rw [indEval_mul, deltaHalf_maxK (proj₂_maxK h hp), Units.val_one, one_smul]

lemma ind_ext_maxK {v w : ind a b h σ}
    (he : ∀ k ∈ maxK n K, indEval h σ k v = indEval h σ k w) : v = w := by
  apply ind_ext
  intro g
  obtain ⟨p, k, rfl⟩ := (Blocks.bin a b h).iwasawa g
  rw [indEval_mul, indEval_mul, he _ k.property]

set_option backward.isDefEq.respectTransparency.types false in
lemma exists_ind_maxK (f : MGL n K → σ)
    (he : ∀ p : P, p.val ∈ maxK n K → ∀ k ∈ maxK n K,
      f (p.val * k) = σ.ρ (pr p) (f k))
    (hs : ∀ᶠ g in 𝓝 (1 : MGL n K), ∀ k ∈ maxK n K, f (k * g) = f k) :
    ∃ v, ∀ k ∈ maxK n K, indEval h σ k v = f k := by
  choose q l hq using (Blocks.bin a b h).iwasawa (K := K)
  let F (g : MGL n K) := (inflate h σ).ρ (q g) (f (l g).val)
  have hF (p : P) (k : MGL n K) (hk : k ∈ maxK n K) :
      F (p.val * k) = (inflate h σ).ρ p (f k) := by
    let g := p.val * k
    let r := (q g)⁻¹ * p
    have hl : (l g).val = r.val * k := by
      change _ = ((q g).val⁻¹ * p.val) * k
      rw [mul_assoc, eq_inv_mul_iff_mul_eq]
      exact (hq g).symm
    have hr : r.val ∈ maxK n K := by
      rw [← mul_inv_eq_iff_eq_mul.mpr hl]
      exact (maxK n K).mul_mem (l g).property ((maxK n K).inv_mem hk)
    have hqr : q g * r = p := mul_inv_cancel_left _ _
    change (inflate h σ).ρ (q g) (f (l g).val) = _
    rw [hl, he r hr k hk, ← inflate_ρ_maxK h σ hr, ← SmRep.ρ_mul, hqr]
  have hFe (p : P) (g : MGL n K) :
      F (p.val * g) = (inflate h σ).ρ p (F g) := by
    rw [hq g, ← mul_assoc, ← Subgroup.coe_mul, hF _ _ (l g).property,
      hF _ _ (l g).property, SmRep.ρ_mul]
  have hFs : ∀ᶠ g in 𝓝 (1 : MGL n K), ∀ x, F (x * g) = F x := by
    filter_upwards [hs, (isOpen_maxK n K).mem_nhds (maxK n K).one_mem] with g hg hg' x
    rw [hq x, mul_assoc, hF _ _ ((maxK n K).mul_mem (l x).property hg'),
      hF _ _ (l x).property, hg _ (l x).property]
  refine ⟨mkInd h σ F hFe hFs, fun k hk => ?_⟩
  simpa only [indEval_mkInd, Subgroup.coe_one, one_mul, SmRep.ρ_one] using hF 1 k hk

lemma ind_mem_fixed_iff (v : ind a b h σ) :
    v ∈ (ind a b h σ).fixed (maxK n K) ↔
      ∀ k ∈ maxK n K, indEval h σ k v = indEval h σ 1 v := by
  constructor
  · intro hv k hk
    have := indEval_ρ h σ 1 k v
    rw [hv k hk, one_mul] at this
    exact this.symm
  · intro hv k hk
    apply ind_ext_maxK
    intro l hl
    rw [indEval_ρ, hv _ ((maxK n K).mul_mem hl hk), hv l hl]

lemma indEval_mem_fixed {v : ind a b h σ}
    (hv : v ∈ (ind a b h σ).fixed (maxK n K)) :
    indEval h σ 1 v ∈ σ.fixed L := by
  intro m hm
  have e := indEval_block h σ m 1 v
  rw [mul_one, (ind_mem_fixed_iff h σ v).mp hv _ ((block₂_mem_maxK h m).mpr hm),
    deltaHalf_maxK hm, Units.val_one, one_smul] at e
  exact e.symm

private lemma exists_fixedInd :
    ∃ e : ((ind a b h σ).fixed (maxK n K)) ≃ₗ[ℂ] σ.fixed L,
      ∀ v : (ind a b h σ).fixed (maxK n K), indEval h σ 1 v.val = (e v).val := by
  let f : ((ind a b h σ).fixed (maxK n K)) →ₗ[ℂ] σ.fixed L :=
    ((indEval h σ 1).comp (Submodule.subtype _)).codRestrict _ fun v =>
      indEval_mem_fixed h σ v.property
  have hf : Function.Bijective f := by
    constructor
    · intro v w hv
      apply Subtype.ext
      apply ind_ext_maxK
      intro k hk
      rw [(ind_mem_fixed_iff h σ _).mp v.property k hk,
        (ind_mem_fixed_iff h σ _).mp w.property k hk]
      exact congrArg Subtype.val hv
    · intro x
      obtain ⟨v, hv⟩ := exists_ind_maxK h σ (fun _ => x.val)
        (fun p hp _ _ => (x.property _ (proj₂_maxK h hp)).symm)
        (Eventually.of_forall fun _ _ _ => rfl)
      have h₁ := hv 1 (maxK n K).one_mem
      refine ⟨⟨v, (ind_mem_fixed_iff h σ _).mpr fun k hk => (hv k hk).trans h₁.symm⟩, ?_⟩
      exact Subtype.ext h₁
  exact ⟨LinearEquiv.ofBijective f hf, fun _ => rfl⟩

/-- Evaluation at the identity identifies the spherical vectors. -/
@[no_expose]
def fixedInd : ((ind a b h σ).fixed (maxK n K)) ≃ₗ[ℂ] σ.fixed L :=
  (exists_fixedInd h σ).choose

lemma fixedInd_apply (v : (ind a b h σ).fixed (maxK n K)) :
    (fixedInd h σ v).val = indEval h σ 1 v.val :=
  ((exists_fixedInd h σ).choose_spec v).symm

variable {σ} {τ : SmRep (MGL a K × MGL b K)}

private lemma exists_transfer (e : σ ≃ₗ[ℂ] τ)
    (he : ∀ m ∈ L, ∀ x, e (σ.ρ m x) = τ.ρ m (e x)) (v : ind a b h σ) :
    ∃ w, ∀ k ∈ maxK n K, indEval h τ k w = e (indEval h σ k v) := by
  apply exists_ind_maxK h τ (fun g => e (indEval h σ g v))
  · intro p hp k _
    rw [indEval_maxK_mul _ _ hp, he _ (proj₂_maxK h hp)]
  · filter_upwards [indEval_smooth h σ v] with g hg k _
    rw [hg k]

lemma ind_equiv_maxK (e : σ ≃ₗ[ℂ] τ)
    (he : ∀ m ∈ L, ∀ x, e (σ.ρ m x) = τ.ρ m (e x)) :
    ∃ f : (ind a b h σ) ≃ₗ[ℂ] ind a b h τ,
      ∀ k ∈ maxK n K, ∀ v, indEval h τ k (f v) = e (indEval h σ k v) := by
  choose f hf using exists_transfer h e he
  have he' : ∀ m ∈ L, ∀ y, e.symm (τ.ρ m y) = σ.ρ m (e.symm y) := by
    intro m hm y
    apply e.injective
    rw [he m hm, e.apply_symm_apply, e.apply_symm_apply]
  choose g hg using exists_transfer h e.symm he'
  let F : (ind a b h σ) ≃ₗ[ℂ] ind a b h τ :=
    { toFun := f
      invFun := g
      left_inv v := by
        apply ind_ext_maxK
        intro k hk; rw [hg _ _ hk, hf _ _ hk, e.symm_apply_apply]
      right_inv w := by
        apply ind_ext_maxK
        intro k hk; rw [hf _ _ hk, hg _ _ hk, e.apply_symm_apply]
      map_add' v w := by
        apply ind_ext_maxK
        intro k hk
        rw [hf _ _ hk, map_add, map_add, map_add, hf _ _ hk, hf _ _ hk]
      map_smul' c v := by
        apply ind_ext_maxK
        intro k hk
        rw [hf _ _ hk, map_smul, map_smul, map_smul, hf _ _ hk, RingHom.id_apply] }
  exact ⟨F, fun k hk v => hf v k hk⟩

end OAI.NumberTheory.Langlands.BZ
