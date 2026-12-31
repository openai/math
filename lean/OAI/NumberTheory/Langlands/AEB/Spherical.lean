module

public import OAI.NumberTheory.Langlands.AEB.Dictionary
public import OAI.NumberTheory.Langlands.AEB.API
public import OAI.NumberTheory.Langlands.Flath
public import OAI.NumberTheory.Langlands.SatakeLaw
import OAI.NumberTheory.Langlands.AEB.Model
import OAI.NumberTheory.Langlands.HilbRep.HilbRepAverage
import OAI.NumberTheory.Langlands.FlathBasic
import OAI.NumberTheory.Langlands.Satake.LawProof
import OAI.NumberTheory.Langlands.FinPlace.Residue
import OAI.NumberTheory.Langlands.LocalFieldModulus
import OAI.NumberTheory.Langlands.MGL.Maps
import OAI.NumberTheory.Langlands.MGL.Arch
import OAI.NumberTheory.Langlands.MaxK

/-!
# Spherical places and parameters in HC models

Fixed vectors: use density and averaging (finite orbit at finite places).
Eigenvalues: use local spherical law and separation by local projections,
and the determinant for the twist. Uniqueness by the elementary symmetric polynomials.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.AEB

open Extensions

set_option autoImplicit false

open Filter Topology MGL

variable {n : ℕ} {F : Type} [Field F] [NumberField F]
  {K : Subgroup (ArchGL n F)} {W : Submodule ℂ (MGL n (Adele F) → ℂ)}
  {π : UCusp F n} {s : ℂ}

variable (π) (v : FinPlace F)

private abbrev fixed : Submodule ℂ π.rep :=
  (π.rep.comp (single v.toPlace) (MGL.continuous_single v.toPlace)).fixed (maxK n v.Comp)

private lemma spherical_iff [HasFlath] : (π.loc v).Spherical ↔ fixed π v ≠ ⊥ :=
  π.base.fixed_loc_ne_bot_iff v _

private lemma unramified_iff (r : CuspRealization π.rep) (x : π.rep.ASmooth) :
    Unramified (twist s (r.form x)) v ↔ π.rep.aVal x ∈ fixed π v := by
  change _ ↔ ∀ k ∈ maxK n v.Comp, π.rep.ρ (single v.toPlace k) _ = _
  refine forall_congr' fun k => forall_congr' fun hk => ?_
  rw [right_twist, right_form, nu_apply, detNorm_single, detNorm_of_mem_maxK hk,
    Complex.ofReal_one, Complex.one_cpow, one_smul, (twist_injective s).eq_iff,
    r.form_injective.eq_iff, ← π.rep.aVal_aρ, π.rep.aVal_injective.eq_iff]

private lemma arch_small (k : MGL n v.Comp) : arch (single v.toPlace k) = 1 := by
  funext w
  rw [arch_apply, eval_single_of_ne (by simp)]
  rfl

private lemma witness [HaveHC n F] (hK : MaxCompact K) (hf : fixed π v ≠ ⊥) :
    ∃ z ∈ fin K π.rep, z ≠ 0 ∧ π.rep.aVal z ∈ fixed π v := by
  let τ := π.rep.comp (single v.toPlace) (MGL.continuous_single v.toPlace)
  let J := maxK n v.Comp
  let σ := τ.res J
  have : ∃ x : fin K π.rep, σ.avg (inc x) ≠ 0 := by
    obtain ⟨y, hy, hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hf
    by_contra! hz
    apply hn
    rw [← τ.avg_of_mem_fixed J hy]
    exact (HaveHC.dense hK π.base).induction_on y
      (isClosed_eq σ.avg.continuous continuous_const) hz
  obtain ⟨x, hx⟩ := this
  let y := σ.avg (inc x)

  -- Finite vectors give locally constant orbit maps at this place,
  -- so the compact orbit is finite; the average stays in its span.
  let f (k : J) := σ.ρ k (inc x)
  have h1 : ∀ᶠ k : J in 𝓝 1, f k = inc x := by
    let e (k : J) : FinGL n F := ⟨single v.toPlace k.val, mem_finGL_iff_arch.mpr (arch_small v k.val)⟩
    have hc : Continuous e :=
      ((MGL.continuous_single v.toPlace).comp continuous_subtype_val).subtype_mk _
    have he : e 1 = 1 := Subtype.ext (map_one (single v.toPlace))
    have ht := hc.tendsto 1
    rw [he] at ht
    exact ht.eventually (π.rep.mem_aSub.mp x.val.property)

  have hl : IsLocallyConstant f := (IsLocallyConstant.iff_eventually_eq _).mpr fun k => by
    have ht : Tendsto (fun j : J => k⁻¹ * j) (𝓝 k) (𝓝 1) := by
      have hc : Continuous fun j => k⁻¹ * j := continuous_const.mul continuous_id'
      simpa only [inv_mul_cancel] using hc.tendsto k
    filter_upwards [ht.eventually h1] with j hj
    change σ.ρ (k⁻¹ * j) _ = _ at hj
    simpa only [← σ.ρ_mul, mul_inv_cancel_left] using congrArg (σ.ρ k) hj
  let S := Submodule.span ℂ (Set.range f)
  have : FiniteDimensional ℂ S := FiniteDimensional.span_of_finite _ hl.range_finite
  have hy : y ∈ S :=
    σ.avg_mem S.closed_of_finiteDimensional
      fun k => Submodule.subset_span ⟨k, rfl⟩
  have le : S ≤ (inc (K := K) (σ := π.rep)).range := Submodule.span_le.mpr (by
    rintro _ ⟨k, rfl⟩
    let g := single v.toPlace k.val
    have hg : arch g ∈ K := (arch_small v k.val).symm ▸ K.one_mem
    exact ⟨⟨π.rep.aρ g x.val, (HaveHC.simple hK π.base).stable (.rt g hg) x.property⟩,
      π.rep.aVal_aρ g _⟩)
  obtain ⟨z, hz⟩ := le hy
  change π.rep.aVal z.val = y at hz
  exact ⟨z.val, z.property, fun h => hx (hz.symm.trans (by rw [h, map_zero])),
    hz.symm ▸ τ.avg_mem_fixed J _⟩

variable {π} {v} in
public lemma Model.spherical [HasFlath] [HaveHC n F] (hK : MaxCompact K)
    (h : Model K W π s) :
    Spherical W v ↔ (π.loc v).Spherical := by
  rw [spherical_iff]
  obtain ⟨r, rfl⟩ := h
  have hn (x) : twist s (r.form x) ≠ 0 ↔ x ≠ 0 := by
    rw [map_ne_zero_iff _ (twist_injective s), map_ne_zero_iff _ r.form_injective]
  constructor
  · rintro ⟨_, ⟨_, ⟨x, _, rfl⟩, rfl⟩, hx, hf⟩ hz
    rw [unramified_iff] at hf
    exact (map_ne_zero_iff _ π.rep.aVal_injective).mpr ((hn x).mp hx) (hz.le hf)
  · intro hf
    obtain ⟨x, hx, h0, hy⟩ := witness π v hK hf
    exact ⟨_, ⟨_, ⟨x, hx, rfl⟩, rfl⟩, (hn x).mpr h0, (unramified_iff ..).mpr hy⟩

/-! ### Eigenvalues -/

open Satake

private lemma detNorm_rep {r : ℕ} (c : Cell n v.Comp r) :
    detNorm c.rep = (v.q : ℝ)⁻¹ ^ r := by
  have h : RightK (fun g : MGL n v.Comp => detNorm g) := fun g k hk => by
    dsimp only
    rw [map_mul, detNorm_of_mem_maxK hk, mul_one]
  obtain ⟨p, rfl⟩ := param.surjective c
  have he := h.eq_of_lattice ((param p).colLattice_rep.trans (lattice_triangular p).symm)
  rw [he, triangular, map_mul, detNorm_of_mem_maxK (echU_mem_maxK p), one_mul]
  change (modulus v.Comp (det (Satake.step v.Comp p.1.val)) : ℝ) = _
  rw [det_step, mem_subsets.mp p.1.property, Units.val_pow_eq_pow_val, map_pow,
    NNReal.coe_pow, coe_modulus_uniformizer, v.resCard_comp]

private lemma nu_rep {r : ℕ} (c : Cell n v.Comp r) :
    nu s (single v.toPlace c.rep) = ((v.q : ℂ) ^ (-s)) ^ r := by
  rw [nu_apply, detNorm_single, detNorm_rep, Complex.ofReal_pow, Complex.ofReal_inv,
    Complex.ofReal_natCast, inv_pow, Complex.inv_cpow, ← Complex.cpow_neg,
    ← Complex.natCast_cpow_natCast_mul, Complex.cpow_nat_mul]
  rw [← Nat.cast_pow, Complex.natCast_arg]
  exact Real.pi_pos.ne

private lemma hecke_smooth [HasFlath] [Law] (hv : (π.loc v).Spherical)
    (r : ℕ) (hr : r ≤ n) (x : π.rep.ASmooth) (hf : π.rep.aVal x ∈ fixed π v) :
    ∑ c : Cell n v.Comp r, π.rep.aρ (single v.toPlace c.rep) x =
      eigen n v.Comp (π.satake v) r • x := by
  apply π.rep.aVal_injective
  rw [map_sum, map_smul]
  simp only [HilbRep.aVal_aρ]
  by_contra h
  obtain ⟨L, hL, hn⟩ := π.base.exists_loc_intertwiner v (sub_ne_zero.mpr h)
  have hx : L (π.rep.aVal x) ∈ (π.loc v).rep.fixed (maxK n v.Comp) :=
    fun g hg => (hL g _).symm.trans (congrArg L (hf g hg))
  apply hn
  rw [map_sub, map_sum, map_smul, sub_eq_zero]
  exact (Finset.sum_congr rfl fun c _ => hL c.rep _).trans (hv.laws.hasSatake.hecke r hr hx)

variable {π} {v}

private lemma parameters_unique (h : Spherical W v) {a b : Multiset ℂ}
    (ha : HasParameters W v a) (hb : HasParameters W v b) : a = b := by
  obtain ⟨f, hf, hn, hv⟩ := h
  exact ext_eigen (K := v.Comp) ha.card hb.card fun r hr =>
    smul_left_injective ℂ hn ((ha.hecke r hr f hf hv).symm.trans (hb.hecke r hr f hf hv))

public lemma Model.parameters [HaveHC n F] [HasFlath] [Law] (hK : MaxCompact K)
    (h : Model K W π s) (hv : Spherical W v) (roots : Multiset ℂ) :
    HasParameters W v roots ↔ roots = (π.satake v).map ((v.q : ℂ) ^ (-s) * ·) := by
  let z := (v.q : ℂ) ^ (-s)
  let a := (π.satake v).map (z * ·)
  suffices ha : HasParameters W v a from
    ⟨fun hb => parameters_unique hv hb ha, fun he => he.symm ▸ ha⟩
  have hs := (h.spherical hK).mp hv
  obtain ⟨p, rfl⟩ := h
  refine ⟨(Multiset.card_map ..).trans hs.laws.card, ?_⟩
  rintro r hr _ ⟨_, ⟨x, _, rfl⟩, rfl⟩ hx
  rw [unramified_iff] at hx
  simp only [right_twist, nu_rep, right_form, ← Finset.smul_sum, ← map_sum]
  rw [hecke_smooth π v hs r hr x hx, map_smul, map_smul, smul_smul]
  dsimp only [eigen, a]
  rw [Multiset.esymm_map_mul, mul_left_comm (z ^ r)]

end OAI.NumberTheory.Langlands.AEB
