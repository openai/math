module

public import OAI.NumberTheory.Langlands.RingHom.Continuous
public import OAI.NumberTheory.Langlands.IndexTower
public import OAI.NumberTheory.Langlands.RingHom.IsGalois.GalRestrict
public import OAI.NumberTheory.Langlands.RingHom.RingNorm

import OAI.NumberTheory.Langlands.RingHom.ExplicitTower
import OAI.NumberTheory.Langlands.LocalFieldModulus
import OAI.NumberTheory.Langlands.ResidueGalSurjective
import OAI.NumberTheory.Langlands.LocalFieldFundamentalIdentity
import OAI.NumberTheory.Langlands.LocalNorm

/-! Frobenius and unramified characters, with explicit embeddings. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.CFT.Local

open Analysis.Langlands Langlands

open Function

variable {K L : Type}
  [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
  [NontriviallyNormedField L] [LocalFld L] [IsUltrametricDist L]
  {f : K →+* L}

def FrobPow (g : f.Gal) (n : ℕ) : Prop :=
  ∀ x : L, ‖x‖ ≤ 1 → ‖g x - x ^ (resCard K ^ n)‖ < 1

theorem ef (cf : Continuous f) : ramIndex K L * resDegree K L = f.degree := by
  let := normedAlgebraOfIsometry f (f.isometry_of_continuous_local cf)
  exact ramIndex_mul_resDegree _ _

theorem resCard_eq (cf : Continuous f) : resCard L = resCard K ^ resDegree K L := by
  let := normedAlgebraOfIsometry f (f.isometry_of_continuous_local cf)
  exact resCard_eq_pow _ _

open IsLocalRing FiniteField in
/-- Frobenius exists and generates the cyclic residue quotient. -/
private theorem model (cf : Continuous f) (hf : f.IsGalois) :
    ∃ (T : Type) (_ : Group T) (π : f.Gal →* T) (t : T),
      Surjective π ∧ Nat.card T = resDegree K L ∧
      (∀ x : T, ∃ n : ℕ, x = t ^ n) ∧
      ∀ g n, FrobPow g n ↔ π g = t ^ n := by
  let := normedAlgebraOfIsometry f (f.isometry_of_continuous_local cf)
  let : IsGalois K L := hf
  let := Fintype.ofFinite (resField K)
  refine ⟨Gal(resField L/resField K), _, (residueGal K L).toMonoidHom,
    frobeniusAlgEquivOfAlgebraic _ _, residueGal_surjective K L,
    by rw [IsGalois.card_aut_eq_finrank, resDegree_eq_finrank], fun x => ?_, fun g n => ?_⟩
  · obtain ⟨n, rfl⟩ := (bijective_frobeniusAlgEquivOfAlgebraic_pow _ _).surjective x
    exact ⟨_, rfl⟩
  · let t := frobeniusAlgEquivOfAlgebraic (resField K) (resField L)
    let σ : Gal(L/K) := g
    have h (x : integers L) :
        residueGal K L σ (residue _ x) = (t ^ n) (residue _ x) ↔
          ‖g x - (x : L) ^ (resCard K ^ n)‖ < 1 := by
      rw [residueGal_residue, AlgEquiv.coe_pow, coe_frobeniusAlgEquivOfAlgebraic_iterate,
        ← Nat.card_eq_fintype_card]
      dsimp only
      rw [← map_pow, ← sub_eq_zero, ← map_sub, residue_eq_zero_iff, integers.mem_maximalIdeal]
      change ‖(integers.gal K L σ x : L) - (x : L) ^ (resCard K ^ n)‖ < 1 ↔ _
      rw [integers.coe_gal]
      rfl
    change _ ↔ residueGal K L σ = t ^ n
    constructor
    · intro hg
      ext x
      obtain ⟨x, rfl⟩ := residue_surjective x
      exact (h x).mpr (hg x x.prop)
    · intro hg x hx
      exact (h ⟨x, hx⟩).mp (by rw [hg])

theorem exists_frob (cf : Continuous f) (hf : f.IsGalois) :
    ∃ g : f.Gal, FrobPow g 1 := by
  obtain ⟨T, _, π, t, surj, _, _, h⟩ := model cf hf
  obtain ⟨g, hg⟩ := surj (t ^ 1)
  exact ⟨g, (h g _).mpr hg⟩

theorem exists_frobPow (cf : Continuous f) (hf : f.IsGalois) (g : f.Gal) :
    ∃ n, FrobPow g n := by
  obtain ⟨T, _, π, t, _, _, gen, h⟩ := model cf hf
  obtain ⟨n, hn⟩ := gen (π g)
  exact ⟨n, (h _ _).mpr hn⟩

theorem FrobPow.eq (cf : Continuous f) (hf : f.IsGalois)
    (h : ramIndex K L = 1)
    {s g : f.Gal} (hs : FrobPow s 1) {n : ℕ} (hg : FrobPow g n) :
    g = s ^ n := by
  obtain ⟨T, _, π, t, surj, hc, _, e⟩ := model cf hf
  have fin := f.finite_of_continuous_local cf
  have := fin.gal
  have bij := (Nat.bijective_iff_surjective_and_card π).mpr
    ⟨surj, by rw [hc, hf.card_gal fin, ← ef cf, h, one_mul]⟩
  exact bij.injective (by rw [(e _ _).mp hg, map_pow, (e _ _).mp hs, pow_one])

theorem FrobPow.gen (cf : Continuous f) (hf : f.IsGalois)
    (h : ramIndex K L = 1)
    {s : f.Gal} (hs : FrobPow s 1) (g : f.Gal) :
    g ∈ Subgroup.zpowers s := by
  obtain ⟨n, hg⟩ := exists_frobPow cf hf g
  exact ⟨n, by dsimp only; rw [zpow_natCast, ← FrobPow.eq cf hf h hs hg]⟩

theorem ramIndex_one_iff (cf : Continuous f) (hf : f.IsGalois) :
    ramIndex K L = 1 ↔ ∀ g : f.Gal, FrobPow g 0 → g = 1 := by
  constructor
  · intro h g hg
    obtain ⟨s, hs⟩ := exists_frob cf hf
    rw [FrobPow.eq cf hf h hs hg, pow_zero]
  · intro h
    obtain ⟨T, _, π, t, surj, hc, _, e⟩ := model cf hf
    have inj : Injective π := (injective_iff_map_eq_one π).mpr fun g hg =>
      h g ((e _ 0).mpr (by rw [pow_zero, hg]))
    have fin := f.finite_of_continuous_local cf
    have he := (Nat.card_congr (Equiv.ofBijective π ⟨inj, surj⟩)).trans hc
    rw [hf.card_gal fin] at he
    exact Nat.eq_of_mul_eq_mul_right (show 0 < resDegree K L by rw [← he]; exact fin.degree_pos)
      (by rw [ef cf, one_mul, he])

variable {X : Type*} [Group X]

/-- Unramified with given eigenvalue at arithmetic Frobenius. -/
def UR (χ : f.Gal →* X) (z : X) : Prop :=
  ∀ g n, FrobPow g n → χ g = z ^ n

theorem UR.unique (cf : Continuous f) (hf : f.IsGalois)
    {χ ψ : f.Gal →* X} {z} (h : UR χ z) (k : UR ψ z) :
    χ = ψ := by
  ext g
  obtain ⟨n, hg⟩ := exists_frobPow cf hf g
  rw [h g n hg, k g n hg]

theorem UR.pow (cf : Continuous f) (hf : f.IsGalois)
    {χ : f.Gal →* X} {z} (h : UR χ z) :
    z ^ f.degree = 1 := by
  obtain ⟨s, hs⟩ := exists_frob cf hf
  have fin := f.finite_of_continuous_local cf
  have he : χ s = z := (h s 1 hs).trans (pow_one z)
  rw [← he, ← map_pow, ← hf.card_gal fin, pow_card_eq_one', map_one]

theorem ur_of_inertia (cf : Continuous f) (hf : f.IsGalois)
    {s : f.Gal} (hs : FrobPow s 1) (χ : f.Gal →* X)
    (h : ∀ g, FrobPow g 0 → χ g = 1) :
    UR χ (χ s) := by
  obtain ⟨T, _, π, t, _, _, _, e⟩ := model cf hf
  intro g n hg
  rw [← map_pow, ← div_eq_one, ← map_div]
  apply h
  rw [e, pow_zero, map_div, map_pow, (e _ _).mp hs, pow_one, (e _ _).mp hg, div_self']

theorem ur_of_one (cf : Continuous f) (hf : f.IsGalois)
    (h : ramIndex K L = 1)
    {s : f.Gal} (hs : FrobPow s 1) (χ : f.Gal →* X) :
    UR χ (χ s) := by
  intro g n hg
  rw [FrobPow.eq cf hf h hs hg, map_pow]

section

variable {K' L' : Type}
  [NontriviallyNormedField K'] [LocalFld K'] [IsUltrametricDist K']
  [NontriviallyNormedField L'] [LocalFld L'] [IsUltrametricDist L']
  (hf : f.IsGalois) (f' : K' →+* L')
  {i : K →+* K'} (ci : Continuous i)
  {j : L →+* L'} (cj : Continuous j)
  (sq : j.comp f = f'.comp i)

omit [IsUltrametricDist L] [IsUltrametricDist L']
include ci cj

theorem FrobPow.restrict {g : f'.Gal} {n : ℕ} (hg : FrobPow g n) :
    FrobPow (hf.restrict f' i j sq g) (resDegree K K' * n) := by
  have he (x : L) : ‖j x‖ = ‖x‖ :=
    (j.isometry_of_continuous_local cj).norm_map_of_map_zero (map_zero j) x
  intro x hx
  rw [pow_mul, ← resCard_eq ci, ← he, map_sub, map_pow, hf.map_restrict]
  exact hg _ (by rwa [he])

theorem UR.restrict {χ : f.Gal →* X} {z} (h : UR χ z) :
    UR (χ.comp (hf.restrict f' i j sq)) (z ^ resDegree K K') := by
  intro g n hg
  rw [MonoidHom.comp_apply, ← pow_mul]
  exact h _ _ (hg.restrict hf f' ci cj sq)

end

theorem ord_map (cf : Continuous f) (x : K) :
    ordInt (f x) = ramIndex K L * ordInt x := by
  let := normedAlgebraOfIsometry f (f.isometry_of_continuous_local cf)
  exact ordInt_algebraMap _ _ _

theorem ord_normUnits (cf : Continuous f) (x : Lˣ) :
    ordInt (f.normUnits x : K) = resDegree K L * ordInt (x : L) := by
  have h := f.modulus_algebraNorm (f.isometry_of_continuous_local cf) x
  rw [← RingHom.normUnits_val, ← NNReal.coe_inj, coe_modulus_eq_zpow (Units.ne_zero _),
    coe_modulus_eq_zpow x.ne_zero, resCard_eq cf, Nat.cast_pow, ← zpow_natCast,
    ← zpow_mul, mul_neg] at h
  have hq : 1 < (resCard K : ℝ) := by exact_mod_cast one_lt_resCard K
  exact neg_injective ((zpow_right_strictMono₀ hq).injective h)

end OAI.NumberTheory.Langlands.CFT.Local
