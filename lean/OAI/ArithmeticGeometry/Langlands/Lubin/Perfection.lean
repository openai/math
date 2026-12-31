module

public import OAI.ArithmeticGeometry.Langlands.Lubin.Period
import OAI.NumberTheory.Langlands.BarEval

/-!
# Rigidity at weight zero
-/

open OAI.NumberTheory.Langlands

@[expose] public section
set_option autoImplicit false

noncomputable section
namespace OAI.ArithmeticGeometry.Langlands.Lubin

variable [PeriodRings] [PeriodRingFacts] {p : ℕ} [Fact p.Prime]

local notation "k" => QpBar p
local notation "S" => Cris p

open TensorBase
open scoped TensorProduct

private def emb : BCris p →ₗ[ℚ_[p]] BdR p :=
  (IsScalarTower.toAlgHom ℚ_[p] _ _).toLinearMap

omit [PeriodRingFacts] in
private theorem barEval_emb (σ : Gp p) (x : S) :
    barEval (BdR p) σ (emb.baseChange k x) = eval σ x := by
  induction x using TensorProduct.inductionOn with
  | add _ _ hx hy => rw [map_add, map_add, hx, hy, map_add]
  | tmul _ _ => rfl

theorem eval_ext {x y : S} (h : ∀ σ, eval σ x = eval σ y) : x = y := by
  have hh : emb.baseChange k x = emb.baseChange k y := barEval_ext fun σ =>
    by rw [barEval_emb, barEval_emb]; exact h σ
  apply coeff_ext
  intro L
  suffices emb (coeff L x) = emb (coeff L y) from BCris.injective p this
  rw [← coeff_naturality, ← coeff_naturality, hh]


theorem fundamental {x : S} (hx : OnLine 1 0 x) :
    ∃ c : k, algebraMap _ _ c = x := by
  have h (L) : ∃ c : ℚ_[p], algebraMap _ _ c = coeff L x := by
    apply BCris.constants
    · let F := (BCris.phi p).toLinearEquiv.toLinearMap
      change F _ = _
      rw [← coeff_naturality]
      have e : phi p x = x := by rw [hx.frob, map_one, one_mul]
      exact congrArg (coeff L) e
    · rw [← BdR.mem_fil_zero]
      change emb _ ∈ _
      rw [← coeff_naturality]
      exact mem_baseChange.mp (BdR.mem_fil_baseChange_iff.mpr (fun σ =>
        by rw [barEval_emb]; exact hx.fil _)) L
  let b := Module.Free.chooseBasis ℚ_[p] k
  obtain ⟨s,hs⟩ := (eventually_sum_coeff b x).exists
  choose c hc using fun i => h (b.coord i)
  refine ⟨∑ i ∈ s, c i • b i, ?_⟩
  rw [map_sum]
  refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) hs
  change (c i • b i) ⊗ₜ (1 : BCris p) = _
  rw [TensorProduct.smul_tmul, Algebra.smul_def, mul_one, hc]

end OAI.ArithmeticGeometry.Langlands.Lubin

end
end

/-!
# Rigidity and perfection of periods
-/

@[expose] public section
set_option autoImplicit false

noncomputable section
namespace OAI.ArithmeticGeometry.Langlands.Lubin

variable [PeriodRings] [PeriodRingFacts] {p : ℕ} [Fact p.Prime]
  {a b : QpBar p} {w z : Gp p → ℤ} {x y : Cris p}

local notation "k" => QpBar p
local notation "S" => Cris p

theorem Perfect.rigid (hx : Perfect a w x) (hy : OnLine a w y) (ha : a ≠ 0) :
    ∃ c, algebraMap k S c * x = y := by
  obtain ⟨t,ht,e⟩ := hx.dual
  have : OnLine 1 0 (y*t) := by
    simpa only [mul_inv_cancel₀ ha, add_neg_cancel] using hy.mul ht
  obtain ⟨c,hc⟩ := fundamental this
  exact ⟨c, by rw [hc, mul_assoc, mul_comm t x, e, mul_one]⟩

theorem Perfect.rigid_perfect (hx : Perfect a w x) (hy : OnLine a w y)
    (ha : a ≠ 0) (hne : y ≠ 0) :
    Perfect a w y := by
  obtain ⟨c, rfl⟩ := Perfect.rigid hx hy ha
  have hc : c ≠ 0 := fun h => hne (by rw [h, map_zero, zero_mul])
  have h : Perfect 1 0 (algebraMap k S c) :=
    ⟨onLine_scalar _, algebraMap _ _ c⁻¹,
      by simpa using onLine_scalar (p := p) c⁻¹,
      by rw [← map_mul, mul_inv_cancel₀ hc, map_one]⟩
  simpa only [one_mul, zero_add] using h.mul hx

variable [Lang.HasModels]

theorem perfect_weight_one (h : OnLine a 1 x) (hne : x ≠ 0) (ha : ‖a‖ = ‖(p : k)‖) :
    Perfect a 1 x := by
  have hp : (p : k) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hunit : ‖a / p‖ = 1 := by rw [norm_div, ha, div_self (norm_ne_zero_iff.mpr hp)]
  obtain ⟨y,hy,-⟩ := exists_unram _ hunit
  have ht := hy.mul perfect_t
  rw [div_mul_cancel₀ _ hp, zero_add] at ht
  exact Perfect.rigid_perfect ht h
    (norm_ne_zero_iff.mp <| ha.symm ▸ norm_ne_zero_iff.mpr hp) hne

theorem perfect_all {ι : Type*} [Fintype ι] {a : ι → k} {w : ι → Gp p → ℤ}
    {x : ι → S} (h : ∀ i, OnLine (a i) (w i) (x i))
    (hne : ∏ i, x i ≠ 0)
    (ha : ‖∏ i, a i‖ = ‖(p : k)‖) (hw : ∑ i, w i = 1)
    (i) : Perfect (a i) (w i) (x i) := by
  classical
  let s := Finset.univ.erase i
  have hs : i ∉ s := Finset.notMem_erase _ _
  have he : Finset.univ = insert i s := (Finset.insert_erase (Finset.mem_univ _)).symm
  have hp : Perfect (∏ j, a j) (∑ j, w j) (∏ j, x j) := by
    rw [hw]
    exact perfect_weight_one (hw ▸ OnLine.prod (fun j _ => h j)) hne ha
  have hn : ∏ j, a j ≠ 0 :=
    norm_ne_zero_iff.mp <| by rw [ha]; exact norm_ne_zero_iff.mpr (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
  rw [he, Finset.prod_insert hs, Finset.sum_insert hs, Finset.prod_insert hs] at hp
  rw [he, Finset.prod_insert hs] at hn
  exact (h i).of_mul (OnLine.prod (fun j _ => h j)) (right_ne_zero_of_mul hn) hp

omit [PeriodRingFacts] [Lang.HasModels] in
instance : Nontrivial (Cris p) := (eval (p := p) 1).domain_nontrivial

omit [PeriodRingFacts] [Lang.HasModels] in
theorem scalar_injective (hx : Perfect a w x) {r s : k}
    (e : algebraMap k S r * x = algebraMap k S s * x) : r = s :=
  (algebraMap k S).injective (hx.isUnit.mul_right_cancel e)


omit [Lang.HasModels] in
theorem Perfect.character {G : Type*} [Monoid G] [TopologicalSpace G] (i : G →* Gp p)
    (hi : Continuous i) (hx : Perfect a w x) (ha : a ≠ 0)
    (hw : ∀ g σ, w ((i g)⁻¹ * σ) = w σ) :
    ∃ χ : G →* k, Continuous χ ∧ ∀ g, act (i g) x = algebraMap k S (χ g) * x := by
  choose c hc using fun g => Perfect.rigid hx
    (hx.toOnLine.act_of _ (hw g)) ha
  let χ : G →* k := {
    toFun := c
    map_one' := scalar_injective hx (by rw [hc, map_one, act_one, map_one, one_mul])
    map_mul' g h := scalar_injective hx (by
      rw [hc, map_mul, act_mul, ← hc h, map_mul, AlgHom.commutes, ← hc g,
        ← mul_assoc, map_mul, mul_comm (algebraMap _ _ (c h))])
  }
  refine ⟨χ, ?_, fun g => (hc g).symm⟩
  obtain ⟨L,hL,hcL⟩ := exists_projection (p := p)
  obtain ⟨z,hz⟩ := isUnit_iff_exists_inv.mp hx.isUnit
  have e (g) : L (z * act (i g) x) = χ g := by
    rw [← hc, mul_comm z, mul_assoc, hz, mul_one, hL]
    rfl
  simpa only [Function.comp_def, e] using (hcL z x).comp hi

open AbsGal

/-- At a positive-power Frobenius, the ratio of two period characters is read
from the ratio of their φ-eigenvalues. -/
theorem Perfect.compare (hx : Perfect a w x) (hy : Perfect b w y)
    (ha : a ≠ 0) (hn : ‖a‖ = ‖b‖) (g : Gp p) (n : ℕ)
    (hg : degree ℚ_[p] g = degree ℚ_[p] (aFrob ℚ_[p] ^ n)) (r s : k)
    (hx' : act g x = algebraMap k S r * x) (hy' : act g y = algebraMap k S s * y) :
    s = r * (b/a)^n := by
  have hnorm : ‖b/a‖ = 1 := by rw [norm_div, ← hn, div_self (norm_ne_zero_iff.mpr ha)]
  have hb : b ≠ 0 := norm_ne_zero_iff.mp (hn ▸ norm_ne_zero_iff.mpr ha)
  obtain ⟨u,hu,eu⟩ := exists_unram _ hnorm
  have ht := hu.mul hx
  rw [div_mul_cancel₀ _ ha, zero_add] at ht
  obtain ⟨c,rfl⟩ := Perfect.rigid ht hy.toOnLine hb
  apply scalar_injective hy
  rw [← hy', map_mul, map_mul, map_mul, AlgHom.commutes, hx', eu g n hg]
  ac_rfl

end OAI.ArithmeticGeometry.Langlands.Lubin
