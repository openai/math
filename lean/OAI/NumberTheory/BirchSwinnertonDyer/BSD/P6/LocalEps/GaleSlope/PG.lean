module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.GaleSlope.Fan
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.Kit
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.Functor
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.GaleTwo.Two
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FieldFactor
import Mathlib.NumberTheory.Padics.Hensel

/-! # Eligibility in potentially good reduction -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.GaleSlope

open Common Common.Hodge
open Module Filter Topology
variable {p : Nat.Primes}


open Polynomial

private lemma supersingular {a : ℤ} (hd : (p : ℤ) ∣ a)
    (h : a^2 ≤ 4 * (p : ℤ)) :
    a = 0 ∨ a^2 = 2 * (p : ℤ) ∨ a^2 = 3 * (p : ℤ) := by
  obtain ⟨k,rfl⟩ := hd
  have hp := p.property
  have hp2 : (2:ℤ) ≤ p := by exact_mod_cast hp.two_le
  rw [mul_pow, sq (p:ℤ), mul_assoc, mul_comm 4, mul_le_mul_iff_right₀ (by omega)] at h
  have hk : -1 ≤ k ∧ k ≤ 1 := by
    have hz := (mul_le_mul_of_nonneg_right hp2 (sq_nonneg k)).trans h
    constructor <;> nlinarith
  by_cases hz : k = 0
  · left; simp [hz]
  have hk' : k^2 = 1 := by obtain ⟨h1,h2⟩ := hk; interval_cases k <;> simp_all
  rw [hk', mul_one] at h
  right
  rw [mul_pow, hk', mul_one]
  generalize (p : ℕ) = n at *
  have : n ≤ 4 := by omega
  interval_cases n <;> norm_num at *
  exact (by decide : ¬Nat.Prime 4) hp


private lemma ordinary {a : ℤ} (hd : ¬ (p : ℤ) ∣ a) :
    ∃ b c : ℚ_[p], b+c=a ∧ b*c=p ∧ ∀ m : ℕ, 0 < m → b^m ≠ c^m := by
  let F : ℤ_[p][X] := X^2 - C (a : ℤ_[p]) * X + C (p : ℤ_[p])
  have ha : ‖(a : ℤ_[p])‖ = 1 :=
    le_antisymm (a : ℤ_[p]).property (not_lt.mp fun h =>
      hd ((PadicInt.norm_int_lt_one_iff_dvd a).mp h))
  have hdF : ‖aeval (0 : ℤ_[p]) (derivative F)‖ = 1 := by simp [F, ha]
  have hF : ‖aeval (0 : ℤ_[p]) F‖ < ‖aeval (0 : ℤ_[p]) (derivative F)‖^2 := by
    rw [hdF, one_pow]
    simpa [F,PadicInt.norm_def] using (Padic.norm_p_lt_one (p := p))
  obtain ⟨x,hx,hx',_⟩ := hensels_lemma hF
  simp only [F, map_add, map_sub, map_mul, map_pow, aeval_X, aeval_C, Algebra.algebraMap_self,
    RingHom.id_apply] at hx
  rw [hdF, sub_zero] at hx'
  let y : ℤ_[p] := a-x
  have hy : ‖y‖ = 1 := by
    unfold y
    rw [sub_eq_add_neg, PadicInt.norm_add_eq_max_of_ne, ha, norm_neg, max_eq_left hx'.le]
    rw [ha, norm_neg]; exact hx'.ne'
  have hm : x*y=p := by unfold y; linear_combination -hx
  refine ⟨x,y, by simp [y], by rw [← PadicInt.coe_mul, hm, PadicInt.coe_natCast], fun m hm' => ?_⟩
  exact ne_of_apply_ne norm (by
    rw [norm_pow, norm_pow]
    change ‖x‖^m ≠ ‖y‖^m
    exact (pow_lt_pow_left₀ (hy.symm ▸ hx') (norm_nonneg _) hm'.ne').ne)

variable {V : CRep ℚ_[p] (Gp p)} [Module.Finite ℚ_[p] V]

private abbrev wind (V : CRep ℚ_[p] (Gp p)) [Module.Finite ℚ_[p] V] :=
  Air.weil p V (WeilP.frob p)

/-- A power of wind centralizes the Galois action. -/
private lemma central :
    ∃ m : ℕ, 0 < m ∧ ∀ (g : Gp p) x,
      (wind V ^ m) (Air.gal p V g x) = Air.gal p V g ((wind V ^ m) x) := by
  let b := finBasis (Snow p) (Air p V)
  obtain ⟨M,hM⟩ := GalAbs.exists_quotient_ker_subset
    (eventually_all.mpr (fun i => Air.smooth (b i)))
  let q := GalAbs.quotient M.val
  let m := orderOf (q (WeilP.frob p).gal)
  let w := WeilP.frob p ^ m
  have hw : q w.gal = 1 := by rw [WeilP.gal_pow, map_pow]; exact pow_orderOf_eq_one _
  refine ⟨m,orderOf_pos _,fun g x => ?_⟩
  have hw' : q (g⁻¹ * w.gal * g) = 1 := by
    rw [map_mul, map_mul, hw, mul_one, ← map_mul, inv_mul_cancel, map_one]
  unfold wind
  rw [← map_pow]
  change Air.weil p V w _ = Air.gal p V g (Air.weil p V w x)
  have hi (i) : Air.weil p V w (Air.gal p V g (b i)) =
      Air.gal p V g (Air.weil p V w (b i)) := by
    have hi' : Air.gal p V w.gal (Air.gal p V g (b i)) = Air.gal p V g (b i) := by
      rw [← End.mul_apply, ← map_mul, show w.gal * g = g * (g⁻¹ * w.gal * g) by group,
        map_mul, End.mul_apply, show Air.gal p V (g⁻¹ * w.gal * g) (b i) = _ from hM hw' i]
    rw [Air.weil_apply, Air.gal_zpow_phi, hi', Air.weil_apply, Air.gal_zpow_phi w.gal,
      show Air.gal p V w.gal (b i) = _ from hM hw i, Air.gal_zpow_phi]
  rw [← b.sum_repr x]
  simp only [map_sum, Air.gal_smul, map_smul, hi]

private def line (m : ℕ)
    (h : ∀ g x, (wind V ^ m) (Air.gal p V g x) = Air.gal p V g ((wind V ^ m) x))
    (a : ℚ_[p]) (ha : a ≠ 0) : Leaf V m where
  D := (wind V ^ m).eigenspace (algebraMap _ _ a)
  gal_mem g := by
    intro x hx
    rw [SetLike.mem_coe, End.mem_eigenspace_iff, IsScalarTower.algebraMap_smul] at hx ⊢
    rw [h,hx,map_smul]
  phi_mem := by
    intro x hx
    rw [SetLike.mem_coe, End.mem_eigenspace_iff, IsScalarTower.algebraMap_smul] at hx ⊢
    unfold wind at hx ⊢
    rw [← map_pow, Air.weil_phi, map_pow, hx, map_smul]
  wind_mem := by
    intro x hx
    rw [SetLike.mem_coe, End.mem_eigenspace_iff] at hx ⊢
    change (wind V ^ m) (wind V x) = _ • wind V x
    rw [← End.mul_apply, ← pow_succ, pow_succ', End.mul_apply, hx, map_smul]
  a := a
  ne := ha
  scalar x hx := by
    simpa only [IsScalarTower.algebraMap_smul] using (End.mem_eigenspace_iff.mp hx)

private lemma joint {k W : Type} [Field k] [AddCommGroup W] [Module k W] [FiniteDimensional k W]
    (hd : finrank k W = 2) (f : End k W) {x y : k} (hx : f.HasEigenvalue x) (hy : f.HasEigenvalue y)
    (h : x ≠ y) : IsCompl (f.eigenspace x) (f.eigenspace y) := by
  have hdj := f.eigenspaces_iSupIndep.pairwiseDisjoint h
  refine ⟨hdj, codisjoint_iff_le_sup.mpr ?_⟩
  rw [top_le_iff]
  apply Submodule.eq_top_of_finrank_eq
  apply le_antisymm (Submodule.finrank_le _)
  have hpos (z) (hz : f.HasEigenvalue z) : 1 ≤ finrank k (f.eigenspace z) := by
    rw [Nat.one_le_iff_ne_zero, Ne, Submodule.finrank_eq_zero]
    exact End.hasEigenvalue_iff.mp hz
  have hdim := (f.eigenspace x).finrank_sup_add_finrank_inf_eq (f.eigenspace y)
  rw [hdj.eq_bot, finrank_bot, add_zero] at hdim
  rw [hdim, hd]
  exact add_le_add (hpos _ hx) (hpos _ hy)

private lemma via_roots (hd : finrank (Snow p) (Air p V) = 2) (hp : IsPCris p V)
    (b c : ℚ_[p]) (hb : b ≠ 0) (hc : c ≠ 0) (hne : ∀ m : ℕ, 0 < m → b^m ≠ c^m)
    (hx : (wind V).HasEigenvalue (algebraMap _ _ b)) (hy : (wind V).HasEigenvalue (algebraMap _ _ c)) :
    Eligible V := by
  obtain ⟨m,hm,h⟩ := central (V := V)

  refine ⟨hp, m, hm, ⟨{
    ι := Bool
    l := fun
      | false => line m h (b^m) (pow_ne_zero _ hb)
      | true => line m h (c^m) (pow_ne_zero _ hc)
    decmp := ?_ }⟩⟩
  apply (DirectSum.isInternal_submodule_iff_isCompl _ (show false ≠ true by decide)
    (by ext i; cases i <;> simp)).mpr
  apply joint hd
  · rw [map_pow]; exact hx.pow _
  · rw [map_pow]; exact hy.pow _
  · exact (algebraMap _ (Snow p)).injective.ne (hne _ hm)

private lemma multiple {R : Type} [CommRing R] (x y a : R)
    (h : a = 0 ∨ a^2 = 2*y ∨ a^2 = 3*y) :
    ∃ n : ℕ, 0 < n ∧ x^2 - a*x + y ∣ x^(2*n) + y^n := by
  rcases h with rfl|h|h
  · exact ⟨1, by decide, by simp⟩
  · refine ⟨2, by decide, x^2 + a*x + y, ?_⟩
    linear_combination x^2 * h
  · refine ⟨3, by decide, (x^2 + a*x + y)*(x^2+y), ?_⟩
    linear_combination x^2 * (x^2+y) * h

private lemma from_trace (hd : finrank (Snow p) (Air p V) = 2) (hp : IsPCris p V)
    (a : ℤ)
    (he : (wind V).charpoly = X^2 - C (a : Snow p)*X + C (p : Snow p))
    (h : a^2 ≤ 4 * (p : ℤ)) : Eligible V := by
  have hp' : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr p.property.ne_zero
  by_cases ht : (p : ℤ) ∣ a
  · let t := C (a : Snow p)
    let q := C (p : Snow p)
    have hdj : t = 0 ∨ t^2 = 2*q ∨ t^2 = 3*q := by
      let f := (C (R := Snow p)).comp (Int.castRingHom _)
      rcases supersingular ht h with rfl|e|e
      · left; simp [t]
      · right; left; simpa [t,q] using congrArg f e
      · right; right; simpa [t,q] using congrArg f e
    obtain ⟨n,hn,r,hr⟩ := multiple X q t hdj
    unfold q t at hr
    rw [← he] at hr
    have hc := congrArg (aeval (wind V)) hr
    rw [map_mul, LinearMap.aeval_self_charpoly, zero_mul, map_add, map_pow, aeval_X, map_pow,
      aeval_C, ← map_pow _ _ n, add_eq_zero_iff_eq_neg, ← map_neg] at hc
    apply Eligible.of_scalar hp (show 0 < 2*n by omega) (-(p : ℚ_[p])^n)
      (neg_ne_zero.mpr (pow_ne_zero _ hp'))
    intro x
    change (wind V ^ (2*n)) x = _
    rw [hc, Module.algebraMap_end_apply,
      ← IsScalarTower.algebraMap_smul (Snow p) (-(p : ℚ_[p])^n),
      map_neg, map_pow, map_natCast]
  · obtain ⟨b,c,h1,h2,h3⟩ := ordinary ht
    have h1' := congrArg (algebraMap _ (Snow p)) h1
    rw [map_add,map_intCast] at h1'
    have h2' := congrArg (algebraMap _ (Snow p)) h2
    rw [map_mul,map_natCast] at h2'
    rw [← h2, mul_ne_zero_iff] at hp'
    apply via_roots hd hp b c hp'.1 hp'.2 h3 <;>
      rw [End.hasEigenvalue_iff_isRoot_charpoly, he, IsRoot.def, eval_add,
        eval_sub, eval_pow, eval_mul, eval_C, eval_X, eval_C, ← h1', ← h2'] <;> ring


theorem Eligible.pg {A : ∀ ℓ : Nat.Primes, CRep ℚ_[ℓ] (Gp p)}
    [∀ ℓ : Nat.Primes, Module.Finite ℚ_[ℓ] (A ℓ)]
    (hd : finrank ℚ_[p] (A p) = 2) (h : PGCase p A) : Eligible (A p) := by
  obtain ⟨a,ht,_,ha⟩ := h.trace (WeilP.frob p)
  rw [WeilP.deg_frob,zpow_one] at ha
  obtain ⟨⟨b,rfl⟩,hb⟩ := ha one_pos
  rw [Rat.cast_intCast] at ht
  have hd' := h.pcris.finrank_eq.trans hd
  apply from_trace hd' h.pcris b
  · rw [wind, GaleTwo.charpoly_two _ hd', ht, h.det, WeilP.deg_frob, zpow_one]
  · exact_mod_cast hb

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.GaleSlope
