module

public import OAI.NumberTheory.Langlands.BZ.HopfTheory
public import OAI.NumberTheory.Langlands.Uniformizer
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import OAI.NumberTheory.Langlands.BZ.Cuts
import OAI.NumberTheory.Langlands.BZ.ExponentBasic
import OAI.NumberTheory.Langlands.BZ.Central
import OAI.NumberTheory.Langlands.ProductAdjunction
import OAI.NumberTheory.Langlands.SmRep.Length
import OAI.NumberTheory.Langlands.LocalFieldModulus

/-!
# Further cut calculations

The prefix scalar action on a Jacquet module.

Its spectrum and an annihilator from cut multiplicities. Further,
given a cut, we can replace it by another of the same first slope
giving an embedding. This will be used for Harder–Narasimhan.

Also proper cuts of products of two cuspidals (used for analysis
of a pair, also in rank two).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BZ

open Polynomial

section Central

variable {G : Type} [Group G] [TopologicalSpace G] {π σ : SmRep G}
variable (g : G) (hg : ∀ k, g*k = k*g) (z : ℂ)

private def diffHom (π : SmRep G) (hg : ∀ k, g*k = k*g) (z : ℂ) : π.Hom π :=
  ⟨π.ρ g - z • 1, by
    intro k x
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply, map_sub, map_smul,
      ← SmRep.ρ_mul, hg]⟩

private lemma diffHom_map (f : π.Hom σ) (x : π) :
    f (diffHom g π hg z x) = diffHom g σ hg z (f x) := by
  change f (_ - z • x) = _ - z • f x
  rw [map_sub, map_smul, f.comm]

private lemma central_hasEigenvalue :
    Module.End.HasEigenvalue (π.ρ g) z ↔ ¬ Function.Injective (diffHom g π hg z) := by
  rw [Module.End.hasEigenvalue_iff, Module.End.eigenspace_def, Ne, LinearMap.ker_eq_bot]
  rfl

include hg

lemma hasEigenvalue_of_scalar (hp : π.FiniteLength) (hs : σ.IsSubquotient π)
    (hn : Nontrivial σ) (hz : ∀ x, σ.ρ g x = z • x) :
    Module.End.HasEigenvalue (π.ρ g) z := by
  rw [central_hasEigenvalue g hg]
  intro h
  obtain ⟨τ,i,f,hi,hf⟩ := hs
  have ht := (SmRep.IsSubquotient.of_injective hi).finiteLength hp
  have inj : Function.Injective (diffHom g τ hg z) :=
    fun _ _ he => hi <| h (by rw [← diffHom_map, ← diffHom_map, he])
  obtain ⟨y,hy⟩ := exists_ne (0 : σ)
  obtain ⟨x,rfl⟩ := hf y
  obtain ⟨w,rfl⟩ :=
    ((diffHom g τ hg z).injective_iff_surjective_FL ht ht rfl).mp inj x
  apply hy
  rw [diffHom_map]
  exact sub_eq_zero.mpr (hz _)

lemma exists_scalar_quotient (hp : π.FiniteLength)
    (he : Module.End.HasEigenvalue (π.ρ g) z) :
    ∃ (τ : SmRep G) (f : π.Hom τ), Function.Surjective f ∧ τ.Irred ∧
      ∀ x, τ.ρ g x = z • x := by
  let S := (diffHom g π hg z).range
  have hn : Nontrivial (π.quot S) := by
    rw [S.nontrivial_quot_iff, Ne, SmRep.Hom.range_eq_top,
      ← SmRep.Hom.injective_iff_surjective_FL _ hp hp rfl]
    exact (central_hasEigenvalue g hg z).mp he
  obtain ⟨τ,q,ht,hq⟩ := (S.ses.finiteLength_right hp).exists_irred_quot hn
  let f := q.comp S.proj
  have hf : Function.Surjective f := hq.comp S.ses.surjective
  refine ⟨τ,f,hf,ht,fun y => ?_⟩
  obtain ⟨x,rfl⟩ := hf y
  apply sub_eq_zero.mp
  change diffHom g τ hg z (f x) = 0
  rw [← diffHom_map]
  have : S.proj (diffHom g π hg z x) = 0 := (S.proj_eq_zero _).mpr ⟨x,rfl⟩
  change q (S.proj _) = _
  rw [this, map_zero]

omit hg

private lemma factorsPoly_annihilates (c : ℂ) (v : SmRep.Irr G → ℂ)
    (hv : ∀ a, ∀ x, a.out.ρ g x = v a • x)
    {m} (h : π.HasFactors m) :
    aeval (c • π.ρ g) ((m.map fun a => X - C (c * v a)).prod) = 0 := by
  induction h with
  | zero => exact Subsingleton.elim _ _
  | @one π a hi =>
    rw [Multiset.map_singleton, Multiset.prod_singleton, map_sub, aeval_X, aeval_C]
    obtain ⟨e⟩ := hi
    ext x
    rw [LinearMap.sub_apply, Module.algebraMap_end_apply,
      LinearMap.zero_apply, sub_eq_zero, LinearMap.smul_apply]
    apply e.injective
    rw [map_smul, map_smul, e.comm, hv, smul_smul]
  | @ses π σ τ i f m n h _ _ hm hn =>
    rw [Multiset.map_add, Multiset.prod_add, map_mul]
    ext x
    rw [Module.End.mul_apply]
    obtain ⟨w,hw⟩ := (h.exact (aeval (c • σ.ρ g) ((n.map fun a => X - C (c * v a)).prod) x)).mp
      (by rw [map_aeval_rho, hn]; rfl)
    rw [← hw, ← map_aeval_rho, hm, LinearMap.zero_apply, map_zero]; rfl

end Central

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K] {a b : ℕ}

lemma Irr.norm_central_uniformizer (x : Irr K) :
    ‖(x.central (uniformizer K) : ℂ)‖ = (resCard K : ℝ) ^ (-(x.rank * x.slope)) := by
  rw [LocalChar.norm_apply, coe_modulus_uniformizer, rank_mul_slope,
    Real.inv_rpow (by positivity), Real.rpow_neg (by positivity)]

lemma Irr.slope_eq_of_uniformizer {x y : Irr K} (hr : x.rank = y.rank)
    (he : (x.central (uniformizer K) : ℂ) = (y.central (uniformizer K) : ℂ)) :
    x.slope = y.slope := by
  have h := congrArg norm he
  rw [norm_central_uniformizer, norm_central_uniformizer,
    (Real.strictMono_rpow_of_base_gt_one
      (show (1:ℝ) < resCard K by exact_mod_cast one_lt_resCard K)).injective.eq_iff,
    hr, neg_inj] at h
  rcases Nat.eq_zero_or_pos y.rank with hy|hy
  · rw [eq_one_of_rank_zero (hr.trans hy), eq_one_of_rank_zero hy]
  · exact mul_left_cancel₀ (by positivity : (y.rank : ℝ) ≠ 0) h

section

variable [PairTheory K] {σ : SmRep (MGL a K × MGL b K)} (u : Kˣ)

local notation "s" => ((MGL.scalar (Fin a) u, 1) : MGL a K × MGL b K)

set_option backward.isDefEq.respectTransparency.types false in
lemma pairOf_scalar (hi : σ.Irred) (v : σ) :
    σ.ρ s v = ((pairOf σ).1.central u : ℂ) • v := by
  obtain ⟨e⟩ := isIso_pairOf hi
  apply e.injective
  rw [e.comm, map_smul]
  induction e v using TensorProduct.inductionOn with
  | add _ _ h k => rw [map_add, h, k, smul_add]
  | tmul x y =>
    erw [SmRep.outer_ρ_tmul, Irr.rho_scalar, SmRep.ρ_one,
      TensorProduct.smul_tmul']

lemma aeval_pairs (hs : σ.FiniteLength) (c : ℂ) :
    aeval (c • σ.ρ s)
      (((pairs σ).map fun p => X - C (c * (p.1.central u : ℂ))).prod) = 0 := by
  rw [pairs, Multiset.map_map]
  exact factorsPoly_annihilates s c (fun a => (pairOf a.out).1.central u)
    (fun a => pairOf_scalar u a.irred) hs.hasFactors

lemma hasEigenvalue_pairs (hs : σ.FiniteLength) {p : Irr K × Irr K} (hp : p ∈ pairs σ) :
    Module.End.HasEigenvalue (σ.ρ s) (p.1.central u : ℂ) := by
  obtain ⟨x,hx,rfl⟩ := Multiset.mem_map.mp hp
  exact hasEigenvalue_of_scalar s (comm_prefix_scalar u) _ hs (hs.mem_factors.mp hx)
    x.irred.nontrivial (pairOf_scalar u x.irred)

lemma exists_pair_quotient (hs : σ.FiniteLength) {z : ℂ}
    (he : Module.End.HasEigenvalue (σ.ρ s) z) :
    ∃ (τ : SmRep (MGL a K × MGL b K)) (f : σ.Hom τ), Function.Surjective f ∧ τ.Irred ∧
      ((pairOf τ).1.central u : ℂ) = z := by
  obtain ⟨τ,f,hf,ht,h⟩ := exists_scalar_quotient s (comm_prefix_scalar u) z hs he
  have := ht.nontrivial
  obtain ⟨x,hx⟩ := exists_ne (0 : τ)
  exact ⟨τ,f,hf,ht,smul_left_injective ℂ hx
    ((pairOf_scalar u ht x).symm.trans (h x))⟩

lemma hasEigenvalue_pairs_iff (hs : σ.FiniteLength) (z : ℂ) :
    Module.End.HasEigenvalue (σ.ρ s) z ↔ ∃ p ∈ pairs σ, (p.1.central u : ℂ) = z := by
  constructor
  · intro he
    obtain ⟨τ,_,hf,ht,h⟩ := exists_pair_quotient u hs he
    exact ⟨_,(pairOf_mem_pairs ht hs).mpr (.of_surjective hf),h⟩
  · rintro ⟨_,hp,rfl⟩
    exact hasEigenvalue_pairs u hs hp

end

namespace Irr

variable [LengthTheory K] [PairTheory K] {x y z : Irr K}

lemma eigenvalue_cut (hc : (y,z) ∈ x.cuts) (u : Kˣ) :
    Module.End.HasEigenvalue
      ((jacquet _ _ (rank_cuts hc) x.rep).ρ (MGL.scalar (Fin y.rank) u, 1))
      (y.central u : ℂ) :=
  hasEigenvalue_pairs u (p := (y,z)) (finiteLength_jacquet _ _ _ x.irred.finiteLength)
    ((mem_pairs_jacquet _).mpr ⟨hc,rfl⟩)

set_option backward.isDefEq.respectTransparency.types false in
lemma exists_lies_of_cut (hc : (y,z) ∈ x.cuts) :
    ∃ y' z' : Irr K, y'.rank = y.rank ∧ z'.rank = z.rank ∧
      y'.slope = y.slope ∧ x.Lies [y',z'] := by
  let h := rank_cuts hc
  obtain ⟨τ,f,hf,ht,hu⟩ := exists_pair_quotient (uniformizer K)
    (finiteLength_jacquet _ _ h x.irred.finiteLength) (eigenvalue_cut hc _)
  refine ⟨(pairOf τ).1,(pairOf τ).2,rfl,rfl,slope_eq_of_uniformizer rfl hu,
    lies_pair.mpr (((prod_prodAt h _ _).embeds_iff x).mpr ?_)⟩
  obtain ⟨e⟩ := isIso_pairOf ht
  have hn : e.toHom.comp f ≠ 0 :=
    SmRep.Hom.ne_zero_of_surjective (e.surjective.comp hf)
      ((isIso_pairOf ht).nontrivial_iff.mp ht.nontrivial)
  exact ⟨rfl,(frobenius h).symm (e.toHom.comp f),
    x.irred.injective ((map_ne_zero_iff _ (frobenius h).symm.injective).mpr hn)⟩

end Irr

/-- The multiset of proper cuts (both sides positive rank). -/
def properCuts (m : Multiset (Irr K)) : Multiset (Irr K × Irr K) :=
  (coprod m).filter fun p => 0 < p.1.rank ∧ 0 < p.2.rank

lemma properCuts_mono {m n : Multiset (Irr K)} (h : m ≤ n) : properCuts m ≤ properCuts n :=
  Multiset.filter_le_filter _ (coprod_mono h)

lemma properCuts_add (m n : Multiset (Irr K)) : properCuts (m+n) = properCuts m + properCuts n :=
  by simp [properCuts, coprod_add]

lemma properCuts_zero : properCuts (K := K) 0 = 0 := by simp [properCuts]

namespace Irr

variable {x y z : Irr K}

lemma mem_properCuts : (y,z) ∈ properCuts {x} ↔ (y,z) ∈ x.cuts ∧ 0 < y.rank ∧ 0 < z.rank := by
  simp [properCuts]

lemma properCuts_eq_zero [LengthTheory K] : properCuts {x} = 0 ↔ Cuspidal x.rep := by
  rw [← not_iff_not, not_cuspidal_iff]
  constructor
  · intro h
    obtain ⟨⟨y,z⟩,hp⟩ := Multiset.exists_mem_of_ne_zero h
    exact ⟨y,z,mem_properCuts.mp hp⟩
  · rintro ⟨y,z,h⟩ he
    have := mem_properCuts.mpr h
    rw [he] at this
    simp at this

lemma properCuts_pair [HopfTheory K] (hx : Cuspidal x.rep) (hy : Cuspidal y.rep)
    (px : 0 < x.rank) (py : 0 < y.rank) :
    properCuts (x.cross y) = {(x,y)} + {(y,x)} := by
  let P (p : Irr K × Irr K) := 0 < p.1.rank ∧ 0 < p.2.rank
  have h₁ (m : Multiset (Irr K)) : (m ×ˢ ({1} : Multiset (Irr K))).filter P = 0 := by
    simp [Multiset.filter_eq_nil, P]
  have h₂ (m : Multiset (Irr K)) : (({1} : Multiset (Irr K)) ×ˢ m).filter P = 0 := by
    simp [Multiset.filter_eq_nil, P]
    rintro a b rfl _ h
    simp at h
  change (coprod _).filter P = _
  rw [coprod_cross, cuts_cusp hx px, cuts_cusp hy py, add_box]
  simp only [box_add, box_singleton, cross_one, one_cross, Multiset.product_singleton,
    Multiset.filter_add, h₁, h₂, zero_add, add_zero]
  simp [Multiset.filter_singleton,P,px,py]

end Irr

end OAI.NumberTheory.Langlands.BZ
