module

public import OAI.NumberTheory.Beal.Jets.FontaineBase
public import OAI.NumberTheory.Transcendence.Curves.Cover.Splitting
public import OAI.NumberTheory.Transcendence.Arith.Place.Padic

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Jets

namespace Fontaine

open NumberField Module
open OAI.NumberTheory.Transcendence Arith

abbrev Branch (p : Nat.Primes) (K : Type) [Field K] := K →+* ℂ_[p]

variable {p : Nat.Primes} {K : Type} [Field K] [NumberField K]

/-! ## Arithmetic embeddings -/

lemma branch_norm (σ : Branch p K) (x : 𝓞 K) : ‖σ x‖ ≤ 1 := by
  rw [← PPlace.abv_ofHom p]
  exact (PPlace.ofHom p σ).val.abv_le_one x

omit [NumberField K] in
def restriction (σ : Branch p K) : 𝓞 K →+* ℂ_[p] :=
  σ.comp (algebraMap (𝓞 K) K)

lemma branch_ext {σ τ : Branch p K} (h : ∀ x : 𝓞 K, σ x = τ x) : σ = τ :=
  IsFractionRing.ringHom_ext (A := 𝓞 K) h

variable (p K) in
lemma branch_card : Fintype.card (Branch p K) = finrank ℤ (𝓞 K) := by
  rw [RingOfIntegers.rank]
  exact NumberField.Embeddings.card ..

variable (p K) in
def arithBasis : Basis (Branch p K) ℤ (𝓞 K) :=
  (Module.finBasis ℤ (𝓞 K)).reindex (Fintype.equivFinOfCardEq (branch_card p K)).symm

lemma branch_det [DecidableEq (Branch p K)] :
    (Matrix.of fun σ τ : Branch p K => σ (arithBasis p K τ)).det ^ 2 =
      (discr K : ℂ_[p]) := by
  let s (σ : Branch p K) : Sol (Int.castRingHom ℂ_[p]) (𝓞 K) :=
    ⟨restriction σ, fun x => by rw [eq_intCast (algebraMap ℤ (𝓞 K)) x, map_intCast]; rfl⟩
  have hs : Sol.IsSplitting s := .of_injective
    (fun _ _ h => branch_ext (fun x => congrArg (fun t => t x) h)) (branch_card ..)
  exact (hs.discr (arithBasis p K)).symm.trans (by rw [discr_eq_discr]; rfl)

open IsLocalRing in
lemma unram_ext (hd : ‖(discr K : ℂ_[p])‖ = 1)
    {σ τ : Branch p K} (h : ∀ x : 𝓞 K, ‖σ x - τ x‖ < 1) : σ = τ := by
  classical
  let s (σ : Branch p K) : Sol (Int.castRingHom (OC p)) (𝓞 K) :=
    ⟨(restriction σ).codRestrict _ (branch_norm σ),
      fun x => by rw [eq_intCast (algebraMap ℤ (𝓞 K)) x, map_intCast]; rfl⟩
  have hs : Sol.IsSplitting s := by
    rw [Sol.IsSplitting.iff_isUnit_det (arithBasis p K), Local.isUnit_iff_norm]
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [one_pow]
    change ‖algebraMap (OC p) ℂ_[p] _‖ ^ 2 = 1
    rw [RingHom.map_det, ← norm_pow]
    exact (congrArg norm branch_det).trans hd
  apply (hs.map (residue (OC p))).injective
  refine Sol.ext (fun x => ?_)
  rw [Sol.map_apply, Sol.map_apply, ← sub_eq_zero, ← map_sub, residue_eq_zero_iff,
    Local.mem_maximalIdeal_iff_norm]
  exact h x

/-! ## Tensor extension -/

open scoped TensorProduct

variable (F : Fontaine p)

section
omit [NumberField K]

variable (K) in
abbrev R := F.A ⊗[ℤ] 𝓞 K

variable (K) in
def incl := algebraMap F.A (F.R K)

variable (K) in
def const : 𝓞 K →+* F.R K :=
  Algebra.TensorProduct.includeRight.toRingHom

variable {S : Type} [CommRing S]

def pair (f : F.A →+* S) (g : 𝓞 K →+* S) : F.R K →+* S :=
  (Algebra.TensorProduct.lift f.toIntAlgHom g.toIntAlgHom (fun _ _ => Commute.all ..)).toRingHom

@[simp] lemma pair_incl (f : F.A →+* S) (g : 𝓞 K →+* S) (x) :
    F.pair f g (F.incl K x) = f x := by
  change f x * g 1 = _
  simp

@[simp] lemma pair_const (f : F.A →+* S) (g : 𝓞 K →+* S) (x) :
    F.pair f g (F.const K x) = g x := by
  change f 1 * g x = _
  simp

lemma pair_ext {f g : F.R K →+* S}
    (hi : ∀ x, f (F.incl K x) = g (F.incl K x))
    (hc : ∀ x, f (F.const K x) = g (F.const K x)) : f = g :=
  Algebra.TensorProduct.ringHom_ext (RingHom.ext hi) (RingHom.ext hc)

def ev (s : ℕ) (σ : Branch p K) : F.R K →+* ℂ_[p] :=
  F.pair (F.atShift s) (restriction σ)

@[simp] lemma ev_incl (s) (σ : Branch p K) (x) :
    F.ev s σ (F.incl K x) = F.atShift s x := F.pair_incl ..

@[simp] lemma ev_const (s) (σ : Branch p K) (x) :
    F.ev s σ (F.const K x) = σ x := F.pair_const ..

end

lemma norm_ev_le (s) (σ : Branch p K) (x) : ‖F.ev s σ x‖ ≤ 1 := by
  induction x using TensorProduct.inductionOn with
  | tmul a b =>
    change ‖F.atShift s a * σ b‖ ≤ 1
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (F.norm_atShift_le ..)).trans (branch_norm ..)
  | add x y hx hy =>
    rw [map_add]
    exact (IsUltrametricDist.norm_add_le_max ..).trans (max_le hx hy)

lemma norm_ev_le_of_dvd (s) (σ : Branch p K) {x y} (h : x ∣ y) :
    ‖F.ev s σ y‖ ≤ ‖F.ev s σ x‖ := by
  obtain ⟨_, rfl⟩ := h
  rw [map_mul, norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (F.norm_ev_le ..)

variable (K) in
def basis : Basis (Branch p K) F.A (F.R K) :=
  (arithBasis p K).baseChange F.A

lemma basis_apply (τ : Branch p K) :
    F.basis K τ = F.const K (arithBasis p K τ) :=
  Basis.baseChange_apply ..

omit [NumberField K] in
def point (s) (σ : Branch p K) : Sol (F.atShift s) (F.R K) :=
  ⟨F.ev s σ, F.ev_incl s σ⟩

variable (K) in
lemma split (s) : Sol.IsSplitting (F.point (K := K) s) := by
  refine .of_injective ?_ (finrank_eq_card_basis (F.basis K)).symm
  intro σ τ h
  apply branch_ext
  intro x
  rw [← F.ev_const s σ, ← F.ev_const s τ]
  exact congrArg (fun t => t (F.const K x)) h

lemma norm_prod_ev (s) (x : F.R K) :
    ∏ σ, ‖F.ev s σ x‖ = ‖F.atShift s (Algebra.norm F.A x)‖ := by
  rw [(F.split K s).norm, norm_prod]
  rfl

variable (K) in
def xi (s : ℕ) := F.incl K (F.ξ s)

omit [NumberField K] in
@[simp] lemma ev_xi (s) (σ : Branch p K) : F.ev s σ (F.xi K s) = 0 := by simp [xi]

omit [NumberField K] in
lemma norm_ev_xi_succ (s) (σ : Branch p K) :
    ‖F.ev (s+1) σ (F.xi K s)‖ = ‖(p.val : ℂ_[p])‖ := by
  rw [xi, ev_incl, F.norm_succ_ξ]

lemma xi_dvd (s) (x : F.R K) (h : ∀ σ, F.ev s σ x = 0) : F.xi K s ∣ x := by
  rw [← (F.basis K).sum_repr x]
  refine Finset.dvd_sum fun τ _ => ?_
  rw [Algebra.smul_def _ ((F.basis K) τ)]
  apply dvd_mul_of_dvd_left
  apply map_dvd (F.incl K)
  apply F.dvd_of_atShift
  rw [← (F.split K s).isChange.basis_repr,
    show Sol.evalMap (F.point s) x = 0 from funext h, map_zero]
  rfl

variable (K) in
lemma xi_regular (s) : F.xi K s ∈ nonZeroDivisors _ := by
  rw [mem_nonZeroDivisors_iff_left, xi, incl]
  intro x hx
  rw [← Algebra.smul_def, smul_eq_zero] at hx
  exact hx.resolve_left (F.ξ_ne _)

lemma unit_of_prod (s) (x : F.R K) (h : 1 ≤ ∏ σ, ‖F.ev s σ x‖) : IsUnit x := by
  rw [norm_prod_ev] at h
  have hu := F.unit_atShift ((F.norm_atShift_le ..).antisymm h)
  rw [Algebra.norm_apply, ← LinearMap.isUnit_iff_isUnit_det, Module.End.isUnit_iff] at hu
  obtain ⟨y, hy⟩ := hu.2 1
  exact isUnit_iff_dvd_one.mpr ⟨y, hy.symm⟩

lemma kernel_prod_bound {s} {σ : Branch p K} {x}
    (h : F.ev s σ x = 0) : ∏ τ, ‖F.ev (s+1) τ x‖ ≤ ‖(p.val : ℂ_[p])‖ := by
  obtain ⟨z,hz⟩ : F.ξ s ∣ Algebra.norm F.A x := by
    apply F.dvd_of_atShift
    rw [(F.split K s).norm]
    exact Finset.prod_eq_zero (Finset.mem_univ σ) h
  rw [norm_prod_ev, hz, map_mul, norm_mul, norm_succ_ξ]
  exact mul_le_of_le_one_right (norm_nonneg _) (F.norm_atShift_le ..)

/-- The specialization determinant is no larger than that of the integral basis. -/
lemma ev_det_bound [DecidableEq (Branch p K)] (s) (x : Branch p K → F.R K) :
    ‖(Matrix.of fun σ τ => F.ev s σ (x τ)).det‖ ^ 2 ≤ ‖(discr K : ℂ_[p])‖ := by
  let E := Matrix.of fun σ τ : Branch p K => σ (arithBasis p K τ)
  let M := Matrix.of fun σ τ => (F.basis K).repr (x τ) σ
  have h : (Matrix.of fun σ τ => F.ev s σ (x τ)) = E * (F.atShift s).mapMatrix M := by
    ext σ τ
    rw [Matrix.of_apply, Matrix.mul_apply, ← (F.basis K).sum_repr (x τ), map_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [Algebra.smul_def _ (F.basis K j)]
    change F.ev _ _ (F.incl K _ * _) = _
    rw [map_mul, ev_incl, basis_apply, ev_const, mul_comm]
    rfl
  have he : E.det ^ 2 = discr K := branch_det
  rw [h, Matrix.det_mul, ← RingHom.map_det, norm_mul, mul_pow, ← norm_pow E.det, he]
  exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _)
    (F.norm_atShift_le ..))

end Fontaine
end OAI.NumberTheory.Beal.Jets
