module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Tame
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Rep
public import OAI.NumberTheory.BirchSwinnertonDyer.Representation.Equiv
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FieldFactor
import Mathlib.Topology.Instances.Matrix

/-!
# Local monodromy

After shrinking to a small open normal subgroup, wild elements act
trivially because of powers prime to ℓ arbitrarily close to one.
Thus small inertia elements have action A conjugated to its q-th
power by Frobenius. Cayley-Hamilton (or any linear dependence) on
powers of that conjugation operator gives a fixed polynomial annihilating
all such A; continuity removes all factors except X−1 after shrinking
once more, giving unipotence.

For uniformity, maximize inertia fixed dimension over shrinking open
subgroups. Wild elements there act trivially: they commute in the
representation with a sufficiently small tame generator and act
trivially on its fixed space, hence are themselves unipotent.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open Common Filter Topology Polynomial

section Matrix

variable {k : Type*} [NontriviallyNormedField k]
    {n : Type*} [Fintype n] [DecidableEq n]


private lemma conjugate_nil (q : ℕ) (hq : 1 < q)
    (x y : Matrix n n k) (hyx : y * x = 1) (hxy : x * y = 1) :
    ∀ᶠ A : Matrix n n k in 𝓝 1, x * A * y = A ^ q → IsNilpotent (A - 1) := by
  let φ : Matrix n n k →ₐ[k] Matrix n n k := {
    toFun := fun z ↦ x * z * y
    map_add' := by simp [mul_add,add_mul]
    map_zero' := by simp
    map_one' := by simp [hxy]
    map_mul' := fun a b ↦ by
      simp only [← mul_assoc]
      rw [mul_assoc (x*a) y x,hyx,mul_one]
    commutes' := fun r ↦ by rw [← Algebra.commutes,mul_assoc,hxy,mul_one]
  }
  let a : Module.End k (Matrix n n k) := φ.toLinearMap
  have h : ¬ LinearIndependent k (fun i : ℕ ↦ a ^ i) :=
    fun h ↦ by have := h.finite; exact _root_.not_finite ℕ
  obtain ⟨s,c,hc,j,hj,hj'⟩ := not_linearIndependent_iff.mp h
  let P := ∑ i ∈ s, monomial (q^i) (c i)
  have hp : P ≠ 0 := by
    intro he
    have : P.coeff (q^j) = 0 := by rw [he,coeff_zero]
    simp [P, coeff_monomial, (pow_right_strictMono₀ hq).injective.eq_iff,
      hj,hj'] at this
  obtain ⟨Q,he,hq⟩ := P.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hp 1
  have hunit : IsUnit (aeval (1 : Matrix n n k) Q) := by

    rw [← map_one (algebraMap k (Matrix n n k)),aeval_algebraMap_apply,aeval_def]
    rw [dvd_iff_isRoot] at hq
    exact (isUnit_iff_ne_zero.mpr (show Q.eval 1 ≠ 0 from hq)).map (algebraMap k (Matrix n n k))
  rw [Matrix.isUnit_iff_isUnit_det,isUnit_iff_ne_zero] at hunit
  filter_upwards [Q.continuous_aeval.matrix_det.continuousAt.eventually_ne hunit] with A hA had
  have hu : IsUnit (aeval A Q) := (Matrix.isUnit_iff_isUnit_det _).mpr
    (isUnit_iff_ne_zero.mpr hA)
  have ha (i : ℕ) : (a^i) A = A ^ (q^i) := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ',Module.End.mul_apply,ih,pow_succ',pow_mul]
      change φ _ = _
      rw [map_pow, show φ A = _ from had]
  have heval : aeval A P = 0 := by
    simp only [P,map_sum,aeval_monomial,← Algebra.smul_def,← ha]
    simpa [LinearMap.sum_apply] using DFunLike.congr_fun hc A
  rw [he,map_mul,map_pow,map_sub,aeval_X,map_one,map_one,hu.mul_left_eq_zero] at heval
  exact ⟨_,heval⟩

variable [IsUltrametricDist k]

private lemma sum_lt {ι : Type*} (s : Finset ι) (f : ι → k) {c : ℝ} (hc : 0 < c)
    (h : ∀ i, ‖f i‖ < c) : ‖∑ i ∈ s, f i‖ < c := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa
  | @insert i s h' ih =>
    rw [Finset.sum_insert h']
    exact (IsUltrametricDist.norm_add_le_max ..).trans_lt (max_lt (h _) ih)

/-- Visibility of a nonzero error even on powers prime to ℓ. If A is
unipotent take its last nonzero layer; otherwise assume all powers small. -/
private lemma visible (A : Matrix n n k)
    (h : ∀ S ∈ 𝓝 (1 : Matrix n n k), ∃ m : ℕ, ‖(m : k)‖ = 1 ∧ A ^ m ∈ S)
    (ha : IsNilpotent (A - 1) ∨ ∀ (r : ℕ) (i j : n), ‖(A^r - 1) i j‖ < 1) :
    A = 1 := by
  suffices main : ∀ D : Matrix n n k,
      (A * ((A - 1) * D) = (A - 1) * D ∨ ∀ (r : ℕ) (i j : n), ‖(A^r - 1) i j‖ < 1) →
        (A - 1) * D = 0 by
    rcases ha with ⟨⟨m,hm⟩⟩ | hs
    · suffices ∀ m : ℕ, (A - 1) ^ m = 0 → A = 1 from this m hm

      intro r
      induction r with
      | zero =>
        intro h
        rw [pow_zero] at h
        exact (mul_one A).symm.trans (by rw [h,mul_zero])
      | succ r ih =>
        intro h
        cases r with
        | zero => simpa [sub_eq_zero] using h
        | succ r =>
          apply ih
          rw [pow_succ',pow_succ',sub_mul,one_mul,sub_eq_zero] at h
          rw [pow_succ']
          exact main _ (Or.inl h)
    · simpa [sub_eq_zero] using main 1 (Or.inr hs)
  intro D hd
  let B := (A - 1) * D
  by_contra hB
  obtain ⟨i,j,hij⟩ : ∃ i j, B i j ≠ 0 := by
    by_contra! hn
    exact hB (Matrix.ext hn)
  obtain ⟨⟨i₀,j₀⟩,_,hm⟩ := Finset.exists_max_image Finset.univ
    (fun p : n × n ↦ ‖B p.1 p.2‖) ⟨(i,j),Finset.mem_univ _⟩
  let c := ‖B i₀ j₀‖
  have hc : 0 < c := (norm_pos_iff.mpr hij).trans_le (hm (i,j) (Finset.mem_univ _))
  obtain ⟨m,hm₁,hm₂⟩ := h {x | ‖((x - 1) * D) i₀ j₀‖ < c}
    ((isOpen_lt (by fun_prop) continuous_const).mem_nhds (by simpa))
  have he :
      (A^m - 1) * D - (∑ r ∈ Finset.range m, (A^r - 1) * B) = (m : k) • B := by

    simp only [sub_mul _ 1 B,one_mul,Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_range, Nat.cast_smul_eq_nsmul]
    rw [← geom_sum_mul, mul_assoc, Finset.sum_mul]
    exact sub_sub_cancel _ _
  apply (lt_irrefl c)
  have : c = ‖((m : k) • B) i₀ j₀‖ := by rw [Matrix.smul_apply,norm_smul,hm₁,one_mul]
  conv_lhs => rw [this,← he,sub_eq_add_neg, Matrix.add_apply]
  apply (IsUltrametricDist.norm_add_le_max ..).trans_lt
  apply max_lt hm₂
  rw [Matrix.neg_apply,norm_neg,Matrix.sum_apply]
  apply sum_lt _ _ hc
  intro r
  rcases hd with he' | hs
  · change A * B = B at he'
    have hr (r : ℕ) : A ^ r * B = B := by
      induction r with
      | zero => simp
      | succ r ih => rw [pow_succ,mul_assoc,he',ih]
    simpa [sub_mul,hr]
  · rw [Matrix.mul_apply]
    apply sum_lt _ _ hc
    intro l
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_left (hm (l,j₀) (Finset.mem_univ _)) (norm_nonneg _)).trans_lt
      (mul_lt_of_lt_one_left hc (hs ..))

end Matrix

variable {F : Type} [NontriviallyNormedField F] [LocalFld F]

section

variable {ℓ : Nat.Primes} (V : CRep ℚ_[ℓ.val] (GalAbs F))
    [FiniteDimensional ℚ_[ℓ.val] V] [T2Space V] [ContinuousSMul ℚ_[ℓ.val] V]
    (hℓ : (ℓ.val : LocalRes F) ≠ 0)

include hℓ

lemma small_action (S : Subgroup (GalAbs F)) (hS : IsOpen (S : Set (GalAbs F))) :
    (∀ g ∈ localWild F, IsNilpotent (V.ρ g - 1) → V.ρ g = 1) ∧
    ∃ T : Subgroup (GalAbs F), T ≤ S ∧ IsOpen (T : Set (GalAbs F)) ∧ T.Normal ∧
      ∀ g ∈ T ⊓ localInertia F, IsNilpotent (V.ρ g - 1) := by
  let b := Module.finBasis ℚ_[ℓ.val] V
  let e := LinearMap.toMatrixAlgEquiv b
  let ρ := e.toAlgHom.toMonoidHom.comp V.ρ
  have hc : Continuous ρ := by
    apply continuous_matrix
    intro i j
    change Continuous (fun g ↦ LinearMap.toMatrixAlgEquiv b (V.ρ g) i j)
    simp_rw [LinearMap.toMatrixAlgEquiv_apply]
    exact (b.coord i).continuous_of_finiteDimensional.comp
      (CRep.continuous_ρ continuous_id continuous_const)
  have ht : Tendsto ρ (𝓝 1) (𝓝 1) := by simpa using hc.tendsto 1
  have hw {g} (hg : g ∈ localWild F) := visible (ρ g) (fun s hs ↦ by
    obtain ⟨m,a,h⟩ := exists_pow_wild hℓ hg (ht hs)
    exact ⟨m,a,(map_pow ρ g m) ▸ h⟩)

  constructor
  · intro g hg hn
    apply e.injective
    rw [map_one]
    apply hw hg
    left
    simpa [ρ] using hn.map e
  have hs : ∀ᶠ g in 𝓝 1, ∀ i j, ‖(ρ g - 1) i j‖ < 1 := by
    simp only [eventually_all]
    intro i j
    apply ContinuousAt.eventually_lt (by fun_prop) continuousAt_const
    simp
  let f := localFrob F
  have hp := ht.eventually (conjugate_nil (Nat.card (LocalRes F))
    Finite.one_lt_card (ρ f) (ρ f⁻¹) (by rw [← map_mul]; simp) (by rw [← map_mul]; simp))
  obtain ⟨L,hL⟩ := GalAbs.exists_quotient_ker_subset
    (inter_mem (hS.mem_nhds S.one_mem) (hs.and hp))
  let T := (GalAbs.quotient L.val).ker
  have ht : T ⊓ localWild F ≤ ρ.ker := by
    rintro g ⟨hg,hg'⟩
    exact hw hg' (Or.inr fun r ↦ by
      rw [← map_pow]
      exact (hL (T.pow_mem hg r)).2.1)
  have hN : T.Normal := by unfold T; infer_instance
  refine ⟨T, fun _ hg ↦ (hL hg).1, GalAbs.quotient_openKer _, hN, ?_⟩
  rintro g ⟨hg,hg'⟩
  have hn : IsNilpotent (ρ g - 1) := by
    apply (hL hg).2.2
    rw [← map_pow,← map_mul,← map_mul]
    exact ρ.eq_iff.mpr (ht ⟨T.mul_mem (T.inv_mem (T.pow_mem hg _))
      (hN.conj_mem g hg f),frob_mul_mod_wild hg'⟩)
  simpa [ρ] using hn.map e.symm

theorem wild_nil (g : GalAbs F) (hg : g ∈ localWild F) (hn : IsNilpotent (V.ρ g - 1)) :
    V.ρ g = 1 :=
  (small_action V hℓ ⊤ isOpen_univ).1 _ hg hn

theorem positiveUpper_le_ker' {r : ℝ} (hr : 0 < r)
    (h : ∀ g ∈ localUpper F r, IsNilpotent (V.ρ g - 1)) :
    localUpper F r ≤ V.ρ.ker :=
  fun g hg ↦ wild_nil V hℓ g (localUpper_le_wild F hr hg) (h _ hg)

private lemma exists_single (J : Subgroup (GalAbs F)) (hj : J ≤ localInertia F)
    (hc : IsClosed (J : Set (GalAbs F))) (hn : ∀ g ∈ J, IsNilpotent (V.ρ g - 1)) :
    ∃ τ ∈ J, LinearMap.ker (V.ρ τ - 1) = (V.ρ.pull J.subtype).invariants := by
  obtain ⟨τ,hτ,hτ'⟩ := exists_tame_generator J hj hc
  refine ⟨τ,hτ,?_⟩
  ext x
  rw [LinearMap.mem_ker,LinearMap.sub_apply, Module.End.one_apply, sub_eq_zero,
    Representation.mem_invariants]
  refine ⟨fun hx g ↦ ?_,fun hx ↦ hx ⟨τ,hτ⟩⟩
  let S : Subgroup (GalAbs F) := {
    carrier := {s | V.ρ s x = x}
    one_mem' := by simp
    mul_mem' := by
      intro g h (hg : V.ρ g x = x) (hh : V.ρ h x = x)
      change V.ρ _ _ = _
      rw [map_mul, Module.End.mul_apply,hh,hg]

    inv_mem' := by
      intro g (hg : V.ρ g x = x)
      change V.ρ _ _ = _
      conv_lhs => rw [← hg,← Module.End.mul_apply,← map_mul]
      simp
  }
  refine hτ' S (isClosed_eq (CRep.continuous_ρ continuous_id continuous_const)
    continuous_const) hx ?_ g.2
  rintro s ⟨hs,hs'⟩
  change V.ρ _ _ = _
  rw [wild_nil V hℓ s hs' (hn _ hs)]
  rfl

private lemma full_aux (hn : ∀ g ∈ localInertia F, IsNilpotent (V.ρ g - 1)) :
    ∃ τ ∈ localInertia F,
      LinearMap.ker (V.ρ τ - 1) = (V.ρ.pull (localInertia F).subtype).invariants ∧
      V.ρ (localFrob F) * V.ρ τ = (V.ρ τ) ^ Nat.card (LocalRes F) * V.ρ (localFrob F) := by
  obtain ⟨τ,hτ,hk⟩ := exists_single V hℓ _ le_rfl (isClosed_localInertia F) hn
  have he : V.ρ (localFrob F * τ * (localFrob F)⁻¹) = (V.ρ τ) ^ Nat.card (LocalRes F) := by
    rw [← map_pow,V.ρ.eq_iff]
    exact wild_nil V hℓ _ (frob_mul_mod_wild hτ)
      (hn _ (localWild_le_inertia F (frob_mul_mod_wild hτ)))
  exact ⟨τ,hτ,hk,by rw [← he, ← map_mul, ← map_mul, inv_mul_cancel_right]⟩


open scoped LocalIntAlgebra in
theorem potential_monodromy' :
    ∃ S : Subgroup (GalAbs F), IsOpen (S : Set (GalAbs F)) ∧ S.Normal ∧
      ∀ (E : Type) [NontriviallyNormedField E] [LocalFld E]
        [NormedAlgebra F E] [FiniteDimensional F E]
        (i : AlgebraicClosure F →ₐ[F] AlgebraicClosure E),
        (GalAbs.restrict i).toMonoidHom.range ≤ S →
        let ρ := V.ρ.pull (GalAbs.restrict i).toMonoidHom
        (∀ g ∈ localInertia E, IsNilpotent (ρ g - 1)) ∧
        ∃ τ ∈ localInertia E,
          LinearMap.ker (ρ τ - 1) = (ρ.pull (localInertia E).subtype).invariants ∧
          ρ (localFrob E) * ρ τ = (ρ τ) ^ Nat.card (LocalRes E) * ρ (localFrob E) := by
  obtain ⟨S,-,hs,hN,hn⟩ := (small_action V hℓ ⊤ isOpen_univ).2
  refine ⟨S,hs,hN,?_⟩
  intro E _ _ _ _ i hi ρ
  have hn' : ∀ g ∈ localInertia E, IsNilpotent (ρ g - 1) :=
    fun g hg ↦ hn _ ⟨hi ⟨g,rfl⟩, (restrict_mem_localInertia i g).mpr hg⟩
  have hℓ' : (ℓ.val : LocalRes E) ≠ 0 := by
    rw [← map_natCast (algebraMap (LocalRes F) (LocalRes E))]
    exact (_root_.map_ne_zero _).mpr hℓ
  exact ⟨hn', full_aux (V.res (GalAbs.restrict i)) hℓ' hn'⟩


end

private lemma nil_of_ker {k M : Type*} [Field k] [AddCommGroup M] [Module k M]
    (A B : Module.End k M) (ha : IsNilpotent A) (hc : Commute A B)
    (hb : LinearMap.ker A ≤ LinearMap.ker B) :
    IsNilpotent B := by
  have step (n : ℕ) (x : M) (h : (A ^ n) x = 0) : (B ^ n) x = 0 := by
    induction n generalizing x with
    | zero => simpa using h
    | succ n ih =>
      rw [pow_succ,Module.End.mul_apply] at h
      rw [pow_succ',Module.End.mul_apply,← LinearMap.mem_ker]
      apply hb
      rw [LinearMap.mem_ker,← Module.End.mul_apply,(hc.pow_right n).eq]
      exact ih (A x) h
  obtain ⟨n,hn⟩ := ha
  exact ⟨n,LinearMap.ext (fun x ↦ step _ _ (by rw [hn]; rfl))⟩

section

variable {ℓ : Nat.Primes} (V : CRep ℚ_[ℓ.val] (GalAbs F))
    [FiniteDimensional ℚ_[ℓ.val] V] [T2Space V] [ContinuousSMul ℚ_[ℓ.val] V]
    (hℓ : (ℓ.val : LocalRes F) ≠ 0)

private abbrev inv (S : Subgroup (GalAbs F)) :=
  (V.ρ.pull (S ⊓ localInertia F).subtype).invariants


private abbrev d (S : Subgroup (GalAbs F)) :=
  Module.finrank ℚ_[ℓ.val] (inv V S)

include hℓ in
private lemma uniform_aux (S : Subgroup (GalAbs F)) (hs : IsOpen (S : Set (GalAbs F)))
    (hd : ∀ T : Subgroup (GalAbs F), IsOpen (T : Set (GalAbs F)) → d V T ≤ d V S) :
    ∀ g ∈ S ⊓ localInertia F, IsNilpotent (V.ρ g - 1) := by
  obtain ⟨T,hT,ht,hN,hn⟩ := (small_action V hℓ S hs).2
  have hl : inv V S ≤ inv V T :=
    fun _ hx g ↦ hx ⟨g,hT g.2.1,g.2.2⟩
  have he : inv V S = inv V T :=
    Submodule.eq_of_le_of_finrank_le hl (hd T ht)
  obtain ⟨τ,⟨ht₁,ht₂⟩,hk⟩ := exists_single V hℓ _ inf_le_right
    ((T.isClosed_of_isOpen ht).inter (isClosed_localInertia F)) hn
  rintro g ⟨hg,hg'⟩
  have hc : Commute (V.ρ τ) (V.ρ g) := by
    have hw : T ⊓ localWild F ≤ V.ρ.ker :=
      fun s hs ↦ wild_nil V hℓ _ hs.2 (hn s ⟨hs.1,localWild_le_inertia F hs.2⟩)
    unfold Commute SemiconjBy
    rw [← map_mul,← map_mul,V.ρ.eq_iff]
    apply hw
    constructor
    · have := hN.conj_mem' τ ht₁ g
      rw [mul_inv_rev, mul_assoc, ← mul_assoc g⁻¹]
      exact T.mul_mem (T.inv_mem ht₁) this

    · exact commute_mod_wild hg' ht₂
  refine nil_of_ker _ _ (hn τ ⟨ht₁,ht₂⟩) ((hc.sub_left (Commute.one_left _)).sub_right
    (Commute.one_right _)) ?_
  rw [hk.trans he.symm]
  intro x hx
  rw [LinearMap.mem_ker,LinearMap.sub_apply,Module.End.one_apply,sub_eq_zero]
  exact hx ⟨g,hg,hg'⟩

end


variable (V : ∀ ℓ : Nat.Primes, CRep ℚ_[ℓ.val] (GalAbs F))
    [∀ ℓ, FiniteDimensional ℚ_[ℓ.val] (V ℓ)] [∀ ℓ, T2Space (V ℓ)]
    [∀ ℓ, ContinuousSMul ℚ_[ℓ.val] (V ℓ)]
    (h : ∀ S : Subgroup (GalAbs F), IsOpen (S : Set (GalAbs F)) →
      ∀ ℓ ℓ' : Nat.Primes, (ℓ.val : LocalRes F) ≠ 0 → (ℓ'.val : LocalRes F) ≠ 0 →
        Module.finrank ℚ_[ℓ.val]
          ((V ℓ).ρ.pull (S ⊓ localInertia F).subtype).invariants =
        Module.finrank ℚ_[ℓ'.val]
          ((V ℓ').ρ.pull (S ⊓ localInertia F).subtype).invariants)

omit [∀ ℓ, T2Space (V ℓ)] [∀ ℓ, ContinuousSMul ℚ_[ℓ.val] (V ℓ)] in
private lemma maximizing (ℓ : Nat.Primes) :
    ∃ S : Subgroup (GalAbs F), IsOpen (S : Set (GalAbs F)) ∧
      ∀ T : Subgroup (GalAbs F), IsOpen (T : Set (GalAbs F)) → d (V ℓ) T ≤ d (V ℓ) S := by
  let D := d (V ℓ) '' {S | IsOpen (S : Set (GalAbs F))}
  have hb : BddAbove D :=
    ⟨Module.finrank ℚ_[ℓ.val] (V ℓ), by rintro _ ⟨S,-,rfl⟩; exact (inv (V ℓ) S).finrank_le⟩
  obtain ⟨S,hS,he⟩ := Nat.sSup_mem (show D.Nonempty from ⟨_,⊤,by simp,rfl⟩) hb
  exact ⟨S,hS,fun T hT ↦ (le_csSup hb ⟨T,hT,rfl⟩).trans_eq he.symm⟩

include h

theorem uniform_monodromy' :
    ∃ S : Subgroup (GalAbs F), IsOpen (S : Set (GalAbs F)) ∧ S.Normal ∧
      ∀ ℓ : Nat.Primes, (ℓ.val : LocalRes F) ≠ 0 →
        ∀ g ∈ S ⊓ localInertia F, IsNilpotent ((V ℓ).ρ g - 1) := by
  by_cases hn : ∃ l : Nat.Primes, (l.val : LocalRes F) ≠ 0; swap
  · exact ⟨⊤,isOpen_univ,inferInstance,fun l hl ↦ (hn ⟨l,hl⟩).elim⟩
  obtain ⟨l,hl⟩ := hn
  obtain ⟨S,o,m⟩ := maximizing V l
  obtain ⟨L,r⟩ := GalAbs.exists_quotient_ker_subset (o.mem_nhds S.one_mem)
  refine ⟨_,GalAbs.quotient_openKer L.val,inferInstance,fun ℓ p g e ↦
    uniform_aux (V ℓ) p S o (fun T t ↦ ?_) g ⟨r e.1,e.2⟩⟩
  exact (h T t ℓ l p hl).trans_le ((m T t).trans_eq (h S o l ℓ hl p))


theorem uniform_upper' :
    ∃ r : ℝ, ∀ ℓ : Nat.Primes, (ℓ.val : LocalRes F) ≠ 0 → localUpper F r ≤ (V ℓ).ρ.ker := by
  obtain ⟨S,o,-,m⟩ := uniform_monodromy' V h
  obtain ⟨r,hr⟩ := exists_localUpper_le F S o
  refine ⟨max r 1,fun ℓ p ↦ positiveUpper_le_ker' (V ℓ) p
    (lt_of_lt_of_le one_pos (le_max_right ..)) (fun g e ↦ ?_)⟩
  exact m ℓ p g ⟨hr (antitone_localUpper F (le_max_left ..) e),
    localWild_le_inertia F (localUpper_le_wild F (lt_of_lt_of_le one_pos (le_max_right ..)) e)⟩

private lemma wild_imp {ℓ l : Nat.Primes}
    (p : (ℓ.val : LocalRes F) ≠ 0) (q : (l.val : LocalRes F) ≠ 0)
    {g} (w : g ∈ localWild F) (z : (V ℓ).ρ g = 1) : (V l).ρ g = 1 := by
  obtain ⟨S,o,m⟩ := maximizing V ℓ
  let N := (V ℓ).ρ.ker ⊓ localInertia F
  let T := S ⊔ N
  have t : IsOpen (T : Set (GalAbs F)) :=
    T.isOpen_of_mem_nhds (mem_of_superset (o.mem_nhds S.one_mem) (show S ≤ T from le_sup_left))
  have gi := localWild_le_inertia F w
  have gt : g ∈ T := (show N ≤ T from le_sup_right) ⟨z,gi⟩

  have k : inv (V ℓ) S ≤ inv (V ℓ) T := by
    rintro x hx ⟨u,hu,cu⟩
    obtain ⟨a,ha,b,⟨nb,cb⟩,rfl⟩ := Subgroup.mem_sup_of_normal_right.mp hu
    have ca : a ∈ localInertia F := by
      rw [← mul_inv_cancel_right a b]
      exact (localInertia F).mul_mem cu ((localInertia F).inv_mem cb)
    change (V ℓ).ρ (a*b) x = x
    rw [map_mul,show (V ℓ).ρ b = 1 from nb,mul_one]
    exact hx ⟨a,ha,ca⟩
  apply wild_nil (V l) q g w
  exact uniform_aux (V l) q T t (fun U r ↦ (h U r l ℓ q p).trans_le
    (((m U r).trans (Submodule.finrank_mono k)).trans_eq (h T t ℓ l p q))) g ⟨gt,gi⟩

theorem wild_independent' {ℓ ℓ' : Nat.Primes}
    (p : (ℓ.val : LocalRes F) ≠ 0) (q : (ℓ'.val : LocalRes F) ≠ 0)
    {g} (w : g ∈ localWild F) : (V ℓ).ρ g = 1 ↔ (V ℓ').ρ g = 1 := by
  exact ⟨wild_imp V h p q w,wild_imp V h q p w⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD
