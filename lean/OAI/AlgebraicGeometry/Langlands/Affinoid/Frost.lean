module

public import OAI.AlgebraicGeometry.Langlands.Affinoid.Glass
public import OAI.AlgebraicGeometry.Langlands.Polybox
public import OAI.AlgebraicGeometry.Langlands.Affinoid.Diagonal
import OAI.AlgebraicGeometry.Langlands.Polybox.LaurentApprox
import OAI.AlgebraicGeometry.Langlands.ClassicalAffinoidPoints
import OAI.AlgebraicGeometry.Langlands.AffinoidNoetherNormalization
import Mathlib.RingTheory.Nakayama
import OAI.AlgebraicGeometry.Langlands.AffinoidFrobenius
import Mathlib.LinearAlgebra.Matrix.Adjugate

/-!
# Frobenius size and changing p-basis at a point
-/

set_option linter.unusedSectionVars false

@[expose] public noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.Affinoid

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K] [IsAlgClosed K]


section
variable {R S : Type} [CommRing R] [CommRing S] [Algebra R S] {ι : Type} [Fintype ι]

def cube {p : ℕ} (x : ι → S) (n : ι → Fin p) : S := ∏ i, x i ^ (n i).val

lemma cube_span (x : ι → S) {p : ℕ}
    (h : ∀ i (n : ℕ), x i ^ n ∈
      Submodule.span R (Set.range fun m : Fin p => x i ^ m.val)) :
    (Algebra.adjoin R (Set.range x)).toSubmodule ≤ Submodule.span R (Set.range (cube (p := p) x)) := by
  rw [Algebra.adjoin_eq_span, Submodule.span_le]

  classical
  intro y hy
  obtain ⟨n,rfl⟩ : ∃ n : ι → ℕ, ∏ i, x i ^ n i = y := by
    change y ∈ Submonoid.closure (Set.range x) at hy
    induction hy using Submonoid.closure_induction with
    | mem _ hm =>
      obtain ⟨i,rfl⟩ := hm
      exact ⟨fun j => if j = i then 1 else 0, by simp [apply_ite]⟩
    | one => exact ⟨0,by simp⟩
    | mul _ _ _ _ ih₁ ih₂ =>
      obtain ⟨a,rfl⟩ := ih₁
      obtain ⟨b,rfl⟩ := ih₂
      exact ⟨a+b,by simp [pow_add,Finset.prod_mul_distrib]⟩
  choose c hc using fun i => (Submodule.mem_span_range_iff_exists_fun R).mp (h i (n i))
  apply (Submodule.mem_span_range_iff_exists_fun R).mpr
  refine ⟨fun m => ∏ i, c i (m i), ?_⟩
  simp_rw [← hc, Fintype.prod_sum, cube, Finset.prod_smul]

end

section
variable {R : Type} [CommRing R] {p : ℕ} [Fact p.Prime] [CharP R p]
  {ι : Type} [Fintype ι] [DecidableEq ι]

def Frost (p : ℕ) (x : ι → R) : Prop :=
  ∀ r, ∃ a : (ι → Fin p) → R, ∑ n, a n ^ p * cube x n = r

lemma frost (x : ι → R) (h : ∀ S : Subring R, (∀ a : R, a ^ p ∈ S) →
    (∀ i, x i ∈ S) → ∀ a, a ∈ S) : Frost p x := by
  let F := (frobenius R p).range
  let root (r : R) : F := ⟨r ^ p, r, rfl⟩
  let S := Algebra.adjoin F (Set.range x)
  intro a
  have ha := h S.toSubring (fun b => S.algebraMap_mem (root b))
    (fun i => Algebra.subset_adjoin (Set.mem_range_self i)) a
  have hs : a ∈ Submodule.span F (Set.range (cube (p := p) x)) := by
    refine cube_span x (fun i n => ?_) ha
    let m : Fin p := ⟨n%p,Nat.mod_lt n (Fact.out : p.Prime).pos⟩
    rw [show x i ^ n = root (x i ^ (n / p)) • x i ^ m.val by
      change _ = (x i ^ (n / p)) ^ p * x i ^ (n%p)
      rw [← pow_mul, ← pow_add,Nat.div_add_mod']]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨m,rfl⟩)
  obtain ⟨c,rfl⟩ := (Submodule.mem_span_range_iff_exists_fun F).mp hs
  choose b hb using fun i => (c i).property
  refine ⟨b, Finset.sum_congr rfl fun i _ => ?_⟩
  change _ = (c i : R) * _
  rw [← hb]
  rfl

end

variable {A : Type} [NormedCommRing A] [NormedAlgebra K A] [IsUltrametricDist A]
    [CompleteSpace A] [Affinoid K A]
  {ι : Type} [Fintype ι] {p : ℕ} [Fact p.Prime] [CharP K p]

open TateAlg

private lemma gen_p {x : ι → A} (h : Generates (Algebra.ofId K A) x)
    (S : Subring A) (hp : ∀ a : A, a ^ p ∈ S) (hx : ∀ i, x i ∈ S) (a : A) : a ∈ S := by
  classical
  obtain ⟨q,hq,-,hX⟩ := h
  obtain ⟨t,rfl⟩ := hq a
  obtain ⟨g,rfl⟩ := frobenius_span p t
  rw [map_sum]
  refine S.sum_mem fun _ _ => ?_
  rw [map_mul,map_pow,← ofPoly_monomial,MvPolynomial.monomial_eq, map_mul]
  simp only [map_one,one_mul,Finsupp.prod,map_prod,map_pow,ofPoly_X,hX]
  exact S.mul_mem (S.prod_mem (fun i _ => S.pow_mem (hx i) _)) (hp _)

lemma Glass.frost [Nontrivial A] [DecidableEq ι] {P : Polybox K ι} {f : P.A →ₐ[K] A} {n}
    (h : Glass f n) : Frost p (f ∘ P.X) := by
  classical
  have := charP_of_injective_algebraMap (algebraMap K A).injective p
  apply Affinoid.frost
  intro S hp hX a
  have pos := (Fact.out : p.Prime).pos
  refine h.spans pos S ?_ hp a
  intro b
  let R := S.comap f.toRingHom
  have hr (z : P.A) : z ^ p ∈ R := by change f _ ∈ S; rw [map_pow]; apply hp
  have hk (k) : algebraMap K P.A k ∈ R := by
    obtain ⟨c,rfl⟩ := IsAlgClosed.exists_pow_nat_eq k pos
    rw [map_pow]; apply hr
  refine gen_p P.generates R hr ?_ b
  rintro (i|i)
  · rw [Sum.elim_inl,Polybox.outer,Algebra.smul_def]
    exact R.mul_mem (hk _) (hX _)
  obtain ⟨w,hw⟩ := P.isUnit _ i.property
  let v : P.A := ↑(w⁻¹)
  have eq : P.X i * v = 1 := hw ▸ Units.mul_inv w
  have hv : v ∈ R := by
    have eq' : P.X i ^ (p-1) * v ^ p = v := by
      nth_rw 2 [← Nat.sub_add_cancel pos]
      rw [pow_succ,← mul_assoc,← mul_pow,eq,one_pow,one_mul]
    rw [← eq']
    exact R.mul_mem (R.pow_mem (hX _) _) (hr _)
  rw [Sum.elim_inr, ← mul_one (P.inner i), ← eq, ← mul_assoc,P.inner_mul_X]
  exact R.mul_mem (hk _) hv

variable [DecidableEq ι]

def Ice (p : ℕ) {F : Type} [Field F] (w : ι → F) : Prop :=
  ∀ a : (ι → Fin p) → F, ∑ n, a n ^ p * cube w n = 0 → a = 0

open Matrix

private lemma combine {R σ : Type} [CommRing R] [CharP R p] [Fintype σ]
    {x y : σ → R} (M : Matrix σ σ R) (h : ∀ i, ∑ j, M i j ^ p * x j = y i) (a : σ → R) :
    ∑ i, a i ^ p * y i = ∑ j, (a ᵥ* M) j ^ p * x j := by
  simp_rw [← h,Finset.mul_sum,← mul_assoc]
  rw [Finset.sum_comm]
  simp [vecMul,dotProduct,sum_pow_char,Finset.sum_mul,mul_pow]

variable {x w : ι → A} {y : Berk A}

lemma Frost.exchange (h : Frost p x) (hi : Ice p (y.val K ∘ w)) :
    ∃ d : A, y d ≠ 0 ∧ ∀ r, ∃ a : (ι → Fin p) → A, ∑ n, a n ^ p * cube w n = d ^ p * r := by
  have := y.nontrivial
  have := charP_of_injective_algebraMap (algebraMap K A).injective p
  have := charP_of_injective_algebraMap (algebraMap K (y.H K)).injective p
  choose m hm using fun i : ι → Fin p => h (cube w i)
  let M := Matrix.of m
  refine ⟨M.det, ?_, fun r => ?_⟩
  · intro hz
    let N := (y.val K).toRingHom.mapMatrix M
    have he i : ∑ j, N i j ^ p * y.val K (cube x j) = cube (y.val K ∘ w) i := by
      simpa [cube] using! congrArg (y.val K) (hm i)
    obtain ⟨a,ha,ha'⟩ := exists_vecMul_eq_zero_iff.mpr (show N.det = 0 from
      ((y.val K).toRingHom.map_det M).symm.trans ((Berk.val_eq_zero ..).mpr hz))
    apply ha
    apply hi
    rw [combine N he,ha']
    simp [(Fact.out : p.Prime).ne_zero]
  · obtain ⟨a,rfl⟩ := h r
    use a ᵥ* M.adjugate
    rw [combine M hm,vecMul_vecMul,adjugate_mul,vecMul_smul,vecMul_one,Finset.mul_sum]
    simp [mul_pow,mul_assoc]

lemma Frost.spansAt {B : Type} [NormedCommRing B] [NormedAlgebra K B] [IsUltrametricDist B]
    [CompleteSpace B] [Affinoid K B]
    (h : Frost p x) (hi : Ice p (y.val K ∘ w))
    {f : B →ₐ[K] A} (hw : ∀ i, w i ∈ Set.range f) : SpansAt p f y := by
  obtain ⟨d,hd,hr⟩ := h.exchange hi
  refine dense_univ.mono fun a _ => ⟨d, hd, ?_⟩
  obtain ⟨c,hc⟩ := hr a
  rw [← hc]
  exact sum_mem fun i _ => mul_mem (Algebra.subset_adjoin (.inr ⟨c i,rfl⟩))
    (prod_mem fun j _ => pow_mem (Algebra.subset_adjoin (.inl (hw j))) _)

private lemma annihilate {R : Type} [CommRing R] [IsNoetherianRing R]
    (I : Ideal R) [I.IsPrime] {d} (hd : d ∉ I) (h : ∀ a ∈ I, d * a ∈ I * I)
    (a) (ha : a ∈ I) : ∃ u ∉ I, u * a = 0 := by
  let S := Localization.AtPrime I
  let f := algebraMap R S
  let N := I.map f
  have hh : N ≤ N * N := by
    rw [show N = I.map f from rfl, ←Ideal.map_mul,Ideal.map_le_iff_le_comap]
    intro b hb
    have hu := IsLocalization.map_units S (⟨d,hd⟩ : I.primeCompl)
    have hm : f (d*b) ∈ (I*I).map f := Ideal.mem_map_of_mem _ (h b hb)
    rw [map_mul] at hm
    exact (Ideal.unit_mul_mem_iff_mem _ hu).mp hm
  have he := Submodule.eq_bot_of_le_smul_of_le_jacobson_bot N N
    (Ideal.FG.map (isNoetherian_def.mp inferInstance _) _) hh (by
      rw [IsLocalRing.jacobson_eq_maximalIdeal _ bot_ne_top]
      exact Localization.AtPrime.map_eq_maximalIdeal.le)
  have hm : f a ∈ N := Ideal.mem_map_of_mem _ ha
  rw [he] at hm
  obtain ⟨u,hu⟩ := (IsLocalization.map_eq_zero_iff I.primeCompl S a).mp hm
  exact ⟨_,u.property,hu⟩

lemma Frost.vanishes (h : Frost p x) (hi : Ice p (y.val K ∘ w)) {b} (hb : y b = 0) :
    ∀ᶠ z in nhds y, z b = 0 := by
  have := isNoetherianRing K A
  obtain ⟨d,hd,hr⟩ := h.exchange hi
  let I := RingHom.ker (y.val K)
  have : I.IsPrime := RingHom.ker_isPrime _
  have iff a : a ∈ I ↔ y a = 0 := Berk.val_eq_zero ..
  have hm (a) (ha : a ∈ I) : d ^ p * a ∈ I * I := by
    obtain ⟨c,hc⟩ := hr a
    change y.val K a = 0 at ha
    have he : y.val K ∘ c = 0 := by
      apply hi
      simpa [cube,ha] using congrArg (y.val K) hc
    rw [← hc]
    refine (I*I).sum_mem fun m _ => (I*I).mul_mem_right _ ?_
    rw [← pow_two]
    exact Ideal.pow_le_pow_right (Fact.out : p.Prime).two_le
      (Ideal.pow_mem_pow (show c m ∈ I from congrFun he m) _)
  have hn : d ^ p ∉ I := by rw [iff,map_pow]; exact pow_ne_zero _ hd
  obtain ⟨u,hu,he⟩ := annihilate I hn hm b ((iff b).mpr hb)
  rw [iff] at hu
  filter_upwards [(Berk.continuous_eval u).continuousAt.eventually_ne hu] with z hz
  exact (mul_eq_zero.mp (show z u * z b = 0 by rw [← map_mul,he,map_zero])).resolve_left hz

end OAI.AlgebraicGeometry.Langlands.Affinoid
