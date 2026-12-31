module

public import OAI.ArithmeticGeometry.Langlands.NATensor.TensorNorm
public import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Algebra.Module.Submodule.Union
import Mathlib.RingTheory.Artinian.Module

/-!
# Lang extension over a coefficient algebra: near 1
-/

set_option autoImplicit false

noncomputable section
namespace OAI.ArithmeticGeometry.Langlands.Lang
open scoped TensorProduct NATensor
open Topology Filter

variable {k A U G : Type} [Monoid G]

local notation "R" => A ⊗[k] U

section Basic
variable [Field k] [Ring A] [Algebra k A]
variable [Ring U] [Algebra k U] [MulSemiringAction G U] [SMulCommClass G k U]

variable (k A U) in

/-- Galois action on the second factor. -/
@[expose] public def act (g : G) : R →ₐ[k] R :=
  Algebra.TensorProduct.map (AlgHom.id _ _) (MulSemiringAction.toAlgHom _ _ g)

public theorem act_tmul (g : G) (x : A) (y : U) :
    act k A U g (x ⊗ₜ y) = x ⊗ₜ (g • y) := rfl

public theorem act_include (g : G) (x : A) :
    act k A U g (Algebra.TensorProduct.includeLeft (S := k) x) = Algebra.TensorProduct.includeLeft (S := k) x := by
  change act k A U g (x ⊗ₜ 1) = x ⊗ₜ 1
  rw [act_tmul, smul_one]

public theorem act_mul_apply (g h : G) (x : R) : act k A U (g*h) x = act k A U g (act k A U h x) := by
  induction x with
  | tmul => simp [act_tmul, mul_smul]
  | add _ _ hx hy => simp [hx, hy]

public theorem act_one_apply (x : R) : act k A U (1:G) x = x := by
  induction x with
  | tmul => simp [act_tmul]
  | add _ _ hx hy => simp [hx, hy]
end Basic

variable [NontriviallyNormedField k] [CompleteSpace k]
variable [NormedField U] [NormedAlgebra k U] [IsUltrametricDist U]
variable [MulSemiringAction G U] [SMulCommClass G k U]
variable [NormedRing A] [NormedAlgebra k A] [FiniteDimensional k A]

public theorem continuous_eval_act [TopologicalSpace G] [ContinuousSMul G U] (x : R) : Continuous (fun g : G => act k A U g x) := by
  induction x with
  | tmul => simp only [act_tmul]; exact (NATensor.continuous_tmul _).comp (continuous_id.smul continuous_const)
  | add _ _ hx hy => simp only [map_add]; exact hx.add hy

variable [IsIsometricSMul G U]
private theorem continuous_act (g : G) : Continuous (act k A U g : R → R) := by
  refine ((act k A U g).toLinearMap.mkContinuous 1 ?_).continuous
  refine NATensor.norm_le (act k A U g) (map_add _) zero_le_one ?_
  intro x y
  rw [act_tmul, one_mul]
  exact (NATensor.norm_tmul_le ..).trans_eq (congrArg (‖x‖ * ·)
    ((isometry_smul _ g).norm_map_of_map_zero (smul_zero g) y))

private theorem exists_series {B : Type} [NormedRing B] [IsUltrametricDist B]
    [CompleteSpace B] (φ : B →+* B) (hφ : Continuous φ) (d : B) {r : ℝ}
    (hr : 0 ≤ r) (ha : r < 1) (b : ℕ → B) (bz : b 0 = 1)
    (hb : ∀ i, ‖b (i+1)‖ ≤ r*r^i)
    (step : ∀ i, φ (b (i+1)) - b (i+1) = d*b i) :
    ∃ x, IsUnit x ∧ φ x - x = d*x := by
  let s : ℕ → B := fun n => ∑ i ∈ Finset.range (n+1), b i
  have sz : s 0 = 1 := by simp [s, bz]
  have ss (i) : s (i+1) = s i + b (i+1) := Finset.sum_range_succ ..
  obtain ⟨x, hx⟩ : ∃ x, Tendsto s atTop (𝓝 x) := by
    refine cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric r r ha ?_)
    intro i
    rw [ss, dist_comm, dist_eq_norm, add_sub_cancel_left]
    exact hb i
  refine ⟨x, ?_, ?_⟩
  · have : ‖1 - x‖ ≤ r := by
      refine le_of_tendsto_of_tendsto' (tendsto_const_nhds.sub hx).norm tendsto_const_nhds ?_
      intro n
      induction n with
      | zero => rw [sz, sub_self, norm_zero]; exact hr
      | succ i ih =>
        rw [ss, ← sub_sub, sub_eq_add_neg (1-_)]
        exact (IsUltrametricDist.norm_add_le_max ..).trans (max_le ih (by
          rw [norm_neg]
          exact (hb i).trans (mul_le_of_le_one_right (hr)
            (pow_le_one₀ (hr) ha.le))))
    simpa using isUnit_one_sub_of_norm_lt_one (this.trans_lt ha)
  have step' (i) : φ (s (i+1)) - s (i+1) = d * s i := by
    simp only [s, map_sum, ← Finset.sum_sub_distrib]
    rw [Finset.sum_range_succ']
    simp only [step, ← Finset.mul_sum]
    simp [bz]
  have hx' := hx.comp (tendsto_add_atTop_nat 1)
  have e : φ x - x = d * x :=
    tendsto_nhds_unique_of_eventuallyEq
      ((hφ.continuousAt.tendsto.comp hx').sub hx')
      (tendsto_const_nhds.mul hx) (Eventually.of_forall step')
  exact e

public theorem lang_close [CompleteSpace U] {h : G}
    (hh : ∀ x : U, ∃ y, ‖y‖ ≤ ‖x‖ ∧ h • y - y = x)
    (a : A) (ha : ‖a - 1‖ < 1) :
    ∃ x : R, IsUnit x ∧ act k A U h x = Algebra.TensorProduct.includeLeft (S := k) a * x := by
  choose L hL hL' using hh
  let c : ℕ → U := Nat.rec 1 (fun _ => L)
  have hc (i) : ‖c i‖ ≤ 1 := by
    induction i with
    | zero => simp [c]
    | succ i ih => exact (hL (c i)).trans ih
  let d := a - 1
  let b : ℕ → R := fun i => (d^i) ⊗ₜ c i
  have hb (i) : ‖b (i+1)‖ ≤ ‖d‖ * ‖d‖^i := by
    rw [← pow_succ']
    exact (NATensor.norm_tmul_le ..).trans
      ((mul_le_of_le_one_right (norm_nonneg (d^(i+1))) (hc (i+1))).trans (norm_pow_le' d i.succ_pos))
  have step (i) : act k A U h (b (i+1)) - b (i+1) = Algebra.TensorProduct.includeLeft (S := k) d * b i := by
    dsimp only [b]
    rw [act_tmul, ← TensorProduct.tmul_sub,
      show h • c (i+1) - c (i+1) = c i from hL' (c i)]
    change _ = (d ⊗ₜ 1) * _
    rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, pow_succ']
  have bz : b 0 = 1 := by simp only [b, c, pow_zero]; rfl
  obtain ⟨x, xu, e⟩ := exists_series (act k A U h).toRingHom (continuous_act h)
    (Algebra.TensorProduct.includeLeft (S := k) d) (norm_nonneg d) ha b bz hb step
  refine ⟨x, xu, ?_⟩
  dsimp only [d] at e
  rw [map_sub, map_one, sub_mul, one_mul, sub_left_inj] at e
  exact e

end OAI.ArithmeticGeometry.Langlands.Lang
end

/-!
# Finite descent for Lang
-/

set_option autoImplicit false

noncomputable section
namespace OAI.ArithmeticGeometry.Langlands.Lang

open Finset
open scoped TensorProduct

variable {k A U G : Type}

private theorem unit_avoidance [Field k] [Infinite k] [CommRing A] [Algebra k A]
    [IsArtinianRing A] (S : Submodule k A)
    (h : ∀ I : Ideal A, (∀ x ∈ S, x ∈ I) → I = ⊤) :
    ∃ x ∈ S, IsUnit x := by
  classical
  let T := {I : Ideal A | I.IsMaximal}
  let : Fintype T := (IsArtinianRing.setOfPred_isMaximal_finite A).fintype
  let p (I : T) : Submodule k S :=
    (I.1.restrictScalars k).comap S.subtype
  have hp (I : T) : p I ≠ ⊤ := by
    intro he
    refine I.2.ne_top (h _ fun x hx => ?_)
    change (⟨x, hx⟩ : S) ∈ p I; rw [he]; trivial
  obtain ⟨x, _, hx⟩ := Set.exists_of_ssubset
    (Submodule.iUnion_ssubset_of_forall_ne_top_of_card_lt univ p hp (by simpa using IsArtinianRing.setOfPred_isMaximal_finite A))
  refine ⟨x, x.2, ?_⟩
  rw [← Ideal.span_singleton_eq_top]
  by_contra htop
  obtain ⟨I, hI, hxI⟩ := Ideal.exists_le_maximal _ htop
  exact hx (Set.mem_iUnion₂.mpr ⟨⟨I, hI⟩, mem_univ _, hxI (Ideal.subset_span (Set.mem_singleton _))⟩)

private theorem descend [Field k] [Infinite k] [CommRing A] [Algebra k A] [IsArtinianRing A]
    {n N : ℕ} (hn : n ≠ 0)
    (f : ℕ → A →ₐ[k] A) (fone : ∀ x, f 0 x = x)
    (fs : ∀ i x, f 1 (f i x) = f (i+1) x)
    (a : A) (ua : IsUnit a) (fa : f 1 a = a)
    (b c : ℕ → A) (bc : ∀ j, f n (c j) = c j)
    (res : ∀ i < n, ∑ j ∈ range N, b j * f i (c j) = if i = 0 then 1 else 0)
    (x : A) (xu : IsUnit x) (xe : f n x = a^n * x) :
    ∃ y, IsUnit y ∧ f 1 y = a * y := by
  let v : A := ↑(ua.unit⁻¹)
  have av : a*v = 1 := ua.unit.mul_inv
  have fv : f 1 v = v := ua.mul_right_inj.mp (by
    calc
      a * _ = f 1 (a*v) := by rw [map_mul, fa]
      _ = a*v := by rw [av, map_one])
  let S : Submodule k A :=
    (f 1).toLinearMap.eqLocus (LinearMap.mulLeft k a)
  let F (i) (y : A) := v^i * f i y
  let z j := ∑ i ∈ range n, F i (x * c j)

  have hz (j) : z j ∈ S := by
    change f 1 (z j) = a * z j
    have step (i y) : f 1 (F i y) = a * F (i+1) y := by
      dsimp only [F]
      rw [map_mul, map_pow, fv, fs, pow_succ', ← mul_assoc, ← mul_assoc, av, one_mul]
    have per : F n (x * c j) = F 0 (x * c j) := by
      dsimp only [F]
      rw [fone, map_mul, xe, bc, pow_zero, ← mul_assoc, ← mul_assoc,
        ← mul_pow, mul_comm v, av, one_pow, mul_assoc]
    have shift := (sum_range_succ' (fun i => F i (x * c j)) n).symm
    rw [sum_range_succ, per] at shift
    simp only [z, map_sum, step, ← mul_sum, add_right_cancel shift]
  have recov : ∑ j ∈ range N, b j * z j = x := by
    have he i j : b j * F i (x * c j) = F i x * (b j * f i (c j)) := by
      dsimp only [F]
      rw [map_mul, ← mul_assoc, ← mul_assoc, ← mul_assoc]
      ac_rfl
    simp only [z, mul_sum, he]
    rw [sum_comm]
    simp only [← mul_sum]
    rw [sum_congr rfl (fun i hi => congrArg (F i x * ·) (res i (mem_range.mp hi)))]
    simp [F, fone, Nat.pos_of_ne_zero hn]
  obtain ⟨y, hy, yu⟩ := unit_avoidance S fun I h =>
    I.eq_top_of_isUnit_mem (recov ▸ I.sum_mem (fun j _ => I.mul_mem_left _ (h _ (hz j)))) xu
  exact ⟨y, yu, hy⟩

variable [Monoid G] [NormedField U] [MulSemiringAction G U]

/-- Inputs for all positive powers: additive Lang and cyclic resolution. -/
public structure Good (U : Type) [NormedField U] [MulSemiringAction G U] (g : G) : Prop where
  additive (n : ℕ) : n ≠ 0 → ∀ x : U, ∃ y, ‖y‖ ≤ ‖x‖ ∧ (g^n) • y - y = x
  resolution (n : ℕ) : n ≠ 0 → ∃ (N : ℕ) (b c : ℕ → U), (∀ j, (g^n) • c j = c j) ∧
    ∀ i < n, ∑ j ∈ range N, b j * ((g^i) • c j) = if i=0 then 1 else 0

variable [NontriviallyNormedField k] [CompleteSpace k] [NormedAlgebra k U]
variable [IsUltrametricDist U] [CompleteSpace U] [SMulCommClass G k U] [IsIsometricSMul G U]
variable [NormedCommRing A] [NormedAlgebra k A] [FiniteDimensional k A]

local notation "R" => A ⊗[k] U
local notation "L" => (Algebra.TensorProduct.includeLeft : A →ₐ[k] R)
local notation "ι" => (Algebra.TensorProduct.includeRight : U →ₐ[k] R)

public theorem Good.lang_comm {g : G} (hg : Good U g) (a : A)
    {n : ℕ} (hn : n ≠ 0) (ha : ‖a^n - 1‖ < 1) :
    ∃ x : R, IsUnit x ∧ act k A U g x = L a * x := by
  have := Module.Finite.of_basis ((Module.finBasis k A).baseChange U)
  have : IsArtinianRing (U ⊗[k] A) := IsArtinianRing.of_finite U _
  have : IsArtinianRing R :=
    (Algebra.TensorProduct.comm k U A).toRingEquiv.isArtinianRing
  have : CompleteSpace A := FiniteDimensional.complete k A
  have ua : IsUnit a := by
    rw [← isUnit_pow_iff hn]
    rw [norm_sub_rev] at ha
    simpa using isUnit_one_sub_of_norm_lt_one ha
  obtain ⟨x, xu, xe⟩ := lang_close (k:=k) (hg.additive n hn) (a^n) ha
  rw [map_pow] at xe
  obtain ⟨N, b, c, hc, res⟩ := hg.resolution n hn
  let f i := act k A U (g^(i : ℕ))
  have fc (i) (y : U) : f i (ι y) = ι ((g^i) • y) := rfl
  have fe : f 1 = act k A U g := by simp [f]
  rw [← fe]
  refine descend hn (N:=N) f ?_ ?_ (L a) (ua.map _) (act_include ..)
    (fun j => ι (b j)) (fun j => ι (c j)) ?_ ?_ x xu xe
  · intro y; simp [f, act_one_apply]
  · intro i y; dsimp only [f]; rw [pow_one, pow_succ', act_mul_apply]
  · intro j; rw [fc, hc]
  · intro i hi
    simp only [fc, ← map_mul, ← map_sum, res i hi]
    split <;> simp only [map_one, map_zero]

end OAI.ArithmeticGeometry.Langlands.Lang
end

/-!
# Lang over noncommutative coefficient algebras
-/

set_option autoImplicit false

noncomputable section
namespace OAI.ArithmeticGeometry.Langlands.Lang
open Topology
open scoped TensorProduct

variable {k A U G : Type}
variable [Monoid G] [TopologicalSpace G] [NormedField U] [MulSemiringAction G U]
variable [NontriviallyNormedField k] [CompleteSpace k] [NormedAlgebra k U]
variable [IsUltrametricDist U] [CompleteSpace U] [SMulCommClass G k U]
variable [IsIsometricSMul G U] [ContinuousSMul G U]

@[expose] public def graph (U : Type) [NormedField U] [MulSemiringAction G U]
    [Monoid A] [TopologicalSpace A] (g : G) (a : A) : Set (G × A) :=
  closure {z | ∃ n : ℕ, z.2 = a^n ∧ ∀ x : U, z.1 • x = (g^n) • x}

local notation "L" => (Algebra.TensorProduct.includeLeft : A →ₐ[k] A ⊗[k] U)

omit [CompleteSpace U] [IsIsometricSMul G U] in
open scoped NATensor in
private theorem extends_graph [NormedCommRing A] [NormedAlgebra k A] [FiniteDimensional k A]
    (g : G) (a : A) (x : A ⊗[k] U) (hx : act k A U g x = L a * x) {h : G} {b : A}
    (hm : (h,b) ∈ graph U g a) :
    act k A U h x = L b * x := by
  have hL : Continuous L := (L).toLinearMap.continuous_of_finiteDimensional

  have hc : IsClosed {z : G × A | act k A U z.1 x = L z.2 * x} :=
    isClosed_eq ((continuous_eval_act _).comp continuous_fst)
      ((hL.comp continuous_snd).mul continuous_const)
  unfold graph at hm
  change (h,b) ∈ {z : G × A | act k A U z.1 x = L z.2 * x}
  refine closure_minimal ?_ hc hm
  rintro ⟨s,b'⟩ ⟨n,hn,h⟩
  change b' = _ at hn
  subst b'
  have e (y) : act k A U s y = act k A U (g^n) y := by
    induction y with
    | tmul => rw [act_tmul, act_tmul, h]
    | add _ _ h₁ h₂ => simp [h₁, h₂]
  change act k A U s x = L (a^n) * x
  rw [e]
  clear h e
  induction n with
  | zero => rw [pow_zero, act_one_apply, pow_zero, map_one, one_mul]
  | succ n ih =>
    rw [pow_succ', act_mul_apply, ih, map_mul, act_include, hx, ← mul_assoc,
      pow_succ, map_mul]

private theorem lift_graph {G A S U : Type} [TopologicalSpace G] [Monoid G]
    [NormedField U] [MulSemiringAction G U]
    [Monoid A] [Monoid S] [TopologicalSpace A] [TopologicalSpace S]
    (f : S →* A) (hf : IsClosedEmbedding f) {g h : G} {a : S} {b : A}
    (hm : (h,b) ∈ graph U g (f a)) :
    ∃ c, f c = b ∧ (h,c) ∈ graph U g a := by
  have : (h,b) ∈ (Prod.map id f) '' graph U g a := by
    unfold graph at hm ⊢
    rw [← ((IsClosedEmbedding.id (X := G)).prodMap hf).closure_image_eq]
    refine closure_mono ?_ hm
    rintro ⟨h,b⟩ ⟨n,hb,he⟩
    change b = _ at hb
    refine ⟨(h,a^n), ⟨n, rfl, he⟩, ?_⟩
    simp [hb]
  rcases this with ⟨⟨h',c⟩, hm', he⟩
  cases he
  exact ⟨c, rfl, hm'⟩

variable [NormedRing A] [NormedAlgebra k A]

private theorem via_closed {S : Type}
    [NormedCommRing S] [NormedAlgebra k S] [FiniteDimensional k S]
    (f : S →ₐ[k] A) (hf : IsClosedEmbedding f)
    (g : G) (hg : Good U g) (a : S) {n : ℕ} (hn : n ≠ 0) (ha : ‖a^n - 1‖ < 1) :
    ∃ x : A ⊗[k] U, IsUnit x ∧
      ∀ h b, (h,b) ∈ graph U g (f a) →
        act k A U h x = L b * x ∧ act k A U h x = x * L b := by
  obtain ⟨x, hx, hx'⟩ := hg.lang_comm (k:=k) a hn ha
  let F : S ⊗[k] U →ₐ[k] A ⊗[k] U := Algebra.TensorProduct.map f (AlgHom.id _ _)
  refine ⟨F x, hx.map _, ?_⟩
  intro h b hb
  obtain ⟨c, rfl, hc⟩ := lift_graph f.toMonoidHom hf hb
  have he := congrArg F (extends_graph _ _ x hx' hc)
  have comm (y) : F (act k S U h y) = act k A U h (F y) := by
    induction y with
    | tmul => rfl
    | add _ _ h₁ h₂ => simp [h₁, h₂]
  rw [comm] at he
  constructor
  · rw [map_mul] at he; exact he
  · rw [mul_comm, map_mul] at he; exact he

/-- Lang with integral matrix parameter in any normed algebra.
No topology needed on tensor coefficients in the conclusion. -/
public theorem Good.lang {g : G} (hg : Good U g) (a : A) (hi : IsIntegral k a)
    {n : ℕ} (hn : n ≠ 0) (ha : ‖a^n - 1‖ < 1) :
    ∃ x : A ⊗[k] U, IsUnit x ∧
      ∀ h b, (h,b) ∈ graph U g a →
        act k A U h x = L b * x ∧ act k A U h x = x * L b := by
  let S := Algebra.adjoin k {a}
  let a' : S := ⟨a, Algebra.subset_adjoin rfl⟩
  have : Module.Finite k S := Algebra.finite_adjoin_simple_of_isIntegral hi
  have hc : IsClosed (S : Set A) := S.toSubmodule.closed_of_finiteDimensional
  have comm : IsMulCommutative S := Algebra.isMulCommutative_adjoin k (s := {a}) (by simp)
  let : NormedCommRing S := { (inferInstance : NormedRing S) with mul_comm := comm.is_comm.comm }
  exact via_closed S.val hc.isClosedEmbedding_subtypeVal g hg a' hn ha

end OAI.ArithmeticGeometry.Langlands.Lang
end
