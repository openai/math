module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.WaveSpectralContour
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Spectral.ContourAux
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fredholm
public import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
public import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Quasi-compact spectral analysis

Proofs behind `Quasi`; also used by `Floquet` and `Observe`.

* `qc_fred`: Fredholm of index zero for `1 - A` when
  quasi-compact at radius one (parametrix; deformation).
* `qc_small`: raising to high powers beats any
  required constant in quasi-compactness.
* `finite_eigen`: finiteness of the outer eigenvalues
  (Riesz separation for a high power).
* `finite_outer`: outer projection has finite rank.
* `no_decay_obs`: in finite dimension with no eigenvalues
  of modulus < 1, a real-linear observation tending to zero
  on an orbit must vanish there.
  Induct on dimension, dropping an eigenvalue z using
  the quadratic with roots z, conj z (real coefficients).
* `prime_ok`: no new multiplier-one obstructions after
  a sufficiently large prime repetition.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Spectral

set_option autoImplicit false
open scoped Accelerate FastAdditive

noncomputable section

open Filter ContinuousLinearMap Function
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {A B K : E →L[ℂ] E} {r : ℝ} {z : ℂ}

local notation "End" => (E →L[ℂ] E)

abbrev Cpt (K : End) := IsCompactOperator K

lemma Cpt.plus (h : Cpt A) (h' : Cpt B) : Cpt (A + B) := h.add h'
lemma Cpt.minus (h : Cpt A) (h' : Cpt B) : Cpt (A - B) := h.sub h'
lemma Cpt.left (h : Cpt K) (A : End) : Cpt (A * K) := h.clm_comp A
lemma Cpt.right (h : Cpt K) (A : End) : Cpt (K * A) := h.comp_clm A
lemma cpt_zero : Cpt (0 : End) := isCompactOperator_zero

lemma cpt_pow (h : Cpt (A - B)) (n : ℕ) : Cpt (A ^ n - B ^ n) := by
  induction n with
  | zero => rw [pow_zero, pow_zero, sub_self]; exact cpt_zero
  | succ n ih =>
    rw [pow_succ, pow_succ, ← sub_add_sub_cancel _ (B ^ n * A), ← sub_mul, ← mul_sub]
    exact (ih.right A).plus (h.left _)

lemma unit_smul (hz : z ≠ 0) (h : IsUnit A) : IsUnit (z • A) :=
  h.smul (Units.mk0 z hz)

lemma unit_scale (hz : z ≠ 0) : IsUnit (z • (1 : End)) := unit_smul hz isUnit_one

lemma mem_res : z ∈ resolventSet ℂ A ↔ IsUnit (z • 1 - A) := by
  rw [← Algebra.algebraMap_eq_smul_one]
  rfl

lemma qc_scale (h : QuasiCompact A r) (hz : ‖z‖ * r ≤ 1) :
    QuasiCompact (z • A) 1 := by
  obtain ⟨m, K, hm, hK, hb⟩ := h.split
  refine ⟨zero_lt_one, m, z ^ m • K, hm, hK.smul _, ?_⟩
  rw [smul_pow, ← smul_sub, norm_smul, norm_pow]
  have hz' : ‖z‖ ≤ 1 / r := (le_div_iff₀ h.pos).mpr hz
  calc
    _ ≤ (1 / r) ^ m * ‖A ^ m - K‖ := mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (norm_nonneg _) hz' m) (norm_nonneg _)
    _ < (1 / r) ^ m * r ^ m := mul_lt_mul_of_pos_left hb (pow_pos (one_div_pos.mpr h.pos) _)
    _ = 1 ^ m := by rw [← mul_pow, div_mul_cancel₀ _ h.pos.ne']

section Index
variable [CompleteSpace E]

lemma isUnit_fred (h : IsUnit A) : Fredholm A 0 :=
  Fredholm.of_bijective (isUnit_iff_bijective.mp h)

-- If `B * A = A * B` is a unit minus compact,
-- then A has a parametrix.

lemma param (U : (End)ˣ) (hK : Cpt K)
    (h₁ : B * A = ↑U - K) (h₂ : A * B = ↑U - K) :
    ∃ k, Fredholm A k := by
  apply Fredholm.of_parametrix ((↑U⁻¹ : End) * B) (B * (↑U⁻¹ : End))
  · change Cpt ((↑U⁻¹ : End) * B * A - 1)
    rw [mul_assoc, h₁, mul_sub, U.inv_mul, sub_right_comm, sub_self]
    exact cpt_zero.minus (hK.left _)
  · change Cpt (A * (B * (↑U⁻¹ : End)) - 1)
    rw [← mul_assoc, h₂, sub_mul, U.mul_inv, sub_right_comm, sub_self]
    exact cpt_zero.minus (hK.right _)

lemma qc_some_index (h : QuasiCompact A 1) : ∃ k, Fredholm (1 - A) k := by
  obtain ⟨m, K, _, hK, hb⟩ := h.split
  rw [one_pow] at hb
  let U := Units.oneSub _ hb
  have e : 1 - A ^ m = ↑U - K := by
    change _ = (1 - (A ^ m - K)) - K
    rw [sub_sub, sub_add_cancel]
  exact param U hK ((geom_sum_mul_neg A m).trans e) ((mul_neg_geom_sum A m).trans e)

lemma qc_fred (h : QuasiCompact A 1) : Fredholm (1 - A) 0 := by
  let X := fun t : Set.Icc (0 : ℝ) 1 => 1 - ((t : ℝ) : ℂ) • A
  have hc : Continuous X := by unfold X; fun_prop
  have hall (t : Set.Icc (0 : ℝ) 1) : ∃ k, Fredholm (X t) k := by
    apply qc_some_index
    apply qc_scale h
    rw [mul_one, Complex.norm_real, Real.norm_of_nonneg t.2.1]
    exact t.2.2
  have h0 : Fredholm (X ⟨0, le_rfl, zero_le_one⟩) 0 := by
    simpa only [X, Complex.ofReal_zero, zero_smul, sub_zero]
      using isUnit_fred (A := (1 : End)) isUnit_one
  have h1 := Fredholm.propagate hc hall h0 ⟨1, zero_le_one, le_rfl⟩
  simpa only [X, Complex.ofReal_one, one_smul] using h1

end Index

def compactPart (A K : End) (n m : ℕ) : End :=
  A ^ (n * m) - (A ^ n - K) ^ m

lemma cpt_part (h : Cpt K) (n m : ℕ) : Cpt (compactPart A K n m) := by
  rw [compactPart, pow_mul]
  exact cpt_pow (by rwa [sub_sub_cancel]) m

lemma part_bound {n m : ℕ} (hm : 0 < m) :
    ‖A ^ (n * m) - compactPart A K n m‖ ≤ ‖A ^ n - K‖ ^ m := by
  rw [compactPart, sub_sub_cancel]
  exact norm_pow_le' _ hm

lemma grow_small {c r ε : ℝ} (hc : 0 ≤ c) (hcr : c < r) (hε : 0 < ε) :
    ∃ m : ℕ, 0 < m ∧ c ^ m < r ^ m * ε := by
  have hr := hc.trans_lt hcr
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hc hr.le)
    ((div_lt_one hr).mpr hcr)
  obtain ⟨m, hm, hm'⟩ := ((eventually_gt_atTop 0).and
    (ht.eventually (eventually_lt_nhds hε))).exists
  rw [div_pow, div_lt_iff₀ (pow_pos hr m), mul_comm ε] at hm'
  exact ⟨m, hm, hm'⟩

lemma qc_small (h : QuasiCompact A r) {ε : ℝ} (hε : 0 < ε) :
    ∃ (n : ℕ) (K : End), 0 < n ∧ Cpt K ∧ ‖A ^ n - K‖ < r ^ n * ε := by
  obtain ⟨n, K, hn, hK, hb⟩ := h.split
  obtain ⟨m, hm, hm'⟩ := grow_small (norm_nonneg _) hb hε
  rw [← pow_mul] at hm'
  exact ⟨n * m, _, Nat.mul_pos hn hm, cpt_part hK n m, (part_bound hm).trans_lt hm'⟩

lemma lower_rate {n : ℕ} {c : ℝ} (hr : 0 < r) (hc : c < r ^ n) :
    ∃ s, 0 < s ∧ s < r ∧ c < s ^ n := by
  obtain ⟨s, hs, hs', hs''⟩ := ((frequently_lt_nhds r).and_eventually
    ((eventually_gt_nhds hr).and
      (((continuous_id.pow n).tendsto r).eventually (eventually_gt_nhds hc)))).exists
  exact ⟨s, hs', hs, hs''⟩

lemma qc_lower (h : QuasiCompact A r) : ∃ s < r, QuasiCompact A s := by
  obtain ⟨n, K, hn, hK, hb⟩ := h.split
  obtain ⟨s, hs, hsr, hbs⟩ := lower_rate h.pos hb
  exact ⟨s, hsr, hs, n, K, hn, hK, hbs⟩

section Riesz
open Module Set

lemma riesz {V W : Submodule ℂ E} [FiniteDimensional ℂ V]
    (h : V < W) : ∃ x ∈ W, ‖x‖ ≤ 3 ∧ ∀ y ∈ V, 1 ≤ ‖x - y‖ := by
  let U := V.comap W.subtype
  have hc : IsClosed (U : Set W) :=
    V.closed_of_finiteDimensional.preimage continuous_subtype_val
  obtain ⟨z, hz, hz'⟩ := Set.exists_of_ssubset (show (V : Set E) ⊂ W from h)
  obtain ⟨x, hx, hx'⟩ := riesz_lemma_of_norm_lt (c := (2 : ℂ)) (R := 3)
    (by norm_num) (by norm_num) hc ⟨⟨z, hz⟩, hz'⟩
  exact ⟨x, x.property, hx, fun y hy => hx' ⟨y, h.le hy⟩ hy⟩

-- If B has upper triangular action on an infinite flag, with diagonal
-- entries large, it cannot be too close to compact.

lemma sep_triangular {z : ℕ → ℂ} (hz : ∀ i, r ≤ ‖z i‖) (hr : 0 < r)
    {W : ℕ → Submodule ℂ E} (hW : StrictMono W) [∀ i, FiniteDimensional ℂ (W i)]
    (he : ∀ i x, x ∈ W (i + 1) → B x - z i • x ∈ W i)
    (hK : Cpt K) (hb : ‖B - K‖ < r * (1 / 12)) : False := by
  choose x hx hx' hx'' using fun i => riesz (hW (Nat.lt_succ_self i))
  obtain ⟨i, j, hij, close⟩ : ∃ i j, i < j ∧ ‖K (x j - x i)‖ < r / 2 := by
    have hc := (show IsCompactOperator K from hK).isCompact_closure_image_closedBall
      (f := K.toLinearMap) 3
    obtain ⟨_, _, p, hp, ht⟩ := hc.tendsto_subseq (x := fun i => K (x i))
      (fun i => subset_closure ⟨_, mem_closedBall_zero_iff.mpr (hx' i), rfl⟩)
    obtain ⟨m, hm⟩ := Metric.cauchySeq_iff.mp ht.cauchySeq (r / 2) (half_pos hr)
    refine ⟨_, _, hp (Nat.lt_succ_self m), ?_⟩
    rw [map_sub, ← dist_eq_norm]
    exact hm _ (Nat.le_succ _) _ le_rfl
  have hw : x i ∈ W j := hW.monotone hij (hx i)
  have hd : x j - x i ∈ W (j + 1) :=
    (W _).sub_mem (hx _) (hW.monotone (Nat.le_succ j) hw)
  let d := x j - x i
  -- Modulo W j, B d = z j • x j. Thus B d is large.
  have far := hx'' j _ ((W j).sub_mem hw ((W j).smul_mem (z j)⁻¹ (he j d hd)))
  have hk := mul_le_mul_of_nonneg_left far (norm_nonneg (z j))
  have hn := norm_pos_iff.mp (hr.trans_le (hz j))
  rw [mul_one, ← norm_smul, ← sub_add, smul_add, smul_smul, mul_inv_cancel₀ hn,
    one_smul, show z j • d + (B d - z j • d) = B d by rw [add_comm, sub_add_cancel]] at hk
  have bd : ‖B d - K d‖ ≤ r * (1 / 12) * (3 + 3) :=
    (B - K).le_of_opNorm_le_of_le hb.le
      ((norm_sub_le _ _).trans (add_le_add (hx' _) (hx' _)))
  change ‖K d‖ < _ at close
  linarith only [hk, close, bd, norm_le_norm_sub_add (B d) (K d), hz j]

lemma pow_eigen {x : E} (hx : A x = z • x) (n : ℕ) : (A ^ n) x = z ^ n • x := by
  induction n with
  | zero => rw [pow_zero, pow_zero, one_smul]; rfl
  | succ n ih => rw [pow_succ', mul_apply_eq_comp, ih, map_smul, hx, smul_smul, pow_succ]

lemma finite_eigen (h : QuasiCompact A r) (S : Set ℂ)
    (hs : ∀ z ∈ S, r ≤ ‖z‖ ∧ ∃ x, x ≠ 0 ∧ A x = z • x) :
    S.Finite := by
  by_contra hn
  let f := Set.Infinite.natEmbedding S hn
  let z := fun i => (f i : ℂ)
  choose v hv he using fun i => (hs (z i) (f i).property).2
  have hi : LinearIndependent ℂ v :=
    Module.End.eigenvectors_linearIndependent' A.toLinearMap z
      (Subtype.val_injective.comp f.injective) _ (fun i =>
        ⟨Module.End.mem_eigenspace_iff.mpr (he i), hv i⟩)
  let W (i : ℕ) := Submodule.span ℂ (v '' Iio i)
  have hw {i j} (hij : i < j) : v i ∈ W j := Submodule.subset_span ⟨i, hij, rfl⟩
  have hW : StrictMono W := by
    intro i j hij
    refine lt_of_le_not_ge (Submodule.span_mono (image_mono (Iio_subset_Iio hij.le))) ?_
    intro hle
    apply hi.notMem_span i
    exact Submodule.span_mono (image_mono (fun _ hk => (mem_Iio.mp hk).ne)) (hle (hw hij))
  have : ∀ i, FiniteDimensional ℂ (W i) := fun i =>
    FiniteDimensional.span_of_finite ℂ ((finite_Iio i).image v)
  obtain ⟨n, K, _, hK, hb⟩ := qc_small h (ε := 1 / 12) (by norm_num)
  have hz (i) : r ^ n ≤ ‖z i ^ n‖ := by
    rw [norm_pow]
    exact pow_le_pow_left₀ h.pos.le (hs _ (f i).property).1 n
  refine sep_triangular (z := fun i => z i ^ n) hz (pow_pos h.pos _) hW ?_ hK hb
  intro i
  let T := A ^ n - z i ^ n • 1
  change W (i + 1) ≤ (W i).comap T.toLinearMap
  apply Submodule.span_le.mpr
  rintro _ ⟨j, hj, rfl⟩
  change (A ^ n) (v j) - z i ^ n • v j ∈ W i
  rw [pow_eigen (he j), ← sub_smul]
  rcases (Nat.lt_succ_iff.mp hj).eq_or_lt with rfl | hj'
  · rw [sub_self, zero_smul]
    exact Submodule.zero_mem _
  · exact (W i).smul_mem _ (hw hj')

end Riesz

-- Factor the outer projection as a high power times a backward step,
-- so it is close to compact: rem_small estimates the contribution
-- from the noncompact term; finite_outer concludes that
-- (identity minus projection) is Fredholm.

lemma rem_small {X : Type*} [NormedRing X] {L R : X} {s C ε : ℝ} {n : ℕ}
    (hs : 0 < s) (hC : 0 < C) (hL : ‖L‖ < s ^ n * (ε / C))
    (hR : ‖R‖ ≤ C * s⁻¹ ^ n) :
    ‖L * R‖ < ε := calc
  _ ≤ ‖L‖ * (C * s⁻¹ ^ n) :=
    (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left hR (norm_nonneg _))
  _ < (s ^ n * (ε / C)) * (C * s⁻¹ ^ n) :=
    mul_lt_mul_of_pos_right hL (mul_pos hC (pow_pos (inv_pos.mpr hs) _))
  _ = ε := by
    rw [inv_pow, mul_assoc, ← mul_assoc (ε / C), div_mul_cancel₀ _ hC.ne',
      mul_comm ε, ← mul_assoc, mul_inv_cancel₀ (pow_pos hs n).ne', one_mul]

lemma finite_outer [CompleteSpace E] (h : QuasiCompact A r)
    {N : ℕ → E →L[ℂ] E} (hc : Cut A r N) : FiniteDimensional ℂ (N 0).range := by
  obtain ⟨s, hs, hq⟩ := qc_lower h
  obtain ⟨C, hC, hN⟩ := hc.outerEst s⁻¹ (inv_strictAnti₀ hq.pos hs)
  obtain ⟨n, K, _, hK, hb⟩ := qc_small hq (div_pos zero_lt_one hC)
  have hf := isUnit_fred (Units.oneSub _ (rem_small hq.pos hC hb (hN n))).isUnit
  change Fredholm (1 - (A ^ n - K) * N n) 0 at hf
  have hf' := hf.add_compact (K := -(K * N n)) (hK.right (N n)).neg
  have he := hc.pow_step 0 n
  rw [zero_add] at he
  rw [sub_mul, he, ← sub_add, add_neg_cancel_right] at hf'
  have := hf'.finite_ker
  apply Submodule.finiteDimensional_of_le (S₂ := (1 - N 0 : End).ker)
  rintro _ ⟨x, rfl⟩
  change N 0 x - (N 0 * N 0) x = 0
  rw [hc.mul_left, sub_self]

section Observe
open scoped ComplexConjugate

-- A finite-dimensional expanding space admits no decaying observations.
-- Drop an eigenvalue by a real quadratic recurrence.

def InvSpace (A : End) (V : Submodule ℂ E) := ∀ ⦃x⦄, x ∈ V → A x ∈ V

variable {V : Submodule ℂ E} {x : E}

lemma inv_eigen [FiniteDimensional ℂ V] (hV : InvSpace A V)
    (hx : x ∈ V) (hx' : x ≠ 0) :
    ∃ z : ℂ, ∃ y ∈ V, y ≠ 0 ∧ A y = z • y := by
  have : Nontrivial V :=
    ⟨⟨⟨x, hx⟩, 0, fun e => hx' (congrArg Subtype.val e)⟩⟩
  obtain ⟨z, hz⟩ := Module.End.exists_eigenvalue (A.toLinearMap.restrict hV)
  obtain ⟨y, hy, hy'⟩ := hz.exists_hasEigenvector
  exact ⟨z, y, y.property, fun e => hy' (Subtype.ext e),
    congrArg Subtype.val (Module.End.mem_eigenspace_iff.mp hy)⟩

lemma drop_lt [FiniteDimensional ℂ V] (hV : InvSpace B V)
    (hx : x ∈ V) (hx' : x ≠ 0) (hz : B x = 0) : V.map B.toLinearMap < V := by
  have hl : V.map B.toLinearMap ≤ V := by rintro _ ⟨v, hv, rfl⟩; exact hV hv
  refine lt_of_le_not_ge hl fun hge => ?_
  have hs : Surjective (B.toLinearMap.restrict hV) := fun y => by
    obtain ⟨v, hv, he⟩ := hge y.property
    exact ⟨⟨v, hv⟩, Subtype.ext he⟩
  have he : (⟨x, hx⟩ : V) = 0 :=
    (LinearMap.injective_iff_surjective.mpr hs) (by rw [map_zero]; exact Subtype.ext hz)
  exact hx' (congrArg Subtype.val he)

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
  {y : ℕ → F}

def diffZ (z : ℂ) (y : ℕ → F) (n : ℕ) := y (n + 1) - z • y n

lemma diff_lim (h : Tendsto y atTop (𝓝 0)) (z : ℂ) : Tendsto (diffZ z y) atTop (𝓝 0) := by
  unfold diffZ
  simpa only [smul_zero, sub_self, Function.comp_apply] using
    (h.comp (tendsto_add_atTop_nat 1)).sub (h.const_smul z)

lemma diff_kill (hz : 1 ≤ ‖z‖) (h : Tendsto y atTop (𝓝 0))
    (he : ∀ n, diffZ z y n = 0) (n : ℕ) : y n = 0 := by
  have hm : Monotone (fun k => ‖y k‖) := monotone_nat_of_le_succ fun k => by
    rw [sub_eq_zero.mp (he k), norm_smul]
    exact le_mul_of_one_le_left (norm_nonneg _) hz
  exact norm_le_zero_iff.mp ((hm.ge_of_tendsto h.norm n).trans_eq (norm_zero))

def RealLin (T : E → F) : Prop :=
  (∀ x y, T (x - y) = T x - T y) ∧
  (∀ (a : ℝ) x, T ((a : ℂ) • x) = (a : ℂ) • T x)

lemma expandQuad (z : ℂ) {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G] (a b c : G) :
    (c - conj z • b) - z • (b - conj z • a) =
    c - ((z + conj z) • b - (z * conj z) • a) := by
  rw [smul_sub, smul_smul, add_smul, sub_sub, ← add_sub_assoc, add_comm (conj z • b)]

lemma quadratic (T : E → F) (hT : RealLin T) (u v w : E) (z : ℂ) :
    T ((w - conj z • v) - z • (v - conj z • u)) =
    (T w - conj z • T v) - z • (T v - conj z • T u) := by
  rw [expandQuad, expandQuad, Complex.add_conj, Complex.mul_conj, hT.1, hT.1, hT.2, hT.2]

lemma quadratic_orbit (T : E → F) (hT : RealLin T) (A : End) (x : E) (z : ℂ) :
    let y := A x - conj z • x
    (fun n : ℕ => T ((A ^ n) (A y - z • y))) =
      diffZ z (diffZ (conj z) (fun n => T ((A ^ n) x))) := by
  dsimp only
  funext n
  unfold diffZ
  rw [map_sub, ← mul_apply_eq_comp, ← pow_succ, map_smul, map_sub,
    ← mul_apply_eq_comp, ← pow_succ, map_smul, map_sub,
    ← mul_apply_eq_comp, ← pow_succ, map_smul, quadratic T hT]

lemma no_decay_obs (T : E → F) (hT : RealLin T) [FiniteDimensional ℂ V]
    (hV : InvSpace A V)
    (he : ∀ z : ℂ, ∀ y ∈ V, y ≠ 0 → A y = z • y → 1 ≤ ‖z‖)
    (hx : x ∈ V) (ht : Tendsto (fun n : ℕ => T ((A ^ n) x)) atTop (𝓝 0)) :
    ∀ n : ℕ, T ((A ^ n) x) = 0 := by
  induction hm : Module.finrank ℂ V using Nat.strong_induction_on generalizing V x with
  | h m ih =>
    by_cases hx' : x = 0
    · intro n
      rw [hx', map_zero]
      simpa only [sub_self] using hT.1 x x
    obtain ⟨z, v, hv, hv', hev⟩ := inv_eigen hV hx hx'
    have hz := he z v hv hv' hev
    let B := A - z • 1
    let W := V.map B.toLinearMap
    have hB : InvSpace B V :=
      fun _ hw => V.sub_mem (hV hw) (V.smul_mem z hw)
    have hlt : W < V := drop_lt hB hv hv' (sub_eq_zero.mpr hev)
    have : FiniteDimensional ℂ W := Submodule.finiteDimensional_of_le hlt.le
    have hW : InvSpace A W := by
      rintro _ ⟨u, hu, rfl⟩
      refine ⟨A u, hV hu, ?_⟩
      change A (A u) - z • A u = A (A u - z • u)
      rw [map_sub, map_smul]
    let y := A x - conj z • x
    let x' := A y - z • y
    have hxw : x' ∈ W :=
      ⟨y, V.sub_mem (hV hx) (V.smul_mem _ hx), rfl⟩
    have hq : (fun n : ℕ => T ((A ^ n) x')) = _ := quadratic_orbit T hT A x z
    apply diff_kill (z := conj z) (by simpa only [Complex.norm_conj]) ht
    apply diff_kill hz (diff_lim ht _)
    rw [← hq]
    apply ih _ ((Submodule.finrank_lt_finrank_of_lt hlt).trans_eq hm) hW
      (fun w u hu => he w u (hlt.le hu)) hxw _ rfl
    rw [hq]
    exact diff_lim (diff_lim ht _) _

variable [CompleteSpace E]

lemma outer_space (h : LeftGap A r) : InvSpace A (outerProj A r).range := by
  rintro _ ⟨v, rfl⟩
  exact ⟨A v, DFunLike.congr_fun h.commute.eq.symm v⟩

lemma outer_eigen (h : LeftGap A r)
    (hx : x ∈ (outerProj A r).range) (hx' : x ≠ 0) (he : A x = z • x) :
    r ≤ ‖z‖ := by
  by_contra! hn
  obtain ⟨s, hs, hs'⟩ := exists_between hn
  have hsx : Slow A r x := by
    refine ⟨s, (norm_nonneg _).trans_lt hs, hs', ‖x‖, fun n => ?_⟩
    dsimp only
    rw [pow_eigen he, norm_smul, norm_pow, mul_comm ‖x‖]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hs.le n) (norm_nonneg _)
  have hzero : outerProj A r x = 0 := (cut h.gap).kill 0 hsx
  obtain ⟨y, rfl⟩ := hx
  exact hx' ((DFunLike.congr_fun h.idempotent.symm y).trans hzero)

lemma inner_lim (h : LeftGap A 1) :
    Tendsto (fun n : ℕ => A ^ n * (1 - outerProj A 1)) atTop (𝓝 0) := by
  obtain ⟨s, C, hs, hs', _, hb⟩ := h.pow_inner_bound
  apply squeeze_zero_norm hb
  simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one hs.le hs').const_mul C

lemma inner_apply (h : LeftGap A 1) (x : E) :
    Tendsto (fun n : ℕ => (A ^ n) (x - outerProj A 1 x)) atTop (𝓝 0) :=
  ((show Continuous (fun L : End => L x) from by fun_prop).tendsto _).comp (inner_lim h)

lemma outer_no_decay (h : LeftGap A 1)
    [FiniteDimensional ℂ (outerProj A 1).range]
    (T : E → F) (hT : RealLin T) (x : E)
    (hx : x ∈ (outerProj A 1).range)
    (ht : Tendsto (fun n : ℕ => T ((A ^ n) x)) atTop (𝓝 0)) :
    T x = 0 := by
  have hh := no_decay_obs T hT (outer_space h)
    (fun _ _ => outer_eigen h) hx ht 0
  rw [pow_zero] at hh
  exact hh

lemma outer_kill (h : LeftGap A 1)
    [FiniteDimensional ℂ (outerProj A 1).range]
    (T : E →L[ℂ] F) (x : E)
    (ht : Tendsto (fun n : ℕ => T ((A ^ n) x)) atTop (𝓝 0)) :
    T (outerProj A 1 x) = 0 := by
  refine outer_no_decay h T ⟨map_sub T, fun _ => map_smul T _⟩ _ ⟨x, rfl⟩ ?_
  simpa only [Function.comp_apply, map_sub, sub_sub_cancel, map_zero, sub_zero] using
    ht.sub ((T.continuous.tendsto _).comp (inner_apply h x))

end Observe

open Polynomial in
lemma prime_ok [CompleteSpace E]
    (hs : Set.Finite {z : ℂ | 1 ≤ ‖z‖ ∧ z ∈ spectrum ℂ A}) :
    ∀ᶠ n : ℕ in atTop, n.Prime → IsUnit (∑ k ∈ Finset.range n, A ^ k) := by
  obtain ⟨m, hm⟩ := (hs.image orderOf).bddAbove
  filter_upwards [eventually_gt_atTop m] with n hn hp
  cases subsingleton_or_nontrivial (End)
  · exact ⟨1, Subsingleton.elim _ _⟩
  let p := ∑ k ∈ Finset.range n, (X : ℂ[X]) ^ k
  have e : aeval A p = ∑ k ∈ Finset.range n, A ^ k := by
    simp only [p, map_sum, map_pow, aeval_X]
  by_contra hu
  rw [← e, ← spectrum.zero_mem_iff ℂ, spectrum.map_polynomial_aeval] at hu
  obtain ⟨z, hz, he⟩ := hu
  simp only [p, eval_finsetSum, eval_pow, eval_X] at he
  have he' := geom_sum_mul z n
  rw [he, zero_mul, eq_comm, sub_eq_zero] at he'
  have hz1 : 1 ≤ ‖z‖ := by
    by_contra! hz'
    exact (pow_lt_one₀ (norm_nonneg _) hz' hp.pos.ne').ne (by rw [← norm_pow, he', norm_one])
  rcases (Nat.dvd_prime hp).mp (orderOf_dvd_of_pow_eq_one he') with ho | ho
  · rw [orderOf_eq_one_iff] at ho
    simp [ho, hp.pos.ne'] at he
  · exact hn.not_ge (hm ⟨z, ⟨hz1, hz⟩, ho⟩)

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Spectral
