module

public import OAI.AlgebraicGeometry.Resolution.Arcs.UnipotentDescent
public import OAI.RingTheory.Frobenius.OrthonormalBasis
import OAI.AlgebraicGeometry.Resolution.Arcs.CoarseReduction

/-!
# Wound stabilizers and integral changes of frame

A stabilizer remains wound under extensions preserving p-independence of a
p-basis. Applying this to the residue field gives two consequences for a
point with wound reduction.

* There is a uniform gap above norm one for frames carrying the point into
  the unit ball. The bound works over every extension that preserves
  p-independence of the residue basis.
* Suppose that the original coordinates lie over a subfield closed under
  anisotropic additive roots modulo the unit ball. If frames over this
  subfield approximate a change of frame with ratio norm arbitrarily close
  to one, some such frame already has integral ratio.

Both statements follow by applying unipotent descent in a coarse reduction
ring of sequences.
-/

noncomputable section

namespace OAI.AlgebraicGeometry.Resolution.Arcs.FrameAction

open OAI.RingTheory OAI.RingTheory.Frobenius OAI.RingTheory.AdditivePolynomial
open OAI.LinearAlgebra.Unitriangular (framesOver mem_framesOver)
open OAI.LinearAlgebra OAI.Analysis.Nonarchimedean Reduction
open UnipotentDescent

universe u

section BaseChange

variable {p : ℕ} [Fact p.Prime]
variable {τ : Type*} [Finite τ]

open Polynomial

variable {n : ℕ} {ι : Type} [Fintype ι] {U : FrameAction.{u} n ι}

private theorem wound_of_residueEmbedding {k L : Type u} [Field k] [CharP k p] [Infinite k]
    [Field L] [Algebra k L] {w : ι → k} (hw : U.WoundStabilizer w)
    {z : τ → k} (hz : IsPBasis p z) (hz' : IsPIndependent p (algebraMap k L ∘ z)) :
    U.WoundStabilizer (algebraMap k L ∘ w) := by
  intro g h0 hg
  let B := (IsScalarTower.toAlgHom k L L[X]).range
  have hb (i j) : g i j ∈ B := by
    refine entries_mem_of_woundStabilizer p hw B ?_ ?_ i j
    · intro _ _ P hP x hx i
      obtain ⟨a, ha⟩ := hx
      change C a = ∑ i, aeval (x i) (P i) at ha
      suffices (x i).natDegree = 0 from
        ⟨_, (eq_C_of_natDegree_eq_zero this).symm⟩
      have h := hP.map_of_isPIndependent hz hz'
      apply h.anisotropic.natDegree_eq_zero h.natDegree_pos x
      simp only [comp_eq_aeval, aeval_map_algebraMap, ← ha, natDegree_C]
    · intro i
      change U.act g (C ∘ algebraMap k L ∘ w) i ∈ B
      rw [hg]
      exact ⟨_, rfl⟩
  apply Unitriangular.ext_lt
  intro i j hij
  obtain ⟨a, ha⟩ := hb i j
  change C a = g i j at ha
  have : a = 0 := by
    simpa [← ha, Unitriangular.one_apply_ne hij.ne] using
      congrArg (fun g : Unitriangular n L => g i j) h0
  rw [← ha, this, C_0, Unitriangular.one_apply_ne hij.ne]

/-- A stabilizer remains wound under field extensions preserving p-independence of a p-basis. -/
public theorem WoundStabilizer.map {k L : Type u} [Field k] [CharP k p] [Infinite k] [Field L]
    {w : ι → k} (hw : U.WoundStabilizer w) (φ : k →+* L)
    {z : τ → k} (hz : IsPBasis p z) (hz' : IsPIndependent p (φ ∘ z)) :
    U.WoundStabilizer (φ ∘ w) := by
  let := φ.toAlgebra
  exact wound_of_residueEmbedding hw hz hz'

variable {K L : Type u} [NormedField K] [IsUltrametricDist K]
  [NormedField L] [IsUltrametricDist L]

private theorem charP_residue (K : Type u) [NormedField K] [IsUltrametricDist K]
    (p : ℕ) [Fact p.Prime] [CharP K p] :
    CharP (ResidueRing K) p := by
  have : CharP (UnitBall K) p := UnitBall.coe.charP UnitBall.coe_injective p
  exact (CharP.charP_iff_prime_eq_zero Fact.out).mpr (by
    rw [← map_natCast (ResidueRing.mk (A := K)), CharP.cast_eq_zero, map_zero])

/-- Wound reduction persists when a residue p-basis remains p-independent. -/
public theorem WoundReduction.map [CharP K p] [Infinite (ResidueRing K)] {w : ι → K}
    (hw : U.WoundReduction w) (φ : K →+*₁ L)
    {z : τ → ResidueRing K} (hz : IsPBasis p z)
    (hz' : IsPIndependent p (ResidueRing.map φ ∘ z)) :
    U.WoundReduction (φ ∘ w) := by
  have := charP_residue K p
  refine ⟨(pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i =>
    (φ.norm_le _).trans ((norm_le_pi_norm w i).trans hw.1), ?_⟩
  rw [residue_comp_map φ hw.1]
  exact hw.2.map _ hz hz'

end BaseChange

/-!
## A uniform norm gap

If a frame carries a point with wound reduction to an integral point,
its norm cannot lie in `(1, Δ]` for some `Δ > 1` depending only on the
point and its residue p-basis.

Otherwise there would be a sequence of such frames with norms tending
to one from above. Apply the descent criterion in the coarse reduction
ring, with `B` the image of the sequences of integral elements. Its
closure under the anisotropic additive test follows by lifting coefficients
and using anisotropy to prevent cancellation among the leading terms.
-/

section Isolation

open Finset Filter Topology

open CoarseReduction

section

variable {K : Type u} [NormedField K] [IsUltrametricDist K]
variable {L : ℕ → Type u} [∀ m, NormedField (L m)] [∀ m, IsUltrametricDist (L m)]
variable {σ : Type} [Fintype σ] {p : ℕ} [Fact p.Prime]

open Polynomial in
/-- Lifting sparse coefficients in an evaluation. -/
private theorem lift_eval [CharP (ResidueRing K) p] [Algebra (ResidueRing K) (SequenceResidue L)]
    (f : ∀ m, K →+*₁ L m) (hf : algebraMap (ResidueRing K) (SequenceResidue L) = diagonalMap f)
    {P : σ → Polynomial (ResidueRing K)} (hP : AnisotropicPresentation p P) (x : σ → asymptoticBall L) :
    ∃ (d : σ → ℕ) (a : σ → ℕ → UnitBall K) (b : asymptoticBall L),
      (∀ i, (P i).natDegree = p ^ d i) ∧
      (∀ i, ResidueRing.mk (a i (d i)) = (P i).leadingCoeff) ∧
      quotientMap b = columnMap p hP.additive (SequenceResidue L) (quotientMap ∘ x) ∧
      ∀ m, evalAt m b = ∑ i, ∑ j ∈ range (d i + 1), f m (a i j) * evalAt m (x i) ^ p ^ j := by
  choose d hd using fun i => (hP.additive i).natDegree (hP.ne_zero i)
  choose a ha using fun i (j : ℕ) => ResidueRing.mk_surjective ((P i).coeff (p ^ j))
  let b := ∑ i, ∑ j ∈ range (d i + 1), CoarseReduction.const f (a i j) * x i ^ p ^ j
  refine ⟨d, a, b, hd, fun i => by rw [ha, ← hd]; rfl, ?_, ?_⟩
  · unfold b
    rw [map_sum]
    refine sum_congr rfl fun i _ => ?_
    change _ = aeval (quotientMap (x i)) (P i)
    rw [(P i).as_sum_support_C_mul_X_pow, map_sum, map_sum]
    have hp : 1 < p := (Fact.out : p.Prime).one_lt
    have h (j : ℕ) : quotientMap (CoarseReduction.const f (a i j) * x i ^ p ^ j) =
        aeval (quotientMap (x i)) (C ((P i).coeff (p ^ j)) * X ^ p ^ j) := by
      rw [map_mul, map_mul, map_pow quotientMap, map_pow (aeval (quotientMap (x i))), aeval_X, aeval_C,
        hf, ← diagonalMap_mk, ha]
    simp_rw [h]
    rw [← sum_image (g := fun j : ℕ => p ^ j)
      (f := fun r => aeval (quotientMap (x i)) (C ((P i).coeff r) * X ^ r))
      (pow_right_strictMono₀ hp).injective.injOn]
    symm
    apply sum_subset
    · intro r hr
      obtain ⟨j, rfl⟩ := hP.additive i r (mem_support_iff.mp hr)
      have hl := le_natDegree_of_ne_zero (mem_support_iff.mp hr)
      rw [hd] at hl
      have := (pow_right_strictMono₀ hp).le_iff_le.mp hl
      exact mem_image_of_mem _ (mem_range.mpr (Nat.lt_succ_of_le this))
    · intro r _ hr
      simp [notMem_support_iff.mp hr]
  · intro m
    simp only [b, map_sum, map_mul, map_pow, evalAt_const]

/-- Dominance by the principal terms, in integral-value form. -/
private theorem norm_le_one_of_anisotropic_sum
    (d : σ → ℕ) (a : σ → ℕ → K) (ha : ∀ i j, ‖a i j‖ ≤ 1)
    (hanis : ∀ y : σ → ResidueRing K,
      ∑ i, residue (a i (d i)) * y i ^ p ^ d i = 0 → y = 0)
    (x : σ → K)
    (hx : ‖∑ i, ∑ j ∈ range (d i + 1), a i j * x i ^ p ^ j‖ ≤ 1)
    (i) : ‖x i‖ ≤ 1 := by
  classical
  by_contra! h
  have hp : 1 < p := (Fact.out : p.Prime).one_lt
  let N (i : σ) := ‖x i‖ ^ p ^ d i
  obtain ⟨s, -, hs⟩ := exists_max_image univ N ⟨i, mem_univ _⟩
  have hNs : 1 < N s :=
    lt_of_lt_of_le (one_lt_pow₀ h (pow_ne_zero _ (by omega))) (hs i (mem_univ i))
  obtain ⟨t, ht, hmax⟩ := exists_max_image {i | N i = N s} d ⟨s, by simp⟩
  let c := x t ^ p ^ d t
  have hc : ‖c‖ = N s := (norm_pow ..).trans (mem_filter.mp ht).2
  have hc1 : 1 < ‖c‖ := hNs.trans_eq hc.symm
  have hc0 : 0 < ‖c‖ := zero_lt_one.trans hc1
  let z (i : σ) (j : ℕ) := x i ^ p ^ j / c

  have hl (i j) (hj : j < d i) : ‖z i j‖ < 1 := by
    rw [show z i j = _ / c from rfl, norm_div, norm_pow, div_lt_one hc0]
    obtain hn | hn := le_or_gt ‖x i‖ 1
    · exact lt_of_le_of_lt (pow_le_one₀ (norm_nonneg _) hn) hc1
    · exact lt_of_lt_of_le ((pow_right_strictMono₀ hn) ((pow_right_strictMono₀ hp) hj))
        ((hs i (mem_univ i)).trans_eq hc.symm)
  have hb (i) (j) (hj : j ∈ range (d i + 1)) : ‖z i j‖ ≤ 1 := by
    obtain hj' | rfl := (Nat.lt_succ_iff.mp (mem_range.mp hj)).lt_or_eq
    · exact (hl i j hj').le
    · unfold z
      rw [norm_div, norm_pow, div_le_one hc0, hc]
      exact hs i (mem_univ i)
  have hy (i) : ∃ y : ResidueRing K, y ^ p ^ d i = residue (z i (d i)) := by
    obtain hn | hn := (hs i (mem_univ i)).lt_or_eq
    · have : ‖z i (d i)‖ < 1 := by
        unfold z; rw [norm_div, norm_pow, div_lt_one hc0, hc]; exact hn
      exact ⟨0, by rw [zero_pow (pow_ne_zero _ (by omega)), (residue_eq_zero this.le).mpr this]⟩
    · have : d i ≤ d t := hmax i (by simp [hn])
      refine ⟨residue (x i / x t ^ p ^ (d t - d i)), ?_⟩
      rw [← residue_pow', div_pow, ← pow_mul, ← pow_add, Nat.sub_add_cancel this]
  choose y hy using hy
  have hy0 : y = 0 := by
    have hsmall : ‖∑ i, ∑ j ∈ range (d i + 1), a i j * z i j‖ < 1 := by
      simp_rw [z, div_eq_mul_inv, ← mul_assoc, ← sum_mul]
      rw [← div_eq_mul_inv]
      rw [norm_div, div_lt_one hc0]
      exact hx.trans_lt hc1
    have hterm (i) (j) (hj : j ∈ range (d i + 1)) :
        ‖a i j * z i j‖ ≤ 1 := by
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (ha i j)).trans (hb i j hj)
    apply hanis
    rw [← (residue_eq_zero hsmall.le).mpr hsmall, residue_sum (fun i _ =>
      (UnitBall.subring K).sum_mem (hterm i))]
    refine sum_congr rfl fun i _ => ?_
    rw [residue_sum (hterm i), sum_range_succ, sum_eq_zero, zero_add, hy,
      residue_mul (ha _ _) (hb i _ (by simp))]
    intro j hj
    have := hl i j (mem_range.mp hj)
    rw [residue_mul (ha _ _) this.le, (residue_eq_zero this.le).mpr this, mul_zero]
  have := hy t
  rw [hy0, Pi.zero_apply, zero_pow (pow_ne_zero _ (by omega)),
    show z t (d t) = 1 from div_self (norm_pos_iff.mp hc0), residue_one] at this
  exact zero_ne_one this

variable {τ : Type*} [Finite τ] [CharP K p] [Infinite (ResidueRing K)]
variable {n : ℕ} {ι : Type} [Fintype ι] {U : FrameAction.{u} n ι}

private theorem sequence_isolation {w : ι → K} (hw : U.WoundReduction w) {z : τ → ResidueRing K}
    (hz : IsPBasis p z) (f : ∀ m, K →+*₁ L m)
    (hz' : ∀ m, IsPIndependent p (ResidueRing.map (f m) ∘ z))
    (g : Unitriangular n (asymptoticBall L))
    (hg : ∀ m, ‖U.act (Unitriangular.map (evalAt m) g) (f m ∘ w)‖ ≤ 1) :
    ∀ᶠ m in atTop, ‖Unitriangular.map (evalAt m) g‖ ≤ 1 := by
  let B := fun m => UnitBall.subring (L m)
  let := (diagonalMap f).toAlgebra
  have := FrameAction.charP_residue K p
  let T : Subalgebra (ResidueRing K) (SequenceResidue L) := {
    reducedSubring B with
    algebraMap_mem' := diagonalMap_mem B f (fun m x => ((f m).norm_le x).trans x.norm_le)
  }
  apply eventually_integral
  refine entries_mem_of_woundStabilizer p hw.2 T ?_ (g := Unitriangular.map quotientMap g)
    (CoarseReduction.act_mem B f g hw.1 (fun m i => (norm_le_pi_norm _ i).trans (hg m)))
  intro σ _ P hP y hy j
  obtain ⟨x, rfl⟩ : ∃ x, quotientMap ∘ x = y := by
    choose x hx using fun i => quotientMap_surjective (y i)
    exact ⟨x, funext hx⟩
  obtain ⟨d, a, b, hd, ha, hb, he⟩ := lift_eval f rfl hP x
  rw [← hb] at hy
  apply (mem_unitBall_reduction_iff (x j)).mpr
  filter_upwards [(mem_unitBall_reduction_iff b).mp hy] with m hm
  rw [he] at hm
  refine norm_le_one_of_anisotropic_sum d (fun i j => f m (a i j))
    (fun i j => ((f m).norm_le _).trans (a i j).norm_le) ?_ (evalAt m ∘ x) hm j
  intro y hy
  let := (ResidueRing.map (f m)).toAlgebra
  refine hP.eq_zero_of_leading_sum_eq_zero hz (hz' m) y ?_
  refine Eq.trans (sum_congr rfl ?_) hy
  intro i _
  rw [Algebra.smul_def, hd, residue_map _ (a _ _).norm_le, residue_coe, ha]
  rfl

end

variable {τ : Type*} [Finite τ] {p : ℕ} [Fact p.Prime]
variable {K : Type u} [NormedField K] [IsUltrametricDist K]
  [CharP K p] [Infinite (ResidueRing K)]
variable {n : ℕ} {ι : Type} [Fintype ι] {U : FrameAction.{u} n ι}

/-- Isolation of integral frames, uniform under extension with the given
p-basis of the residue field remaining p-independent. -/
public theorem WoundReduction.exists_norm_gap_of_residue_pBasis {w : ι → K} (hw : U.WoundReduction w)
    {z : τ → ResidueRing K}
    (hz : IsPBasis p z) :
    ∃ Δ : ℝ, 1 < Δ ∧
      ∀ {L : Type u} [NormedField L] [IsUltrametricDist L] (f : K →+*₁ L),
        IsPIndependent p (ResidueRing.map f ∘ z) →
        ∀ g : Unitriangular n L, ‖g‖ ≤ Δ → ‖U.act g (f ∘ w)‖ ≤ 1 → ‖g‖ ≤ 1 := by
  by_contra! bad
  obtain ⟨r, -, hr, hr'⟩ := exists_seq_strictAnti_tendsto (1 : ℝ)
  choose L il iu f hf using fun m => bad _ (hr m)
  choose g hg ha hbad using fun m => (hf m).2
  obtain ⟨g', hg'⟩ := exists_frame_of_tendsto_one g hr' hg
  obtain ⟨m, hm⟩ := (sequence_isolation hw hz f (fun m => (hf m).1) g'
    (fun m => by rw [hg']; exact ha m)).exists
  rw [hg'] at hm
  exact (hbad m).not_ge hm

end Isolation

/-!
## Orthonormal p-bases
-/

section OrthonormalBasis

variable {p : ℕ} [Fact p.Prime]
variable {K L : Type u} [NormedField K] [IsUltrametricDist K] [CharP K p]
  [NormedField L] [IsUltrametricDist L]
variable {σ : Type*} [Finite σ] {b : σ → K}

private theorem isPIndependent_map_residue (hb : IsOrthonormalPBasis p b) (f : K →+*₁ L)
    (hm : PMonomialBound p (fun i => f (b i)) 1) :
    IsPIndependent p (ResidueRing.map f ∘ fun i => residue (b i)) := by
  let := f.toRingHom.toAlgebra
  have := charP_of_injective_algebraMap (algebraMap K L).injective p
  rw [show ResidueRing.map f ∘ (fun i => residue (b i)) = fun i => residue (f (b i)) from
    funext fun i => (residue_map f (hb.unit i).le).symm]
  exact hm.isPIndependent_residue (fun i => (f.norm_map _).trans (hb.unit i))

variable [Infinite (ResidueRing K)] {n : ℕ} {ι : Type} [Fintype ι]
  {U : FrameAction.{u} n ι} {x : ι → K}

/-- Wound reduction persists if the image of an orthonormal p-basis
retains its p-monomial bound. -/
public theorem WoundReduction.map_of_orthonormalPBasis
    (hw : U.WoundReduction x) (hb : IsOrthonormalPBasis p b) (f : K →+*₁ L)
    (hm : PMonomialBound p (fun i => f (b i)) 1) :
    U.WoundReduction (fun i => f (x i)) :=
  hw.map f hb.residue (isPIndependent_map_residue hb f hm)

/-- A uniform gap for integral frames over extensions preserving the
p-monomial bound of an orthonormal p-basis. -/
public theorem WoundReduction.exists_norm_gap (hw : U.WoundReduction x) (hb : IsOrthonormalPBasis p b) :
    ∃ Δ : ℝ, 1 < Δ ∧
      ∀ {L : Type u} [NormedField L] [IsUltrametricDist L] (f : K →+*₁ L),
        PMonomialBound p (f ∘ b) 1 →
        ∀ g : Unitriangular n L, ‖g‖ ≤ Δ → ‖U.act g (f ∘ x)‖ ≤ 1 → ‖g‖ ≤ 1 := by
  obtain ⟨Δ, h₁, h⟩ := hw.exists_norm_gap_of_residue_pBasis hb.residue
  exact ⟨Δ, h₁, fun f hm => h f (isPIndependent_map_residue hb f hm)⟩

end OrthonormalBasis

/-!
## Exact descent

If the norms of frame ratios can be made arbitrarily close to one,
`WoundReduction.exists_integral_ratio` gives a frame with integral ratio.
We apply descent to a sequence of approximations and compare it with
its left shift. Closure under additive roots modulo the unit ball gives
the required condition on the coarse reduction.
-/

section Descent

open Finset Filter Topology

variable {M : Type u} [NormedField M] [IsUltrametricDist M]

open CoarseReduction

local notation "Ls" => (fun _ : ℕ => M)

variable (K : Subfield M)

private abbrev consts : ResidueRing M →+* SequenceResidue Ls :=
  diagonalMap (fun _ => ContractiveHom.id M)

private abbrev rings : ℕ → Subring M := fun _ => K.toSubring

private abbrev near (x : M) := ∃ b ∈ K, ‖x - b‖ ≤ 1

private theorem eventually_near (x : asymptoticBall Ls) (a : ResidueRing M)
    (h : quotientMap x - consts a ∈ reducedSubring (rings K)) :
    ∀ᶠ m in atTop, near K (evalAt m x) := by
  obtain ⟨a, rfl⟩ := ResidueRing.mk_surjective a
  rw [consts, diagonalMap_mk, ← map_sub, mem_reducedSubring_iff] at h
  obtain ⟨r, hr, h⟩ := h
  filter_upwards [h] with m hm
  obtain ⟨y, hy, hd⟩ := hm
  rw [map_sub, evalAt_const, sub_right_comm] at hd
  exact ⟨y, hy, by
    rw [← sub_add_cancel (evalAt m x - y) (a : M)]
    exact (IsUltrametricDist.norm_add_le_max ..).trans
      (max_le (hd.trans hr.le) a.norm_le)⟩

private theorem approx_const (x : asymptoticBall Ls)
    (hshift : quotientMap x - shift (quotientMap x) ∈ reducedSubring (rings K))
    (h : ∀ᶠ m in atTop, near K (evalAt m x)) :
    ∃ a, quotientMap x - consts a ∈ reducedSubring (rings K) := by
  rw [shift_quotientMap, ← map_sub, mem_reducedSubring_iff] at hshift
  obtain ⟨r, hr, hstep⟩ := hshift
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hstep.and h)
  obtain ⟨b, hb, ha⟩ := (hN N le_rfl).2
  let a : UnitBall M := ⟨_, ha⟩
  refine ⟨ResidueRing.mk a, ?_⟩
  rw [consts, diagonalMap_mk, ← map_sub, mem_reducedSubring_iff]
  refine ⟨r, hr, eventually_atTop.2 ⟨N, ?_⟩⟩
  simp only [map_sub, evalAt_const]
  change ∀ m ≥ N, ∃ y ∈ K, ‖evalAt m x - a - y‖ ≤ r
  intro m hm
  induction m, hm using Nat.le_induction with
  | base =>
      obtain ⟨_, _, hd⟩ := (hN N le_rfl).1
      exact ⟨b, hb, by simpa [a] using ((norm_nonneg _).trans hd)⟩
  | succ m hm ih =>
      obtain ⟨y, hy, hdy⟩ := ih
      obtain ⟨z, hz, hdz⟩ := (hN m hm).1
      rw [map_sub, evalAt_leftShift] at hdz
      refine ⟨y-z, K.sub_mem hy hz, ?_⟩
      rw [show evalAt (m+1) x - a - (y-z) = (evalAt m x - a - y) -
        (evalAt m x - evalAt (m+1) x - z) by abel]
      exact (norm_sub_bound ..).trans (max_le hdy hdz)

private def inclusion : K →+*₁ M := ⟨K.subtype, fun _ => le_rfl⟩

private theorem inter (x : ResidueRing M) (h : consts x ∈ reducedSubring (rings K)) :
    x ∈ Set.range (ResidueRing.map (inclusion K)) := by
  obtain ⟨x, rfl⟩ := ResidueRing.mk_surjective x
  rw [consts, diagonalMap_mk, mem_reducedSubring_iff] at h
  obtain ⟨r, hr, h⟩ := h
  obtain ⟨m, y, hy, h⟩ := h.exists
  change ‖(x : M) - y‖ ≤ r at h
  have hy' : ‖y‖ ≤ 1 := by
    rw [← sub_sub_cancel (x : M) y]
    exact (norm_sub_bound ..).trans (max_le x.norm_le (h.trans hr.le))
  let y' : UnitBall K := ⟨⟨y, hy⟩, hy'⟩
  refine ⟨ResidueRing.mk y', ?_⟩
  rw [Reduction.map_mk]
  exact (ResidueRing.mk_eq_mk.mpr (h.trans_lt hr)).symm

variable {p : ℕ} [Fact p.Prime] [CharP M p]
variable {n : ℕ} {ι : Type} [Fintype ι] {U : FrameAction.{u} n ι}

private theorem descend [Infinite (ResidueRing K)] (hc : ClosedUnderAdditiveRoots p K)
    {w : ι → ResidueRing M} (hw : U.WoundStabilizer w) (h : Unitriangular n (SequenceResidue Ls))
    (hm : ∀ i, U.act h (consts ∘ w) i ∈ reducedSubring (rings K))
    (hp : h * (Unitriangular.map shift h)⁻¹ ∈ framesOver n (reducedSubring (rings K))) :
    ∃ a : Unitriangular n (ResidueRing M), h * (Unitriangular.map consts a)⁻¹ ∈
        framesOver n (reducedSubring (rings K)) := by
  let f := fun _ : ℕ => inclusion K
  let := (ResidueRing.map (inclusion K)).toAlgebra
  let := (diagonalMap f).toAlgebra
  have : CharP K p := K.subtype.charP K.subtype_injective p
  have := FrameAction.charP_residue K p
  have comm (x : ResidueRing K) : consts (algebraMap (ResidueRing K) (ResidueRing M) x) =
      algebraMap (ResidueRing K) (SequenceResidue Ls) x := by
    change consts (ResidueRing.map (inclusion K) x) = diagonalMap f x
    obtain ⟨x, rfl⟩ := ResidueRing.mk_surjective x
    rw [consts, Reduction.map_mk, diagonalMap_mk, diagonalMap_mk]
    rfl
  let B : Subalgebra (ResidueRing K) (SequenceResidue Ls) := {
    reducedSubring (rings K) with
    algebraMap_mem' := diagonalMap_mem _ f (fun _ x => (x : K).property)
  }

  let d : DescentDiagram p (ResidueRing K) (ResidueRing M) (SequenceResidue Ls) (SequenceResidue Ls) := {
    constants := { consts with commutes' := comm }
    source := B
    mem_base_of_mem_source := inter K
    target := B
    left := AlgHom.id _ _
    right := { shift with
      commutes' := by
        intro x
        change shift (algebraMap (ResidueRing K) (SequenceResidue Ls) x) = _
        rw [← comm]
        exact shift_diagonalMap _
    }
    agree_constants := fun x => (shift_diagonalMap x).symm
    left_mem := fun _ h => h
    right_mem := shift_mem _
    additive_test := by
      intro τ _ P hP x c hx hp j
      obtain ⟨x, rfl⟩ : ∃ x', quotientMap ∘ x' = x := by
        choose x' h using fun i => quotientMap_surjective (x i)
        exact ⟨_, funext h⟩
      obtain ⟨d, a, b, hd, ha, hb, he⟩ := lift_eval f rfl hP x
      rw [← hb] at hx
      refine approx_const K (x j) (hp j) ?_
      filter_upwards [eventually_near K b c hx] with m hm
      rw [he] at hm
      exact hc d a (fun y hy => hP.anisotropic y (by simpa only [hd, ha] using hy))
        (fun i => evalAt m (x i)) hm j
  }
  exact d.descendsModuloConstants hw (g := h) hp hm

variable {K}

/-- Under additive closure modulo the unit ball, approximating the ratio
of two frames arbitrarily close to norm one suffices for an integral ratio. -/
public theorem WoundReduction.exists_integral_ratio (p : ℕ) [Fact p.Prime] [CharP M p]
    [Infinite (ResidueRing K)] (hc : ClosedUnderAdditiveRoots p K)
    {x : ι → M} (hx : ∀ i, x i ∈ K) {g : Unitriangular n M}
    (hw : U.WoundReduction (U.act g x))
    (h : ∀ ε : ℝ, 1 < ε → ∃ a : Unitriangular n K, ‖Unitriangular.map K.subtype a / g‖ ≤ ε) :
    ∃ a : Unitriangular n K, ‖Unitriangular.map K.subtype a / g‖ ≤ 1 := by
  obtain ⟨r, -, hr, hr'⟩ := exists_seq_strictAnti_tendsto (1 : ℝ)
  choose a ha using fun m => h (r m) (hr m)
  obtain ⟨u, hu⟩ := exists_frame_of_tendsto_one (L := Ls) _ hr' ha
  have hm := CoarseReduction.act_mem (U := U) (rings K) (fun _ => ContractiveHom.id M) u hw.1 (by
    intro m i
    change U.act (Unitriangular.map (evalAt (L := Ls) m) u) (U.act g x) i ∈ K
    rw [hu, U.div_act_act]
    exact U.act_mem K (fun i j => (a m i j).property) hx i)
  have hp : Unitriangular.map quotientMap u * (Unitriangular.map shift
      (Unitriangular.map quotientMap u))⁻¹ ∈ framesOver n (reducedSubring (rings K)) := by
    rw [show Unitriangular.map shift (Unitriangular.map quotientMap u) =
      Unitriangular.map quotientMap (Unitriangular.map leftShift u)
      from Unitriangular.ext fun i j => shift_quotientMap (u i j), ← map_inv, ← map_mul, mem_framesOver]
    intro i j
    rw [Unitriangular.map_apply]
    apply quotientMap_mem
    intro m
    rw [← Unitriangular.map_apply, map_mul, map_inv,
      show Unitriangular.map (evalAt m) (Unitriangular.map leftShift u) =
          Unitriangular.map (evalAt (m+1)) u
        from Unitriangular.ext fun i j => evalAt_leftShift m (u i j),
      hu, hu, ← div_eq_mul_inv, div_div_div_cancel_right, ← map_div]
    exact ((a m / a (m+1)) i j).property
  obtain ⟨c, hc⟩ := descend K hc hw.2 _ hm hp
  obtain ⟨b, hb, hbK⟩ := exists_lift_over_subrings _ _ hc
  have hq : Unitriangular.map quotientMap (b⁻¹ * u) = Unitriangular.map consts c := by
    rw [map_mul, map_inv, hb, mul_inv_rev, inv_inv, inv_mul_cancel_right]
  obtain ⟨m, hm⟩ := (eventually_integral (b⁻¹ * u) (fun i j => by
    rw [← Unitriangular.map_apply, hq, Unitriangular.map_apply]
    exact diagonalMap_mem _ _ (fun _ x => x.norm_le) _)).exists
  obtain ⟨b', hb'⟩ := Unitriangular.exists_map K.subtype (g := Unitriangular.map (evalAt m) b)
    (fun i j => ⟨⟨_, hbK m i j⟩, rfl⟩)
  refine ⟨b'⁻¹ * a m, ?_⟩
  rw [map_mul, map_inv, hb', mul_div_assoc, ← hu, ← map_inv, ← map_mul]
  exact hm

end Descent

end OAI.AlgebraicGeometry.Resolution.Arcs.FrameAction
