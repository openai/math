module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.Rings
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Normed.Group.Quotient

/-! A criterion ensuring that a complete ultrametric algebra with a
dense polynomial or Laurent polynomial subalgebra is a PID. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.Window
open Polynomial

variable {K A : Type*} [NontriviallyNormedField K] [NormedCommRing A]
  [NormedAlgebra K A]

def Fractional (t y : A) (K : Type*) [Field K] [Algebra K A] : Prop :=
  ∃ p q : K[X], IsUnit (aeval t q) ∧ aeval t q * y = aeval t p

structure Criterion (K : Type*) [NontriviallyNormedField K] [NormedAlgebra K A] (t : A) : Prop where
  dense : Dense {y : A | Fractional t y K}
  lower (x : A) (hx : x ≠ 0) : ∃ c : ℝ, 0 < c ∧ ∀ y, c * ‖y‖ ≤ ‖x * y‖

namespace Criterion
variable {t : A} (h : Criterion K t)


include h

lemma dom [Nontrivial A] : IsDomain A := by
  have : NoZeroDivisors A := by
    refine ⟨fun {x y} he => ?_⟩
    by_contra! hh
    obtain ⟨c, hc, hc'⟩ := h.lower x hh.1
    exact (mul_pos hc (norm_pos_iff.mpr hh.2)).not_ge ((hc' y).trans_eq (by rw [he, norm_zero]))
  exact NoZeroDivisors.to_isDomain _

variable [CompleteSpace A]

lemma closed {x : A} (hx : x ≠ 0) : IsClosed (Ideal.span {x} : Set A) := by
  have e : (Ideal.span {x} : Set A) = Set.range (x * ·) := by
    ext y; simp [Ideal.mem_span_singleton, dvd_def, eq_comm]
  rw [e]
  obtain ⟨c, hc, hc'⟩ := h.lower x hx
  have hl : AntilipschitzWith ⟨c⁻¹, by positivity⟩ (x * ·) := by
    refine .of_le_mul_dist fun u v => ?_
    change _ ≤ c⁻¹ * _
    rw [dist_eq_norm, dist_eq_norm, ← mul_sub, le_inv_mul_iff₀ hc]
    exact hc' _
  apply hl.isClosed_range
  exact (⟨LinearMap.mulLeft K x, continuous_const.mul continuous_id⟩ : A →L[K] A).uniformContinuous

open Ideal.Quotient

variable [ProperSpace K]

omit [CompleteSpace A] in
private lemma poly_onto (I : Ideal A) [IsClosed (I : Set A)]
    (hf : Module.Finite K (aeval (R := K) (mkₐ K I t)).range)
    (y : A ⧸ I) : y ∈ (aeval (R := K) (mkₐ K I t)).range := by
  let π := mkₐ K I
  let S := (aeval (R := K) (π t)).range
  have hf' : Module.Finite K S.toSubmodule := hf
  have hc : IsClosed (S : Set (A ⧸ I)) := S.toSubmodule.closed_of_finiteDimensional
  have hπ : Continuous π := QuotientAddGroup.continuous_mk (N := I.toAddSubgroup)
  obtain ⟨x, rfl⟩ := mk_surjective y
  refine closure_minimal ?_ (hc.preimage hπ) (h.dense x)
  rintro z ⟨p, q, hq, he⟩
  let q' : S := ⟨π (aeval t q), q, aeval_algHom_apply π t q⟩
  let p' : S := ⟨π (aeval t p), p, aeval_algHom_apply π t p⟩
  have hs : Function.Surjective (LinearMap.mulLeft K q') := by
    apply LinearMap.injective_iff_surjective.mp
    exact fun u v e => Subtype.ext ((hq.map π).mul_left_cancel (congr_arg Subtype.val e))
  obtain ⟨u, hu⟩ := hs p'
  change π z ∈ S

  have : π z = u.val := (hq.map π).mul_left_cancel (by
    rw [← map_mul, he]
    exact congr_arg Subtype.val hu.symm)
  exact this.symm ▸ u.property

private lemma fractional_cofinite {y : A} (hy : y ≠ 0) (hy' : Fractional t y K) :
    Module.Finite K (A ⧸ Ideal.span {y}) := by
  have := h.closed hy
  let I := Ideal.span {y}
  let π := mkₐ K I
  have ha : IsAlgebraic K (π t) := by
    obtain ⟨p, q, hq, he⟩ := hy'
    refine ⟨p, ?_, ?_⟩
    · rintro rfl
      exact hy (hq.mul_left_cancel (by rw [he, map_zero, mul_zero]))
    · rw [aeval_algHom_apply, ← he]
      exact eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr (dvd_mul_left _ _))
  have hf := Algebra.finite_adjoin_simple_of_isIntegral (isAlgebraic_iff_isIntegral.mp ha)
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hf
  let S := (aeval (R := K) (π t)).range
  apply Module.Finite.of_surjective S.val.toLinearMap
  exact fun z => ⟨⟨z, h.poly_onto I hf z⟩, rfl⟩


omit h [CompleteSpace A] in
private lemma close_pair (I : Ideal A) [IsClosed (I : Set A)] (hf : Module.Finite K (A ⧸ I))
    (a : ℕ → A) (B : ℝ) (ha : ∀ n, ‖a n‖ ≤ B) :
    ∃ n m, n ≠ m ∧ ∃ z : A, ‖z‖ < 1 ∧ a n - a m - z ∈ I := by
  have := FiniteDimensional.proper K (A ⧸ I)
  let q := Ideal.Quotient.mk I
  have hb (n) : q (a n) ∈ Metric.closedBall 0 B := by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (norm_mk_le I _).trans (ha n)
  obtain ⟨_, -, f, hf', hlim⟩ := (isCompact_closedBall _ _).tendsto_subseq hb
  obtain ⟨n, hn⟩ := Metric.cauchySeq_iff.mp hlim.cauchySeq 1 zero_lt_one
  specialize hn n le_rfl (n+1) (Nat.le_succ n)
  dsimp only [Function.comp_apply] at hn
  rw [dist_eq_norm, ← map_sub] at hn
  obtain ⟨z, hz, hn'⟩ := norm_mk_lt (q (a (f n) - a (f (n+1)))) (sub_pos.mpr hn)
  exact ⟨_, _, (hf' (Nat.lt_succ_self n)).ne, z, by linarith, Ideal.Quotient.eq.mp hz.symm⟩

variable [IsUltrametricDist A]
open IsUltrametricDist

omit h [CompleteSpace A] in
private lemma sub (x y : A) : ‖x - y‖ ≤ max ‖x‖ ‖y‖ := by
  simpa [sub_eq_add_neg] using norm_add_le_max x (-y)


omit h [CompleteSpace A] in
private lemma perturb {x y g : A} {c B : ℝ}
    (hx : c * ‖g‖ ≤ ‖x * g‖) (hB : 1 < B)
    (hy : ‖x - y‖ < c / B) (hg : ‖y * g‖ ≤ B) :
    ‖(x - y) * g‖ < 1 := by
  by_cases hg0 : g = 0
  · simp [hg0]
  have hB0 : 0 < B := by linarith
  have hlt : B * ‖(x - y) * g‖ < ‖x * g‖ := by
    apply lt_of_lt_of_le _ hx
    calc
      _ ≤ B * (‖x - y‖ * ‖g‖) := by gcongr; apply norm_mul_le
      _ < _ := by
        rw [← mul_assoc]
        exact mul_lt_mul_of_pos_right ((lt_div_iff₀' hB0).mp hy) (by positivity)
  have hh := norm_add_le_max ((x - y) * g) (y * g)
  rw [← add_mul, sub_add_cancel] at hh
  rcases le_max_iff.mp hh with h|h
  · nlinarith [norm_nonneg ((x - y) * g)]
  · exact (mul_lt_mul_iff_right₀ hB0).mp (by rw [mul_one]; exact hlt.trans_le (h.trans hg))

lemma cofinite {x : A} (hx : x ≠ 0) : Module.Finite K (A ⧸ Ideal.span {x}) := by
  by_contra hh
  have := h.closed hx
  obtain ⟨R, s, hR, hs, hsep⟩ := exists_seq_norm_le_one_le_norm_sub hh
  choose a ha ha' using fun n => norm_mk_lt (s n) zero_lt_one
  let B := R + 1
  have hB : 1 < B := by unfold B; linarith
  have haB (n) : ‖a n‖ ≤ B := (ha' n).le.trans (add_le_add_left (hs n) 1)
  obtain ⟨c, hc, hc'⟩ := h.lower x hx
  have hpos : 0 < min ‖x‖ (c / B) := by
    have : 0 < B := by linarith
    positivity
  obtain ⟨y, hy, hy'⟩ := h.dense.exists_dist_lt x hpos
  rw [dist_eq_norm, lt_min_iff] at hy'
  have hy0 : y ≠ 0 := by rintro rfl; simpa using hy'.1
  have := h.closed hy0
  obtain ⟨n, m, hnm, z, hz, hz'⟩ := close_pair _ (h.fractional_cofinite hy0 hy) a B haB
  obtain ⟨g, hg⟩ := Ideal.mem_span_singleton.mp hz'
  have hgB : ‖y * g‖ ≤ B := by
    rw [← hg]
    exact (sub _ _).trans (max_le ((sub _ _).trans (max_le (haB n) (haB m))) (hz.trans hB).le)
  have hlt : ‖a n - a m - x * g‖ < 1 := by
    rw [show a n - a m - x * g = z - (x - y) * g by rw [sub_mul, ← hg]; abel]

    exact (sub _ _).trans_lt (max_lt hz (perturb (hc' g) hB hy'.2 hgB))
  have hzero : Ideal.Quotient.mk (Ideal.span {x}) (x * g) = 0 :=
    eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr (dvd_mul_right _ _))
  have hlt' := (norm_mk_le (Ideal.span {x}) _).trans_lt hlt
  rw [map_sub, hzero, sub_zero, map_sub, ha, ha] at hlt'
  exact hlt'.not_ge (hsep hnm)

lemma div {x : A} (hx : x ≠ 0) (y : A) : ∃ p : K[X], x ∣ y - aeval t p := by
  have := h.cofinite hx
  have := h.closed hx
  obtain ⟨p, hp⟩ := h.poly_onto (Ideal.span {x}) inferInstance (mkₐ K _ y)
  change aeval (mkₐ K _ t) p = mkₐ K (Ideal.span {x}) y at hp
  rw [aeval_algHom_apply, mkₐ_eq_mk] at hp
  exact ⟨p, Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp hp.symm)⟩


variable [Nontrivial A]

theorem pid : IsPrincipalIdealRing A := by
  have := h.dom
  refine ⟨fun I => ?_⟩
  by_cases h0 : I = ⊥
  · subst I; infer_instance
  obtain ⟨p, hp, hp0⟩ : ∃ p : K[X], aeval t p ∈ I ∧ aeval t p ≠ 0 := by
    by_cases h1 : I = ⊤
    · subst I; exact ⟨1, by simp⟩
    obtain ⟨x, hxI, hx⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h0
    obtain ⟨p, hp⟩ := h.div (mul_ne_zero hx hx) x
    refine ⟨p, ?_, fun he => ?_⟩
    · simpa using I.sub_mem hxI (I.mem_of_dvd hp (I.mul_mem_left _ hxI))
    rw [he, sub_zero] at hp
    obtain ⟨y, hy⟩ := hp
    have : 1 = x * y := mul_left_cancel₀ hx (by rw [mul_one, ← mul_assoc, ← hy])
    exact h1 ((I.eq_top_iff_one).mpr (this.symm ▸ I.mul_mem_right _ hxI))
  let J := I.comap (aeval t : K[X] →ₐ[K] A)
  obtain ⟨q, hq⟩ := (IsPrincipalIdealRing.principal J).principal
  have hd (f : K[X]) : aeval t f ∈ I ↔ q ∣ f := by
    change f ∈ J ↔ _
    rw [hq]
    exact Ideal.mem_span_singleton
  refine ⟨aeval t q, ?_⟩

  change I = Ideal.span {aeval t q}
  ext y
  rw [Ideal.mem_span_singleton]
  refine ⟨fun hy => ?_, fun hdiv => I.mem_of_dvd hdiv ((hd q).mpr dvd_rfl)⟩
  obtain ⟨f, hf⟩ := h.div hp0 y
  have hfq : q ∣ f := (hd f).mp (by simpa using I.sub_mem hy (I.mem_of_dvd hf hp))
  have h1 := (map_dvd (aeval t) ((hd p).mp hp)).trans hf
  simpa using dvd_add h1 (map_dvd (aeval t) hfq)

end Criterion

open Ideal.Quotient IsUltrametricDist

private lemma loc [IsDomain A] [IsPrincipalIdealRing A]
    {x : A} (hx : Prime x) {n : ℕ} (hn : n ≠ 0) :
    IsLocalRing (A ⧸ Ideal.span {x ^ n}) := by
  let I := Ideal.span {x}
  have hI : I.IsMaximal :=
    ((Ideal.span_singleton_prime hx.ne_zero).mpr hx).isMaximal (by simpa [I] using hx.ne_zero)
  let q := mk (Ideal.span {x ^ n})
  have hm : (I.map q).IsMaximal := by
    apply Ideal.IsMaximal.map_of_surjective_of_ker_le mk_surjective
    simp only [Ideal.mk_ker, I, Ideal.span_singleton_le_span_singleton]
    exact dvd_pow_self x hn
  refine IsLocalRing.of_unique_max_ideal ⟨_, hm, fun J hJ => (hm.eq_of_le hJ.ne_top ?_).symm⟩
  rw [Ideal.map_le_iff_le_comap]
  rw [show I = Ideal.span {x} from rfl, Ideal.span_le, Set.singleton_subset_iff]
  change q x ∈ J
  apply hJ.isPrime.mem_of_pow_mem n
  have he : q (x ^ n) = 0 := eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr dvd_rfl)
  rw [← map_pow, he]
  exact J.zero_mem

private lemma ultra [IsUltrametricDist A] (I : Ideal A) : IsUltrametricDist (A ⧸ I) := by
  apply isUltrametricDist_of_forall_norm_add_le_max_norm
  intro x y
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨x, rfl, hx⟩ := norm_mk_lt x hε
  obtain ⟨y, rfl, hy⟩ := norm_mk_lt y hε
  rw [← map_add, ← max_add_add_right]
  exact (norm_mk_le I _).trans ((norm_add_le_max x y).trans (max_le_max hx.le hy.le))


lemma Criterion.punch {p : Nat.Primes} {k : Common.Hodge.Base p}
    {R : Keg p} [NormedAlgebra k R] [IsScalarTower ℚ_[p] k R]
    {t : R} (h : Criterion k t) (x : R) (hx : Prime x) (n : ℕ) (hn : n ≠ 0) :
    Nonempty (Punch R (x ^ n)) := by
  have : Nontrivial R := ⟨x, 0, hx.ne_zero⟩
  have := h.dom
  have := h.pid
  have hx' := pow_ne_zero n hx.ne_zero
  have := h.cofinite hx'
  have := h.closed hx'
  have := loc hx hn
  let I := Ideal.span {x ^ n}
  have : NormOneClass (R ⧸ I) :=
    ⟨le_antisymm (by simpa using norm_mk_le I 1) (one_le_norm_one _)⟩
  have := ultra I
  exact ⟨{
    S := { carrier := (R ⧸ I) }
    finite := Module.Finite.trans k _
    pir := .of_surjective (Ideal.Quotient.mk I) mk_surjective
    map := ⟨mkₐ ℚ_[p] I, QuotientAddGroup.continuous_mk (N := I.toAddSubgroup)⟩
    surj := mk_surjective
    ker := fun _ => eq_zero_iff_mem.trans Ideal.mem_span_singleton
  }⟩


lemma Criterion.ker [ProperSpace K] [CompleteSpace A] [IsUltrametricDist A]
    {t : A} (h : Criterion K t) (ht : t ≠ 0)
    (f : A →ₐ[K] K) (hf : f t = 0) {b : K} (hb : b ≠ 0) (x : A) :
    f x = 0 ↔ b • t ∣ x := by
  have hd : b • t ∣ t := ⟨algebraMap _ _ b⁻¹, by
    rw [Algebra.smul_def, mul_comm _ t, mul_assoc, ← map_mul, mul_inv_cancel₀ hb, map_one, mul_one]⟩
  have hh {z} (hz : t ∣ z) : f z = 0 := by simpa [hf] using map_dvd f hz
  constructor
  · intro hx
    obtain ⟨p, hp⟩ := h.div ht x
    have h0 := hh hp
    rw [_root_.map_sub, hx, ← aeval_algHom_apply, hf, sub_eq_zero] at h0
    have hr : p.IsRoot 0 := by simpa [IsRoot.def] using h0.symm
    have hv : t ∣ aeval t p := by
      simpa using map_dvd (aeval t) (dvd_iff_isRoot.mpr hr)
    exact hd.trans (by simpa using dvd_add hp hv)
  · rw [Algebra.smul_def]
    exact fun hx => hh ((dvd_mul_left _ _).trans hx)

namespace Fractional
variable {t x y : A}

lemma poly (p : K[X]) : Fractional t (aeval t p) K :=
  ⟨p, 1, by simp⟩

lemma zero : Fractional t 0 K := by simpa using poly (t := t) (0 : K[X])

lemma add (hx : Fractional t x K) (hy : Fractional t y K) :
    Fractional t (x + y) K := by
  obtain ⟨p, q, hq, hx⟩ := hx
  obtain ⟨r, s, hs, hy⟩ := hy
  refine ⟨s * p + q * r, q * s, by rw [map_mul]; exact hq.mul hs, ?_⟩
  rw [map_mul, map_add, map_mul, map_mul, ← hx, ← hy]
  ring

lemma mul (hx : Fractional t x K) (hy : Fractional t y K) :
    Fractional t (x * y) K := by
  obtain ⟨p, q, hq, hx⟩ := hx
  obtain ⟨r, s, hs, hy⟩ := hy
  refine ⟨p * r, q * s, by rw [map_mul]; exact hq.mul hs, ?_⟩
  rw [map_mul, map_mul, ← hx, ← hy]
  ring

lemma constant (a : K) : Fractional t (algebraMap _ _ a) K := by
  simpa using poly (t := t) (C a)

lemma pow (n : ℕ) : Fractional t (t ^ n) K := by
  simpa using poly (t := t) ((X : K[X]) ^ n)

lemma inv_pow {n : ℕ} (h : t ^ n * x = 1) : Fractional t x K := by
  refine ⟨1, X ^ n, ?_⟩
  simp only [map_pow, aeval_X, map_one]
  exact ⟨⟨⟨_, _, h, mul_comm x _ |>.trans h⟩, rfl⟩, h⟩

end Fractional

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.Window
