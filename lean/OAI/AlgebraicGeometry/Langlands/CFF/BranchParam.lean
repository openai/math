module

public import OAI.AlgebraicGeometry.Langlands.CFF.Branch.BranchAffine
import Mathlib.Analysis.SpecificLimits.Basic

/-! # Power-series parametrization via polynomial jets -/

@[expose] public section

noncomputable section
open Set Polynomial Filter Topology

namespace OAI.AlgebraicGeometry.Langlands.CFF

variable {k F : Type*} [Field k] [Field F] [Algebra k F] [Curve k F] [IsAlgClosed k]

variable (w : Place k F)

namespace Place

def Fits (n : ℕ) (x : w.ring) (P : k[X]) : Prop :=
  w.param ^ n ∣ x - aeval w.param P

theorem exists_fits (n : ℕ) (x : w.ring) : ∃ P, w.Fits n x P := by
  induction n generalizing x with
  | zero => exact ⟨0, by simp [Fits]⟩
  | succ n ih =>
    let a := w.residue x
    have hd : w.param ∣ x - algebraMap k w.ring a := by
      rw [← Ideal.mem_span_singleton, ← (IsDiscreteValuationRing.irreducible_iff_uniformizer
        _).mp w.irreducible_param]
      intro hu
      apply (hu.map w.residue).ne_zero
      simp [a]
    obtain ⟨y, hy⟩ := hd
    obtain ⟨P, hp⟩ := ih y
    refine ⟨C a + X * P, ?_⟩
    rw [Fits, map_add, aeval_C, map_mul, aeval_X, ← sub_sub, hy, ← mul_sub, pow_succ']
    exact mul_dvd_mul_left _ hp

/-- Polynomial jets. -/
def jet (n : ℕ) (x : w.ring) : k[X] := (w.exists_fits n x).choose

theorem fits_jet (n : ℕ) (x : w.ring) : w.Fits n x (w.jet n x) :=
  (w.exists_fits n x).choose_spec

theorem dvd_polynomial (P : k[X]) (n : ℕ) (h : w.param ^ n ∣ aeval w.param P) :
    X ^ n ∣ P := by
  induction n generalizing P with
  | zero => simp
  | succ n ih =>
    obtain ⟨Q, a, rfl⟩ : ∃ Q a, P = Q * X + C a := ⟨_, _, (divX_mul_X_add P).symm⟩
    rw [map_add, map_mul, aeval_X, aeval_C, pow_succ] at h
    have hp : w.residue w.param = 0 := (w.residue_zero _).mpr (.inr (by simp))
    have ha : a = 0 := by simpa [hp] using map_dvd w.residue h
    subst a
    rw [map_zero, add_zero, mul_dvd_mul_iff_right w.irreducible_param.ne_zero] at h
    rw [map_zero, add_zero, pow_succ]
    exact mul_dvd_mul_right (ih Q h) _

end Place

variable {K : Type*} [NormedField K] [Algebra k K]

namespace Branch

variable (b : Branch K k F)

def coord : K := b.ρ b.w.param

theorem dist_fit {n} {x : b.w.ring} {P} (h : b.w.Fits n x P) :
    dist (b.ρ x) (aeval b.coord P) ≤ ‖b.coord‖ ^ n := by
  obtain ⟨y, hy⟩ := h
  rw [dist_eq_norm_sub, coord, aeval_algHom_apply, ← map_sub, hy, map_mul, map_pow,
    norm_mul, norm_pow]
  exact mul_le_of_le_one_right (by positivity) (b.le_one y)

theorem dist_jet (x : b.w.ring) (n) :
    dist (b.ρ x) (aeval b.coord (b.w.jet n x)) ≤ ‖b.coord‖ ^ n := b.dist_fit (b.w.fits_jet n x)

theorem tendsto_jet (x : b.w.ring) :
    Tendsto (fun n => aeval b.coord (b.w.jet n x)) atTop (𝓝 (b.ρ x)) :=
  tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ => dist_nonneg)
    (fun n => (dist_comm ..).trans_le (b.dist_jet x n))
    (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) b.param))

theorem eq_of_coord (c : Branch K k F) (hw : b.w = c.w) (he : b.coord = c.coord) : b = c := by
  have hb := b.tendsto_jet
  have hc := c.tendsto_jet
  cases b; cases c; cases hw
  congr
  ext x
  exact tendsto_nhds_unique (hb x) (by rw [he]; exact hc x)

variable [IsUltrametricDist K] (hk : ∀ a, ‖algebraMap k K a‖ ≤ 1) (u : K) (hu : ‖u‖ < 1)

include hk hu

omit [IsAlgClosed k] in
private theorem bound (P : k[X]) : ‖aeval u P‖ ≤ 1 := by
  induction P using Polynomial.induction_on' with
  | add _ _ hp hq =>
    rw [map_add]
    exact (IsUltrametricDist.norm_add_le_max ..).trans (max_le hp hq)
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial, map_mul, aeval_C, map_pow, aeval_X, norm_mul, norm_pow]
    exact (mul_le_of_le_one_left (by positivity) (hk _)).trans (pow_le_one₀ (norm_nonneg _) hu.le)

private theorem pair {x : w.ring} {n m : ℕ} {P Q}
    (hp : w.Fits n x P) (hq : w.Fits m x Q) (h : m ≤ n) :
    dist (aeval u P) (aeval u Q) ≤ ‖u‖ ^ m := by
  obtain ⟨R, hR⟩ := w.dvd_polynomial (P - Q) m (by
    rw [map_sub, ← sub_sub_sub_cancel_left _ _ x]
    exact dvd_sub hq ((pow_dvd_pow _ h).trans hp))
  rw [dist_eq_norm_sub, ← map_sub, hR, map_mul, map_pow, aeval_X, norm_mul, norm_pow]
  exact mul_le_of_le_one_right (by positivity) (bound hk u hu R)

theorem exists_coord [CompleteSpace K] : ∃ b : Branch K k F, b.w = w ∧ b.coord = u := by
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) hu
  let f (x : w.ring) := limUnder atTop (fun n => aeval u (w.jet n x))
  have hf (x : w.ring) : Tendsto (fun n => aeval u (w.jet n x)) atTop (𝓝 (f x)) := by
    apply CauchySeq.tendsto_limUnder
    refine Metric.cauchySeq_iff'.mpr fun ε he => ?_
    obtain ⟨n, hn⟩ := (ht.eventually (gt_mem_nhds he)).exists
    exact ⟨n, fun m hm =>
      (pair w hk u hu (w.fits_jet m x) (w.fits_jet n x) hm).trans_lt hn⟩
  have eq (x : w.ring) (g : ℕ → K) (z : K) (P : ℕ → k[X])
      (h : Tendsto g atTop (𝓝 z))
      (he : ∀ n, g n = aeval u (P n))
      (hp : ∀ n, w.Fits n x (P n)) : f x = z := by
    rw [← dist_le_zero]
    exact le_of_tendsto_of_tendsto' ((hf x).dist h) ht
      (fun n => (congrArg _ (he n)).trans_le (pair w hk u hu (w.fits_jet n x) (hp n) le_rfl))
  have comm (a) : f (algebraMap k _ a) = algebraMap k K a :=
    eq _ _ _ (fun _ => C a) tendsto_const_nhds (by simp) (by simp [Place.Fits])
  have fx : f w.param = u :=
    eq _ _ _ (fun _ => X) tendsto_const_nhds (by simp) (by simp [Place.Fits])
  have fb (x) : ‖f x‖ ≤ 1 := le_of_tendsto' ((hf x).norm) (fun _ => bound hk u hu _)
  have add (x y) : f (x + y) = f x + f y :=
    eq _ _ _ (fun n => w.jet n x + w.jet n y) ((hf x).add (hf y)) (by simp) (fun n => by
      rw [Place.Fits, map_add, add_sub_add_comm]; exact dvd_add (w.fits_jet ..) (w.fits_jet ..))
  have mul (x y) : f (x * y) = f x * f y :=
    eq _ _ _ (fun n => w.jet n x * w.jet n y) ((hf x).mul (hf y)) (by simp) (fun n => by
      rw [Place.Fits, map_mul, ← sub_add_sub_cancel (x * y) (x * aeval w.param (w.jet n y)),
        ← mul_sub, ← sub_mul]
      exact dvd_add (dvd_mul_of_dvd_right (w.fits_jet ..) _)
        (dvd_mul_of_dvd_left (w.fits_jet ..) _))
  let g : w.ring →ₐ[k] K :=
    { toFun := f
      map_add' := add
      map_mul' := mul
      commutes' := comm
      map_zero' := by simpa using comm 0
      map_one' := by simpa using comm 1 }
  exact ⟨⟨w, g, fb, show ‖f w.param‖ < 1 by rwa [fx]⟩, rfl, fx⟩

end Branch

end OAI.AlgebraicGeometry.Langlands.CFF
