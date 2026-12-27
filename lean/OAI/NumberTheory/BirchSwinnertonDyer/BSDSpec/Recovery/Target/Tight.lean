module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Probe
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Target.Level
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Sonar.Level
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Track.Track

/-!
# The low-count regime in the classical completion case

Disk pole count O(R log R).
-/

set_option autoImplicit false

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Target

open Set Metric Filter Sonar Track

variable (T : Target)

private def rect (R : ℝ) : Set ℂ := {z | |z.im| ≤ R ∧ |z.re| ≤ 1}

private theorem strip : ∃ C : ℝ, ∀ R : ℝ, 1 ≤ R →
    mass T.m (rect R) ≤ C * R * (1 + Real.log R) := by
  have prof : Profile (logModulus (P5.centered T.D)) T.v T.m :=
    ⟨T.spectrum.singularities,T.spectrum.matches_log⟩
  obtain ⟨C,h⟩ := (factorization.facts
    (factorization.starts (.av _ _ T.av T.euler)).2.2 prof).geometry.strip
  exact ⟨C, fun R => h _ R le_rfl⟩

private theorem rect_finite (R : ℝ) : (rect R ∩ T.poles).Finite := by
  refine (T.spectrum.finite (1 + R)).subset ?_
  intro z hz
  exact ⟨mem_closedBall_zero_iff.mpr ((Complex.norm_le_abs_re_add_abs_im z).trans
    (add_le_add hz.1.2 hz.1.1)), hz.2⟩

private theorem count_le_mass (hi : ∀ z, ∃ k : ℤ, T.m z = k)
    (R : ℝ) :
    ((rect R ∩ T.poles).ncard : ℝ) ≤ mass T.m (rect R) := by
  have hs : Function.support (fun z => |T.m z|) = T.poles := by
    rw [poles, T.spectrum.support]; ext; simp
  have hf := rect_finite T R
  rw [mass, ← finsum_mem_inter_support, hs,
    ncard_eq_toFinset_card _ hf, finsum_mem_eq_finite_toFinset_sum _ hf]
  have hz (z) (hz : z ∈ hf.toFinset) : 1 ≤ |T.m z| := by
    have hp := (hf.mem_toFinset.mp hz).2
    rw [poles, T.spectrum.support] at hp
    change T.m z ≠ 0 at hp
    obtain ⟨k,hk⟩ := hi z
    rw [hk] at hp ⊢
    exact_mod_cast Int.one_le_abs (by exact_mod_cast hp)
  simpa using Finset.sum_le_sum hz

private theorem count_compare
    (hl : ∀ z : ℂ, z.re < -1 → T.m z ≠ 0 → ∃ n : ℕ, z = -n)
    {R : ℝ} (hR : 0 ≤ R) : T.count R ≤ (rect R ∩ T.poles).ncard + (R + 1) := by
  let q : Finset ℕ := .Iic ⌊R⌋₊
  let s : Set ℂ := (fun n : ℕ => -(n:ℂ)) '' q
  have hs : s.Finite := q.finite_toSet.image _
  have hi : closedBall 0 R ∩ T.poles ⊆ rect R ∩ T.poles ∪ s := by
    rintro z ⟨hr,hz⟩
    rw [mem_closedBall_zero_iff] at hr
    rcases lt_or_ge z.re (-1) with hh | hh
    · right
      rw [poles, T.spectrum.support] at hz
      obtain ⟨n,rfl⟩ := hl z hh hz
      exact ⟨n, Finset.mem_Iic.mpr (Nat.le_floor (by simpa using hr)), rfl⟩
    · left
      have : z.re ≤ 1/2 := le_of_not_gt fun e => disjoint_left.mp T.spectrum.avoids hz e
      exact ⟨⟨(Complex.abs_im_le_norm z).trans hr, abs_le.mpr ⟨hh, by linarith⟩⟩, hz⟩
  have he : s.ncard ≤ ⌊R⌋₊ + 1 := (ncard_image_le q.finite_toSet).trans (by rw [Set.ncard_coe_finset]; simp [q])
  have hc := (ncard_le_ncard hi ((rect_finite T R).union hs)).trans
    ((ncard_union_le ..).trans (Nat.add_le_add_left he _))
  unfold count
  exact le_trans (by exact_mod_cast hc) (add_le_add le_rfl (add_le_add (Nat.floor_le hR) le_rfl))

private theorem tight_of_atoms (hi : ∀ z, ∃ k : ℤ, T.m z = k)
    (hl : ∀ z : ℂ, z.re < -1 → T.m z ≠ 0 → ∃ n : ℕ, z = -n) :
    Tight T := by
  obtain ⟨C,hC⟩ := strip T
  refine Asymptotics.isBigO_iff.mpr ⟨2 * |C| + 2, ?_⟩
  filter_upwards [eventually_ge_atTop (1:ℝ), Real.tendsto_log_atTop.eventually
    (eventually_ge_atTop 1)] with R hR hlog
  have hr : 0 ≤ R := by linarith
  have hl' : 0 ≤ Real.log R := by linarith
  rw [Real.norm_of_nonneg (show 0 ≤ T.count R from Nat.cast_nonneg _),
    Real.norm_of_nonneg (by positivity)]
  refine (count_compare T hl hr).trans ?_
  calc
    _ ≤ C * R * (1 + Real.log R) + (R + 1) :=
      add_le_add ((count_le_mass T hi _).trans (hC _ hR)) le_rfl
    _ ≤ |C| * R * (Real.log R + Real.log R) + (R * Real.log R + R * Real.log R) := by
      have : R ≤ R * Real.log R := le_mul_of_one_le_right hr hlog
      gcongr
      · exact le_abs_self _
      · exact hR.trans this
    _ = _ := by ring

theorem tight_of_level {N : ℝ} (h : HasLevel T.A N) : Tight T := by
  obtain ⟨Λ,hΛ⟩ := h
  apply tight_of_atoms
  · intro z
    obtain ⟨k,-,e⟩ := BSD.Sonar.order_mark T.av hΛ T.marks z
    rw [e]
    split
    · exact ⟨k + (gammaDegree T.A : ℤ), by simp⟩
    · exact ⟨k, by simp⟩
  · intro z hz hm
    obtain ⟨k,hk,e⟩ := BSD.Sonar.order_mark T.av hΛ T.marks z
    have hi : 1/2 < (-z).re := by simpa using (show 1/2 < -(z.re) by linarith)
    obtain ⟨j,hj,e'⟩ := BSD.Sonar.order_right T.av hΛ T.marks
      (z := -z) (by linarith)
    rw [BSD.Sonar.order_reflected T.av hΛ z, hj] at hk
    obtain rfl : j = k := WithTop.coe_eq_coe.mp hk
    have hz' := disjoint_right.mp T.spectrum.avoids hi
    rw [T.spectrum.support, Function.notMem_support, e'] at hz'
    rw [hz', zero_add] at e
    split at e
    · next h =>
        obtain ⟨n,hn⟩ := h
        exact ⟨n+1, by simpa using hn⟩
    · exact (hm e).elim

theorem tight_elliptic (h : T.g = 1) : Tight T := by
  obtain ⟨_,hN⟩ := T.exists_level h
  exact T.tight_of_level hN

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Target
