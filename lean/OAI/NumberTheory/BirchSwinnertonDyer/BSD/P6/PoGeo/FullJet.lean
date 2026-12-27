module
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Leading-order Kronecker test

`FullJet m N f`: every nonzero linear probe sees a nonzero leading
Taylor term of order below `N`, divisible by `m` (expressed by limits;
no Taylor series required). If `FullJet m N f` and
`FullJet r R g` with `N ≤ r`, then their tensor also has full jets at scale 1 below `N+R`.
Used for paired CY top columns, which are staggered to have
successive order scales.

In `FullJet.kron`, a nonzero bilinear form induces a leading coefficient
in the second variable that acts as a probe on the first. The gap r
ensures that the leading term this probe detects occurs before any
contribution from the remainder.
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo

open Filter Topology

variable {V W : Type*} [AddCommGroup V] [AddCommGroup W] [Module ℂ V] [Module ℂ W]

/-- Every nonzero linear probe has a nonvanishing leading term of
order below `N`, divisible by `m`. -/
@[expose] def FullJet (m N : ℕ) (f : ℂ → V) : Prop :=
  ∀ L : V →ₗ[ℂ] ℂ, L ≠ 0 → ∃ k : ℕ, k < N ∧ m ∣ k ∧
    ∃ c : ℂ, c ≠ 0 ∧ Tendsto (fun z ↦ L (f z) / z ^ k) (𝓝[≠] 0) (𝓝 c)

namespace FullJet

variable {m N r R : ℕ} {f : ℂ → V} {g : ℂ → W}

theorem congr (h : FullJet m N f) {f' : ℂ → V} (e : f =ᶠ[𝓝[≠] 0] f') :
    FullJet m N f' := by
  intro L hne
  obtain ⟨k, hk, hm, c, hc, ht⟩ := h L hne
  exact ⟨k, hk, hm, c, hc, ht.congr' (e.mono fun z he ↦ by dsimp; rw [he])⟩

theorem map (h : FullJet m N f) (e : V →ₗ[ℂ] W) (he : Function.Surjective e) :
    FullJet m N (e ∘ f) := by
  intro L hne
  apply h (L.comp e)
  contrapose! hne
  ext v
  obtain ⟨u, rfl⟩ := he v
  exact LinearMap.congr_fun hne u

theorem eq_zero (h : FullJet m N f) (L : V →ₗ[ℂ] ℂ)
    (hL : ∀ᶠ z in 𝓝[≠] 0, L (f z) = 0) : L = 0 := by
  by_contra hne
  obtain ⟨k, _, _, c, hc, ht⟩ := h L hne
  refine hc (tendsto_nhds_unique_of_eventuallyEq ht tendsto_const_nhds ?_)
  filter_upwards [hL] with z hz
  simp [hz]

theorem eq_top (h : FullJet m N f) (p : Submodule ℂ V)
    (hp : ∀ᶠ z in 𝓝[≠] 0, f z ∈ p) : p = ⊤ := by
  apply Submodule.dualAnnihilator_eq_bot_iff.mp
  exact eq_bot_iff.mpr fun L hL ↦ h.eq_zero L
    (hp.mono fun _ ↦ (Submodule.mem_dualAnnihilator L).mp hL _)

private theorem lower {h : ℂ → ℂ} {k : ℕ} {c : ℂ}
    (ht : Tendsto (fun z ↦ h z / z ^ k) (𝓝[≠] 0) (𝓝 c)) {j : ℕ} (hj : j < k) :
    Tendsto (fun z ↦ h z / z ^ j) (𝓝[≠] 0) (𝓝 0) := by
  rcases Nat.exists_eq_add_of_lt hj with ⟨n, rfl⟩
  have hh := ht.mul ((tendsto_id.mono_left nhdsWithin_le_nhds).pow (n + 1))
  rw [zero_pow (by simp), mul_zero] at hh
  refine hh.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z hz
  change z ≠ 0 at hz
  simp [pow_add]
  field_simp

theorem tendsto_some (h : FullJet m N f) (L : V →ₗ[ℂ] ℂ) :
    ∃ c, Tendsto (fun z ↦ L (f z)) (𝓝[≠] 0) (𝓝 c) := by
  by_cases he : L = 0
  · exact ⟨0, he.symm ▸ tendsto_const_nhds⟩
  obtain ⟨k, _, _, c, _, ht⟩ := h L he
  cases k
  · exact ⟨c, by simpa using ht⟩
  · exact ⟨0, by simpa using lower ht (Nat.zero_lt_succ _)⟩

/-- If vanishing to one admissible order, then also vanishing through the gap. -/
theorem gap (h : FullJet m N f) (L : V →ₗ[ℂ] ℂ) {k : ℕ} (hk : m ∣ k)
    (hL : Tendsto (fun z ↦ L (f z) / z ^ k) (𝓝[≠] 0) (𝓝 0))
    {d : ℕ} (hd : d < m) :
    Tendsto (fun z ↦ L (f z) / z ^ (k + d)) (𝓝[≠] 0) (𝓝 0) := by
  by_cases he : L = 0
  · simp [he]
  obtain ⟨j, _, hj, c, hc, ht⟩ := h L he
  rcases lt_trichotomy j k with hjk | rfl | hkj
  · exact (hc <| tendsto_nhds_unique ht (lower hL hjk)).elim
  · exact (hc <| tendsto_nhds_unique ht hL).elim
  · have := Nat.le_of_dvd (Nat.sub_pos_of_lt hkj) (Nat.dvd_sub hj hk)
    exact lower ht (by omega)

private theorem leading (h : FullJet r R g)
    (L : V →ₗ[ℂ] W →ₗ[ℂ] ℂ) (hne : L ≠ 0) :
    ∃ k : ℕ, k < R ∧ r ∣ k ∧ ∃ ℓ : V →ₗ[ℂ] ℂ, ℓ ≠ 0 ∧
      ∀ v, Tendsto (fun z ↦ L v (g z) / z ^ k) (𝓝[≠] 0) (𝓝 (ℓ v)) := by
  classical
  have ex : ∃ k : ℕ, k < R ∧ r ∣ k ∧ ∃ v c, c ≠ 0 ∧
      Tendsto (fun z ↦ L v (g z) / z ^ k) (𝓝[≠] 0) (𝓝 c) := by
    have : ∃ v, L v ≠ 0 := by
      by_contra! h'
      exact hne (LinearMap.ext h')
    obtain ⟨v, hv⟩ := this
    obtain ⟨k, hn, hk, hc⟩ := h (L v) hv
    exact ⟨k, hn, hk, v, hc⟩
  let k := Nat.find ex
  have hall (v) : ∃ c, Tendsto (fun z ↦ L v (g z) / z ^ k) (𝓝[≠] 0) (𝓝 c) := by
    by_cases he : L v = 0
    · exact ⟨0, by simp [he]⟩
    obtain ⟨j, hn, hj, c, hc, ht⟩ := h (L v) he
    have : k ≤ j := Nat.find_min' ex ⟨hn, hj, v, c, hc, ht⟩
    rcases this.eq_or_lt with rfl | hlt
    · exact ⟨_, ht⟩
    · exact ⟨_, lower ht hlt⟩
  choose C hC using hall
  let D : V →ₗ[ℂ] ℂ :=
    { toFun := C
      map_add' := fun x y ↦ tendsto_nhds_unique (hC _) (by
        simpa [add_div] using (hC x).add (hC y))
      map_smul' := fun a x ↦ tendsto_nhds_unique (hC _) (by
        simpa [smul_eq_mul, mul_div_assoc] using (hC x).const_mul a) }
  obtain ⟨hn, hk, v, c, hc, ht⟩ := Nat.find_spec ex
  refine ⟨k, hn, hk, D, fun h0 ↦ hc ?_, hC⟩
  rw [tendsto_nhds_unique ht (hC v)]
  exact LinearMap.congr_fun h0 v

/-- Kronecker test for staggered jets. -/
theorem kron [Module.Finite ℂ V] (hf : FullJet m N f) (hg : FullJet r R g)
    (hr : N ≤ r) (L : V →ₗ[ℂ] W →ₗ[ℂ] ℂ) (hn : L ≠ 0) :
    ∃ j < N+R, ∃ c : ℂ, c ≠ 0 ∧
      Tendsto (fun z ↦ L (f z) (g z) / z ^ j) (𝓝[≠] 0) (𝓝 c) := by
  obtain ⟨k, hR, hk, ℓ, hℓ, ht⟩ := hg.leading L hn
  obtain ⟨d, hd, _, c, hc, hc'⟩ := hf ℓ hℓ
  have : ∃ v, ℓ v = 1 := by
    have : ∃ v, ℓ v ≠ 0 := by
      by_contra! h'
      exact hℓ (LinearMap.ext h')
    obtain ⟨v, hv⟩ := this
    exact ⟨(ℓ v)⁻¹ • v, by simp [hv]⟩
  obtain ⟨v, hv⟩ := this
  let D := ℓ.smulRight (L v) - L
  have hD (x) : Tendsto (fun z ↦ D x (g z) / z ^ (k + d)) (𝓝[≠] 0) (𝓝 0) :=
    hg.gap _ hk (by
      simpa [D, smul_eq_mul, hv, sub_div, mul_div_assoc] using
        ((ht v).const_mul (ℓ x)).sub (ht x)) (hd.trans_le hr)
  have htD : Tendsto (fun z ↦ D (f z) (g z) / z ^ (k + d)) (𝓝[≠] 0) (𝓝 0) := by
    let b := Module.Free.chooseBasis ℂ V
    have hi (i) : Tendsto (fun z ↦ D (b.repr (f z) i • b i) (g z) / z ^ (k + d)) (𝓝[≠] 0) (𝓝 0) := by
      obtain ⟨t, h⟩ := hf.tendsto_some (b.coord i)
      simpa [smul_eq_mul, mul_div_assoc] using h.mul (hD (b i))
    have H := tendsto_finsetSum Finset.univ fun i _ ↦ hi i
    simp_rw [div_eq_mul_inv, ← Finset.sum_mul, ← LinearMap.sum_apply, ← map_sum, b.sum_repr,
      Finset.sum_const_zero] at H
    exact H
  have h := hc'.mul (ht v)
  rw [hv, mul_one] at h
  have t := h.sub htD
  rw [sub_zero] at t
  refine ⟨k+d, by omega, c, hc, t.congr' (.of_forall fun z ↦ ?_)⟩
  simp [D, smul_eq_mul, div_mul_div_comm, pow_add, mul_comm, sub_div]

end FullJet

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo
