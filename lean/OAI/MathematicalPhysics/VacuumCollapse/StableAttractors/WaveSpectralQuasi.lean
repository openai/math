module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.WaveSpectralContour
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fredholm
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.IsStable
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Spectral.QuasiAux

-- internal

/-!
# Outer spectrum under quasi-compactness

Main API: `QuasiCompact.fredholm`, `.finite_spectrum`,
`.left` (so the spectral cut API applies), `.finite` (outer projection
has finite rank). Power stability criteria: `.isStable_iff`,
`.isStable_of_*`.

Based on the Fredholm theory of `Fredholm` and spectral cut of
`Contour`. See the file header in `QuasiAux` for key steps.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false
open scoped Accelerate FastAdditive

noncomputable section

open Spectral ContinuousLinearMap -- internal

open Filter
open scoped Topology

variable {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
  {A : E →L[ℂ] E} {B : F →L[ℂ] F} {r : ℝ}

namespace QuasiCompact

-- Uniform Banach hypotheses in API. -- internal

set_option linter.unusedSectionVars false -- internal

theorem mono (h : QuasiCompact A r) {s : ℝ} (hrs : r ≤ s) : QuasiCompact A s := /-impl-/ by
  obtain ⟨n, K, hn, hK, hb⟩ := h.split
  exact ⟨h.pos.trans_le hrs, n, K, hn, hK, hb.trans_le (pow_le_pow_left₀ h.pos.le hrs _)⟩

theorem add_compact (h : QuasiCompact A r) {K : E →L[ℂ] E} (hK : IsCompactOperator K) :
    QuasiCompact (A + K) r := /-impl-/ by
  obtain ⟨n, J, hn, hJ, hb⟩ := h.split
  have hc : Cpt (A + K - A) := by rw [add_sub_cancel_left]; exact hK
  refine ⟨h.pos, n, _, hn, (cpt_pow hc n).plus hJ, ?_⟩
  rwa [← sub_sub, sub_sub_cancel]

theorem pow (h : QuasiCompact A r) {n : ℕ} (hn : 0 < n) :
    QuasiCompact (A ^ n) (r ^ n) := /-impl-/ by
  obtain ⟨m, K, hm, hK, hb⟩ := h.split
  refine ⟨pow_pos h.pos n, m, _, hm, cpt_part (A := A) hK m n, ?_⟩
  rw [← pow_mul, ← pow_mul, Nat.mul_comm n m]
  exact (part_bound hn).trans_lt
    ((pow_lt_pow_left₀ hb (norm_nonneg _) hn.ne').trans_eq (pow_mul r m n).symm)

theorem fredholm (h : QuasiCompact A r) {z : ℂ} (hz : r ≤ ‖z‖) :
    Fredholm (z • 1 - A) 0 := /-impl-/ by
  have hz' := h.pos.trans_le hz
  have hn := norm_pos_iff.mp hz'
  have hi : ‖z⁻¹‖ * r ≤ 1 := by rw [norm_inv, inv_mul_le_iff₀ hz', mul_one]; exact hz
  have h1 := qc_fred (qc_scale h hi)
  have h2 : Fredholm ((z • 1) * (1 - z⁻¹ • A)) 0 := (isUnit_fred (unit_scale hn)).comp h1
  rwa [smul_mul_assoc, one_mul, smul_sub, smul_smul, mul_inv_cancel₀ hn, one_smul] at h2

theorem exists_eigenvector (h : QuasiCompact A r) {z : ℂ}
    (hz : r ≤ ‖z‖) (hmem : z ∈ spectrum ℂ A) :
    ∃ x : E, x ≠ 0 ∧ A x = z • x := /-impl-/ by
  by_contra! hn
  have hi : Function.Injective (z • 1 - A : E →L[ℂ] E) :=
    (injective_iff_map_eq_zero _).mpr fun x hx =>
      by_contradiction fun hx' => hn x hx' (sub_eq_zero.mp hx).symm
  exact hmem (mem_res.mpr (isUnit_iff_bijective.mpr
    ⟨hi, (h.fredholm hz).injective_iff_surjective.mp hi⟩))

theorem finite_spectrum (h : QuasiCompact A r) :
    Set.Finite {z : ℂ | r ≤ ‖z‖ ∧ z ∈ spectrum ℂ A} := /-impl-/ by
  exact finite_eigen h _ fun _ hz => ⟨hz.1, h.exists_eigenvector hz.1 hz.2⟩

theorem left (h : QuasiCompact A r) : LeftGap A r := /-impl-/ by
  obtain ⟨s, hs, hq⟩ := qc_lower h
  let S := norm '' {z : ℂ | s ≤ ‖z‖ ∧ z ∈ spectrum ℂ A}
  have hf : S.Finite := hq.finite_spectrum.image _
  have he : ∀ᶠ t in 𝓝 r, t ∉ S \ {r} :=
    hf.sdiff.isClosed.isOpen_compl.mem_nhds (show r ∈ (S \ {r})ᶜ from fun hr => hr.2 rfl)
  refine ⟨h.pos, ?_⟩
  filter_upwards [he.filter_mono nhdsWithin_le_nhds, Ioo_mem_nhdsLT hs] with t ht ht'
  exact ⟨hq.pos.trans ht'.1, fun z hz => by_contradiction fun hn =>
    ht ⟨⟨z, ⟨hz.symm ▸ ht'.1.le, hn⟩, hz⟩, ht'.2.ne⟩⟩

theorem finite (h : QuasiCompact A r) : FiniteDimensional ℂ (outerProj A r).range := /-impl-/ by
  exact finite_outer (N := negLim A r) h (cut h.left.gap)

theorem outerProj_pow (h : QuasiCompact A r) {n : ℕ} (hn : 0 < n) :
    outerProj (A ^ n) (r ^ n) = outerProj A r := /-impl-/ by
  refine ext fun x => ?_
  have he := ((cut h.left.gap).power n hn).intertwine
    (cut (h.pow hn).left.gap) (.id ℂ E) (fun _ => rfl) 0 x
  rw [mul_zero] at he
  exact he

theorem intertwine_range (h : QuasiCompact A r) (h' : QuasiCompact B r)
    (L : E →L[ℂ] F) (hL : L.comp A = B.comp L) (hd : DenseRange L) :
    (outerProj A r).range.map L.toLinearMap = (outerProj B r).range := /-impl-/ by
  have he (x : E) : L (outerProj A r x) = outerProj B r (L x) :=
    DFunLike.congr_fun (h.left.intertwine h'.left L hL) x
  have := h.finite
  apply le_antisymm
  · rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
    exact ⟨_, (he x).symm⟩
  · rintro _ ⟨y, rfl⟩
    exact hd.induction_on y
      ((Submodule.closed_of_finiteDimensional _).preimage (outerProj B r).continuous)
      (fun x => ⟨_, ⟨x, rfl⟩, he x⟩)

theorem outerProj_eq_zero_iff (h : QuasiCompact A 1) (x : E) :
    outerProj A 1 x = 0 ↔ Tendsto (fun n : ℕ => (A ^ n) x) atTop (𝓝 0) := /-impl-/ by
  have := h.finite
  constructor
  · intro hx
    simpa only [hx, sub_zero] using inner_apply h.left x
  · exact outer_kill h.left (1 : E →L[ℂ] E) x

theorem isStable_iff (h : QuasiCompact A 1) : IsStable A ↔ outerProj A 1 = 0 := /-impl-/ by
  constructor
  · intro hs
    refine ext fun x => (h.outerProj_eq_zero_iff x).mpr ?_
    have hc : Continuous (fun L : E →L[ℂ] E => L x) := by fun_prop
    exact (hc.tendsto _).comp hs.tendsto
  · intro hP
    have ht := inner_lim h.left
    simp only [hP, sub_zero, mul_one] at ht
    exact (ht.norm.eventually (eventually_lt_nhds (by simp : ‖(0 : E →L[ℂ] E)‖ < 1))).exists

theorem isStable_of_dense (h : QuasiCompact A 1)
    (hd : Dense {x | Tendsto (fun n : ℕ => (A ^ n) x) atTop (𝓝 0)}) : IsStable A := /-impl-/ by
  refine h.isStable_iff.mpr (ext fun x =>
    closure_minimal (fun y hy => (h.outerProj_eq_zero_iff y).mpr hy)
      (isClosed_eq (outerProj A 1).continuous continuous_const) (hd x))

/-- Observation criterion. The only separation hypothesis on the
observations is that they detect each neutral or unstable eigenvector.
Their decay on orbits from a dense set forces power stability. -/
theorem isStable_of_obs (h : QuasiCompact A 1)
    {ι : Type*} (obs : ι → E →L[ℂ] F)
    (hd : Dense {x | ∀ i, Tendsto (fun n : ℕ => obs i ((A ^ n) x)) atTop (𝓝 0)})
    (hne : ∀ x (z : ℂ), 1 ≤ ‖z‖ → A x = z • x → (∀ i, obs i x = 0) → x = 0) :
    IsStable A := /-impl-/ by
  have := h.finite
  refine h.isStable_iff.mpr (ext fun x => by_contradiction fun hx => ?_)
  obtain ⟨z, v, hv, hv', hev⟩ := inv_eigen (outer_space h.left) ⟨x, rfl⟩ hx
  have hz := outer_eigen h.left hv hv' hev
  refine hv' (hne v z hz hev fun i => ?_)
  obtain ⟨y, rfl⟩ := hv
  refine closure_minimal ?_
    (isClosed_eq ((obs i).continuous.comp (outerProj A 1).continuous) continuous_const) (hd y)
  exact fun u hu => outer_kill h.left (obs i) u (hu i)

theorem isStable_of_no_eigen (h : QuasiCompact A 1)
    (he : ∀ z : ℂ, 1 ≤ ‖z‖ → ∀ x, A x = z • x → x = 0) : IsStable A := /-impl-/ by
  exact h.isStable_of_obs (F := E) (fun _ : Empty => 0)
    (dense_univ.mono (fun _ _ i => i.elim))
    (fun x z hz hx _ => he z hz x hx)

/-- Large prime repetition introduces no new multiplier-one obstructions
[V, F5.5]. -/
theorem prime_sum_isUnit (h : QuasiCompact A 1) :
    ∀ᶠ n : ℕ in atTop, n.Prime → IsUnit (∑ k ∈ Finset.range n, A ^ k) := /-impl-/ by
  exact prime_ok h.finite_spectrum

end QuasiCompact

theorem IsStable.mem_resolventSet (h : IsStable A) {z : ℂ} (hz : 1 ≤ ‖z‖) :
    z ∈ resolventSet ℂ A := /-impl-/ by
  obtain ⟨n, hn⟩ := h
  cases subsingleton_or_nontrivial E
  · exact mem_res.mpr ⟨1, Subsingleton.elim _ _⟩
  by_contra hs
  have hb := spectrum.norm_le_norm_of_mem (spectrum.pow_mem_pow A n (hs : z ∈ spectrum ℂ A))
  rw [norm_pow] at hb
  exact hb.not_gt (hn.trans_le (one_le_pow₀ hz))

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
