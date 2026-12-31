module

public import OAI.NumberTheory.Langlands.Prime
public import OAI.NumberTheory.Langlands.PlacePt.PointRational

/-!
# Displacement at a good prime

We make an arbitrary choice of displacement at each point. Its image
under an observation at which the prime is good is independent of the
choice and continuous.
-/

public noncomputable section

open Multiplicative

namespace OAI.NumberTheory.Langlands

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]

namespace PlacePt

variable (x : PlacePt K)

lemma exists_displacement :
    ∃ k : K, (ofAdd x.rational.period, k) ∈ x.D := by
  obtain ⟨⟨t, k⟩, h, ht⟩ := (x.rational_times _).mp x.rational.period_mem_times
  rw [← ht]
  exact ⟨k, h⟩

/-- Some lift of the displacement at the point. -/
def displacement : K := x.exists_displacement.choose

lemma displacement_mem :
    (ofAdd x.rational.period, x.displacement) ∈ x.D :=
  x.exists_displacement.choose_spec

end PlacePt

namespace goodPrime

variable {G : Type*} [Group G] [TopologicalSpace G]
  {p : FinPlace ℚ} {f : K →ₜ* G}
  (h : goodPrime K p {k | f k = 1}) {x : PlacePt K} (hx : x.rational = p)

include h hx

theorem eq {t} {k k' : K} (hk : (t, k) ∈ x.D) (hk' : (t, k') ∈ x.D) :
    f k = f k' := by
  rw [← inv_mul_eq_one, ← map_inv, ← map_mul]
  apply h x hx
  have : (t, k)⁻¹ * (t, k') ∈ x.D := x.D.mul_mem (x.D.inv_mem hk) hk'
  simpa using this

lemma displacement_eq {k} (hk : (ofAdd (Real.log p.q), k) ∈ x.D) :
    f x.displacement = f k := by
  apply h.eq hx x.displacement_mem
  rwa [hx]

theorem displacement_zpow (n : ℤ) {k} (hk : (ofAdd (n * Real.log p.q), k) ∈ x.D) :
    f x.displacement ^ n = f k := by
  rw [← map_zpow]
  apply h.eq hx _ hk
  have : (ofAdd x.rational.period, x.displacement) ^ n ∈ x.D :=
    x.D.zpow_mem x.displacement_mem n
  rw [hx, Place.finite_period] at this
  rw [← zsmul_eq_mul]
  exact this

theorem displacement_smul (z : TimeGroup K) :
    f (z • x).displacement = f z.2 * f x.displacement * (f z.2)⁻¹ := by
  rw [← map_inv, ← map_mul, ← map_mul]
  apply h.displacement_eq ((x.rational_smul z).trans hx)
  have : (ofAdd (Real.log p.q), z.2 * x.displacement * z.2⁻¹) =
      z * (ofAdd x.rational.period, x.displacement) * z⁻¹ :=
    Prod.ext (by simp [hx, mul_comm]) rfl
  rw [this, PlacePt.mem_D, mul_smul, inv_smul_smul, mul_smul,
    (x.mem_D _).mp x.displacement_mem]

omit hx in
theorem continuousOn_displacement :
    ContinuousOn (fun x : PlacePt K => f x.displacement) {x | x.rational = p} := by
  rw [continuousOn_iff_continuous_domRestrict, continuous_iff_isClosed]
  intro s hs
  let t := ofAdd (Real.log p.q)
  let E := {y : {x : PlacePt K // x.rational = p} × K | (t, y.2) • y.1.val = y.1.val ∧ f y.2 ∈ s}
  have hE : IsClosed E :=
    (isClosed_eq (by fun_prop) (by fun_prop)).inter (hs.preimage (by fun_prop))
  refine (congrArg IsClosed ?_).mpr (isClosedMap_fst_of_compactSpace E hE)
  ext x
  change f x.val.displacement ∈ s ↔ _
  constructor
  · intro hx
    have hm := x.val.displacement_mem
    rw [x.property] at hm
    exact ⟨(x, _), ⟨hm, hx⟩, rfl⟩
  · rintro ⟨⟨x, k⟩, ⟨hm, hx⟩, rfl⟩
    rwa [h.displacement_eq x.property hm]

end goodPrime

end OAI.NumberTheory.Langlands
