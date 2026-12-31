module

import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.HighData.CauchyHighJet -- internal
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.CauchyLinearDefs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobIntBasic
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.EvolutionDefs

/-!
# Slab spacetime regularity corollaries

For solutions at high regularity: local spacetime Sobolev regularity
and pointwise jet bounds. See `Wave.Cauchy.Linear` for a guide.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave

set_option autoImplicit false
open Filter Set
open scoped Topology

public section
noncomputable section

open HighData -- internal

variable {E ι : Type} [Fintype ι] {n : ℕ} {a b : ℝ}

/-- A slice-regular quasilinear solution is also spacetime Sobolev,
including local extendibility at end slices. -/
theorem QSol.hNear (hab : a < b) (hn : 6 ≤ n)
    {Q : QEq ι} {f u : X 4 → ι → ℝ}
    (hu : QSol n (Icc a b) Q f u)
    (hp : ∀ x ∈ slab (Icc a b), CAt (↑(n-1 : ℕ)) Q.wp (x, u x))
    (hl : ∀ x ∈ slab (Icc a b), CAt (↑(n-2 : ℕ)) Q.low (x, jet u (pd 0 u) x))
    (hf : HNear (n-2) f (slab (Icc a b))) :
    HNear n u (slab (Icc a b)) := /-impl-/
  nearQ hab hn hu hp hl hf

/-- Local spacetime Sobolev regularity, linear case. -/
theorem LSol.hNear [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (hab : a < b) (hn : 6 ≤ n)
    {A : LinearEq ι} {f u : X 4 → ι → E}
    (hu : LSol n (Icc a b) A f u)
    (hp : HNear (n-1) A.wp (slab (Icc a b)))
    (hl : HNear (n-2) (fun x => (A x).low) (slab (Icc a b)))
    (hf : HNear (n-2) f (slab (Icc a b))) :
    HNear n u (slab (Icc a b)) := /-impl-/
  nearL hab hn hu hp hl hf

/-- Classical synthesis with pointwise derivative bounds from a
linear real Fourier evolution. Constant may depend on slab. -/
theorem LinearEq.synthesize_real (ι : Type) [Fintype ι]
    (hab : a < b) (hn : 6 ≤ n) (M : ℝ) :
    ∃ C > 0, ∀ {A : LinearEq ι} {f : X 4 → ι → ℝ} {v : ℝ → State ι}
      (_ : ∀ x ∈ slab (Icc a b), JetBound (n-1) A x M)
      (_ : ∀ t ∈ Icc a b, Torus.Per (slice A t))
      (_ : A.Solves .raw (Icc a b) v (fun t => ofRealFields 0 (slice f t)))
      (_ : (Y ι).ContOn n v (Icc a b))
      (_ : ∀ t ∈ Icc a b, (Y ι).bar (v t) = v t)
      {B} (_ : ∀ t ∈ Icc a b, (Y ι).norm n (v t) ≤ B)
      (_ : ∀ x ∈ slab (Icc a b), JetBound (n-1) f x B)
      (_ : ∀ t ∈ Icc a b, Torus.Per (slice f t)),
    ∃ u, LSol n (Icc a b) A f u ∧
      (∀ t ∈ Icc a b, (ydata u t).realState = v t) ∧
      (∀ x ∈ slab (Icc a b), JetBound (n-3) u x (C * B)) := /-impl-/ by
  obtain ⟨K, hk, hK⟩ := ynorm_real_comparison ι
  obtain ⟨C, hc, hC⟩ := finish ℝ ι hab hn M K
  refine ⟨C, hc, ?_⟩
  intro A f v ha hp hs hv hr B hb hf hfp
  refine hC ha hf hfp (fun t d => d.realState = v t)
    (fun ca cf => synth_real hab (by omega) ca hp cf hv hs hr) ?_
  intro t ht d hd e
  refine (hK n (by omega) hd).2.trans (mul_le_mul_of_nonneg_left ?_ hk.le)
  rw [e]
  exact hb _ ht

/-- Linear Cauchy problem with zero data, pointwise jet bounds
uniform in slab length up to exponential growth. -/
theorem LinearEq.cauchy_classical (ι E : Type) [Fintype ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (k : ℕ) (hk : 10 ≤ k) (M : ℝ) :
    ∃ C > 0, ∀ {a b t₀} (_ : a < b) (_ : t₀ ∈ Icc a b)
      {A : LinearEq ι}
      (_ : ∀ x ∈ slab (Icc a b), JetBound k A x M)
      (_ : ∀ t ∈ Icc a b, Torus.Per (slice A t))
      (_ : ∀ x ∈ slab (Icc a b), (A x).p.Good)
      (_ : ∀ x ∈ slab (Icc a b), ∀ ξ, ‖ξ‖ ^ 2 ≤ M * (A x).p.quad ξ)
      {f : X 4 → ι → E}
      (_ : COn k f (slab (Icc a b)))
      (_ : ∀ t ∈ Icc a b, Torus.Per (slice f t)),
    ∃ u, LSol k (Icc a b) A f u ∧ ydata u t₀ = 0 ∧
      COn (↑(k-3 : ℕ)) u (slab (Icc a b)) ∧
      ∀ j : ℕ, j + 3 ≤ k →
      ∀ {F}, (∀ x ∈ slab (Icc a b), JetBound (j+3) f x F) →
      ∀ x ∈ slab (Icc a b), JetBound j u x (C * Real.exp (C*(b-a)) * F) := /-impl-/ by
  obtain ⟨C, hc, hC⟩ := zero_bound E ι (k := k) (by omega) M
  refine ⟨C, hc, ?_⟩
  intro a b t₀ hab ht A ha hp hg hq f hf hfp
  have h : SmoothCoeff k M (Icc a b) A := ⟨ha, hp, hg, hq⟩
  obtain ⟨u, hu, d, c⟩ := HighData.solve (by omega) hab ht h hf hfp
  exact ⟨u, hu, d, c, fun j hj => hC j (mem_Iic.mpr (by omega)) hab ht h hu d c hfp⟩

variable (ι)

/-- Classical regularity of an existing quasilinear solution with
pointwise derivative bounds on coefficients at solution jets. We
return a version agreeing on the slab and regular (through order n−3) at endpoints. -/
theorem QSol.classical (hn : 6 ≤ n) (M : ℝ) :
    ∃ C, ∀ {a b} (_ : a < b)
      {Q : QEq ι} {u : X 4 → ι → ℝ} (_ : QSol n (Icc a b) Q 0 u)
      (_ : ∀ t ∈ Icc a b, ∀ x, QBound (n-1) Q (X.cons t x) ((ydata u t).jet x) M)
      (_ : ∀ t ∈ Icc a b, ynorm n (ydata u t) ≤ M),
    ∃ v, QSol n (Icc a b) Q 0 v ∧ EqOn (ydata v) (ydata u) (Icc a b) ∧
      ∀ x ∈ slab (Icc a b), JetBound (n-3) v x C := /-impl-/ by
  obtain ⟨C, _, hC⟩ := quasilinear ι hn M
  refine ⟨C * max M 1, ?_⟩
  intro a b hab Q u hu hq hy
  exact hC hab hu hq _ le_rfl
    (fun t ht => (hy t ht).trans (le_max_left ..))
    (fun _ _ _ => Or.inl (le_max_right ..))

/-- Preserve smallness on upgrading. -/
theorem QSol.classical_small (hn : 6 ≤ n) (M : ℝ) :
    ∃ C > 0, ∀ {a b} (_ : a < b)
      {Q : QEq ι} {u : X 4 → ι → ℝ} (_ : QSol n (Icc a b) Q 0 u)
      (_ : ∀ t ∈ Icc a b, ∀ x, ∀ z ∈ segment ℝ 0 ((ydata u t).jet x),
        QBound (n-1) Q (X.cons t x) z M)
      {ε : ℝ} (_ : ε ≤ 1)
      (_ : ∀ x ∈ slab (Icc a b), JetBound (n-2) (fun z => Q.low (z, 0)) x ε)
      (_ : ∀ t ∈ Icc a b, ynorm n (ydata u t) ≤ ε),
    ∃ v, QSol n (Icc a b) Q 0 v ∧ EqOn (ydata v) (ydata u) (Icc a b) ∧
      ∀ x ∈ slab (Icc a b), JetBound (n-3) v x (C * ε) := /-impl-/ by
  obtain ⟨C, hc, hC⟩ := quasilinear ι hn M
  refine ⟨C, hc, ?_⟩
  intro a b hab Q u hu hq ε hε hb hy
  exact hC hab hu (fun t ht x => hq t ht x _ (right_mem_segment ..)) ε
    (hε.trans (le_max_right ..)) hy (fun t ht x => Or.inr
      ⟨fun z hz => qBound_lower (hq t ht x z hz) (by omega),
        (hb (X.cons t x) ht).lower (by omega)⟩)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave
