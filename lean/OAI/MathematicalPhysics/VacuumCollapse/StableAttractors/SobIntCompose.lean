module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobIntPull
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobRHGeom
import all OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobIntChain -- internal
import all OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobIntMult -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobProductsIntMul -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobIntEmbedding -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobIntNorm -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobIntLocal -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobRDomains

-- internal

/-!
# Composition by high Sobolev maps

Specialize the `Sob.Int.Chain` estimate (`pull_bound`) using the
Sobolev multiplication theorem for bounded Lipschitz domains. An
Hᵐ change with measure distortion control (`HPull`) costs a polynomial
in geometry and the Hᵐ norm; the latter degree is at most the number
of derivatives taken, ≤ m. We require m > d/2 + 1, so the derivatives
of the change are good multipliers up to order m-1.

Also a germ version for local diffeomorphisms.
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false
open scoped Accelerate FastAdditive

open Filter MeasureTheory Set
open scoped ContDiff Topology

variable {d e n : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {s : Set (X d)} {t : Set (X e)} {φ : X d → X e} {f : X e → E} {J : ℝ}
  [FiniteDimensional ℝ E] {m : ℕ} {L : ℝ}

-- begin internal
-- Uniform constants for multiplying by Hᵐ across orders ≤ m

private lemma sob_mult (d e m : ℕ) (hm : d < 2*m) :
    ∃ (N : ℕ) (C : ℝ), 1 ≤ C ∧
      ∀ ⦃s : Set (X d)⦄ ⦃L⦄ ⦃a : X d → X e⦄ ⦃r⦄, HGeom s L →
        HBound m a s r → ∀ k ≤ m, MultBound E k a s (C * L^N * r) := by
  have hmk (k : ℕ) : d + 2*k < 2*(m+k) := by omega
  choose n c hc h using fun k : Fin (m+1) =>
    hNorm_bilinear (E := X e) (F := E) (G := E) d m k k (Nat.lt_succ_iff.mp k.isLt) le_rfl (hmk k)
  obtain ⟨N, hN⟩ := (finite_range n).bddAbove
  obtain ⟨C, hC⟩ := (finite_range c).bddAbove
  refine ⟨N, max C 1, le_max_right .., fun s L a r hs ha k hk B hB u q hu =>
    ⟨ha.1.bilinear hu.1 hs B hk le_rfl (hmk k), ?_⟩⟩
  let j : Fin (m+1) := ⟨k, Nat.lt_succ_iff.mpr hk⟩
  have cost : c j * L^(n j) * ‖B‖ ≤ max C 1 * L^N := by
    have : 0 ≤ L := hs.pos.le
    refine mul_le_of_le_one_right (mul_nonneg (hc j).le (pow_nonneg this _)) hB |>.trans ?_
    exact mul_le_mul ((hC ⟨j, rfl⟩).trans (le_max_left ..))
      (pow_le_pow_right₀ hs.one_le (hN ⟨j, rfl⟩)) (by positivity) (by positivity)
  have cost₀ : 0 ≤ max C 1 * L^N := mul_nonneg (by positivity) (pow_nonneg hs.pos.le _)
  exact (h j B hs ha.1 hu.1).trans (mul_le_mul
    (mul_le_mul cost ha.2 (hNorm_nonneg ..) cost₀) hu.2 (hNorm_nonneg ..)
    (mul_nonneg cost₀ ha.nonneg))

private lemma comp_aux (d e m n : ℕ) (hm : d + 2 < 2*m) (hn : n ≤ m) :
    ∃ (N : ℕ) (C : ℝ), 0 ≤ C ∧
      ∀ ⦃s : Set (X d)⦄ ⦃t : Set (X e)⦄ ⦃φ L J⦄ ⦃f : X e → E⦄,
        HGeom s L → HPull s φ t J → MemH n f t → HOn m φ s →
        MemH n (f ∘ φ) s ∧ hNorm n (f ∘ φ) s ≤ C * L ^ N * Real.sqrt J *
          (1 + hNorm m φ s) ^ n * hNorm n f t := by
  obtain _ | m := m
  · omega
  obtain ⟨N, C, hC, mult⟩ := sob_mult (E := E) d e m (by omega)
  refine ⟨N*n, ((1 + d*e)*C)^n, by positivity, fun s t φ L J f hs h hf hφ => ?_⟩
  let A := 1 + hNorm (m+1) φ s
  have hM : 1 ≤ C * L^N * A := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le hC (one_le_pow₀ hs.one_le))
    (le_add_of_nonneg_right (hNorm_nonneg ..))
  have pd_b i : HBound m (pd i φ) s A :=
    ⟨hφ.mem.pder h.c1 i, (hφ.mem.norm_pd_le h.c1 i).trans (le_add_of_nonneg_left zero_le_one)⟩
  apply (pull_bound h
    (fun _ i _ hx => hφ.pds_le hs (w := [i]) (by simpa using hm) hx) hM
    (fun k hk i => mult hs (pd_b i) k (by omega)) ⟨hf, le_rfl⟩).mono
  apply le_of_eq
  rw [pow_mul, mul_assoc C, ← mul_assoc _ C, mul_pow, mul_pow (L^N)]
  unfold A; ac_rfl

-- end internal

lemma MemH.comp (hf : MemH n f t) (hφ : HOn m φ s)
    (h : HPull s φ t J) (hs : HGeom s L) (hm : d + 2 < 2*m) (hn : n ≤ m) :
    MemH n (f ∘ φ) s := /-impl-/ by
  obtain ⟨N, C, _, b⟩ := comp_aux (E := E) d e m n hm hn
  exact (b hs h hf hφ).1

lemma HOn.comp (hf : HOn n f t) (hφ : HOn m φ s)
    (h : HPull s φ t J) (ht : MapsTo φ s t)
    (hs : HGeom s L) (hm : d + 2 < 2*m) (hn : n ≤ m) :
    HOn n (f ∘ φ) s := /-impl-/
  ⟨hf.mem.comp hφ h hs hm hn, hf.continuousOn.comp hφ.continuousOn ht⟩

variable (E) in
lemma hNorm_comp (d e m n : ℕ) (hm : d + 2 < 2*m) (hn : n ≤ m) :
    ∃ (N : ℕ) (C : ℝ), 0 ≤ C ∧
      ∀ ⦃s : Set (X d)⦄ ⦃t : Set (X e)⦄ ⦃φ L J⦄ ⦃f : X e → E⦄,
        HGeom s L → HPull s φ t J → MemH n f t → HOn m φ s →
        hNorm n (f ∘ φ) s ≤ C * L ^ N * Real.sqrt J *
          (1 + hNorm m φ s) ^ n * hNorm n f t := /-impl-/ by
  obtain ⟨N, C, hC, b⟩ := comp_aux (E := E) d e m n hm hn
  exact ⟨N, C, hC, fun _ _ _ _ _ _ hs h hf hφ => (b hs h hf hφ).2⟩

variable {g : X d → X d} {p : X d → E} {x : X d}

lemma HAt.comp_of_le (hp : HAt n p (g x)) (hg : HAt m g x)
    (hi : Function.Injective (fderiv ℝ g x))
    (hm : d + 2 < 2*m) (hn : n ≤ m) :
    HAt n (fun y => p (g y)) x := /-impl-/ by
  have c : CAt 1 g x := by simpa using hg.cAt (k := 1) (by omega)
  obtain ⟨u, hu, pu⟩ := hp
  obtain ⟨s, hs, gs⟩ := hg
  obtain ⟨v, hv, J, h⟩ := exists_local_hPull c hi hu
  obtain ⟨r, hr, sub⟩ := Metric.mem_nhds_iff.mp (inter_mem hs (inter_mem hv (c.continuousAt hu)))
  obtain ⟨L, hL⟩ := (lipDomain_ball x hr).hGeom Metric.isBounded_ball
  have hv' : Metric.ball x r ⊆ v := fun _ hy => (sub hy).2.1
  exact ⟨_, Metric.ball_mem_nhds x hr, pu.comp (gs.mono (fun _ hy => (sub hy).1))
    (h.mono hv' (h.maps.mono_left (interior_mono hv'))) (fun _ hy => (sub hy).2.2) hL hm hn⟩

lemma HAt.comp (hp : HAt n p (g x)) (hg : HAt n g x)
    (hi : Function.Injective (fderiv ℝ g x))
    (hn : d + 2 < 2*n) :
    HAt n (fun y => p (g y)) x := /-impl-/
  hp.comp_of_le hg hi hn le_rfl

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
