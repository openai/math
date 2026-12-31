module

public import OAI.NumberTheory.Langlands.BlochKato.Engine.Source
public import OAI.NumberTheory.Langlands.BlochKato.OpticsDefs
public import OAI.NumberTheory.Langlands.BlochKato.Boiler.Echo
import OAI.NumberTheory.Langlands.BlochKato.HS.TraceLip

/-!
# Sonar hypotheses on an engine

To iterate the echo and sector arguments. In particular
the probe superadditivity through a passive target.
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Eye

open EN Lab _root_.MeasureTheory

variable {X : Geo finiteKit} {A U : Lab finiteKit}
  {Ω : Type} [MeasurableSpace Ω]

/-- Integrated probe against an independent target. -/
@[expose] def ping (e : Eye X Ω) (μ : Measure Ω) (x : State X A) (y : State X U) : ℝ :=
  ∫ ω, (e.shade ω).j (x ⊗ₑ 0) (0 ⊗ₑ y) ∂μ

end OAI.NumberTheory.Langlands.BlochKato.Eye

namespace OAI.NumberTheory.Langlands.BlochKato.Engine

open Boiler EN Lab Filter _root_.MeasureTheory Topology TimeGroup
open scoped RealInnerProductSpace

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {B : Surface G}
  (E : Engine B)

@[expose] section

def spectralPing (v : B.score.Space) {A} (x : State E.X A) :=
  ⟪E.w 0 x, v⟫

def darkPing (p : Nat.Primes) (s : ℝ) (t : Set (PhasePair G p))
    {A} (x : State E.X A) :=
  ∫ ω in t, E.dark p s x ω ∂legMeasure G p

end

structure Sonar : Prop extends E.Source where
  scan (A : Lab finiteKit) : HS.Trace (E.free A) (E.w 0) 0
  sharp : Sharp E.free
  visible (v) : Echo E.free (E.spectralPing v)
  audible {p} (hp : p ∈ B.good) {s} (hs : 0 < s) {t} (ht : MeasurableSet t) :
    Echo E.free (E.darkPing p s t)
  law {p} (hp : p ∈ B.good) {s} (hs : 0 < s) : (E.ray p s).Law (legMeasure G p)
  ping {p} (hp : p ∈ B.good) {s} (hs : 0 < s)
    {A U} {x : State E.X A} {a} (hx : Still E.free x a) (y : State E.X U) :
    2 * (E.darkPing p s Set.univ x + (E.ray p s).ping (legMeasure G p) x y) ≤
      E.darkPing p s Set.univ (x ⊗ₑ x) + (E.ray p s).ping (legMeasure G p) (x ⊗ₑ x) y

variable {E}

private theorem rings_of_trace (d : E.free.Law)
    {f : {A : Lab finiteKit} → State E.X A → ℝ}
    {c : ℝ} (hc : 0 ≤ c) (e : Echo E.free f)
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (v : H) (hv : ‖v‖ ≤ c)
    (h : ∀ A, ∃ w : State E.X A → H,
      HS.Trace (E.free A) w 0 ∧ w 0 = 0 ∧ ∀ x ∈ (E.free A).dom, f x = ⟪w x, v⟫) :
    Rings E.free f (20*c) := by

  refine ⟨e, by positivity, ?_, ?_⟩
  · intro A
    obtain ⟨w,_,z,k⟩ := h A
    rw [k 0 (still_zero d A).mem, z, inner_zero_left]
  · intro A x y a hx hy
    obtain ⟨w,t,_,k⟩ := h A
    rw [k _ hx.mem, k _ hy.mem, ← inner_sub_left]
    apply (abs_real_inner_le_norm ..).trans
    rw [← dist_eq_norm]
    apply (mul_le_mul_of_nonneg_left hv dist_nonneg).trans
    exact (mul_le_mul_of_nonneg_right (t.free_lip hx.mix hy.mix) hc).trans_eq (by ring)

lemma Sonar.rings_spectral (h : E.Sonar) (v : B.score.Space) :
    Rings E.free (E.spectralPing v) (20*‖v‖) :=
  rings_of_trace h.sharp.law (norm_nonneg _) (h.visible v) v le_rfl
    (fun A => ⟨_, h.scan A, h.zero Script.Valid.zero, fun _ _ => rfl⟩)

variable {p : Nat.Primes} {s : ℝ} {t : Set (PhasePair G p)}

/-- Indicator probe in a finite measure. -/
@[expose] def detector {Ω : Type} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] {u : Set Ω} (hu : MeasurableSet u) :
    Lp ℝ 2 μ :=
  indicatorConstLp 2 hu (measure_ne_top _ _) 1

theorem integral_eq_detector {Ω : Type} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {u : Set Ω} (hu : MeasurableSet u)
    {f : Ω → ℝ} {v : Lp ℝ 2 μ} (ev : f =ᵐ[μ] v) :
    (∫ x in u, f x ∂μ) = ⟪v, detector μ hu⟫ := by
  rw [real_inner_comm, detector, L2.inner_indicatorConstLp_one]
  exact integral_congr_ae (ae_restrict_of_ae ev)

private theorem detector_norm (ht : MeasurableSet t) :
    ‖detector (legMeasure G p) ht‖ ≤ logPrime p := by
  have hp := logPrime_pos p
  have mass : (legMeasure G p).real t ≤ logPrime p ^ 2 := by
    apply (measureReal_mono (Set.subset_univ _)).trans
    unfold Measure.real
    rw [legMeasure, ← Set.univ_prod_univ, Measure.prod_prod, phaseMeasure_univ]
    simp [sq, hp.le]
  rw [detector, norm_indicatorConstLp (by norm_num) (by norm_num)]
  simpa [Real.sqrt_eq_rpow] using Real.sqrt_le_iff.mpr ⟨hp.le,mass⟩

theorem Sonar.rings_dark (h : E.Sonar) (hp : p ∈ B.good) (hs : 0 < s) (ht : MeasurableSet t) :
    Rings E.free (E.darkPing p s t) (20*(√s * logPrime p)) := by
  have hl := logPrime_pos p
  refine rings_of_trace h.sharp.law (by positivity) (h.audible hp hs ht)
    (√s • detector (legMeasure G p) ht) ?_ ?_
  · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_mul_of_nonneg_left (detector_norm ht) (Real.sqrt_nonneg _)
  · intro A
    obtain ⟨w,tr,z,k⟩ := h.solo hp hs A
    refine ⟨_, tr,z, fun x hx => ?_⟩
    rw [darkPing, integral_eq_detector ht (k x hx),
      real_inner_smul_left, real_inner_smul_right]

end OAI.NumberTheory.Langlands.BlochKato.Engine
