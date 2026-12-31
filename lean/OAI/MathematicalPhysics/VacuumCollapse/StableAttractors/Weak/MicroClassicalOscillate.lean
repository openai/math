module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Weak.Setup
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Weak.MicroClassicalBasic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Weak.MicroClassicalPull -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Weak.MicroClassicalCones -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Weak.MicroClassicalEstimates -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Weak.Test -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Weak.Action -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Weak.Param -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcParts -- internal
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Oscillating moments

Parameterized moments with oscillatory test factors have polynomial growth
in the frequency parameter, with differentiated estimates in the family
parameter. Where the phase avoids the wavefront set, all these estimates
improve to arbitrary negative powers.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Weak

set_option autoImplicit false

open scoped Accelerate FastAdditive
open MeasureTheory
open scoped ContDiff

open Filter Topology
open Internal -- internal

section
variable {E : Type} [MeasureSpace E]
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- Operator-test pairing, read on the representatives or in the limit. -/
def opRead (r : Reading) (u : 𝒲 (E → V)) (φ : E → V →L[ℝ] W) : 𝒲 W :=
  match r with
  | .rep => ∫ y, φ y (u y)
  | .weak => opPair @u φ

end

variable {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FDReal E]
  [Axes E ι] [Fintype ι]
  [MeasureSpace E] [BorelSpace E] [IsAxesVolume E]
include ι
variable {P κ : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FDReal P]
  [Axes P κ] [Fintype κ]
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FDReal V]
variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FDReal W]
variable {A : Type} {u : A → 𝒲 (P × E → V)}
variable {s K : Set P} {D S : Set E}

-- Keep open-domain hypothesis of the API, though stronger than needed here.

set_option linter.unusedVariables false in
/-- Operator-test readings form a smooth family of actions (uniformly in sequence
index as well). -/
theorem PWOn.opRead_action (h : PWOn u s D) (hs : IsOpen s) (hd : IsOpen D) (r : Reading) :
    ParamAction s D (fun i : A × ℕ => fun p φ =>
      seq (opRead (W := W) r (fun y => u i.1 (p, y)) φ) i.2) := /-impl-/ by
  have g := h.family.opProbeAction (W := W) hs
  cases r with
  | rep => exact g
  | weak =>
    refine ⟨fun i _ hp => (h.slice i.1 hp).opAction, fun {φ} t => ?_⟩
    exact ((g.uniform t).limit hs
      (fun a _ hp => (h.slice a hp).opPair_tendsto t)).1.reindex Prod.fst

variable {ψ : P × E → ℝ} {φ : P × E → V →L[ℝ] W}

/-- Polynomial growth with derivatives on compacta. The exponent can even be
taken independent of the amplitude, for a given support compactum. -/
theorem PWOn.oscillate_bd (h : PWOn u s D) (hs : IsOpen s) (hd : IsOpen D)
    (r : Reading) (cK : IsCompact K) (hK : K ⊆ s) (cS : IsCompact S) (hS : S ⊆ D)
    (hc : COn ⊤ ψ (s ×ˢ D))
    (w : List κ) :
    ∃ m : ℕ, ∀ ⦃φ : P × E → V →L[ℝ] W⦄, TestFamily s S φ →
    ∃ C, ∀ p ∈ K, ∀ (a : A) (n : ℕ) (k t : ℝ),
      ‖pds w (fun q =>
        seq (opRead r (fun y => u a (q, y))
          (fun y => Real.cos (k * ψ (q, y) + t) • φ (q, y))) n) p‖ ≤ C * (1 + |k|)^m := /-impl-/ by
  obtain ⟨m, g⟩ := (h.opRead_action (W := W) hs hd r).modulate_growth hs hd cK hK cS hS hc w
  refine ⟨m, fun _ t => ?_⟩
  obtain ⟨C, -, b⟩ := g t
  exact ⟨C, fun p hp a n k t =>
    b (a, n) p hp k t _ (le_add_of_nonneg_right (abs_nonneg _))
      (le_add_of_nonneg_left zero_le_one)⟩

-- begin internal

-- For interpolation on a compactum it suffices to have rapid decay for values
-- on individual neighborhoods of its points.

omit ι in
private theorem interior_decay {I : Type} {r : I → ℝ} {f : I → P → W}
    (h : PolyJet s r f) (hs : IsOpen s) (c : IsCompact K) (d : K ⊆ s)
    (b : ∀ p ∈ K, ∃ U ∈ 𝓝 p, ∀ n : ℕ, ∃ C, ∀ q ∈ U, ∀ i, r i^n * ‖f i q‖ ≤ C)
    (w : List κ) (n : ℕ) :
    ∃ C, ∀ p ∈ K, ∀ i, r i^n * ‖pds w (f i) p‖ ≤ C := by
  apply uniform_compact c
  intro p hp
  obtain ⟨U, m, g⟩ := b p hp
  let T := interior U ∩ s
  have o : IsOpen T := isOpen_interior.inter hs
  obtain ⟨J, k, t, e⟩ := exists_compact_subset o
    (show p ∈ T from ⟨mem_interior_iff_mem_nhds.mpr m, d hp⟩)
  have j : PolyJet T r f := ⟨h.ge, fun i q hq => h.smooth i q hq.2,
    fun a l => h.bd a (l.trans Set.inter_subset_right)⟩
  obtain ⟨C, a⟩ := j.interpolate o (fun _ _ l n =>
    let ⟨C, B⟩ := g n
    ⟨C, fun i q hq => B q (interior_subset (l hq).1) i⟩) k e w n
  refine ⟨C, ?_⟩
  filter_upwards [mem_interior_iff_mem_nhds.mp t] with q hq _ i using a i q hq

-- end internal

/-- Rapid decay through arbitrary fixed parameter derivatives, for operator-valued
amplitudes depending smoothly on the parameters. The nonstationarity hypothesis
off wavefront is only needed on the given compacta in space and parameter. -/
theorem PWOn.oscillate_rapid (h : PWOn u s D) (hs : IsOpen s) (hd : IsOpen D)
    (r : Reading) (cK : IsCompact K) (hK : K ⊆ s) (cS : IsCompact S) (hS : S ⊆ D)
    (hc : COn ⊤ ψ (s ×ˢ D))
    (hf : ∀ p ∈ K, ∀ x ∈ S,
      let ξ := Axes.tr (fderiv ℝ (fun y => ψ (p, y)) x) 1
      ξ ≠ 0 ∧ ¬Front r u p x ξ)
    (w : List κ)
    (hφ : TestFamily s S φ) (m : ℕ) :
    ∃ C, ∀ p ∈ K, ∀ (a : A) (n : ℕ) (k t : ℝ),
      (1 + |k|)^m * ‖pds w (fun q =>
        seq (opRead r (fun y => u a (q, y))
          (fun y => Real.cos (k * ψ (q, y) + t) • φ (q, y))) n) p‖ ≤ C := /-impl-/ by
  let I := (ℝ × ℝ) × A × ℕ
  let R := fun i : I => 1 + |i.1.1|
  let F := fun (i : I) p => seq (opRead r (fun y => u i.2.1 (p, y))
    (fun y => modulate ψ φ i.1.1 i.1.2 (p, y))) i.2.2
  have poly : PolyJet s R F :=
    (h.opRead_action (W := W) hs hd r).modulate_poly hs hd hc (hφ.mono hS)
      (I := I) (r := R) Prod.snd (fun i => i.1.1) (fun i => i.1.2)
      (fun _ => le_add_of_nonneg_right (abs_nonneg _))
      (fun _ => le_add_of_nonneg_left zero_le_one)
  suffices b : ∀ p ∈ K, ∃ U ∈ 𝓝 p, ∀ n : ℕ, ∃ C, ∀ q ∈ U, ∀ i,
      R i^n * ‖F i q‖ ≤ C by
    obtain ⟨C, B⟩ := interior_decay poly hs cK hK b w m
    exact ⟨C, fun p hp a n k t => B p hp ((k, t), a, n)⟩
  intro p hp
  let v (a : A) : 𝒲 (P × E → W) := fun z => φ z (u a z)
  have sm q (hq : q ∈ s) y : ∀ᶠ z in 𝓝 (q, y), CAt ⊤ φ z :=
    (continuousAt_fst.tendsto.eventually (hs.eventually_mem hq)).mono
      fun z hz => hφ.smooth z ⟨hz, trivial⟩
  have hv : PWOn v s D := fun q hq y hy => (h q hq y hy).op (sm q hq y)
  -- Apply rapid oscillation to the field with the amplitude already applied;
  -- localize in space by a scalar partition of unity.
  let M (i : I) q (χ : E → ℝ) :=
    response r (fun y => v i.2.1 (q, y)) i.2.2
      (fun y => χ y * Real.cos (i.1.1 * ψ (q, y) + i.1.2))
  have loc (x : S) : ∃ U ∈ 𝓝 p, ∃ G ∈ 𝓝 x.val, ∀ n : ℕ, ∀ χ, Test G χ →
      ∃ C, ∀ q ∈ U, ∀ i, R i^n * ‖M i q χ‖ ≤ C := by
    obtain ⟨ne, nf⟩ := hf p hp x x.2
    have hp := hK hp
    have hx := hS x.2
    obtain ⟨U, mU, G, mG, T, mT, e⟩ := rapid_phase (ψ := ψ) (q := p) (r := r)
      (hv p hp x hx) (((hs.prod hd).eventually_mem (x := (p, x.val)) ⟨hp, hx⟩).mono hc)
      rfl ne (fun g => nf (Front.of_op (B := φ) g (h p hp x hx) (sm p hp x)))
    refine ⟨_, inter_mem mU mT, G, mG, fun n χ t => ?_⟩
    obtain ⟨l, C, B⟩ := e n
    obtain ⟨J, j⟩ := t.cBd l
    exact ⟨C * J, fun q hq i =>
      B χ t J j q hq.1 q hq.2 i.2.1 i.1.1 i.1.2 i.2.2⟩
  choose U mU G mG e using loc
  obtain ⟨l, χ, t, one⟩ := exists_test_partition (U := fun x => G x ∩ D) cS
    (fun y hy => ⟨⟨y, hy⟩, inter_mem (mG ⟨y, hy⟩) (hd.mem_nhds (hS hy))⟩)
  refine ⟨_, ((hs.eventually_mem (hK hp)).and
    ((eventually_all_finset l).mpr (fun x _ => mU x))), fun n => ?_⟩
  choose C B using fun x => e x n _ ((t x).mono Set.inter_subset_left)
  refine ⟨∑ x ∈ l, C x, fun q hq i => ?_⟩
  suffices eq : F i q = ∑ x ∈ l, M i q (χ x) by
    rw [eq]
    refine (mul_le_mul_of_nonneg_left (norm_sum_le ..)
      (pow_nonneg (zero_le_one.trans (poly.ge i)) _)).trans ?_
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun x hx => B x q (hq.2 x hx) i)
  -- It remains to justify the sum identity: move the sum inside the action,
  -- then use the partition of unity wherever the amplitude doesn't vanish.
  let T x y := χ x y * Real.cos (i.1.1 * ψ (q, y) + i.1.2)
  have g x : Test D (T x) := ((t x).mono Set.inter_subset_right).mul fun y hy =>
    ((contDiffAt_const.mul (hc (q, y) ⟨hq.1, hy⟩).right).add contDiffAt_const).cos
  have lin := ((hv.slice i.2.1 hq.1).response_action r i.2.2).toTestLinear
  refine Eq.trans ?_ (lin.sum (s := l) (fun x _ => g x))
  have eq : (fun y => modulate ψ φ i.1.1 i.1.2 (q, y)) =
      (fun y => (∑ x ∈ l, T x) y • φ (q, y)) := by
    funext y
    rw [modulate, Finset.sum_apply]
    by_cases z : φ (q, y) = 0
    · simp [z]
    simp only [T, ← Finset.sum_mul, (one y ((hφ.test hq.1).mem z)).self_of_nhds, one_mul]
  unfold F
  rw [eq]
  cases r <;> rfl

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Weak
