module

public import OAI.MathematicalPhysics.NavierStokes.WholeSpace.SobolevTrajectory
public import OAI.MathematicalPhysics.NavierStokes.ViscosityControl.BesovLorentz
public import OAI.MathematicalPhysics.NavierStokes.ViscosityControl.ControlProof
public import OAI.MathematicalPhysics.NavierStokes.ViscosityControl.Bootstrap

/-!
# Viscosity control at a common physical time

Write c for the reciprocal viscosity. The target vanishes at c = 0,
the infinite-viscosity endpoint. For each member of the family,
the *same* initial velocity must reach the tolerance at *every*
positive viscosity in the prescribed range.

The threshold on the launch size is sharp. Below we give both sides of
the assertion for the same pointwise test on the Littlewood–Paley blocks.
-/

namespace OAI.MathematicalPhysics.NavierStokes.WholeSpace

public section

open Filter Set _root_.MeasureTheory
open Analysis.Fourier Analysis.Fourier.WeightedSobolev Analysis.Fourier.RealSobolev
open scoped ContDiff ENNReal Topology

/-- Any compact set of reciprocal viscosities, in particular [0,C],
can be used. Both error bounds are uniform in the family parameter. -/
theorem prepare_at_common_time
    (K : Set ℝ) (hc : IsCompact K) (hp : K ⊆ Ici 0)
    {k : ℕ} (hk : 3 ≤ k) (Q : Type) [MetricSpace Q] [CompactSpace Q]
    (target : C(K × Q, SobolevVelocity k))
    (hd : ∀ x, DivergenceFree (target x).1)
    (hz : ∀ x : K × Q, x.1.val = 0 → (target x).1 = 0)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ),
    ∀ (N : ℕ) (χ : DyadicPartition 3) (h : ℝ≥0∞), 2 < h → ∀ β > 0,
      ∃ (a : Q → Space → Space) (aₖ : C(Q, SobolevVelocity k)),
        (∃ S : Set Space, IsCompact S ∧ ∀ q, Function.support (a q) ⊆ S) ∧
        (∀ l, ∃ v : C(Q, SobolevVelocity l), ∀ q, (v q).1 =ᵐ[volume] a q) ∧
        (∀ q, ContDiff ℝ ∞ (a q) ∧ DivergenceFree (a q) ∧ VanishingMoments N (a q) ∧
          (aₖ q).1 =ᵐ[volume] a q ∧ χ.HasBesovLorentzBound h (a q) (β / 2)) ∧
        ∃ η < ε, ∀ (x : K × Q), 0 < x.1.val → ∃ y,
          Reaches x.1.val⁻¹ δ (aₖ x.2) y ∧ dist y (target x) ≤ η := by
  let _ := isCompact_iff_compactSpace.mp hc
  have hk' : 2 ≤ k := by omega
  let i := physicalIsometry k 3
  let back : C(SobolevVelocity k, Sobolev k Space) := ⟨i.symm, i.symm.continuous⟩
  let w := back.comp target
  have eq (x) : i (w x) = target x := i.apply_symm_apply _
  have sol (x) := (divergenceFree_physical_iff (w x)).mp ((eq x).symm ▸ hd x)
  have zero (x : K × Q) (hx : x.1.val = 0) : w x = 0 :=
    (physicalIsometry_val_eq_zero _).mp ((eq x).symm ▸ hz x hx)
  filter_upwards [ViscosityControl.simultaneous_preparation k hk K hp Q w sol zero ε hε,
    self_mem_nhdsWithin] with δ prep hδ
  intro N χ h hh β hβ
  obtain ⟨a, y, smooth, launch, _, outcome, err⟩ :=
    prep N (.ofPartition χ) h hh β hβ
  refine ⟨fun q => a q, ⟨_, i.continuous.comp a.continuous⟩, smooth.support, ?_, ?_,
    dist y w, err, ?_⟩
  · intro l
    obtain ⟨v, e⟩ := smooth.higher l
    exact ⟨⟨_, (physicalIsometry l 3).continuous.comp v.continuous⟩,
      fun q => (physicalIsometry_ae (v q)).trans (Eventually.of_forall (e q))⟩
  · intro q
    refine ⟨smooth.smooth q, (divergenceFree_iff _).mpr (launch q).solenoidal,
      (launch q).moments, physicalIsometry_ae _, ?_⟩
    rw [← χ.hasBesovLorentzBound_congr (physicalIsometry_ae _),
      ViscosityControl.besovBound_iff χ hk' _ hh.le]
    exact (launch q).small
  · intro x hx
    obtain ⟨hl, hit⟩ := (outcome x).1 hx
    refine ⟨i (y x), (reaches_iff (inv_pos.mpr hx) (le_of_lt hδ) hk'
      (launch x.2).solenoidal _).mpr ⟨hl, congrArg i hit⟩, ?_⟩
    rw [← eq, i.dist_eq]
    exact ContinuousMap.dist_apply_le_dist x

/-- At exponent two, small data evolve globally. Their unique Hᵏ trajectory
stays a uniform positive distance from the prescribed nonzero target. -/
theorem small_data_cannot_prepare
    (χ : DyadicPartition 3) {k : ℕ} (hk : 2 ≤ k) {ν : ℝ} (hν : 0 < ν)
    (g : SobolevVelocity k) (hg : g.1 ≠ 0) :
    ∃ ε > 0, ∀ a : SobolevVelocity k, DivergenceFree a.1 →
      χ.HasBesovLorentzBound 2 a.1 ε →
      ∃ w : ℝ → SobolevVelocity k, w 0 = a ∧
        (∀ b : ℝ, 0 ≤ b → ContinuousOn w (Icc 0 b)) ∧
        ∀ t : ℝ, 0 ≤ t → (∀ y, Reaches ν t a y ↔ w t = y) ∧ ε < dist (w t) g := by
  let i := physicalIsometry k 3
  obtain ⟨v, rfl⟩ := i.surjective g
  obtain ⟨ε, hε, far⟩ := ViscosityControl.square_obstruction (.ofPartition χ) k hk ν hν v
    ((physicalIsometry_val_eq_zero v).not.mp hg)
  refine ⟨ε, hε, ?_⟩
  intro a d small
  obtain ⟨u, rfl⟩ := i.surjective a
  obtain ⟨life, sep⟩ := far u ((ViscosityControl.besovBound_iff χ hk _ le_rfl ε).mp small)
  have regular (t : ℝ) : t < SobolevSolution.lifespan ν 1 u := by
    rw [life]
    exact EReal.coe_lt_top _
  have lwp := SobolevSolution.lwp ℝ (SobolevSolution.good_polynomial hk).1 hν 1
  refine ⟨fun t => i (SobolevSolution.solution ν 1 u t), congrArg i (lwp.solution_zero u),
    fun b _ => i.continuous.comp_continuousOn (lwp.continuous (regular b)), ?_⟩
  intro t ht
  constructor
  · intro y
    rw [reaches_iff hν ht hk ((divergenceFree_physical_iff _).mp d) y, and_iff_right (regular t)]
  · rw [i.dist_eq]
    exact sep t ht

end

end OAI.MathematicalPhysics.NavierStokes.WholeSpace
