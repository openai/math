module

public import OAI.MathematicalPhysics.NavierStokes.Millennium.PeriodizationFormulation
public import OAI.MathematicalPhysics.NavierStokes.Periodization.ClassicalComparison
import OAI.MathematicalPhysics.NavierStokes.BoundedMild.InitialTrace
import OAI.MathematicalPhysics.NavierStokes.BoundedMild.InitialRegularity
import OAI.MathematicalPhysics.NavierStokes.Periodization.SeparatedData
import OAI.MathematicalPhysics.NavierStokes.Periodization.MildPressure
import OAI.Analysis.VectorCalculus.Intrinsic

/-!
# A classical solution on its maximal half-open lifespan

The sum over integer triples is the periodization used by the cascade.
We realize the flow with the canonical bounded mild velocity and its
periodic recovered pressure. Comparison on each shorter closed slab
gives maximality and uniqueness.
-/

open Set OAI.Analysis.VectorCalculus

public noncomputable section

namespace OAI.MathematicalPhysics.NavierStokes.Millennium

open Function _root_.MeasureTheory OAI.Analysis.HeatKernel
open Periodization BoundedMild
open scoped ContDiff FastVector FastLp

variable {ν L M R b T : ℝ} {a : R3 → R3}

/-- Integer triples index the entire period lattice without duplication. -/
private def periodIndex (hL : 0 < L) : (Fin 3 → ℤ) ≃ cubicLattice L :=
  Equiv.ofBijective (fun n => ⟨periodVector L n, fun _ => ⟨_, rfl⟩⟩) ⟨by
    intro n m eq
    funext i
    have same : (n i : ℝ) * L = m i * L := congrArg (fun g => (g.val : R3) i) eq
    exact Int.cast_injective (α := ℝ) (mul_right_cancel₀ hL.ne' same), by
    intro g
    choose n hn using show ∀ i, ∃ z : ℤ, (g : R3) i = z * L from g.2
    exact ⟨n, Subtype.ext (PiLp.ext fun i => (hn i).symm)⟩⟩

theorem cubicPeriodization_eq (hL : 0 < L) :
    cubicPeriodization L a = periodize (cubicLattice L) a :=
  funext fun x => (periodIndex hL).tsum_eq (fun g => a (x - g))

theorem cubicPeriodization_hasSum (hL : 0 < L) {x}
    (sum : HasSum (fun g : cubicLattice L => a (x - g)) (periodize (cubicLattice L) a x)) :
    HasSum (fun n => a (x - periodVector L n)) (cubicPeriodization L a x) := by
  rw [cubicPeriodization_eq hL]
  exact (periodIndex hL).hasSum_iff.mpr sum

theorem cubicPeriodization_cell (hR : 0 < R) (off : ∀ x, R < ‖x‖ → a x = 0)
    (large : 4 * R ≤ L) {x} (cell : ∀ i, |x i| ≤ L / 2) : cubicPeriodization L a x = a x := by
  unfold cubicPeriodization
  rw [tsum_eq_single 0, show periodVector L 0 = 0 by ext; simp [periodVector], sub_zero]
  intro n ne
  obtain ⟨i, hi⟩ : ∃ i, n i ≠ 0 := by simpa [funext_iff] using ne
  apply off
  refine lt_of_lt_of_le ?_ (PiLp.norm_apply_le (x - periodVector L n) i)
  have pos : 0 < L := by linarith
  have far : L ≤ |(n i : ℝ) * L| := by
    rw [abs_mul, abs_of_pos pos]
    exact le_mul_of_one_le_left pos.le (by exact_mod_cast Int.one_le_abs hi)
  have gap := abs_sub_abs_le_abs_sub ((n i : ℝ) * L) (x i)
  rw [abs_sub_comm (_ * _)] at gap
  change R < |x i - (n i : ℝ) * L|
  linarith [cell i]

/-- Restrict to a shorter closed slab for comparison. -/
theorem ClassicalPeriodicFlow.restrict {v p} (h : ClassicalPeriodicFlow ν L T a v p)
    {s : ℝ} (lt : s < T) : SolvesPeriodically (cubicLattice L) ν s a v p := by
  have sub : Icc 0 s ⊆ Ico 0 T := fun _ ht => ⟨ht.1, ht.2.trans_lt lt⟩
  have inside : Ioo 0 s ⊆ Ioo 0 T := Ioo_subset_Ioo_right lt.le
  refine ⟨h.init, h.continuous.mono (prod_mono_left sub), h.smooth.mono (prod_mono_left inside),
    h.smooth_pressure.mono (prod_mono_left inside),
    fun _ ht => periodic_cubic fun i x => h.periodic _ (sub ht) x i,
    fun _ ht => periodic_cubic fun i x => h.periodic_pressure _ (inside ht) x i, ?_, ?_⟩
  · intro t ht x
    rw [coordDivergence_eq_trace]
    exact h.divergence_free t (inside ht) x
  · intro t ht x
    have joint : ContDiffAt ℝ ∞ (↿v) (t, x) :=
      h.smooth.contDiffAt ((isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨inside ht, trivial⟩)
    have smooth : ContDiffAt ℝ 2 (v t) x :=
      (joint.comp x (contDiffAt_const.prodMk contDiffAt_id)).of_le (by simp)
    have time : DifferentiableAt ℝ (fun s => v s x) t :=
      (joint.comp t (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt (by simp)
    apply time.hasDerivAt.congr_deriv
    rw [coordLaplacian_eq_laplacian smooth, advect_eq_fderiv, grad_eq_gradient, sub_right_comm]
    exact eq_sub_of_add_eq (h.equation t (inside ht) x)

theorem initial_of_smooth (smooth : ContDiff ℝ ∞ a) (sol : Solenoidal a) :
    InitialVelocityCondition a :=
  ⟨fun x => by
    have h := (solenoidal_iff_coordDivergence (smooth.of_le (by simp))).mp sol
    unfold divergence
    rw [← coordDivergence_eq_trace, h]
    rfl, smooth⟩

lemma hasCoordinatePeriod {α : Type*} {f : R3 → α}
    (per : ∀ g : cubicLattice L, Periodic f (g : R3)) : HasCoordinatePeriod L f :=
  fun x i => per ⟨_, single_mem_cubicLattice i L⟩ x

theorem classical_periodic_blowup (hν : 0 < ν) (hL : 0 < L)
    (h : PeriodicBlowup (cubicLattice L) ν M b a) : ClassicalPeriodicBlowup ν L M b a := by
  obtain ⟨f, ae, T, pos, bd, life, per, rate⟩ := h.evolution
  have reached : positiveTimes ν f = Ioo 0 T := by ext; simp [positiveTimes, life]
  have interior : Ioo 0 T ⊆ positiveTimes ν f := reached.symm.subset
  have closed : Ico 0 T ⊆ insert 0 (positiveTimes ν f) := by
    intro t ht
    rcases ht.1.eq_or_lt with rfl | lt
    · exact mem_insert _ _
    · exact mem_insert_of_mem _ (interior ⟨lt, ht.2⟩)
  let v := velocity ν f
  let p := recoveredPressure ν v
  have sol := h.solenoidal.congr ae
  have flow t (ht : t ∈ Ioo 0 T) := smoothFlowAt hν sol (interior ht)
  refine ⟨initial_of_smooth h.smooth h.solenoidal, hasCoordinatePeriod h.periodic,
    T, ⟨pos, bd⟩, v, p, ?_, ?_, ?_⟩
  · refine
      { init := velocity_zero hν ae h.smooth.continuous
        continuous := (continuousOn_velocity hν ae h.smooth.continuous).mono (prod_mono_left closed)
        smooth := (smooth_velocity hν f).mono (prod_mono_left interior)
        smooth_pressure := fun z hz => ((flow _ hz.1).pressure z.2).contDiffWithinAt
        periodic := fun t ht => hasCoordinatePeriod (per t ht)
        periodic_pressure := fun t ht => hasCoordinatePeriod (periodic_mild_pressure hν hL sol
          (fun _ hs => per _ (Ioo_subset_Ico_self (reached ▸ hs))) (interior ht))
        divergence_free := fun t ht x => by
          unfold divergence
          rw [← coordDivergence_eq_trace]
          exact (flow t ht).free x
        equation := fun t ht x => by
          have eq := ((flow _ ht).pde x).deriv
          rw [coordLaplacian_eq_laplacian ((slice hν (interior ht)).contDiffAt.of_le (by simp)),
            advect_eq_fderiv, grad_eq_gradient, sub_right_comm] at eq
          exact eq_sub_iff_add_eq.mp eq }
  · intro t ht
    obtain ⟨x, hx⟩ := rate _ ht
    obtain ⟨g, hg⟩ := (cubicCell hL).covers x
    exact ⟨_, hg, by unfold v; rwa [(per _ (Ioo_subset_Ico_self ht) g).sub_eq]⟩
  · intro S u q other
    have compare t (ht : t ∈ Ico 0 S) :=
      (other.restrict ht.2).compare (cubicCell hL) hν ht.1 ae
    refine ⟨le_of_not_gt fun late => ?_, fun t ht => (compare t ht).2 t ⟨ht.1, le_rfl⟩⟩
    exact (compare T ⟨pos.le, late⟩).1.ne life.symm

end OAI.MathematicalPhysics.NavierStokes.Millennium
