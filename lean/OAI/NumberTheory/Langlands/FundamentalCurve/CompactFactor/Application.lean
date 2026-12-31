module

public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaws
public import OAI.NumberTheory.Langlands.FundamentalCurve.CompactFactor.Locus
import OAI.NumberTheory.Langlands.FundamentalCurve.CompactFactor.Pull
import OAI.NumberTheory.Langlands.FundamentalCurve.CompactFactor.Limit
import OAI.NumberTheory.Langlands.QuotientSeparation

/-!
# The compact quotient at a finite place
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands
namespace FundamentalCurve.CompactFactor

open LocalLaw _root_.MeasureTheory Set _root_.Topology Function

variable {D : Type} [Group D] [TopologicalSpace D] [MeasurableSpace D] [Setup D]

theorem open_slice {p : ℝ} (hp : 0 < p) (hg : ∀ x : D, time x ∈ TimeGroup.grid p)
    (t) : IsOpen (slice (D := D) t) := by
  refine isOpen_iff_mem_nhds.mpr fun x hx => ?_
  have hc : Continuous (fun y => |time (y*x⁻¹)|) :=
    (continuous_time.comp (continuous_id'.mul continuous_const)).abs
  filter_upwards [hc.continuousAt (x := x) (gt_mem_nhds (by simpa using hp :
    |time (x*x⁻¹)| < p))] with y hy
  have h : time (y*x⁻¹) = 0 := by
    by_contra hn
    exact (TimeGroup.grid_dist hp (hg _) hn).not_gt hy
  rw [time_mul,time_inv, ← sub_eq_add_neg, sub_eq_zero] at h
  exact h.trans hx

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K] [LocalLaws K]


theorem exists_factor (x : PlacePt K) (hp : 0 < x.rational.period) :
    letI := x.setup
    ∃ F : Factor x.D, F.Law := by
  let := x.setup
  let N (i : LieQuotient K) := (x.toDOn i.proj).toMonoidHom.ker
  have mem (i) (z : x.D) : z ∈ N i ↔ z.1.1 = 1 ∧ z.1.2 ∈ i.kernel := by
    rw [← i.proj_eq_one]
    change x.toDOn i.proj z = 1 ↔ _
    rw [Subtype.ext_iff,Prod.ext_iff]
    rfl
  refine stabilize x.finite_lam (open_slice hp x.hasPeriod.mem_grid) hp ?_ N ?_ ?_ ?_
  · change x.rational.period ∈ range (TimeGroup.tau x.D)
    rw [x.hasPeriod.range_tau]
    exact TimeGroup.grid_mem _
  · exact fun i z hz => ((mem i z).mp hz).1
  · intro i V hv
    rw [nhds_subtype_eq_comap] at hv
    obtain ⟨W,hw,w⟩ := hv
    have c : Continuous (fun k : K => ((1,k) : TimeGroup K)) :=
      continuous_const.prodMk continuous_id'
    obtain ⟨j,hj⟩ := LieQuotient.exists_kernel_subset (c.continuousAt (x := 1) hw)
    refine ⟨i ⊔ j, ?_, ?_⟩
    · intro z hz
      obtain ⟨h1,h2⟩ := (mem _ _).mp hz
      exact (mem _ _).mpr ⟨h1,(show i ≤ i ⊔ j from le_sup_left) h2⟩
    · intro z hz
      obtain ⟨h1,h2⟩ := (mem _ _).mp hz
      apply w
      change z.1 ∈ W
      simpa [← h1] using hj ((show j ≤ i ⊔ j from le_sup_right) h2)
  · intro i
    let := x.setupOn i.proj
    exact pull (x.toDOn i.proj) (x.surjective_toDOn _) (fun _ => rfl)
      (x.setupOn_vol _) (x.setupOn_lam _) (factor_of_finiteLaw (LocalLaws.finite x hp _))

end OAI.NumberTheory.Langlands.FundamentalCurve.CompactFactor
