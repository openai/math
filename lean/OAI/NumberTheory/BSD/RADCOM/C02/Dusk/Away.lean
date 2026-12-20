module
public import OAI.NumberTheory.BSD.RADCOM.C02.Dusk.CellAPI
import OAI.NumberTheory.RankCircuits.Momentum.Absolute

/-! # Noncentral cell geometry and integrability -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Dusk


open Filter OAI.NumberTheory.RankCircuits Spectrum Momentum MeasureTheory
open scoped RealInnerProductSpace Pointwise

open Topology

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {U : Set E}

lemma Away.open_ (h : Away U) : IsOpen U := h.cell.isOpen

lemma Away.meas [MeasurableSpace E] [OpensMeasurableSpace E]
    (h : Away U) : MeasurableSet U :=
  h.open_.measurableSet

lemma Away.nhds_zero (h : Away U) : Uᶜ ∈ 𝓝 (0:E) :=
  mem_interior_iff_mem_nhds.mp (by
    rw [interior_compl]
    exact mt h.cell.closedAt_zero h.not_zero)

variable [FiniteDimensional ℝ E]


lemma exists_away_nhds {q : E} (hq : q ≠ 0) {V : Set E} (hv : V ∈ 𝓝 q) :
    ∃ U, Away U ∧ q ∈ U ∧ U ⊆ V := by
  obtain ⟨r,hr,sub⟩ := Metric.mem_nhds_iff.mp hv
  let cap (u : E) := {v : E | 1/2 < ⟪u,v⟫}
  obtain ⟨s,hs⟩ := (isCompact_sphere (0:E) 1).elim_finite_subcover cap
    (fun _ => isOpen_lt continuous_const (by fun_prop)) (by
      intro v hv
      simp only [Metric.mem_sphere, dist_zero_right] at hv
      exact Set.mem_iUnion.mpr ⟨v, show 1/2 < ⟪v,v⟫ by rw [real_inner_self_eq_norm_sq,hv]; norm_num⟩)
  have build (t : Finset E) :
      ∃ U, Away U ∧ q ∈ U ∧ ∀ v ∈ U, ∀ u ∈ t, ⟪u,v-q⟫ < r/2 := by
    classical
    induction t using Finset.induction with
    | empty =>
      have hn : 0 < ‖q‖^2 := by positivity
      refine ⟨half (-q) (-(‖q‖^2/2)), ⟨isCell_half _ (by linarith), ?_⟩, ?_, by simp⟩
      · rw [mem_half,inner_zero_right]; linarith
      · rw [mem_half, inner_neg_left, real_inner_self_eq_norm_sq]; linarith
    | @insert u t _ ih =>
      obtain ⟨U,h,qU,k⟩ := ih
      refine ⟨_, h.half u (r/2+⟪u,q⟫), ⟨qU, mem_half.mpr (by linarith)⟩, ?_⟩
      rintro v ⟨hv,b⟩ w hw
      rcases Finset.mem_insert.mp hw with rfl | hw
      · rw [inner_sub_right]
        exact sub_lt_iff_lt_add.mpr b
      · exact k v hv w hw
  obtain ⟨U,h,qU,k⟩ := build s
  refine ⟨U,h,qU,fun v hv => sub ?_⟩
  rw [Metric.mem_ball, dist_eq_norm]
  by_contra! e
  have pos := hr.trans_le e
  have on : ‖v-q‖⁻¹ • (v-q) ∈ Metric.sphere (0:E) 1 := by
    simp [norm_smul, pos.ne']
  obtain ⟨u,hu,g⟩ := Set.mem_iUnion₂.mp (hs on)
  change 1/2 < ⟪u,_⟫ at g
  rw [real_inner_smul_right, lt_inv_mul_iff₀ pos] at g
  linarith [k v hv u hu]

variable [MeasurableSpace E] [BorelSpace E]


lemma ae_ne_zero : ∀ᵐ q ∂Λ E, q ≠ 0 := by
  rw [ae_iff]
  simpa using Λ_singleton_zero E


lemma finite_away_zero (h : Uᶜ ∈ 𝓝 (0:E)) : Λ E U < ⊤ := by
  obtain ⟨r,hr,sub⟩ := Metric.mem_nhds_iff.mp h
  refine (measure_mono ?_).trans_lt (Λ_tail_lt_top E (half_pos hr))
  intro x hx
  refine (half_lt_self hr).trans_le (not_lt.mp fun e => sub ?_ hx)
  simpa using e

lemma Away.finite (h : Away U) : Λ E U < ⊤ := finite_away_zero h.nhds_zero

lemma Away.int (h : Away U) (a : ℝ) :
    Integrable (U.indicator (fun _ => a)) (Λ E) :=
  (integrable_indicator_iff h.meas).mpr (integrableOn_const h.finite.ne)

lemma Away.licit (h : Away U) (a : ℝ) :
    Licit (U.indicator (fun _ => a)) :=
  .of_int (h.int a)


-- Same proof as Virtual.wall_null; repeat to avoid large dependencies.
lemma ae_inner_ne {u : E} (hu : u ≠ 0) (b : ℝ) :
    ∀ᵐ q ∂Λ E, ⟪u,q⟫ ≠ b := by
  let wall : AffineSubspace ℝ E := ⟨{q | ⟪u,q⟫ = b}, by
    intro c x y z hx hy hz
    simp only [Set.mem_ofPred_eq,vsub_eq_sub,vadd_eq_add] at *
    rw [inner_add_right,inner_smul_right,inner_sub_right,hx,hy,hz]
    ring⟩
  rw [ae_iff]
  simp only [ne_eq,not_not]
  refine ac_Λ E (Measure.addHaar_affineSubspace _ wall ?_)
  intro h
  have he (q : E) : ⟪u,q⟫ = b := show q ∈ wall from by rw [h]; trivial
  exact hu (inner_self_eq_zero.mp (by rw [he,← he 0,inner_zero_right]))
