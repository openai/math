module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Exposure.Request
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.TestBasics
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence

/-!
# Finite relative depth costs give managed observations
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Exposure.Request

open Page Filter MeasureTheory
open scoped ENNReal Topology RealInnerProductSpace

variable {p : ℕ} [Fact p.Prime] {N X I J : Type} [Finite X] [Finite J]
variable (R : Request p N X I J)

def support (q : Plane) := ⨆ j, ENNReal.ofReal ⟪R.v j,q⟫

lemma support_ne_top (q) : R.support q ≠ ⊤ := by
    obtain ⟨b,hb⟩ := (Set.finite_range (fun j => ⟪R.v j,q⟫)).bddAbove
    exact ((iSup_le fun j => ENNReal.ofReal_le_ofReal
      (hb (Set.mem_range_self j))).trans_lt ENNReal.ofReal_lt_top).ne

lemma measurable_support : Measurable R.support :=
  Measurable.iSup fun _ => by fun_prop

structure Fair : Prop extends R.Valid where
  cheap : ∀ i, (∫⁻ q, R.f i q - R.support q ∂Λ Plane) < ∞

def deficit (i) (U : Finset Patch) :=
  ∫⁻ q, ENNReal.ofReal (R.r i).weight * (R.f i q - max (R.support q) (hull U q)) ∂Λ Plane

variable {R}

lemma tendsto_target (h : R.Fair) (i) {u} (hu : Wave (R.f i) u) :
    Tendsto (fun n => R.deficit i (u n)) atTop (𝓝 0) := by
  simp_rw [deficit, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  rw [show (0 : ℝ≥0∞) = ENNReal.ofReal (R.r i).weight * 0 by simp]
  refine ENNReal.Tendsto.const_mul ?_ (.inr ENNReal.ofReal_ne_top)
  have hf := (h.depth i).measurable
  rw [← lintegral_zero (μ := Λ Plane)]
  refine tendsto_lintegral_of_dominated_convergence (fun q => R.f i q - R.support q)
    (fun n => hf.sub (R.measurable_support.max (measurable_hull (u n))))
    (fun _ => .of_forall fun _ => tsub_le_tsub_left (le_max_left ..) _)
    (h.cheap i).ne ?_
  filter_upwards [ae_lt_top (hf.sub R.measurable_support) (h.cheap i).ne,
    Λ_ae_ne_zero] with q hq hn
  have fin : R.f i q ≠ ⊤ := by
    change R.f i q - R.support q < ⊤ at hq
    intro g
    simp [g,R.support_ne_top] at hq
  simpa [tsub_eq_zero_of_le (le_max_right _ _)] using ENNReal.Tendsto.sub (tendsto_const_nhds (x := R.f i q))
    ((tendsto_const_nhds (x := R.support q)).max (hu.tendsto q hn)) (.inl fin)


variable [Nontrivial N] [VerticalSystem] [TestAPI] (c : LocalScene p N)

section
omit [Finite J]

lemma gap_ind [Nonempty X] (h : R.Valid) (T) (i : I) (U : Finset Patch)
    (ht : ∀ d ∈ U, ∃ h', (⟨(i,d),h'⟩ : R.Snip) ∈ T) :
    (R.rough c T).gap (c.etest R.a R.t (R.r i) (R.f i)) ≤ R.deficit i U := by
  have held (j) : c.Held (R.rough c T) (R.a.atTime R.t (R.v j)) id :=
    c.held_iff.mpr (le_sup_of_le_left (le_iSup (fun j => c.D.record (R.a.atTime R.t (R.v j)) id) j))
  have center : c.Held (R.rough c T) (0,R.t) id := by
    obtain ⟨j,hj⟩ := h.zero
    simpa [hj,Apt.atTime] using held j
  rw [← (c.etest _ _ _ _).pull_id]
  refine (c.etest_cost center (h.read i) (h.depth i)).trans (lintegral_mono_ae ?_)
  filter_upwards [Λ_ae_ne_zero] with q hq
  refine mul_le_mul' le_rfl (tsub_le_tsub_left (max_le ?_ ?_) _)
  · exact iSup_le fun j => (c.spectrum _).profile_site center (held j) (h.read i) q
  rw [hull_eq]

  refine iSup₂_le fun d hd => ?_
  obtain ⟨_,hm⟩ := ht d hd
  exact ((c.test_le_iff_id (h.read i) d.isDepth).mp
    (le_sup_of_le_right (Finset.le_sup (f := R.clip c) hm))).2 q hq

variable [Fintype I]

lemma gap_all (h : R.Valid) (T) (U : I → Finset Patch)
    (ht : ∀ i, ∀ d ∈ U i, ∃ h', (⟨(i,d),h'⟩ : R.Snip) ∈ T) :
    (R.rough c T).gap (R.exactObs c) ≤ ∑ i, R.deficit i (U i) := by
  obtain _|_ := isEmpty_or_nonempty X
  · rw [Subsingleton.elim (R.rough c T) (R.exactObs c),State.gap_self]; exact zero_le
  let test i := c.etest R.a R.t (R.r i) (R.f i)
  have eq : R.exactObs c = R.recs c ⊔ Finset.univ.sup test := by
    simp [exactObs,Finset.sup_eq_iSup,test]
  rw [eq]

  classical
  induction (Finset.univ : Finset I) using Finset.induction_on with
  | empty =>
    simp only [Finset.sup_empty,sup_bot_eq,Finset.sum_empty]
    exact (State.gap_eq_zero.mpr le_sup_left).le
  | @insert i s hi ih =>
    rw [Finset.sup_insert,sup_left_comm,Finset.sum_insert hi]
    refine (State.gap_sup_increment ..).trans (add_le_add (gap_ind c h T i (U i) (ht i)) ?_)
    exact (State.gap_mono le_sup_left le_rfl).trans ih
end

theorem Fair.managed [Finite I] (h : R.Fair) : R.Managed := by
  refine ⟨h.toValid,fun ε he => ?_⟩
  classical
  let := Fintype.ofFinite I
  choose u hu using fun i => exists_wave (h.depth i)
  have zero : Tendsto (fun n => ∑ i, R.deficit i (u i n)) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum Finset.univ (fun i _ => tendsto_target h i (hu i))
  obtain ⟨n,hn⟩ := (zero.eventually (ge_mem_nhds (pos_iff_ne_zero.mpr he))).exists
  let z i (d : u i n) : R.Snip := ⟨(i,d), (val_le_hull d.property).trans ((hu i).le n)⟩
  let T := Finset.univ.biUnion fun i => (u i n).attach.image (z i)
  refine ⟨T, fun d => (gap_all d h.toValid T (fun i => u i n) ?_).trans hn⟩
  intro i x hx
  refine ⟨(z i ⟨x,hx⟩).property, ?_⟩
  change z i ⟨x,hx⟩ ∈ T
  exact Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ i,
    Finset.mem_image_of_mem _ (Finset.mem_attach _ ⟨x,hx⟩)⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Exposure.Request
