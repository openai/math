module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.SixthChannelsRepeat
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcLTwo
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.Defs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcNorm2 -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSphereArea -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDot -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPDSupport

-- internal

/-!
# Energy bounds on repeated feedback

Used in exterior upgrades, where energies are taken on slabs `[0,T]`
starting at a seam. Responses evaluated on the slab sense only the
same slab (provided delay is nonnegative), indeed only a lag band of
times; see `band`, `bound`, `comm`.

For comparison, `RepeatOn.germ_congr` and relatives use
`repeatSample`, a one-period stencil that needn't stay on the
positive-time side even for nonnegative output time. Here we work
more precisely at the seam: choose a half-open block (`Base`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Robust

open scoped Accelerate FastAdditive

@[expose] public section
noncomputable section
set_option autoImplicit false

open Set Filter MeasureTheory Wave ER
open scoped Topology

variable {ι E : Type} [Fintype ι]

def span (I : Set ℝ) (D : Set (X 3)) := {x : X 4 | x 0 ∈ I ∧ x.tail ∈ D}

/-- Times in the last period, at least `d` back; for nonnegative `t`,
restrict to nonnegative times. -/
def lag (P d t : ℝ) := {r | r + d ≤ t ∧ t - P ≤ r ∧ (0 ≤ t → 0 ≤ r)}

/-- A per-slice energy hypothesis. -/
def Level (D : Set (X 3)) (f : X 3 → ι → ℝ) (A : ℝ) :=
  ContinuousOn f D ∧ norm2 (volume.restrict D) f ≤ A

/-- A repeatable list with delay `d`, period `P`, compact spatial region `D`.
Sensors and actuators of class `k`, supported in `(0,P) × D`. -/
structure Memory [NormedAddCommGroup E] [NormedSpace ℝ E]
    (k : ℕ∞) (P : ℝ) (D : Set (X 3)) (d : ℝ) (cs : List (Channel ι E)) : Prop where
  pos : 0 < P
  compact : IsCompact D
  good : ∀ c ∈ cs, c.Good k (span (Ioo 0 P) D) d

variable {D : Set (X 3)} {A : ℝ}

theorem Level.smul {f : X 3 → ι → ℝ} (h : Level D f A) {a b : ℝ} (hab : ‖a‖ ≤ b) :
    Level D (a • f) (b * A) := /-impl-/ by
  refine ⟨continuousOn_const.smul h.1, ?_⟩
  rw [norm2_smul]
  exact mul_le_mul hab h.2 (norm2_nonneg ..) ((norm_nonneg _).trans hab)

/-- The sensor reads a spacetime integral; bound it by slice L² norms
(times projecting from the support suffice). No joint continuity needed:
if not integrable, the reading vanishes by convention. -/
theorem read_bound (c : Channel ι E) (hc : Continuous c.sensor)
    (hs : HasCompactSupport c.sensor)
    (hd : IsCompact D) (sub : ∀ x ∈ tsupport c.sensor, x.tail ∈ D) :
    ∃ C > 0, ∀ u A, 0 ≤ A →
      (∀ x ∈ tsupport c.sensor, Level D (slice u (x 0)) A) →
      ‖c.read u‖ ≤ C * A := /-impl-/ by
  obtain ⟨B, hb⟩ := (hs.comp_left (dotCLM ι).map_zero).exists_bound_of_continuous
    ((dotCLM ι).continuous.comp hc)
  let C := norm2 (volume.restrict D) (fun _ => B)
  let S := (fun x : X 4 => x 0) '' tsupport c.sensor
  have hcS : IsCompact S := hs.isCompact.image (continuous_apply _)
  let := Fact.mk (hd.measure_lt_top (μ := volume))
  refine ⟨max (C * volume.real S) 1, lt_max_of_lt_right zero_lt_one, ?_⟩
  intro u A ha hu
  rw [Channel.read_def]
  by_cases hi : ¬ Integrable (c.test u)
  · rw [integral_undef hi, norm_zero]
    exact mul_nonneg (le_sup_of_le_right zero_le_one) ha
  -- Fubini; localize to the time projection S and to D.
  rw [integral_cons (not_not.mp hi)]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := S)]
  swap
  · intro t ht
    have e (x) : c.test u (X.cons t x) = 0 :=
      c.test_of_notMem _ (fun h => ht ⟨_, h, X.cons_zero ..⟩)
    simp [e]
  apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_left ..) ha)
  rw [mul_right_comm C]
  refine norm_setIntegral_le_of_norm_le_const hcS.measure_lt_top (fun t ht => ?_)
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := D)]
  swap
  · intro y hy; exact c.test_of_notMem _ (fun h => hy (by simpa using sub _ h))
  obtain ⟨cu, bd⟩ : Level D (slice u t) A := by obtain ⟨x, h, rfl⟩ := ht; exact hu _ h
  apply le_trans _ (mul_le_mul_of_nonneg_left bd (norm2_nonneg ..))
  -- Cauchy-Schwarz over D.
  apply norm_integral_le_norm2_mul (memLp_const _) (memLp_compact hd cu)
  filter_upwards with y
  exact (dotCLM ι (c.sensor (X.cons t y))).le_of_opNorm_le
    ((hb _).trans (le_abs_self _)) _

namespace Memory

variable [NormedAddCommGroup E] [NormedSpace ℝ E] {k : ℕ∞} {P d : ℝ}
  {cs : List (Channel ι E)} (h : Memory k P D d cs)

include h

theorem repeats : RepeatOn k (span (Ioo 0 P) D) d 0 P cs where
  pos := h.pos
  toChannelsOn := ChannelsOn.of_good h.good
  window _ hx := by simpa only [zero_add] using hx.1
  active _ hc _ hx := by simpa only [zero_add] using ((h.good _ hc).actSupp hx).1

variable {x y : X 4} {m : ℤ}

def Base (P : ℝ) (x : X 4) := x 0 ∈ Ico 0 (0 + P)
local notation:max "T(" a ")" => (X.cons a (0 : X 3))

/-- Band in which input controls output (at `x`). -/
def band (P d : ℝ) (D : Set (X 3)) (x : X 4) := span (lag P d (x 0)) D

lemma maps (hx : Base P x)
    (hy : y ∈ sampleSet (span (Ioo 0 P) D) d x) :
    y + T(m * P) ∈ band P d D (x + T(m * P)) := by
  have a := h.repeats.maps_sample m (Ico_subset_Icc_self hx) hy
  refine ⟨⟨a.2.2, a.2.1, ?_⟩, by simpa using hy.1.2⟩
  -- The extra property: no dependence across the t = 0 seam.
  rw [tick_time, tick_time]
  intro hh
  have hm : 0 ≤ m := by
    by_contra! hm
    have he : (m : ℝ) ≤ -1 := by exact_mod_cast (show m ≤ -1 by omega)
    linarith only [hh, mul_le_mul_of_nonneg_right he h.pos.le, hx.2]
  exact add_nonneg hy.1.1.1.le (mul_nonneg (by exact_mod_cast hm) h.pos.le)

local notation "R" => (responseRep 0 P cs)

variable {u v : X 4 → ι → ℝ}

lemma to_base (m : ℤ) (hx : Base P x) (u) :
    shift (m * P) (R u) =ᶠ[𝓝 x] response cs (shift (m * P) u) := by
  rw [← responseRep_shift _ h.pos]
  exact h.repeats.base _ (Ico_subset_Icc_self hx)

lemma congr (he : EqOn u v (band P d D x)) : R u =ᶠ[𝓝 x] R v := by
  obtain ⟨m, y, hy, rfl⟩ := exists_base 0 h.pos x
  rw [← shift_eventuallyEq_iff]
  exact (h.to_base m hy u).trans ((h.repeats.toChannelsOn.germ_congr
    (fun _ hz => he (h.maps hy hz))).trans (h.to_base m hy v).symm)

lemma sample (hx : Base P x) (hu : ContinuousOn u (band P d D (x + T(m * P)))) :
    ContinuousOn (shift (m * P) u) (sampleSet (span (Ioo 0 P) D) d x) :=
  hu.comp (continuousOn_id.add continuousOn_const) (fun _ hy => h.maps hx hy)

lemma add (hu : ContinuousOn u (band P d D x)) (hv : ContinuousOn v (band P d D x)) :
    R (u + v) =ᶠ[𝓝 x] R u + R v := by
  obtain ⟨m, y, hy, rfl⟩ := exists_base 0 h.pos x
  rw [← shift_eventuallyEq_iff]
  exact (h.to_base m hy _).trans ((h.repeats.toChannelsOn.germ_add (h.sample hy hu)
    (h.sample hy hv)).trans ((h.to_base m hy _).add (h.to_base m hy _)).symm)

lemma sub (hu : ContinuousOn u (band P d D x)) (hv : ContinuousOn v (band P d D x)) :
    R (u - v) =ᶠ[𝓝 x] R u - R v := by
  obtain ⟨m, y, hy, rfl⟩ := exists_base 0 h.pos x
  rw [← shift_eventuallyEq_iff]
  exact (h.to_base m hy _).trans ((h.repeats.toChannelsOn.germ_sub (h.sample hy hu)
    (h.sample hy hv)).trans ((h.to_base m hy _).sub (h.to_base m hy _)).symm)

omit h [Fintype ι] in
lemma slice_shift (a : ℝ) (u : X 4 → ι → ℝ) (r : ℝ) :
    slice (shift a u) r = slice u (r + a) := by
  funext z
  simp only [slice, shift, ← X.cons_add, add_zero]

-- begin internal

private lemma term (w : List (Fin 4)) (hw : (w.length : ℕ∞) ≤ k)
    (c : Channel ι E) (hc : c ∈ cs) :
    ∃ C : ℝ, ∀ (m : ℤ) (x) (_ : Base P x) u A, 0 ≤ A →
      (∀ r ∈ lag P d ((x + T(m * P)) 0), Level D (slice u r) A) →
      ‖c.read (shift (m * P) u) • pds w c.act x‖ ≤ C * A := by
  have g := h.good c hc
  obtain ⟨M, hm, rd⟩ := read_bound c g.sensorCD.continuous g.sensorCompact h.compact
    (fun _ hy => (g.sensorSupp hy).2)
  have cw : Continuous (pds w c.act) := continuous_iff_continuousAt.mpr fun _ =>
    (CAt.pds g.actCD.contDiffAt w (show 0 + _ ≤ k by simpa)).continuousAt
  obtain ⟨N, hn⟩ := g.actCompact.isCompact.exists_bound_of_continuousOn cw.continuousOn
  refine ⟨M * |N|, fun m x hx u A ha hu => ?_⟩
  rw [norm_smul]
  by_cases hs : x ∈ tsupport c.act
  · rw [mul_right_comm M]
    refine mul_le_mul (rd _ _ ha ?_) ((hn x hs).trans (le_abs_self _))
      (norm_nonneg _) (by positivity)
    intro y hy
    rw [slice_shift, ← tick_time]
    exact hu _ (h.maps hx (h.repeats.toChannelsOn.sample hc hs hy)).1
  · rw [pds_eq_zero_of_notMem_tsupport _ hs, norm_zero, mul_zero]
    positivity

-- end internal

/-- Smoothing bound for repeated feedback: output (through order `k`) in
terms of input energy in the lag band. -/
lemma bound (w : List (Fin 4)) (hw : (w.length : ℕ∞) ≤ k) :
    ∃ C > 0, ∀ x u A, 0 ≤ A → (∀ r ∈ lag P d (x 0), Level D (slice u r) A) →
      ‖pds w (R u) x‖ ≤ C * A := /-impl-/ by
  choose C b using fun i => h.term w hw _ (cs.get_mem i)
  refine ⟨max 1 (∑ i, C i), lt_max_of_lt_left zero_lt_one, fun x u A ha hu => ?_⟩
  obtain ⟨m, y, hy, rfl⟩ := exists_base 0 h.pos x
  rw [h.repeats.pds_formula _ w hw m (Ico_subset_Icc_self hy)]
  apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_right ..) ha)
  rw [Finset.sum_mul]
  exact norm_sum_le_of_le _ fun i _ => b i m y hy u A ha hu

/-- Modulating the input by a time factor vs modulating the output: the
commutator gains the variation of that factor over the lag band. -/
lemma comm :
    ∃ C > 0, ∀ (f : ℝ → ℝ), Continuous f → ∀ x u A, 0 ≤ A →
      ContinuousOn u (band P d D x) →
      (∀ r ∈ lag P d (x 0), Level D (slice u r) A) →
      ∀ B, 0 ≤ B → (∀ r ∈ lag P d (x 0), ‖f r - f (x 0)‖ ≤ B) →
      ‖R (fun y => f (y 0) • u y) x - f (x 0) • R u x‖ ≤ C * (B * A) := by
  obtain ⟨C, hc, b⟩ := h.bound [] (by simp)
  refine ⟨_, hc, fun f hf x u A ha cu hu B hb he => ?_⟩
  rw [← Pi.smul_apply, ← responseRep_smul, ← Pi.sub_apply,
    ← (h.sub (x := x) (by fun_prop) (by exact continuousOn_const.smul cu)).self_of_nhds]
  apply b _ _ _ (mul_nonneg hb ha)
  intro r hr
  convert (hu r hr).smul (he r hr) using 1
  ext z; simp [slice, sub_mul]

end Memory

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Robust
