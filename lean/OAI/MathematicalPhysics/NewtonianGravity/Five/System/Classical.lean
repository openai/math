module

public import OAI.MathematicalPhysics.NewtonianGravity.Five.Base
public import OAI.MathematicalPhysics.NewtonianGravity.FlowBasic
import OAI.MathematicalPhysics.NewtonianGravity.Poly.Endpoint
import OAI.MathematicalPhysics.NewtonianGravity.Measurable
import Mathlib.Topology.Metrizable.Urysohn

@[expose] public section

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Five.System

open scoped OAI.MathematicalPhysics.NewtonianGravity.FastNormed

open Filter Set Topology MeasureTheory

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] (S : System E)

def vf : VF (E × E) where
  dom := S.omega
  vec := S.field
  isOpen := S.isOpen_omega
  contDiff := fun _ hz => (S.contDiffAt_field hz).contDiffWithinAt

@[simp] lemma vf_dom : S.vf.dom = S.omega := rfl
@[simp] lemma vf_vec : S.vf.vec = S.field := rfl

open Classical in
/-- Classical observation. Send all launches which did not survive to
`K.star` (including irregular initial points and finite collisions). -/
def F (t : ℝ) (z : E × E) : K E :=
  if t ∈ S.vf.times z then K.emb (S.vf.flow t z) else K.star

lemma F_of_mem {t z} (h : t ∈ S.vf.times z) :
    S.F t z = K.emb (S.vf.flow t z) := ite_eq_left h

lemma F_of_notMem {t z} (h : t ∉ S.vf.times z) :
    S.F t z = K.star := ite_eq_right h

/-- A finite end with position going to infinity. -/
def explosion (s : Side) : Set (E × E) :=
  {z | z ∈ S.omega ∧ S.vf.life s z ≠ ⊤ ∧
    Tendsto (fun t => ‖(S.vf.flow (s.time t) z).1‖) (S.vf.endFilter s z) atTop}

/-- Superhyperbolic: a complete end where position outgrows every linear bound.
In particle systems this is equivalent to the same condition on diameter,
since the center of mass moves uniformly. -/
def super (s : Side) : Set (E × E) :=
  {z | z ∈ S.omega ∧ S.vf.life s z = ⊤ ∧
    Tendsto (fun t => ‖(1 + t)⁻¹ • (S.vf.flow (s.time t) z).1‖) atTop atTop}

/-- A finite end at a finite limiting configuration on the collision set. -/
def collision (s : Side) : Set (E × E) :=
  {z | z ∈ S.omega ∧ S.vf.life s z ≠ ⊤ ∧
    ∃ x, x ∉ S.reg ∧
      Tendsto (fun t => (S.vf.flow (s.time t) z).1) (S.vf.endFilter s z) (𝓝 x)}

def escape (s : Side) : Set (E × E) :=
  S.explosion s ∪ S.super s

/-- Survivors or explosions (including explosions exactly at time t). -/
def good (t : ℝ) : Set (E × E) :=
  S.vf.source t ∪ S.explosion (if t < 0 then .past else .future)

lemma escape_subset (s) : S.escape s ⊆ S.omega := by
  rintro z (h | h) <;> exact h.1

lemma disjoint_explosion_super (s) : Disjoint (S.explosion s) (S.super s) :=
  disjoint_left.mpr fun _ h h' => h.2.1 h'.2.1

/-! ## The classical law -/

section Law

variable [MeasurableSpace E] [BorelSpace E]

lemma measurable_uncurry_F : Measurable (fun w : ℝ × (E × E) => S.F w.1 w.2) := by
  unfold F
  exact Measurable.ite S.vf.isOpen_domain.measurableSet
    (K.continuous_emb.measurable.comp S.vf.measurable_flow) measurable_const

lemma measurable_F (t) : Measurable (S.F t) :=
  S.measurable_uncurry_F.comp (measurable_const.prodMk measurable_id)

/-- Classical law: pushforward by the extended flow. -/
def classical (t : ℝ) (μ : ProbabilityMeasure (E × E)) : ProbabilityMeasure (K E) :=
  μ.map (S.F t)

variable (t : ℝ) (μ : ProbabilityMeasure (E × E))

omit [BorelSpace E] in
lemma classical_def : S.classical t μ = μ.map (S.F t) := rfl

lemma classical_apply {s} (hs : MeasurableSet s) :
    S.classical t μ s = μ (S.F t ⁻¹' s) := by
  rw [classical_def, ProbabilityMeasure.map_apply _ (S.measurable_F t).aemeasurable hs]

lemma classical_apply' {s} (hs : MeasurableSet s) :
    (S.classical t μ : Measure _) s = (μ : Measure _) (S.F t ⁻¹' s) := by
  rw [classical_def, ProbabilityMeasure.map_apply' _ (S.measurable_F t).aemeasurable hs]

/-- Survivors plus a delta contribution. -/
lemma classical_decomposition :
    (S.classical t μ : Measure _) =
      ((μ : Measure _).restrict (S.vf.source t)).map (K.emb ∘ S.vf.flow t) +
      (μ : Measure _) (S.vf.source t)ᶜ • Measure.dirac K.star := by
  have hm := (S.vf.isOpen_source t).measurableSet
  rw [classical_def]
  change Measure.map (S.F t) (μ : Measure _) = _
  conv_lhs =>
    rw [← Measure.restrict_add_restrict_compl (μ := μ) hm, Measure.map_add _ _ (S.measurable_F t)]
  refine congrArg₂ (· + ·) (Measure.map_congr ?_) ?_
  · filter_upwards [ae_restrict_mem hm] with z hz using S.F_of_mem hz
  · rw [← Measure.restrict_apply_univ, ← Measure.map_const]
    apply Measure.map_congr
    filter_upwards [ae_restrict_mem hm.compl] with z hz using S.F_of_notMem hz

end Law

/-! ## Dynamics; endpoint dichotomies -/

lemma hasDerivAt_flow (s : Side) {t z} (ht : s.time t ∈ S.vf.times z) :
    HasDerivAt (fun u => S.vf.flow (s.time u) z)
      (s.time 1 • S.field (S.vf.flow (s.time t) z)) t := by
  have hd : HasDerivAt s.time (s.time 1) t := by
    cases s
    · exact hasDerivAt_id _
    · exact (hasDerivAt_id _).neg
  exact (S.vf.hasDerivAt_flow ht).scomp _ hd

lemma energy_flow {t z} (ht : t ∈ S.vf.times z) :
    ‖(S.vf.flow t z).2‖ ^ 2 / 2 - S.pot (S.vf.flow t z).1 =
    ‖z.2‖ ^ 2 / 2 - S.pot z.1 := by
  let f (t) := ‖(S.vf.flow t z).2‖ ^ 2 / 2 - S.pot (S.vf.flow t z).1
  have hf (u) (hu : u ∈ S.vf.times z) : HasDerivAt f 0 u := by
    have hr : (S.vf.flow u z).1 ∈ S.reg := S.vf.flow_mem hu
    have hd := S.vf.hasDerivAt_flow hu
    have hx : HasDerivAt (fun u => (S.vf.flow u z).1) (S.vf.flow u z).2 u := hd.fst
    have hv : HasDerivAt (fun u => (S.vf.flow u z).2) (S.force (S.vf.flow u z).1) u := hd.snd
    have hp := ((S.contDiffAt_pot hr).differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt
      _ hx
    have h := (hv.norm_sq.div_const 2).sub hp
    rw [S.fderiv_pot_apply hr, mul_div_cancel_left₀ _ two_ne_zero, real_inner_comm,
      sub_self] at h
    exact h
  have h0 := S.vf.zero_mem_times.mpr (S.vf.mem_dom ht)
  have ho := S.vf.isOpen_times z
  have e := ho.is_const_of_deriv_eq_zero (S.vf.ordConnected_times z).isPreconnected
    (fun u hu => (hf u hu).differentiableAt.differentiableWithinAt)
    (fun u hu => (hf u hu).deriv) ht h0
  unfold f at e
  rwa [S.vf.flow_zero] at e

private lemma isMotion (s : Side) {z} (hz : z ∈ S.omega) :
    Poly.IsMotion (fun i => (S.pair i).Q) (fun i => (S.pair i).alpha)
      (fun t => (S.vf.flow (s.time t) z).1) (S.vf.endFilter s z) := by
  obtain ⟨C, hC, h⟩ : ∃ C : ℝ, 0 < C ∧ ∀ i, (S.pair i).alpha * |(S.pair i).c| ≤ C :=
    ((eventually_gt_atTop _).and (eventually_all.mpr fun _ => eventually_ge_atTop _)).exists
  refine ⟨fun t => s.time 1 • (S.vf.flow (s.time t) z).2,
    fun t i => (S.pair i).force (S.vf.flow (s.time t) z).1, C, hC, ?_⟩
  filter_upwards [S.vf.eventually_time_mem_times s hz] with t ht
  have hd := S.hasDerivAt_flow s ht.2
  refine ⟨hd.fst, ?_, fun i => ⟨?_, fun a ha => (S.pair i).inner_force_eq_zero ha _⟩⟩
  · have hv : HasDerivAt (fun u => (S.vf.flow (s.time u) z).2)
        (s.time 1 • S.force (S.vf.flow (s.time t) z).1) t := hd.snd
    have ha := hv.const_smul (s.time 1)
    rw [smul_smul, show s.time 1 * s.time 1 = 1 by cases s <;> simp, one_smul] at ha
    exact ha
  · rw [Pair.norm_force, neg_sub_comm]
    exact mul_le_mul_of_nonneg_right (h i) (Real.rpow_nonneg (norm_nonneg _) _)

/-- Finite-time dichotomy: if not an explosion, the limiting
configuration exists and is a collision. -/
lemma dichotomy (s : Side) {z} (hz : z ∈ S.omega) (hl : S.vf.life s z ≠ ⊤) :
    z ∈ S.explosion s ∨ z ∈ S.collision s := by
  have gm := S.isMotion s hz
  have he : S.vf.endFilter s z = 𝓝[<] (S.vf.life s z).toReal := ite_eq_right hl
  rw [he] at gm
  rcases gm.finite zero_lt_two (fun i => ⟨(S.pair i).alpha_pos, (S.pair i).alpha_lt.le⟩)
      with hex | ⟨y, hy, _⟩
  · rw [← he] at hex
    exact .inl ⟨hz, hl, hex⟩
  rw [← he] at hy
  refine .inr ⟨hz, hl, y, fun hyreg => ?_, hy⟩
  obtain ⟨r, hr, hBr⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (S.isOpen_reg.mem_nhds hyreg)
  have hc := (S.contDiffAt_pot (n := 0) hyreg).continuousAt
  obtain ⟨C, hC⟩ := exists_gt (S.pot y)
  let R := ‖z.2‖ ^ 2 + 2 * (C - S.pot z.1)
  have ho := S.vf.eventually_notMem_compact hz hl
    ((isCompact_closedBall y r).prod (isCompact_closedBall (0 : E) (Real.sqrt R)))
    (fun _ hw => hBr hw.1)
  obtain ⟨t, hout, ht, hy', hpot⟩ := (ho.and ((S.vf.eventually_time_mem_times s hz).and
    ((hy.eventually (Metric.closedBall_mem_nhds _ hr)).and
      ((hc.tendsto.comp hy).eventually (gt_mem_nhds hC))))).exists
  refine hout ⟨hy', ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  apply Real.le_sqrt_of_sq_le
  change S.pot _ < C at hpot
  linarith only [S.energy_flow ht.2, hpot]

/-- Asymptotic velocity: on a complete orbit the scaled position either
goes to infinity or converges. -/
private lemma velocity (s : Side) {z} (hl : S.vf.life s z = ⊤) :
    ∃ a, Tendsto (fun t => OnePoint.some ((1 + t)⁻¹ • (S.vf.flow (s.time t) z).1))
      atTop (𝓝 a) := by
  have hz := S.vf.mem_dom (S.vf.life_top_iff.mp hl 0 le_rfl)
  obtain ⟨b, hb, hb'⟩ : ∃ b : ℝ, 0 < b ∧ ∀ i, b ≤ (S.pair i).alpha :=
    ((show ∀ᶠ b in 𝓝[>] (0 : ℝ), 0 < b from self_mem_nhdsWithin).and
      (eventually_all.mpr fun i =>
        nhdsWithin_le_nhds (ge_mem_nhds (S.pair i).alpha_pos))).exists
  let a (t : ℝ) := 1 - (1 + t)⁻¹
  have ha : Tendsto a atTop (𝓝 1) := by
    simpa only [sub_zero] using! (tendsto_const_nhds (x := (1 : ℝ))).sub
      ((tendsto_atTop_add_const_left _ (1 : ℝ) tendsto_id).inv_tendsto_atTop)
  have he : ∀ᶠ t in atTop, ∀ x : E, a t • (t⁻¹ • x) = (1 + t)⁻¹ • x := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht x
    rw [smul_smul, show a t * t⁻¹ = (1 + t)⁻¹ by unfold a; field_simp; ring]
  have gm := S.isMotion s hz
  rw [show S.vf.endFilter s z = atTop from ite_eq_left hl] at gm
  rcases gm.infinite hb hb' with hex | ⟨y, hy, _⟩
  · refine ⟨_, escapes_iff.mpr ?_⟩
    refine (ha.norm.pos_mul_atTop (norm_pos_iff.mpr one_ne_zero) hex).congr' ?_
    filter_upwards [he] with t ht
    rw [← norm_smul, ht]
  · have h := ha.smul hy
    rw [one_smul] at h
    exact ⟨_, (OnePoint.continuous_coe.tendsto y).comp (h.congr' (he.mono fun _ ht => ht _))⟩

/-! ## Good launches and measurability -/

lemma good_subset (t) : S.good t ⊆ S.omega :=
  union_subset (fun _ ht => S.vf.mem_dom ht) (fun _ h => h.1)

lemma flow_source_zero : S.vf.source 0 = S.omega := Set.ext fun _ => S.vf.zero_mem_times

lemma good_zero : S.good 0 = S.omega := by
  refine Subset.antisymm (S.good_subset _) ?_
  unfold good
  rw [S.flow_source_zero]
  exact subset_union_left

lemma good_time (s : Side) {t : ℝ} (ht : 0 ≤ t) :
    S.good (s.time t) = S.vf.source (s.time t) ∪ S.explosion s := by
  cases s
  · rw [Side.time_future, good, ite_eq_right (not_lt.mpr ht)]
  · rw [Side.time_past]
    rcases ht.eq_or_lt with h | h
    · subst t
      rw [neg_zero, good_zero, S.flow_source_zero]
      exact (union_eq_self_of_subset_right fun _ h => h.1).symm
    · rw [good, ite_eq_left (neg_neg_of_pos h)]

lemma complete (s : Side) {z} (hz : S.vf.life s z = ⊤) :
    ∀ t, 0 ≤ t → s.time t ∈ S.vf.times z :=
  S.vf.life_top_iff.mp hz

lemma good_of_notMem_collision (s : Side) (z) (hz : z ∈ S.omega \ S.collision s) :
    ∀ t, 0 ≤ t → z ∈ S.good (s.time t) := by
  intro t ht
  rw [S.good_time s ht]
  by_cases hl : S.vf.life s z = ⊤
  · exact .inl (S.complete s hl t ht)
  · exact .inr ((S.dichotomy s hz.1 hl).resolve_right hz.2)

private lemma eventually_continuous (s : Side) (z) :
    ∀ᶠ t in S.vf.endFilter s z, ContinuousAt (fun t => S.vf.flow (s.time t) z) t := by
  by_cases hz : z ∈ S.omega
  · filter_upwards [S.vf.eventually_time_mem_times s hz] with t ht
    exact (S.hasDerivAt_flow s ht.2).continuousAt
  · have he (u) : S.vf.flow u z = z :=
      S.vf.flow_of_notMem (fun h => hz (S.vf.mem_dom h))
    simp_rw [he]
    exact Eventually.of_forall (fun _ => continuousAt_const)

section Measurable

private lemma measurable_tendsto {X : Type*} [MeasurableSpace X] {T : X → ENNReal}
    (hT : Measurable T) {f : X → ℝ → ℝ}
    (hm : ∀ t, Measurable (fun z => f z t))
    (hc : ∀ z, ∀ᶠ t in endFilter (T z), ContinuousAt (f z) t) :
    MeasurableSet {z | Tendsto (f z) (endFilter (T z)) atTop} := by
  have he (z) : Tendsto (f z) (endFilter (T z)) atTop ↔
      ∀ n : ℕ, ∀ᶠ t in endFilter (T z), f z t ∈ Ici (n : ℝ) := by
    rw [tendsto_atTop]
    refine ⟨fun h n => h _, fun h b => ?_⟩
    obtain ⟨n, hn⟩ := exists_nat_gt b
    exact (h n).mono fun _ ht => hn.le.trans ht
  simp_rw [he, ofPred_forall]
  exact MeasurableSet.iInter (fun _ => measurableSet_eventually_end hT hm hc isClosed_Ici)

variable [MeasurableSpace E] [BorelSpace E]

lemma measurableSet_explosion (s) : MeasurableSet (S.explosion s) := by
  have hl := S.vf.measurable_life s
  refine S.isOpen_omega.measurableSet.inter
    ((measurableSet_eq_fun hl measurable_const).compl.inter
      (measurable_tendsto hl ?_ ?_))
  · intro t
    exact (S.vf.measurable_flow_const _).fst.norm
  · exact fun z => (S.eventually_continuous s z).mono (fun _ ht => ht.fst.norm)

lemma measurableSet_good (t) : MeasurableSet (S.good t) :=
  (S.vf.isOpen_source t).measurableSet.union (S.measurableSet_explosion _)

end Measurable

lemma disjoint_collision_explosion (s) : Disjoint (S.collision s) (S.explosion s) := by
  refine disjoint_left.mpr ?_
  rintro z ⟨_, _, y, _, hy⟩ ⟨_, _, he⟩
  obtain ⟨d, hd⟩ := exists_gt ‖y‖
  obtain ⟨t, ht, ht'⟩ := ((hy.norm.eventually (gt_mem_nhds hd)).and
    (he.eventually (eventually_ge_atTop d))).exists
  exact (not_lt_of_ge ht') ht

lemma measurableSet_collision [MeasurableSpace E] [BorelSpace E] (s) :
    MeasurableSet (S.collision s) := by
  have he : S.collision s =
      (S.omega ∩ {z | S.vf.life s z ≠ ⊤}) \ S.explosion s := by
    ext z
    exact ⟨fun h => ⟨⟨h.1, h.2.1⟩, disjoint_left.mp (S.disjoint_collision_explosion s) h⟩,
      fun h => (S.dichotomy s h.1.1 h.1.2).resolve_left h.2⟩
  rw [he]
  exact (S.isOpen_omega.measurableSet.inter
    (measurableSet_eq_fun (S.vf.measurable_life s) measurable_const).compl).diff
    (S.measurableSet_explosion s)

/-! ## Asymptotic velocity -/


open scoped OnePoint

variable (s : Side) {z : E × E}

open Classical in
/-- Classical asymptotic mean velocity on complete trajectories
(dividing position by 1 plus elapsed time, also for the past).
Extended by infinity on explosions and zero otherwise. -/
def asymptotic (z : E × E) : OnePoint E :=
  if S.vf.life s z = ⊤ then
    limUnder atTop (fun t => OnePoint.some ((1 + t)⁻¹ • (S.vf.flow (s.time t) z).1))
  else if z ∈ S.explosion s then ∞ else (0 : E)

lemma tendsto_asymptotic (hl : S.vf.life s z = ⊤) :
    Tendsto (fun t => OnePoint.some ((1 + t)⁻¹ • (S.vf.flow (s.time t) z).1))
      atTop (𝓝 (S.asymptotic s z)) := by
  rw [asymptotic, ite_eq_left hl]
  exact tendsto_nhds_limUnder (S.velocity s hl)

lemma asymptotic_default (hz : z ∉ S.omega \ S.collision s) :
    S.asymptotic s z = (0 : E) := by
  rw [asymptotic, ite_eq_right, ite_eq_right]
  · exact fun he => hz ⟨he.1, fun hc => disjoint_left.mp (S.disjoint_collision_explosion s) hc he⟩
  · exact fun hl => hz ⟨S.vf.mem_dom (S.complete s hl 0 le_rfl), fun hc => hc.2.1 hl⟩

lemma asymptotic_infty : S.asymptotic s z = ∞ ↔ z ∈ S.escape s := by
  constructor
  · intro h
    by_cases hl : S.vf.life s z = ⊤
    · exact .inr ⟨S.vf.mem_dom (S.complete s hl 0 le_rfl), hl,
        escapes_iff.mp (h ▸ S.tendsto_asymptotic s hl)⟩
    · rw [asymptotic, ite_eq_right hl] at h
      split at h
      · rename_i he; exact .inl he
      · exact (OnePoint.coe_ne_infty _ h).elim
  · rintro (he | hs)
    · rw [asymptotic, ite_eq_right he.2.1, ite_eq_left he]
    · exact tendsto_nhds_unique (S.tendsto_asymptotic s hs.2.1) (escapes_iff.mpr hs.2.2)

lemma complete_of_finite (hz : z ∈ S.omega \ S.collision s)
    {a : E} (ha : S.asymptotic s z = a) : S.vf.life s z = ⊤ := by
  by_contra hl
  have he := (S.dichotomy s hz.1 hl).resolve_right hz.2
  exact OnePoint.coe_ne_infty _ (ha.symm.trans ((S.asymptotic_infty s).mpr (.inl he)))

variable [MeasurableSpace E] [BorelSpace E]

lemma measurable_asymptotic : Measurable (S.asymptotic s) := by
  classical
  let f t z : OnePoint E :=
    if S.vf.life s z = ⊤ then OnePoint.some ((1 + t)⁻¹ • (S.vf.flow (s.time t) z).1)
    else if z ∈ S.explosion s then ∞ else (0 : E)
  refine measurable_of_tendsto_metrizable' (f := f) atTop ?_ (tendsto_pi_nhds.mpr ?_)
  · intro t
    exact Measurable.ite (measurableSet_eq_fun (S.vf.measurable_life s) measurable_const)
      (OnePoint.continuous_coe.measurable.comp (measurable_const.smul
        (S.vf.measurable_flow_const _).fst))
      (Measurable.ite (S.measurableSet_explosion s) measurable_const measurable_const)
  · intro z
    by_cases hl : S.vf.life s z = ⊤
    · simp only [f, ite_eq_left hl]
      exact S.tendsto_asymptotic s hl
    · simp only [f, asymptotic, ite_eq_right hl]
      exact tendsto_const_nhds

lemma measurableSet_escape : MeasurableSet (S.escape s) := by
  rw [show S.escape s = S.asymptotic s ⁻¹' {∞} from Set.ext fun _ => (S.asymptotic_infty s).symm]
  exact (measurableSet_singleton _).preimage (S.measurable_asymptotic s)

lemma measurableSet_super : MeasurableSet (S.super s) := by
  have : S.escape s \ S.explosion s = S.super s := by
    rw [escape, union_sdiff_left, (S.disjoint_explosion_super s).symm.sdiff_eq_left]
  rw [← this]
  exact (S.measurableSet_escape s).diff (S.measurableSet_explosion s)

end OAI.MathematicalPhysics.NewtonianGravity.Five.System
