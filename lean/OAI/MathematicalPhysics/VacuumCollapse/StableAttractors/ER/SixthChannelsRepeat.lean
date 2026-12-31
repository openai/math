module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.SixthChannelsBasic
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.Settings.Periodic
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDirections

/-!
# Repeating channel laws (V E1)

`shift τ` means translation by +τ, as in `f(t+τ)`.
Seams `t+nP`. The open-block formula for repeated channels extends
as a germ near each edge, since actuators are quiet there.

`Settings.Seamed`: conditions on one block's channels for repetition.
Separate `Settings.Periodic` for the background.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER

set_option autoImplicit false

open scoped Accelerate FastAdditive

open Set Filter Topology

variable {ι E : Type}

/-- A list supported in the open block, with sensing window W and delay d. -/
structure RepeatOn [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (k : ℕ∞) (W : Set (X 4)) (d t P : ℝ) (cs : List (Channel ι E)) : Prop
    extends ChannelsOn k W d cs where
  pos : 0 < P
  window : ∀ x ∈ W, x 0 ∈ Ioo t (t + P)
  active : ∀ c ∈ cs, ∀ x ∈ tsupport c.act, x 0 ∈ Ioo t (t + P)

/-- Repetition assumptions for all relevant lists, including the
gradient (not primitive) of the scale actuator. -/
structure Settings.Seamed (s : Settings) (k : ℕ∞)
    (W : Set (X 4)) (d t P : ℝ) : Prop where
  pos : 0 < P
  window : ∀ x ∈ W, x 0 ∈ Ioo t (t + P)
  channels : s.Channels k W d
  ends : s.ScaleEnds t (t + P)

/-- Window repeated by all integer period shifts. -/
def repeatSet (P : ℝ) (W : Set (X 4)) :=
  {y | ∃ m : ℤ, ∃ x ∈ W, y = x + X.cons (m * P) 0}

/-! ## Shifts -/

local notation:max "T(" t ")" => (X.cons t (0 : X 3))

theorem tick_zero : T(0) = 0 := X.cons_zero_zero

theorem tick_add (a b) : T(a + b) = T(a) + T(b) := by
  rw [← X.cons_add, add_zero]

theorem tick_neg (a) : T(-a) = -T(a) := by
  rw [← X.cons_neg, neg_zero]

theorem tick_time (x : X 4) (a) : (x + T(a)) 0 = x 0 + a := rfl

section
variable (u : X 4 → E)

theorem shift_zero : shift 0 u = u := by
  funext x
  rw [shift, tick_zero, add_zero]

theorem shift_shift (a b) : shift a (shift b u) = shift (a + b) u := by
  funext x
  rw [shift, shift, shift, tick_add, add_assoc]

theorem shift_neg_cancel (a) : shift (-a) (shift a u) = u := by
  rw [shift_shift, neg_add_cancel, shift_zero]

theorem shift_neg_cancel' (a) : shift a (shift (-a) u) = u := by
  rw [shift_shift, add_neg_cancel, shift_zero]

theorem tick_z (m : ℤ) (P) : T(m * P) = m • T(P) := by
  let t : ℝ →+ X 4 := ⟨⟨fun a => T(a), tick_zero⟩, tick_add⟩
  change t (m * P) = m • t P
  rw [← zsmul_eq_mul, map_zsmul]

theorem shift_periods {P} {u : X 4 → E} (h : shift P u = u) (m : ℤ) : shift (m * P) u = u := by
  have h' : Function.Periodic u T(P) := fun x => congrFun h x
  funext x
  rw [shift, tick_z]
  exact h'.zsmul m x

theorem shift_eventuallyEq_iff {u v : X 4 → E} (P x) :
    shift P u =ᶠ[𝓝 x] shift P v ↔ u =ᶠ[𝓝 (x + T(P))] v := by
  rw [← map_add_right_nhds]; rfl

variable [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem pd_shift (P i) : pd i (shift P u) = shift P (pd i u) :=
  pd_comp_add_right i u _

theorem pds_shift (P w) : pds w (shift P u) = shift P (pds w u) :=
  pds_comp_add_right w u _

theorem grad4_shift (P) : grad4 (shift P u) = shift P (grad4 u) := by
  funext x i
  rw [grad4, pd_shift]
  rfl

theorem hes4_shift (P) : hes4 (shift P u) = shift P (hes4 u) := by
  funext x i j
  rw [hes4, pd_shift, pd_shift]
  rfl

theorem shift_cAt_iff (P x) (k : ℕ∞) :
    CAt k (shift P u) x ↔ CAt k u (x + T(P)) := by
  have a (P : ℝ) (x : X 4) (v : X 4 → E) (h : CAt k v (x + T(P))) :
      CAt k (shift P v) x := CAt.chain (f := fun x => x + T(P)) h (by unfold CAt; fun_prop)
  refine ⟨fun h => ?_, a _ _ _⟩
  rw [← shift_neg_cancel u P]
  apply a
  rw [tick_neg, add_neg_cancel_right]
  exact h

end

variable {k : ℕ∞} {W : Set (X 4)} {d t P : ℝ}

theorem shiftBlock_back (t x) (hp : 0 < P) :
    x 0 - shiftBlock t P x ∈ Ico t (t + P) := by
  unfold shiftBlock
  have h := (le_div_iff₀ hp).mp (Int.floor_le ((x 0 - t) / P))
  have g := (div_lt_iff₀ hp).mp (Int.lt_floor_add_one ((x 0 - t) / P))
  exact ⟨by linarith only [h], by linarith only [g]⟩

theorem shiftBlock_shift (t x) (hp : 0 < P) (m : ℤ) :
    shiftBlock t P (x + T(m * P)) = shiftBlock t P x + m * P := by
  unfold shiftBlock
  rw [tick_time]
  rw [add_sub_right_comm, add_div, mul_div_cancel_right₀ _ hp.ne',
    Int.floor_add_intCast, Int.cast_add, add_mul]

/-- Any spacetime point translates into the base block. -/
theorem exists_base (t) (hp : 0 < P) (x : X 4) :
    ∃ m : ℤ, ∃ y : X 4, y 0 ∈ Ico t (t + P) ∧ x = y + T(m * P) :=
  ⟨⌊(x 0 - t) / P⌋, x - T(shiftBlock t P x), shiftBlock_back t x hp,
   (sub_add_cancel x _).symm⟩

/-! ## Uniform germs at block edges -/

section Block
variable {x : X 4}

theorem shiftBlock_eq (hp : 0 < P) (m : ℤ)
    (hx : x 0 - m * P ∈ Ico t (t + P)) :
    shiftBlock t P x = m * P := by
  have h : ⌊(x 0 - t) / P⌋ = m := by
    rw [Int.floor_eq_iff, le_div_iff₀ hp, div_lt_iff₀ hp]
    constructor <;> linarith only [hx.1, hx.2]
  unfold shiftBlock
  rw [h]

private theorem shiftBlock_at (hp : 0 < P) (m : ℤ) {b : ℝ}
    (he : m * P = b) (hx : x 0 - b ∈ Ico t (t + P)) :
    shiftBlock t P x = b := by
  subst b
  exact shiftBlock_eq hp _ hx

private theorem shiftBlock_zero (hp : 0 < P) (hx : x 0 ∈ Ico t (t + P)) :
    shiftBlock t P x = 0 :=
  shiftBlock_at hp 0 (by simp) (by simpa using hx)

/-- Repetition from a field quiet off the open block is germ-exact even on
the closed block; moreover the value can be twisted at nonzero repeats. -/
theorem repeat_uniform [Zero E] {f : X 4 → E}
    (hq : ∀ x, x 0 ∉ Ioo t (t + P) → f =ᶠ[𝓝 x] 0)
    {tw : ℝ → E → E} (hz : ∀ b, tw b 0 = 0) (ht : ∀ v, tw 0 v = v)
    (hp : 0 < P) (hx : x 0 ∈ Icc t (t + P)) :
    (fun y => tw (shiftBlock t P y) (f (y - T(shiftBlock t P y)))) =ᶠ[𝓝 x] f := by
  have n (b : ℝ) (hb : (x - T(b)) 0 ∉ Ioo t (t + P)) :
      ∀ᶠ y in 𝓝 x, f (y - T(b)) = 0 :=
    (continuousAt_id.sub continuousAt_const).eventually (hq _ hb)
  have nl := n (-P) fun hn =>
    not_lt_of_ge (show t + P ≤ x 0 - -P by linarith only [hx.1]) hn.2
  have nr := n P fun hn => not_lt_of_ge (sub_le_iff_le_add.mpr hx.2) hn.1
  have near : ∀ᶠ y : X 4 in 𝓝 x, y 0 ∈ Ioo (t - P) (t + P + P) :=
    (continuous_apply _).continuousAt.eventually
      (Ioo_mem_nhds ((sub_lt_self _ hp).trans_le hx.1)
        (hx.2.trans_lt (lt_add_of_pos_right _ hp)))
  filter_upwards [near, nl, nr] with y hy hl hr
  rcases lt_or_ge (y 0) t with hlo | hlo
  · have e : shiftBlock t P y = -P := by
      apply shiftBlock_at hp (-1) (by simp)
      rw [sub_neg_eq_add]
      exact ⟨(sub_lt_iff_lt_add.mp hy.1).le, add_lt_add_left hlo _⟩
    rw [e, hl, hz]
    exact (hq y fun hh => hlo.not_ge hh.1.le).eq_of_nhds.symm
  rcases lt_or_ge (y 0) (t + P) with hhi | hhi
  · rw [shiftBlock_zero hp ⟨hlo, hhi⟩, ht, tick_zero, sub_zero]
  · have e : shiftBlock t P y = P :=
      shiftBlock_at hp 1 (by simp)
        ⟨le_sub_iff_add_le.mpr hhi, sub_lt_iff_lt_add.mpr hy.2⟩
    rw [e, hr, hz]
    exact (hq y fun hh => hh.2.not_ge hhi).eq_of_nhds.symm

end Block

/-! ## Repeated responses -/

variable [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {cs : List (Channel ι E)} {u v : X 4 → ι → ℝ}

/-- On the base half-open block. -/
theorem responseRep_in (cs : List (Channel ι E)) (hp : 0 < P) (u)
    {x : X 4} (hx : x 0 ∈ Ico t (t + P)) :
    responseRep t P cs u x = response cs u x := by
  simp only [responseRep, shiftBlock_zero hp hx, shift_zero, neg_zero]

theorem responseRep_shift (cs : List (Channel ι E)) (hp : 0 < P) (m : ℤ) (u) :
    responseRep t P cs (shift (m * P) u) = shift (m * P) (responseRep t P cs u) := by
  funext x
  conv_rhs => rw [shift]
  simp only [responseRep, shift_shift, shiftBlock_shift t x hp]
  rw [shift]
  conv_rhs => rw [shift]
  rw [neg_add_rev, tick_add, tick_neg (m * P), ← add_assoc, add_neg_cancel_right]

@[simp] theorem responseRep_zero (cs : List (Channel ι E)) (t P) :
    responseRep t P cs 0 = 0 := by
  funext x
  exact congrFun (response_zero cs) _

theorem responseRep_smul (cs : List (Channel ι E)) (t P r : ℝ) (u) :
    responseRep t P cs (r • u) = r • responseRep t P cs u := by
  funext x
  exact congrFun (response_smul cs r (shift _ _)) _

/-- Only actuators active at x contribute near x, uniformly in the input. -/
theorem response_joint (cs : List (Channel ι E)) (x : X 4) :
    ∃ J : Finset (Fin cs.length),
      (∀ i ∈ J, x ∈ tsupport (cs.get i).act) ∧
      ∀ᶠ y in 𝓝 x, ∀ u, response cs u y =
        ∑ i ∈ J, (cs.get i).read u • (cs.get i).act y := by
  classical
  have e : ∀ᶠ y in 𝓝 x, ∀ i, x ∉ tsupport (cs.get i).act → (cs.get i).act y = 0 :=
    eventually_all.mpr fun _ => eventually_all.mpr fun h =>
      notMem_tsupport_iff_eventuallyEq.mp h
  refine ⟨Finset.univ.filter (fun i => x ∈ tsupport (cs.get i).act),
    fun _ hi => (Finset.mem_filter.mp hi).2, ?_⟩
  filter_upwards [e] with y he u
  rw [response_sum, Finset.sum_apply]
  exact (Finset.sum_subset (Finset.subset_univ _) fun i hi hn => by
    rw [Pi.smul_apply, he i (fun hy => hn (Finset.mem_filter.mpr ⟨hi, hy⟩)), smul_zero]).symm

theorem response_quiet {x : X 4} (hx : x ∉ W) (hs : ∀ c ∈ cs, tsupport c.act ⊆ W) :
    ∀ᶠ y in 𝓝 x, ∀ u, response cs u y = 0 := by
  obtain ⟨J, hJ, e⟩ := response_joint cs x
  filter_upwards [e] with y he u
  exact (he u).trans (Finset.sum_eq_zero fun i hi =>
    (hx (hs _ (cs.get_mem i) (hJ i hi))).elim)

theorem Settings.Channels.aux_act_supp {s : Settings}
    (h : s.Channels k W d) (hs : s.scale = []) :
    ∀ c ∈ s.auxCh, tsupport c.act ⊆ W := by
  rw [auxCh_def, hs, List.map_nil, List.append_nil]
  intro _ hc
  obtain ⟨c, m, rfl⟩ := List.mem_map.mp hc
  exact (gaugeAct_ts _).trans (h.gauge _ m).actSupp

theorem RepeatOn.base_uniform (h : RepeatOn k W d t P cs) {x : X 4} (hx : x 0 ∈ Icc t (t + P)) :
    ∀ᶠ y in 𝓝 x, ∀ u, responseRep t P cs u y = response cs u y := by
  have q x' (hn : x' 0 ∉ Ioo t (t + P)) :
      (fun y u => response cs u y) =ᶠ[𝓝 x'] 0 :=
    (response_quiet (W := {z | z 0 ∈ Ioo t (t + P)}) hn
      (fun c hc _ => h.active c hc _)).mono fun _ => funext
  have e := repeat_uniform q (tw := fun b f u => f (shift b u)) (fun _ => rfl)
    (fun f => funext fun u => congrArg f (shift_zero u)) h.pos hx
  filter_upwards [e] with y he u
  unfold responseRep
  dsimp only
  rw [shift, tick_neg, ← sub_eq_add_neg]
  exact congrFun he u

theorem RepeatOn.trans_uniform (h : RepeatOn k W d t P cs)
    (m : ℤ) {x : X 4} (hx : x 0 - m * P ∈ Icc t (t + P)) :
    ∀ᶠ y in 𝓝 x, ∀ u,
      responseRep t P cs u y = response cs (shift (m * P) u) (y - T(m * P)) := by
  have c : ContinuousAt (fun y => y - T(m * P)) x := by fun_prop
  filter_upwards [c.eventually (h.base_uniform hx)] with y e u
  rw [← e, responseRep_shift cs h.pos, shift, sub_add_cancel]

namespace RepeatOn

variable (h : RepeatOn k W d t P cs)
include h

theorem quiet (u) {x : X 4} (hx : x 0 ∉ Ioo t (t + P)) :
    response cs u =ᶠ[𝓝 x] 0 :=
  response_zero_near _ fun c hc hy => hx (h.active c hc x hy)

/-- The repeated response agrees, as a germ, on the **closed** block. -/
theorem base (u) {x : X 4} (hx : x 0 ∈ Icc t (t + P)) :
    responseRep t P cs u =ᶠ[𝓝 x] response cs u :=
  (h.base_uniform hx).mono fun _ he => he u

theorem cd (u) : ContDiff ℝ k (responseRep t P cs u) := by
  refine contDiff_iff_contDiffAt.mpr fun x => ?_
  obtain ⟨m, y, hy, rfl⟩ := exists_base t h.pos x
  apply (shift_cAt_iff _ _ _ _).mp
  rw [← responseRep_shift cs h.pos]
  exact CAt.congr (h.toChannelsOn.cd _).contDiffAt
    (h.base _ (Ico_subset_Icc_self hy))

theorem pds_formula (u) (w) (hw : (w.length : ℕ∞) ≤ k)
    (m : ℤ) {x : X 4} (hx : x 0 ∈ Icc t (t + P)) :
    pds w (responseRep t P cs u) (x + T(m * P)) =
      ∑ i, (cs.get i).read (shift (m * P) u) • pds w (cs.get i).act x := by
  change shift (m * P) (pds w (responseRep t P cs u)) x = _
  rw [← pds_shift, ← responseRep_shift cs h.pos,
    pds_congr _ (h.base _ hx), pds_response h.toChannelsOn _ w hw]

end RepeatOn

/-- Sampling region in the last period for germ at x. -/
def repeatSample (P : ℝ) (W : Set (X 4)) (d : ℝ) (x : X 4) :=
  {y ∈ repeatSet P W | x 0 - P ≤ y 0 ∧ y 0 + d ≤ x 0}

namespace RepeatOn

variable (h : RepeatOn k W d t P cs)
include h

theorem maps_sample (m : ℤ) {x : X 4} (hx : x 0 ∈ Icc t (t + P)) :
    MapsTo (fun y : X 4 => y + T(m * P)) (sampleSet W d x) (repeatSample P W d (x + T(m * P))) := by
  rintro y ⟨hy, hd⟩
  refine ⟨⟨m, y, hy, rfl⟩, ?_, ?_⟩ <;>
    simp only [tick_time] <;>
    linarith only [hx.2, (h.window y hy).1, hd]

private theorem sample_cont (m : ℤ) {x : X 4} (hx : x 0 ∈ Icc t (t + P))
    (hu : ContinuousOn u (repeatSample P W d (x + T(m * P)))) :
    ContinuousOn (shift (m * P) u) (sampleSet W d x) :=
  hu.comp (continuous_id.add continuous_const).continuousOn (h.maps_sample m hx)

theorem germ_congr {x} (hu : EqOn u v (repeatSample P W d x)) :
    responseRep t P cs u =ᶠ[𝓝 x] responseRep t P cs v := by
  obtain ⟨m, y, hy, rfl⟩ := exists_base t h.pos x
  apply (shift_eventuallyEq_iff _ _).mp
  rw [← responseRep_shift cs h.pos, ← responseRep_shift cs h.pos]
  have hyy := Ico_subset_Icc_self hy
  exact (h.base _ hyy).trans ((h.toChannelsOn.germ_congr
    (fun _ hz => hu (h.maps_sample m hyy hz))).trans (h.base _ hyy).symm)

theorem germ_add {x} (hu : ContinuousOn u (repeatSample P W d x))
    (hv : ContinuousOn v (repeatSample P W d x)) :
    responseRep t P cs (u + v) =ᶠ[𝓝 x] responseRep t P cs u + responseRep t P cs v := by
  obtain ⟨m, y, hy, rfl⟩ := exists_base t h.pos x
  apply (shift_eventuallyEq_iff _ _).mp
  change _ =ᶠ[𝓝 y] shift (m * P) (responseRep t P cs u) + shift (m * P) (responseRep t P cs v)
  simp only [← responseRep_shift cs h.pos]
  have hyy := Ico_subset_Icc_self hy
  exact (h.base _ hyy).trans ((h.toChannelsOn.germ_add (h.sample_cont m hyy hu)
    (h.sample_cont m hyy hv)).trans ((h.base _ hyy).add (h.base _ hyy)).symm)

theorem add (hu : ContinuousOn u (repeatSet P W)) (hv : ContinuousOn v (repeatSet P W)) :
    responseRep t P cs (u + v) = responseRep t P cs u + responseRep t P cs v :=
  funext fun _ => (h.germ_add (hu.mono fun _ hy => hy.1)
    (hv.mono fun _ hy => hy.1)).self_of_nhds

theorem germ_sub {x} (hu : ContinuousOn u (repeatSample P W d x))
    (hv : ContinuousOn v (repeatSample P W d x)) :
    responseRep t P cs (u - v) =ᶠ[𝓝 x] responseRep t P cs u - responseRep t P cs v := by
  have e := h.germ_add hu (hv.const_smul (-1 : ℝ))
  rw [responseRep_smul, neg_one_smul, neg_one_smul] at e
  rwa [sub_eq_add_neg, sub_eq_add_neg]

theorem sub (hu : ContinuousOn u (repeatSet P W)) (hv : ContinuousOn v (repeatSet P W)) :
    responseRep t P cs (u - v) = responseRep t P cs u - responseRep t P cs v :=
  funext fun _ => (h.germ_sub (hu.mono fun _ hy => hy.1)
    (hv.mono fun _ hy => hy.1)).self_of_nhds

theorem congr (hu : EqOn u v (repeatSet P W)) :
    responseRep t P cs u = responseRep t P cs v :=
  funext fun _ => (h.germ_congr (hu.mono fun _ hy => hy.1)).self_of_nhds

end RepeatOn

namespace Settings.Seamed

variable {s : Settings}
variable (h : s.Seamed k W d t P)
include h

theorem gauge : RepeatOn k W d t P s.gauge :=
  ⟨h.channels.gauge_on, h.pos, h.window, fun c hc x hx =>
    h.window x ((h.channels.gauge c hc).actSupp hx)⟩

theorem constraint : RepeatOn k W d t P s.constraint :=
  ⟨h.channels.constraint_on, h.pos, h.window, fun c hc x hx =>
    h.window x ((h.channels.constraint c hc).actSupp hx)⟩

theorem cap : RepeatOn k W d t P s.cap :=
  ⟨h.channels.cap_on, h.pos, h.window, fun c hc x hx =>
    h.window x ((h.channels.cap c hc).actSupp hx)⟩

theorem aux : RepeatOn k W d t P s.auxCh := by
  refine ⟨h.channels.auxCh_on, h.pos, h.window, ?_⟩
  intro c hc x hx
  rw [auxCh_def, List.mem_append, List.mem_map, List.mem_map] at hc
  rcases hc with ⟨c, hc, rfl⟩ | ⟨c, hc, rfl⟩
  · exact h.gauge.active c hc _ (gaugeAct_ts _ hx)
  obtain ⟨δ, hδ, hl, a, hu⟩ := h.ends c hc
  have obs (b : ℝ) (hz : c.act =ᶠ[𝓝 x] fun _ => b) : False :=
    notMem_tsupport_iff_eventuallyEq.mpr (scaleAct_zero hz) hx
  constructor
  · by_contra! hb
    have he : ∀ᶠ y : X 4 in 𝓝 x, y 0 < t+δ :=
      (continuous_apply _).continuousAt.eventually (gt_mem_nhds
        (hb.trans_lt (lt_add_of_pos_right _ hδ)))
    exact obs 0 (he.mono fun _ hy => hl _ hy.le)
  · by_contra! hb
    have he : ∀ᶠ y : X 4 in 𝓝 x, t + P-δ < y 0 :=
      (continuous_apply _).continuousAt.eventually (lt_mem_nhds
        ((sub_lt_self _ hδ).trans_le hb))
    exact obs a (he.mono fun _ hy => hu _ hy.le)

end Settings.Seamed

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER
