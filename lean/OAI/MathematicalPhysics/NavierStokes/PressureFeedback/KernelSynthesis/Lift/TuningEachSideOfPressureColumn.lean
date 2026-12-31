module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.KernelSynthesis.Lift.Price
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Families
public import OAI.Analysis.AsymptoticField.TwoSidedCutoffs
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.PressureLaw.Correction


open OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.Analysis.AsymptoticField.SmoothRepresentative
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback.KernelSynthesis.Lift
open Analysis.AsymptoticField Set PlaneKinematics PressureLaw Matrix
open scoped FastCol Matrix.Norms.Elementwise Quick

variable [Scale]

/-- Input on either side (`s = false` sensor, `true` actuator). -/
structure Track (J : Type) where
  c : Chart
  s : Bool
  focus : J → 𝓡
  M : J → FieldOn AsymptoticMatrix3

variable {J : Type} [p : Params]

/-- Pressure endpoint, opposite the clock tip. -/
def anchor (s : Bool) := if s then start else finish

lemma anchor_span (s) : anchor s ∈ span := by
  cases s
  · exact finish_span
  · exact start_span

lemma anchor_wide (s) : anchor s ∈ wide := span_wide (anchor_span s)

/-- Smoothed reciprocal (modifications only outside the studio) for collar regularity. -/
def gain (c : Chart) (z : Event) := cinv (1 / 2) (overlap (c.axes z))

def load (c : Chart) (m : FieldOn AsymptoticMatrix3) (z : Event) :=
  contract (c.A z) (m z) / (c.axes z).D

namespace Track

variable (r : Track J)

def target (j) := r.c.extend (anchor r.s) (r.M j)

/-- Scalar coefficient for one flag in the exact plane STF decomposition. -/
def tone (k) (j) (z) := factor k (r.c.axes z) (r.M j z) (gain r.c z)

def diagonal (k) (j) (z) := r.tone k j z • panel k (r.c.axes z)

def charge (k) (j) := integrate (anchor r.s) (load r.c (r.diagonal k j))

/-- Contribution of a flag to the target pressure test, including trace completion. -/
def density (k) (j) := r.c.extend (anchor r.s) (r.diagonal k j)

/-- Desired waveform reading; minus normal component of density divided by `D`. -/
def normal (k) (j) (z) := r.tone k j z / (r.c.axes z).D + r.charge k j z

lemma density_eq (k j z) :
    r.density k j z =
      r.diagonal k j z - ((r.c.axes z).D * r.charge k j z) • curtain r.c z := rfl

end Track

abbrev booth (c : Chart) (L) (v) := (playback v).box c L tight

/-- The half-line of silence. -/
def guard (s : Bool) (f : 𝓡) : Set 𝓡 :=
  if s then Iic (f + gap 697) else Ici (f - gap 697)

/-- A track ready for lifting.

`I` collar about the tape where the geometry is regular;
`L` smaller collar about the wide interval where the source is regular too.
-/
structure Loaded [Index J] (r : Track J) (I L : Set 𝓡) : Prop where
  stage : Stage r.c I
  sub : L ⊆ I
  openL : OpenRep L
  interval : L.OrdConnected
  mem : wide ⊆ L
  price : ∀ v, Bill (booth r.c L v) r.M raw
  plane : ∀ j, ∀ z ∈ r.c.studio, Polar (r.c.axes z).d (r.M j z)
  focus : ∀ j, r.focus j ∈ focusRange
  quiet : ∀ j, ∀ {z}, z ∈ r.c.studio → z.1 ∈ guard r.s (r.focus j) ∪ Ici tail → r.M j z = 0

variable [Separated p]

lemma prepare [Index J] {r : Track J} {I} (h : Stage r.c I)
    (timing : Timing r.focus) (source : Source.Program r.c r.M)
    (support : ∀ j, ∀ z ∈ r.c.studio,
      r.M j z ≠ 0 → z.1 ∉ guard r.s (r.focus j) ∧ z.1 < tail) :
    ∃ L, Loaded r I L := by
  have quiet j {z} (hz : z ∈ r.c.studio)
      (silent : z.1 ∈ guard r.s (r.focus j) ∪ Ici tail) : r.M j z = 0 :=
    of_not_not fun n =>
      let h := support j z hz n
      silent.elim h.1 h.2.not_ge
  obtain ⟨S, o, _, m, b⟩ := source.bill
  obtain ⟨L, u, i, s, sub⟩ :=
    trim finish_wide.1 (h.openI.isOpen.inter o) (subset_inter h.wide_mem m)
  refine ⟨L, h, sub.trans inter_subset_left, u, i, s, fun v => ?_, source.plane, timing.mem, quiet⟩
  refine (b.restrict ?_).mono (by tfast)
  exact ⟨prod_mono (sub.trans inter_subset_right) Subset.rfl, Subset.rfl,
    fun _ => Drum.steps_subset (playback_pace ..) (steps_subset (by tfast) (by tfast)),
    .inr (.inl rfl)⟩

/-! ### Mixing coefficient -/

lemma Stage.gain_eq {c I} (h : Stage c I) {z} (hz : z ∈ c.studio) :
    overlap (c.axes z) * gain c z = 1 := by
  have n : ‖eta c 1 z‖ ≤ high 0.84 := (h.latest 1 hz.1 hz.2).eta
  have u : alpha * eta c 1 z < 1 / 2 := by
    apply col_lt (by norm_num)
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_left n (norm_nonneg _)).trans_lt (by tfast)
  have pos : (0 : 𝓡) < 1 / 2 := by norm_num
  have l : 1 / 2 ≤ overlap (c.axes z) :=
    (show (1 : 𝓡) / 2 ≤ 1 - 1 / 2 by norm_num).trans (sub_le_sub le_rfl u.le)
  rw [gain, cinv_eq pos (l.trans (le_abs_self _))]
  exact mul_inv_cancel₀ (pos.trans_le l).ne'

variable [Index J]

/-! ### Track price list -/

namespace Loaded

variable {r : Track J} {I L} (g : Loaded r I L)
include g

omit [Separated p] in
lemma board_OK : (board r.c L).OK :=
  ⟨g.openL, g.stage.openU, g.interval⟩

lemma drum_OK (v) : ((playback v).drum tight).OK (board r.c L) :=
  { g.stage.drum_OK (g.stage.playback_OK v) tight with subset := g.mem }

lemma belt (v) : (LitBox (playback v) r.c I).Gives (booth r.c L v) :=
  ⟨prod_mono g.sub Subset.rfl, Subset.rfl, fun _ => Drum.steps_subset Subset.rfl tight_strong,
    .inr (.inl rfl)⟩

lemma backdrop (v) : Backdrop r.c (booth r.c L v) :=
  ⟨fun k => (g.stage.lit_price (g.stage.playback_OK v) k).restrict (g.belt v)⟩

lemma overlap_price (v) :
    Tab (booth r.c L v) (fun z => overlap (r.c.axes z)) 1 := by
  have h := (g.stage.eta_playback v 1).restrict (g.belt v)
  exact ((Tab.const (1 : 𝓡)).sub ((Tab.const alpha).mul h)).mono (by tfast)

lemma tone_price (v k) : Bill (booth r.c L v) (r.tone k) (raw ^ 12) := by
  have h := g.backdrop v
  have o := g.overlap_price v
  have i : Tab (booth r.c L v) (gain r.c) 1 := by
    have pos : (0 : 𝓡) < 1 / 2 := by norm_num
    exact Tab.of_cjet rfl ((regular_cinv pos).after o.reg) zero_le_one fun z hz ht =>
      ((cjet_cinv_uniform pos _).comp_ball ((o.cjet hz ht).mono (by tfast))).mono (by tfast)
  have u := (g.price v).mulVec (.const h.X)
  have b := (Bill.const h.ky).dot u
  have q : Bill (booth r.c L v) (fun j z =>
      second (r.c.axes z) (r.M j z) (gain r.c z)) (raw ^ 12) :=
    ((Bill.const ((Tab.const (2 * alpha)⁻¹).mul i)).mul b).mono (by tfast)
  unfold Track.tone factor
  by_cases e : k = 0
  · simp only [ite_eq_left e]
    have a := (Bill.const h.kx).dot u
    have c := (Tab.const (1 : 𝓡)).sub ((Tab.const (2 : 𝓡)).mul o)
    exact (a.add ((Bill.const c).mul q)).mono (by tfast)
  · simp only [ite_eq_right e]
    exact q

lemma diagonal_price (v k) : Bill (booth r.c L v) (r.diagonal k) (raw ^ 23) :=
  ((g.tone_price v k).smul (.const ((g.backdrop v).panel_price k))).mono (by tfast)

lemma load_price {v} {m : J → FieldOn AsymptoticMatrix3} (h : Bill (booth r.c L v) m (raw ^ 23)) :
    Bill (booth r.c L v) (fun j => load r.c (m j)) (raw ^ 25) := by
  unfold load
  simp only [div_eq_mul_inv]
  have b := g.backdrop v
  have a := (Bill.const b.A).transpose.matMul h
  have t : Bill (booth r.c L v) (fun j z => contract (r.c.A z) (m j z)) (raw * raw ^ 23) :=
    ⟨a.store.joint.trace, fun j => (a.tab j).trace⟩
  exact (t.mul (.const b.invD)).mono (by tfast)

lemma primitive {v} {m : J → FieldOn AsymptoticMatrix3} (h : Bill (booth r.c L v) m (raw ^ 23)) :
    Bill (booth r.c L v) (fun j => integrate (anchor r.s) (load r.c (m j))) (raw ^ 25) :=
  (g.load_price h).integrate g.board_OK (g.drum_OK v) (anchor_wide _)

lemma target_price (v) : Bill (booth r.c L v) r.target (raw ^ 30) := by
  have h := g.price v
  have l := g.primitive (h.mono (by tfast))
  have b := g.backdrop v
  exact (h.sub (((Bill.const b.D).mul l).smul (.const b.curtain_price))).mono (by tfast)

lemma normal_price (v k) : Bill (booth r.c L v) (r.normal k) (raw ^ 25) := by
  unfold Track.normal
  simp only [div_eq_mul_inv]
  exact (((g.tone_price v k).mul (.const (g.backdrop v).invD)).add
    (g.primitive (g.diagonal_price v k))).mono (by tfast)

/-! ### Exact recombination, including trace charge -/

omit [Separated p] in
lemma valid {z} (hz : z ∈ r.c.studio) : (r.c.axes z).Valid :=
  g.stage.valid z ⟨g.stage.wide_tape hz.1, hz.2⟩

lemma diagonal_sum (j) {z} (hz : z ∈ r.c.studio) :
    r.diagonal 0 j z + r.diagonal 1 j z = r.M j z :=
  both_panels (g.valid hz) (g.plane j z hz) (g.stage.gain_eq hz)

lemma load_sum (j) {z} (hz : z ∈ r.c.studio) :
    load r.c (r.diagonal 0 j) z + load r.c (r.diagonal 1 j) z = load r.c (r.M j) z := by
  simp only [load, ← add_div, ← contract_add, g.diagonal_sum j hz]

variable {x : AsymptoticVector3} {t : 𝓡}

lemma ni_load (k j) (hx : x ∈ r.c.U) :
    NearlyInternalOn (fun t => load r.c (r.diagonal k j) (t, x)) L :=
  (reg_column ((g.load_price (g.diagonal_price .low k)).tab j).reg hx).ni

lemma charge_sum (j) {z} (hz : z ∈ r.c.studio) :
    r.charge 0 j z + r.charge 1 j z =
      integrate (anchor r.s) (load r.c (r.M j)) z := by
  have m := ordConnected_Icc.uIcc_subset (anchor_wide r.s) hz.1
  have ni k := (g.ni_load k j hz.2).mono (m.trans g.mem)
  exact (intervalIntegral_add (ni 0) (ni 1)).symm.trans
    (intervalIntegral_congr fun _ ht => g.load_sum j ⟨m ht, hz.2⟩)

lemma density_sum (j) {z} (hz : z ∈ r.c.studio) :
    r.density 0 j z + r.density 1 j z = r.target j z := by
  rw [r.density_eq, r.density_eq, sub_add_sub_comm, g.diagonal_sum j hz,
    ← add_smul, ← mul_add, g.charge_sum j hz]
  rfl

lemma side (hx : x ∈ r.c.U) :
    Cast.Side r.c x start (fun j t => r.target j (t, x)) := by
  constructor
  · exact (g.target_price .low).store.idx.ni.comp
      (NearlyInternalOn.id.fst.prod (NearlyInternalOn.id.snd.prod (NearlyInternalOn.const x)))
      (fun _ hy => ⟨hy.1, g.mem (span_wide hy.2), hx⟩)
  · intro j t ht
    have hz : (t, x) ∈ r.c.studio := ⟨span_wide ht, hx⟩
    simp only [Track.target, Chart.extend, planeExtend, sub_mulVec, (g.plane j _ hz).2, smul_mulVec,
      screen_kill, smul_zero, sub_zero]

lemma charge_deriv (k j) (hx : x ∈ r.c.U) (ht : t ∈ wide) :
    HasDerivAt (fun t => r.charge k j (t, x))
      (load r.c (r.diagonal k j) (t, x)) t :=
  (hasDerivWithinAt_intervalIntegral g.interval (g.ni_load k j hx)
    (g.mem (anchor_wide _)) (g.mem ht)).hasDerivAt (g.openL.isOpen.mem_nhds (g.mem ht))

end Loaded

/-! ### Guard silence and the final strip

The raw sensor reading `normal` is zero from its guard, actuator zero
through its guard. These are statements throughout the wide
interval (even before the pressure start). On the final strip
the charge is constant, so the scaled normal entry is constant too
(the density's normal entry can still move with D).
-/

omit [Separated p] in
lemma guard_ord (s f) : (guard s f).OrdConnected := by
  cases s
  · exact ordConnected_Ici
  · exact ordConnected_Iic

omit [Separated p] in
lemma early_guard {f} (hf : f ∈ focusRange) : hand 12 ∈ guard true f :=
  (hand_mono (by norm_num)).trans (hf.1.trans (le_add_of_nonneg_right (cpowN_pos _).le))

lemma late_guard {f} (hf : f ∈ focusRange) : tail ∈ guard false f :=
  ((before_lt_focus _).trans (focus_lt_tail hf)).le

lemma anchor_guard (s) {f} (hf : f ∈ focusRange) : anchor s ∈ guard s f := by
  cases s
  · exact le_trans (late_guard hf) tail_wide.2
  · exact le_trans (hand_mono (by norm_num)) (early_guard hf)

omit [Index J] [Separated p] in
lemma Track.tone_zero (r : Track J) (k) {j z} (e : r.M j z = 0) :
    r.tone k j z = 0 := by
  rw [tone, e, factor_zero]

omit [Index J] [Separated p] in
lemma Track.load_zero (r : Track J) (k) {j z} (e : r.M j z = 0) :
    load r.c (r.diagonal k j) z = 0 := by
  rw [load, diagonal, contract_smul, r.tone_zero k e, zero_mul, zero_div]

namespace Loaded

variable {r : Track J} {I L} (g : Loaded r I L)
include g

variable {x : AsymptoticVector3} {t u : 𝓡}

lemma tone_anchor (k j) (hx : x ∈ r.c.U) : r.tone k j (anchor r.s, x) = 0 :=
  r.tone_zero k (g.quiet j ⟨anchor_wide _, hx⟩ (.inl (anchor_guard _ (g.focus j))))

lemma normal_anchor (k j) (hx : x ∈ r.c.U) : r.normal k j (anchor r.s, x) = 0 := by
  rw [Track.normal, g.tone_anchor k j hx, zero_div, zero_add]
  exact intervalIntegral_same ..

private lemma normal_eq (k j) (hx : x ∈ r.c.U) (ht : t ∈ wide) (hu : u ∈ wide)
    (silent : uIcc t u ⊆ guard r.s (r.focus j) ∪ Ici tail) :
    r.normal k j (t, x) = r.normal k j (u, x) := by
  have zero v (hv : v ∈ uIcc t u) : r.M j (v, x) = 0 :=
    g.quiet j ⟨ordConnected_Icc.uIcc_subset ht hu hv, hx⟩ (silent hv)
  rw [Track.normal, Track.normal, r.tone_zero k (zero _ left_mem_uIcc),
    r.tone_zero k (zero _ right_mem_uIcc), zero_div, zero_div, zero_add, zero_add]
  exact (g.ni_load k j hx).intervalIntegral_extend g.interval (g.mem (anchor_wide _))
    (g.mem ht) (g.mem hu) fun _ hv => r.load_zero k (zero _ hv)

lemma normal_guard (k j) (hx : x ∈ r.c.U) (ht : t ∈ wide)
    (h : t ∈ guard r.s (r.focus j)) : r.normal k j (t, x) = 0 := by
  rw [← g.normal_anchor k j hx]
  exact g.normal_eq k j hx ht (anchor_wide _) fun _ hv =>
    .inl ((guard_ord ..).uIcc_subset h (anchor_guard _ (g.focus j)) hv)

lemma normal_tail (k j) (hx : x ∈ r.c.U) (ht : t ∈ wide) (hu : u ∈ wide)
    (t' : tail ≤ t) (u' : tail ≤ u) : r.normal k j (t, x) = r.normal k j (u, x) :=
  g.normal_eq k j hx ht hu fun _ hv =>
    .inr ((le_min t' u').trans hv.1)

end Loaded

/-! ### Two speeds

On each track we taper in from zero after `mute` (hand −10).
We crossfade from low to high speed between hand 6 and 7.
-/

section
omit [Separated p] [Index J]

def gate (v : Speed) (t : 𝓡) :=
  match v with
  | .low => cramp mute margin t - cramp (hand 6) margin t
  | .high => cramp (hand 6) margin t

lemma lead_on {t} (h : start ≤ t) : cramp mute margin t = 1 :=
  cramp.right margin_pos ((hand_next _).trans_le ((hand_mono (by norm_num)).trans h))

lemma lead_fast {t} (h : hand 8 ≤ t) : cramp (hand 6) margin t = 1 :=
  cramp.right margin_pos ((hand_next _).trans_le ((hand_mono (by norm_num)).trans h))

lemma gate_off (v) {t} (h : t ≤ mute) : gate v t = 0 := by
  have k := cramp.left margin_pos (h.trans (hand_mono (by norm_num : (-10 : 𝓡) ≤ 6)))
  cases v
  · rw [gate, cramp.left margin_pos h, k, sub_self]
  · exact k

lemma gate_sum {t} (h : start ≤ t) : gate .low t + gate .high t = 1 := by
  rw [gate, gate, sub_add_cancel, lead_on h]

namespace Track

variable (r : Track J)

/-- Time playback component. -/
def part (k) (v) (j) (z : Event) := gate v z.1 * r.normal k j z

lemma early (k v j x) {t} (h : t ≤ mute) : r.part k v j (t, x) = 0 := by
  simp only [part, gate_off v h, zero_mul]

lemma low_rest (k j x) {t} (h : hand 8 ≤ t) : r.part k .low j (t, x) = 0 := by
  have l : start ≤ t := (hand_mono (by norm_num)).trans h
  simp only [part, gate, lead_on l, lead_fast h, sub_self, zero_mul]

lemma slow_only (k j x) {t} (h : t ≤ hand 5) : r.part k .high j (t, x) = 0 := by
  have l : t ≤ hand 6 := h.trans (hand_mono (by norm_num))
  simp only [part, gate, cramp.left margin_pos l, zero_mul]

lemma tune (k j x) {t} (ht : t ∈ span) :
    r.part k .low j (t, x) + r.part k .high j (t, x) = r.normal k j (t, x) := by
  simp only [part, ← add_mul, gate_sum ht.1, one_mul]

end Track

end

omit [Index J] in
lemma Track.late (r : Track J) (k j x) {t} (h : tail ≤ t) :
    r.part k .high j (t, x) = r.normal k j (t, x) := by
  have l : hand 8 ≤ t := (hand_mono (by norm_num)).trans (dwell_lt_tail.le.trans h)
  simp only [Track.part, gate, lead_fast l, one_mul]

lemma rise_price (c L v a) :
    Tab (booth c L v) (fun z => cramp a margin z.1) 1 :=
  Tab.temporal ((cramp.reg _ _).mono (subset_univ _)) zero_le_one fun _ _ _ =>
    (cramp.jetNorm (pulse_margin _).le).mono_set fun _ h => h.2

lemma gate_price (c L v) :
    Tab (booth c L v) (fun z => gate v z.1) 1 := by
  cases v
  · exact ((rise_price ..).sub (rise_price ..)).mono (max_le le_rfl le_rfl)
  · exact rise_price ..

namespace Loaded

variable {r : Track J} {I L} (g : Loaded r I L)
include g

lemma bill (k v) :
    Bill (booth r.c L v) (r.part k v) (cost 800.3) :=
  ((Bill.const (gate_price ..)).mul (g.normal_price v k)).mono (by tfast)

variable (k : Fin 2) (v : Speed) (j : J) {x} (hx : x ∈ r.c.U) {t} (ht : t ∈ wide)
include hx ht

lemma stable (l : rest v ≤ t) :
    r.part k v j (t, x) = r.part k v j (cap v, x) := by
  have u := (rest_lt_cap v).le
  cases v
  · rw [r.low_rest k j x l, r.low_rest k j x u]
  · rw [r.late k j x l, r.late k j x u]
    exact g.normal_tail k j hx ht (cap_wide _) l u

lemma stop (h : t ∈ guard r.s (r.focus j)) :
    r.part k v j (t, x) = 0 := by
  rw [Track.part, g.normal_guard k j hx ht h, mul_zero]

lemma off (s : r.s = true) : r.part k .low j (t, x) = 0 := by
  rcases le_total t (hand 8) with l | l
  · apply g.stop k _ j hx ht
    rw [s]
    exact l.trans ((hand_mono (by norm_num)).trans (early_guard (g.focus j)))
  · exact r.low_rest k j x l

end Loaded

end PressureFeedback.KernelSynthesis.Lift

end

end OAI.MathematicalPhysics.NavierStokes
