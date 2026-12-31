module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.PressureLaw.PulseShapesAndAlgebra
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.PressureLaw.CompileConsole
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TFast

/-!
# The calendar of pulse transmissions

Paper III §N5. Around each decision time: stages respecting wire
dependencies; each wire uses five binomial terms, each such term
gets a subfamily of slots indexed by the repetitions from `Polar`.

Slots are disjoint affine copies of [0,1]; the repetitions of a term
would all sit at the decision time if they were all assigned
quadrature node zero. This will enable exact extrapolation.
-/

open OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback.PressureLaw

open Analysis.AsymptoticField Filter Set Topology

variable [Scale]

open scoped FastCol Matrix Matrix.Norms.Elementwise Quick

namespace Pulse

/-! ### Time slots -/

structure Bell where
  dawn : 𝓡
  width : 𝓡
  pos : 0 < width

namespace Bell
variable (s : Bell) {t : 𝓡}

def dusk := s.dawn + s.width
def run (t) := s.dawn + t * s.width
def rev (t) := (t - s.dawn) / s.width
def span := Icc s.dawn s.dusk
def active := Ioo s.dawn s.dusk

@[simp] lemma run_zero : s.run 0 = s.dawn := by simp [run]
@[simp] lemma run_one : s.run 1 = s.dusk := by simp [run, dusk]
@[simp] lemma rev_run (t) : s.rev (s.run t) = t := by simp [rev, run, s.pos.ne']
@[simp] lemma run_rev (t) : s.run (s.rev t) = t := by simp [rev, run, s.pos.ne']

lemma inc : StrictMono s.run := fun _ _ h => by
  unfold run; gcongr; exact s.pos

lemma lt : s.dawn < s.dusk := by simpa using s.inc zero_lt_one

lemma dawn_mem : s.dawn ∈ s.span := left_mem_Icc.mpr s.lt.le
lemma dusk_mem : s.dusk ∈ s.span := right_mem_Icc.mpr s.lt.le
lemma sub : s.active ⊆ s.span := Ioo_subset_Icc_self

@[simp] lemma run_span : s.run t ∈ s.span ↔ t ∈ unitTime := by
  rw [span, ← s.run_zero, ← s.run_one, unitTime, uIcc_of_le zero_le_one]
  exact and_congr s.inc.le_iff_le s.inc.le_iff_le

lemma rev_pulse (h : s.rev t ∈ pulseCore) : t ∈ s.active := by
  rw [active, ← s.run_zero, ← s.run_one, ← s.run_rev t]
  exact ⟨s.inc (lt_of_lt_of_le (by norm_num) h.1),
    s.inc (lt_of_le_of_lt h.2 (by norm_num))⟩
@[simp] lemma rev_unit : s.rev t ∈ unitTime ↔ t ∈ s.span := by rw [← s.run_span, s.run_rev]

def clip (t) := min (max t s.dawn) s.dusk

lemma clip_mem (t) : s.clip t ∈ s.span :=
  ⟨le_min (le_max_right ..) s.lt.le, min_le_right ..⟩

lemma clip_span (h : t ∈ s.span) : s.clip t = t := by
  rw [clip, max_eq_left h.1, min_eq_left h.2]
lemma clip_left (h : t ≤ s.dawn) : s.clip t = s.dawn := by
  rw [clip, max_eq_right h, min_eq_left s.lt.le]
lemma clip_right (h : s.dusk ≤ t) : s.clip t = s.dusk :=
  min_eq_right (h.trans (le_max_left ..))

end Bell

/-! ### Studio -/

open Index IsUltrametricDist
abbrev Bin := Fin 5

lemma size_bin : ‖size Bin‖ = 1 := by simp [Bin, size_fin]

/-- Binomial term and quadrature node. -/
abbrev Repeat := Bin × Copy

lemma size_repeat : ‖size Repeat‖ = 1 := by
  rw [size_prod, norm_mul, size_bin, size_copy, mul_one]

variable [p : Params]

/-- The data used by the pulse compiler: channel and cleared geometry;
choice of pulse shapes.

To reduce parameters, `Studio` also owns index types (wires, delivery
ports, signal ports), and works throughout in a scale regime under
`HarmonicTransfer.FarApart`. -/
structure Studio [HarmonicTransfer.FarApart] where
  ι : Type
  κ : Type
  σ : Type
  [wires : Index ι]
  [parts : Index κ]
  [signals : Index σ]
  C : Channel ι κ σ
  v : Venue
  r : Cut
  graph : C.OK v
  day : ClearDay v r
  shape : Shapes

namespace Studio

attribute [instance] wires parts signals

variable [HarmonicTransfer.FarApart] (s : Studio)

abbrev b := s.v.b
abbrev g := s.r.v.g
abbrev dir := s.r.v.dir

lemma venue : s.v.OK := s.day.venue
lemma board : s.b.OK := s.venue.board
lemma vie : s.g.OK s.b := s.day.vie

/-- Wire and binomial term. -/
abbrev Leaf := s.ι × Bin

/-- Index type of the slots. -/
abbrev Slot := s.Leaf × Copy

lemma size_leaf : ‖size s.Leaf‖ = ‖size s.ι‖ := by
  rw [size_prod, norm_mul, size_bin, mul_one]

lemma size_slot : ‖size s.Slot‖ ≤ cost 675 := by
  rw [size_prod, norm_mul, size_leaf, size_copy, mul_one]
  exact s.graph.wire_size


abbrev beat := cpowN (p.B 690 * (-1.01))

/-- Softness scale used throughout the decision strip. -/
abbrev tempo := peak (-1)

def lift (i) := s.C.stage i * beat
def before (i) := s.C.time i + (3 / 8) * s.lift i
def after (i) := s.C.time i + (5 / 4) * s.lift i

abbrev center (l : s.Leaf) := s.C.time l.1

def tail (l : s.Leaf) (x : 𝓡) := (2 * encode l + x) * tickSize

def offset (l : s.Leaf) (x : 𝓡) := s.lift l.1 + s.tail l x

def slot (j : s.Slot) : Bell where
  dawn := s.center j.1 + key j.2 * s.offset j.1 0
  width := depth j.2
  pos := depth_pos j.2

abbrev whenOn (l k) := (s.slot (l, k)).run

lemma run (j : s.Slot) (x) :
    (s.slot j).run x = s.center j.1 + key j.2 * s.offset j.1 x := by
  simp only [slot, offset, tail, Bell.run, depth]
  ring

lemma decision_strip (i) : s.C.time i ∈ strip :=
  (s.graph.decision i).cluster (by rw [sub_self, norm_zero]; exact (Real.exp_pos _).le)

lemma decision (i) : s.C.time i ∈ s.b.U :=
  s.venue.span (strip_span (s.decision_strip i))

variable {x t : 𝓡} {j : s.Slot}

private lemma lift_norm (i) : ‖s.lift i‖ = ‖beat‖ := by
  have u : ‖s.C.stage i‖ = 1 :=
    le_antisymm (s.graph.stage_unit i)
      (norm_one.symm.trans_le (norm_mono zero_le_one (s.graph.stage_one i)))
  rw [lift, norm_mul, u, one_mul]

private lemma lift_pos (i) : 0 < s.lift i :=
  mul_pos (zero_lt_one.trans_le (s.graph.stage_one i)) (cpowN_pos _)

private lemma before_norm (i) : ‖s.before i - s.C.time i‖ = ‖beat‖ := by
  simp [before, s.lift_norm]
private lemma after_norm (i) : ‖s.after i - s.C.time i‖ = ‖beat‖ := by
  simp [after, s.lift_norm]

private lemma cluster (i) (h : ‖t - s.C.time i‖ ≤ ‖beat‖) :
    t ∈ strip ∧ Active t :=
  have a := h.trans (show ‖beat‖ ≤ peak (-0.991) by rw [norm_cpowN]; tfast)
  ⟨(s.graph.decision i).cluster a, (s.graph.decision i).active a⟩

lemma before_strip (i) : s.before i ∈ strip := (s.cluster i (s.before_norm i).le).1
lemma after_strip (i) : s.after i ∈ strip := (s.cluster i (s.after_norm i).le).1

lemma order {i k} (h : s.C.Before i k) : s.after i < s.before k := by
  rcases h with h|⟨e, h⟩
  · refine lt_trans (?_ : _ < s.C.time k) (lt_add_of_pos_right _
      (mul_pos (by norm_num) (s.lift_pos k)))
    apply (sub_lt_sub_iff_right (s.C.time i)).mp
    exact col_lt (sub_nonneg.mpr h.le) ((s.after_norm i).trans_lt (lt_of_lt_of_le
      (by rw [norm_cpowN, norm_mesh]; tfast)
      ((s.graph.decision _).sep (s.graph.decision _) h.ne')))
  · have a : 4 * s.lift i ≤ s.lift k := by
      unfold lift
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (s.graph.stage_gap _ _ h) (cpowN_pos _).le
    rw [after, before, e]
    linarith only [a, s.lift_pos i]

lemma read_guard (i) : s.C.time i - gap 686 ≤ s.before i - gap 697 :=
  sub_le_sub
    (le_add_of_nonneg_right (mul_nonneg (by norm_num) (s.lift_pos i).le))
    (col_lt (cpowN_pos _).le (by rw [norm_cpowN, norm_cpowN]; tfast)).le

lemma play_guard (i) : s.after i + gap 697 ≤ s.C.time i + gap 686 := by
  have h : s.after i - s.C.time i + gap 697 < gap 686 :=
    col_lt (cpowN_pos _).le ((norm_add_le_max ..).trans_lt
      (by rw [s.after_norm, norm_cpowN, norm_cpowN, norm_cpowN]; tfast))
  linarith only [h]

private lemma tail_bound (l) (h : x ∈ unitTime) :
    ‖s.tail l x‖ < ‖beat‖ := by
  have m : ‖encode l‖ ≤ cost 675 :=
    (norm_mono (Index.mem l).2.1 (Index.less l).le).trans
      (s.size_leaf.trans_le s.graph.wire_size)
  have n : ‖2 * encode l + x‖ ≤ cost 675 :=
    (norm_add_le_max ..).trans (max_le
      (by simpa) ((norm_unitTime h).trans (one_le_cost _)))
  rw [tail, norm_mul]
  exact (mul_le_mul_of_nonneg_right n (norm_nonneg _)).trans_lt
    (by rw [norm_cpowN, norm_cpowN]; tfast)

private lemma offset_norm (l) (h : x ∈ unitTime) :
    ‖s.offset l x‖ ≤ ‖beat‖ :=
  (norm_add_le_max ..).trans (max_le (s.lift_norm _).le (s.tail_bound l h).le)

private lemma near (m : t ∈ (s.slot j).span) :
    t ∈ strip ∧ Active t := by
  apply s.cluster j.1.1
  rw [← (s.slot j).run_rev t, s.run, add_sub_cancel_left, norm_mul, norm_key, one_mul]
  exact s.offset_norm j.1 ((s.slot j).rev_unit.mpr m)

lemma slot_strip (j) : (s.slot j).span ⊆ strip := fun _ m => (s.near m).1

lemma active (m : t ∈ (s.slot j).span) : Active t := (s.near m).2

/-- Up to smaller error, the delay in a slot is
`key * lift`. -/
private lemma timing (m : t ∈ (s.slot j).span) :
    ‖t - s.C.time j.1.1 - key j.2 * s.lift j.1.1‖ < ‖beat‖ := by
  rw [← (s.slot j).run_rev t, s.run, add_sub_cancel_left, offset, mul_add, add_sub_cancel_left,
    norm_mul, norm_key, one_mul]
  exact s.tail_bound _ ((s.slot j).rev_unit.mpr m)

lemma slot_guard (m : t ∈ (s.slot j).span) :
    s.before j.1.1 + gap 697 < t ∧ t < s.after j.1.1 - gap 697 := by
  let d := s.lift j.1.1 / 16
  have l := s.lift_pos j.1.1
  have p : 0 ≤ d := div_nonneg l.le (by norm_num)
  have n : ‖beat‖ = ‖d‖ := by simp [d, s.lift_norm]
  have a := col_lt p ((s.timing m).trans_eq n)
  have b := col_lt p ((norm_neg _).trans_lt ((s.timing m).trans_eq n))
  have c : gap 697 < d := col_lt p (by rw [← n, norm_cpowN, norm_cpowN]; tfast)

  unfold d at a b c
  rw [before, after]
  constructor
  · linarith only [b, c, mul_le_mul_of_nonneg_right (key_sample j.2).1 l.le]
  · linarith only [a, c, l, mul_le_mul_of_nonneg_right (key_sample j.2).2 l.le]

/-! ### Disjointness -/

private lemma overlap {k : s.Slot}
    (u : t ∈ (s.slot j).span) (w : t ∈ (s.slot k).span) : ¬ s.C.Before j.1.1 k.1.1 := by
  intro e
  linarith only [(s.slot_guard w).1, (s.slot_guard u).2, s.order e,
    show 0 < gap 697 from cpowN_pos _]

lemma uniq {k : s.Slot} (u : t ∈ (s.slot j).span) (w : t ∈ (s.slot k).span) : j = k := by
  -- Same decision and stage.
  have a := s.overlap u w
  have b := s.overlap w u
  unfold Channel.Before at a b
  push Not at a b
  have T := le_antisymm b.1 a.1
  have S : s.lift j.1.1 = s.lift k.1.1 :=
    congrArg (· * beat) (le_antisymm (b.2 T.symm) (a.2 T))
  -- Same replay node (different keys would give delays separated
  -- at the beat scale).
  have K : j.2 = k.2 := by
    have e := s.timing u
    rw [T, S] at e
    have h := (norm_add_le_max ..).trans_lt
      (max_lt (s.timing w) ((norm_neg _).trans_lt e))
    rw [← sub_eq_add_neg, sub_sub_sub_cancel_left, ← sub_mul,
      norm_mul, s.lift_norm] at h
    exact key_gap (lt_of_not_ge (fun g =>
      h.not_ge (le_mul_of_one_le_left (norm_nonneg _) g)))
  -- Finally, same serial number.
  let x := (s.slot j).rev t
  let y := (s.slot k).rev t
  have e : (s.slot j).run x = (s.slot k).run y :=
    ((s.slot j).run_rev t).trans ((s.slot k).run_rev t).symm
  rw [s.run, s.run, center, center, T, K, offset, offset, S] at e
  have e := mul_right_cancel₀ (show tickSize ≠ 0 from (cpowN_pos _).ne')
    (add_left_cancel (mul_left_cancel₀ (key_pos _).ne' (add_left_cancel e)))
  have m : 0 ≤ x ∧ x ≤ 1 :=
    (uIcc_of_le (α := 𝓡) zero_le_one ▸ (s.slot j).rev_unit.mpr u : x ∈ Icc 0 1)
  have n : 0 ≤ y ∧ y ≤ 1 :=
    (uIcc_of_le (α := 𝓡) zero_le_one ▸ (s.slot k).rev_unit.mpr w : y ∈ Icc 0 1)
  exact Prod.ext (Function.LeftInverse.injective decode_encode
    (cInt_eq (Index.mem _).1 (Index.mem _).1 (abs_lt.mpr
      ⟨by linarith only [m, n, e], by linarith only [m, n, e]⟩))) K

/-! ### Index regularity -/

private lemma lift_var : Varies s.lift :=
  s.graph.stage_var.mul (.const beat)

lemma before_var : Varies s.before :=
  s.graph.time_var.add ((Varies.const _).mul s.lift_var)

lemma after_var : Varies s.after :=
  s.graph.time_var.add ((Varies.const _).mul s.lift_var)

lemma dawn_var : Varies (fun j => (s.slot j).dawn) :=
  have v : Varies (fun l => s.offset l 0) :=
    (s.lift_var.pull Change.id.fst).add
      ((((Varies.const _).mul .encode).add (.const 0)).mul (.const tickSize))
  (s.graph.time_var.pull Change.id.fst.fst).add
    ((key_var.pull Change.id.snd).mul (v.pull Change.id.fst))

lemma width_var : Varies (fun j => (s.slot j).width) :=
  depth_var.pull Change.id.snd

lemma width (j) : ‖(s.slot j).width‖ = peak (-1.05) := norm_depth j.2

lemma slot_store : Store unitTime (fun j => (s.slot j).run) :=
  s.dawn_var.store.add ((Store.const .id).mul s.width_var.store)

lemma store (l) : Store unitTime (s.whenOn l) :=
  s.slot_store.pull ((Change.const l).prod Change.id)

/-! ### Loops for invisibility -/

lemma slot_span (j) : (s.slot j).span ⊆ span :=
  (s.slot_strip j).trans strip_span

lemma within (j) : (s.slot j).span ⊆ s.b.U :=
  (s.slot_span j).trans s.venue.span

lemma run_mem (j) (hx : x ∈ unitTime) : (s.slot j).run x ∈ s.b.U :=
  s.within j ((s.slot j).run_span.mpr hx)

lemma strip_ok (s : Studio) : hand 16 ≤ finish - gap 611 :=
  have m := s.decision_strip (decode 0)
  m.1.trans m.2

/-- Loop on the decision strip. -/
def stripLoop : Loop where
  U := s.b.U
  a := hand 16
  b := finish - gap 611
  width := tempo
  openU := s.board.openU.isOpen
  ord := s.board.interval
  left := s.venue.span (strip_span (left_mem_Icc.mpr s.strip_ok))
  right := s.venue.span (strip_span (right_mem_Icc.mpr s.strip_ok))
  order := s.strip_ok
  pos := Real.exp_pos _

/-- Loop on a single slot. -/
def loop (j : s.Slot) : Loop :=
  { s.stripLoop with
    a := (s.slot j).dawn
    b := (s.slot j).dusk
    left := s.within j (s.slot j).dawn_mem
    right := s.within j (s.slot j).dusk_mem
    order := (s.slot j).lt.le }

/-- A guide is a slowly varying factor, on the whole decision strip. -/
abbrev Guide {E : Type} {E₀ : ℕ → Type} [Model E E₀] [NormedAddCommGroup E]
    [NormedSpace 𝓡 E] (f : 𝓡 → E) :=
  s.stripLoop.Soft f

lemma slot_soft {E : Type} {E₀ : ℕ → Type} [Model E E₀] [NormedAddCommGroup E]
    [NormedSpace 𝓡 E] {f : 𝓡 → E} (h : s.Guide f) (j) :
    (s.loop j).Soft f := by
  obtain ⟨r, A, w⟩ := h
  exact ⟨r, A, fun _ ht => w _ (s.slot_strip j ht)⟩

/-- Sampling a guide over repetitions, the lead is evaluation
at decision time. -/
lemma sample (l) {g : 𝓡 → 𝓡} (h : s.Guide g) (hx : x ∈ unitTime) :
    Sample (fun i => g (s.whenOn l i x)) (g (s.center l)) := by
  have c : s.center l ∈ strip := s.decision_strip _
  obtain ⟨f, a, e⟩ := h.continues c ((s.offset_norm l hx).trans_lt
    (show ‖beat‖ < tempo by rw [norm_cpowN]; tfast))
  refine ⟨f, a, funext (fun i => ?_), ?_⟩
  · have m := s.slot_strip _ ((s.slot (l, i)).run_span.mpr hx)
    rw [whenOn, s.run]
    rw [s.run] at m
    exact e _ (norm_key i).le m
  · simpa using e 0 (by simp) (by rw [zero_mul, add_zero]; exact c)

lemma intervalIntegral_dawn {E : Type} {E₀ : ℕ → Type} [Model E E₀] [NormedAddCommGroup E]
    [NormedSpace 𝓡 E] [ModelVectorSpace E E₀] {f : 𝓡 → E}
      (nf : NearlyInternalOn f s.b.U) (hx : x ∈ unitTime) :
    intervalIntegral (s.slot j).dawn ((s.slot j).run x) f =
    (s.slot j).width • intervalIntegral 0 x (fun t => f ((s.slot j).run t)) := by
  rw [← (s.slot j).run_zero]
  exact (intervalIntegral_affine (nf.mono (s.board.interval.uIcc_subset
    (s.run_mem j left_mem_uIcc) (s.run_mem j hx)))).symm

lemma beat_of_shape (j) {f} (hf : PulseShape f) :
    (s.loop j).Beat (fun t => f ((s.slot j).rev t)) := by
  have r : RegularOn (fun t => f ((s.slot j).rev t)) s.b.U :=
    hf.reg.after ((RegularOn.id.sub (.const _)).div (.const _) (fun _ _ => (s.slot j).pos.ne'))
  refine ⟨r, ?_⟩
  intro g h
  obtain ⟨F, a, e⟩ := h.continues (s.slot j).dawn_mem
    (show ‖(s.slot j).width‖ < tempo by rw [s.width]; tfast)
  have i := s.intervalIntegral_dawn (j := j) (h.reg.ni.smul r.ni) right_mem_uIcc
  simp only [Bell.run_one, Bell.rev_run] at i
  refine i.trans ?_
  rw [intervalIntegral_congr (show EqOn (fun t => g ((s.slot j).run t) • f t)
      (fun t => F t • f t) unitTime from fun t ht =>
        congrArg (· • f t) (e _ (norm_unitTime ht) ((s.slot j).run_span.mpr ht))),
    hf.blind a, smul_zero]

end Studio

end Pulse
end PressureFeedback.PressureLaw

end

end OAI.MathematicalPhysics.NavierStokes
