module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Pod.Kernel
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.SysBookTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Pod.PrismShape
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ExteriorJSysRollCall
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.FieldTransform
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Recovery.Story
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Soft.Handbook
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.DPrice

/-!
# Stage and catalog estimates for the kernel

The beat, ink and grade bookkeeping shared by the various raw
construction proofs; and the phase and wing cutoff for the
energy-current readout. The `Harvest` checks that the payments are
again supported on the allowed waves, and `Story` records equations
and trace identities needed in recovery.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Pod

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Classical
open scoped ZoomCalc.Tablet FastAdd ComplexConjugate

variable [Zoom] [Request] [Design] [Forecast]
variable {σ : Type} {s : Stage} {b : Book}
variable {w : ℝ} {r : Row b}
variable {d : Degree σ} {m : Ink b.Wave} {i : Beat} {e : ℤˣ}

/-! ## Stage costs -/

theorem Width.full (h : Width s w) : w ≤ s.fullWidth :=
  h.2.trans (by eprice [s.weight_pos])

theorem Width.tick (h : Width s w) (hi : s.Allows w i) : Soft.Tick s i :=
  hi.mono (h.2.trans (by eprice [s.weight_pos]))

theorem Width.mem_beats (h : Width s w) (hi : s.Allows w i) : i ∈ s.beats.set :=
  hi.mem_beats h.full

theorem Row.Valid.thread (hr : r.Valid s w) (i) : Prism.Thread s i (r.needle i) :=
  ⟨hr.high _, fun h => hr.width.tick (hr.needle _ h)⟩

theorem shelves_pos (s : Stage) : 0 < s.shelves := by eprice []

theorem shelves_lt_storeCap (s : Stage) : s.shelves < s.storeCap := by eprice []

theorem Live.short (h : Live s b m i) : m.card < s.storeCap :=
  h.ink.trans_lt (shelves_lt_storeCap s)

theorem Live.full (h : Live s b m i) : s.Allows s.fullWidth i :=
  h.tick.mono (by eprice [s.weight_pos])

theorem radius_dry (s : Stage) {p : Prop} (hp : p) (n : ℕ) :
    2.5 * s.w ≤ radius s p n ∧ radius s p n ≤ 3.5 * s.w := by
  rw [radius, ite_eq_left hp]
  have ho : 0 ≤ s.w := by eprice []
  have hu : 1 / ((n:ℝ) + 1) ≤ 1 := div_le_self (by norm_num) (by linarith)
  constructor <;> gcongr <;> linarith [show 0 ≤ 1 / ((n:ℝ) + 1) by positivity]

theorem radius_wet (s : Stage) {p : Prop} (hp : ¬p) (n : ℕ) :
    0.355 * s.w ≤ radius s p n ∧ radius s p n ≤ 0.356 * s.w := by
  rw [radius, ite_eq_right hp]
  have ho : 0 ≤ s.w := by eprice []
  have hu : 0.001 / ((n:ℝ) + 1) ≤ 0.001 := div_le_self (by norm_num) (by linarith)
  constructor <;> gcongr <;> linarith [show 0 ≤ 0.001 / ((n:ℝ) + 1) by positivity]

theorem radius_anti (s : Stage) (p : Prop) : StrictAnti (radius s p) := by
  intro m n h
  unfold radius
  have ho : 0 < s.w := by eprice []
  split <;> gcongr

theorem radius_le (s : Stage) {p q : Prop} (h : p → q) {m n : ℕ} (hle : m ≤ n) :
    radius s p n ≤ radius s q m := by
  obtain hiff | ⟨hp,hq⟩ : p = q ∨ (¬p ∧ q) := by simp; tauto
  · rw [hiff]; exact (radius_anti s q).antitone hle
  · exact (radius_wet s hp n).2.trans (le_trans (by eprice []) (radius_dry s hq m).1)

theorem radius_bounds (s : Stage) (p : Prop) (n : ℕ) :
    0.355 * s.w ≤ radius s p n ∧ radius s p n ≤ 3.5 * s.w :=
  ⟨(radius_wet s not_false n).1.trans (radius_le _ False.elim le_rfl),
    (radius_le _ (fun _ => trivial) le_rfl).trans (radius_dry s trivial n).2⟩

section
variable [Finite σ]

theorem lens_inner_le (s : Stage) {d' : Degree σ} (h : d < d') :
    (lens s d').inner ≤ (lens s d).rim :=
  radius_le s (fun g => g.smaller h.le) (MI.size_lt_size h)

theorem lens_valid (s : Stage) (d : Degree σ) : Lens.Valid s (lens s d) where
  width := le_trans (by eprice []) (radius_bounds s d.Dry _).1
  outer := le_trans (by eprice []) (radius_bounds s d.Dry _).1
  inner := (radius_bounds s d.Dry _).2.trans (by eprice [])
  widen := radius_anti s d.Dry (Nat.lt_succ_self _)

theorem Canvas.live {A B : Type} [Zero A] [Arcs A] [Reps A B] [SMul KC A]
    {f : Ink b.Wave → Beat → K4 → A}
    (h : Canvas s r w e d f) (hw : Width s w) (hd : d.size ≤ s.shelves) (ne : f m i ≠ 0) :
    Live s b m i :=
  ⟨(h.stock _ _ ne).count.card_le.trans hd, (h.cane _ _).sector ne,
    hw.tick (h.stock _ _ ne).allows⟩

theorem Plate.tine {f : Ink b.Wave → Beat → MF}
    (h : Plate s r w e d f) (hw : Width s w) (hd : d.size ≤ s.shelves) (m i) :
    Tine s b m i (f m i) :=
  ⟨h.cane m i, h.sym m i, h.uniform m i, h.live hw hd⟩

end

/-! ## Prescriptions -/

theorem live_atom (hi : Soft.Tick s i) (a : Atom b) : Live s b {a} i :=
  ⟨by rw [Multiset.card_singleton]; exact shelves_pos s, .singleton _, hi⟩

section
variable [BookTheory]

theorem atom_hard (hs : s.Valid) (hb : b.Valid s) (a : Atom b) : ¬SoftInk b {a} := by
  rw [SoftInk, b.charge_singleton]; exact (hb.laws hs).axial_letter a

theorem Live.slot_still (h : Live s b m i) (hs : s.Valid) (hb : b.Valid s) (hi : i.1 = 0) :
    slot s b m i = (slot s b m 0).map fun p => (p.1, p.2 + i) := by
  simpa only [sub_zero, slot, freq] using
    (hb.laws hs).slot_slow h.short h.sector .zero h.full hi.symm

theorem Live.reader_still (h : Live s b m i) (hs : s.Valid) (hb : b.Valid s) (hi : i.1 = 0) :
    reader s b m i = reader s b m 0 := by
  unfold reader
  rw [h.slot_still hs hb hi]
  cases slot s b m 0 <;> rfl

theorem atom_slot (hs : s.Valid) (hb : b.Valid s) (a : Atom b)
    (hi : Soft.Tick s i) (h : i.1 = 0) :
    slot s b {a} i = some (a,i) := by
  rw [(live_atom hi a).slot_still hs hb h]
  have : freq s b {a} 0 = b.letterFreq a := by
    rw [freq, s.sound_zero, b.charge_singleton]
    exact add_zero _
  simp [slot, this, (hb.laws hs).slot_letter]

end

theorem Row.Valid.strike_slot [BookTheory] (hr : r.Valid s w) (hs : s.Valid) (hb : b.Valid s)
    {a} (hne : r.strike a i ≠ 0) : slot s b {a} i = some (a,i) :=
  atom_slot hs hb a (hr.width.tick (hr.strike _ _ hne).1) (hr.strike _ _ hne).2

theorem Row.Valid.strike_inventory (hr : r.Valid s w) {a} (hne : r.strike a i ≠ 0) :
    Inventory s r w (b.side a.2) (toll b a : Degree σ) {a} i where
  count := .strike a
  allows := (hr.strike _ _ hne).1
  slow _ _ := (hr.strike _ _ hne).2
  dc _ dc := dc.strike _ _ hne
  venue _ := by simp [toll, Degree.ofToken, MI.basis]
  side _ :=
    { atom := by simp
      pace := by simp [toll, Degree.ofToken, MI.basis]
      reset := by simp [toll, Degree.ofToken, MI.basis] }

variable {R : Drive s b}

theorem Drive.goal_witness (h : R.goal e d m i ≠ 0) :
    ∃ a, m = {a} ∧ d = toll b a ∧ e = b.side a.2 ∧ R.row.strike a i ≠ 0 := by
  rcases R.goal_cases e d m with h₀ | ⟨a,h₁,h₂,h₃,h₄⟩
  · exact (h (by rw [h₀]; rfl)).elim
  · exact ⟨a,h₁,h₂,h₃, by rwa [← h₄]⟩

theorem Drive.Valid.goal_inventory (hr : R.Valid w) (h : R.goal e d m i ≠ 0) :
    Inventory s R.row w e d m i := by
  obtain ⟨a,rfl,rfl,rfl,ha⟩ := goal_witness h
  exact hr.row.strike_inventory ha

theorem Drive.Valid.goal_entry [BookTheory] (hr : R.Valid w) (h : R.goal e d m i ≠ 0) :
    Live s b m i ∧ ¬SoftInk b m ∧ slot s b m i ≠ none := by
  obtain ⟨a,rfl,rfl,rfl,ha⟩ := goal_witness h
  exact ⟨live_atom (hr.row.width.tick (hr.row.strike _ _ ha).1) a, atom_hard hr.stage hr.book a,
    by rw [hr.row.strike_slot hr.stage hr.book ha]; simp⟩

/-! ## Velocity support -/

theorem Drive.velocity_witness (h : R.velocity e m i ≠ 0) :
    ∃ a ∈ m, b.side a.2 = e ∧ R.row.pace a.2 i ≠ 0 := by
  by_contra! k
  apply h
  rw [velocity, Word.dot_word]
  apply Multiset.sum_eq_zero
  intro _ hz
  obtain ⟨a,ha,rfl⟩ := Multiset.mem_map.mp hz
  split
  · next h => rw [k a ha h, smul_zero]
  · rw [smul_zero]

theorem Drive.Valid.velocity_support (hr : R.Valid w) (h : R.velocity e m i ≠ 0) :
    s.Allows w i ∧ i.1 = 0 ∧ (R.row.DC → i = 0) ∧ (∃ a ∈ m, b.side a.2 = e) := by
  obtain ⟨a,h₁,h₂,h₃⟩ := velocity_witness h
  exact ⟨(hr.row.pace _ _ h₃).1, (hr.row.pace _ _ h₃).2, (·.pace _ _ h₃), a,h₁,h₂⟩

theorem Drive.Valid.velocity_stock (hr : R.Valid w) (h : R.velocity e m i ≠ 0) :
    Stock s R.row w (Degree.ofToken (.pace e) : Degree σ) 0 i where
  count := .token _ (by simp)
  allows := (hr.velocity_support h).1
  slow _ _ := (hr.velocity_support h).2.1
  dc _ := (hr.velocity_support h).2.2.1
  venue _ := MI.basis_ne (by simp)

/-! ## Lifts -/

theorem Drive.goal_sum (R : Drive s b) (e) (d : Degree σ) (m i) :
    R.goal e d m i =
      (m.map fun a =>
        if m = {a} ∧ d = toll b a ∧ e = b.side a.2 then R.row.strike a i else 0).sum := by
  unfold goal
  cases h : prescriber b e d m with
  | none =>
    symm; apply Multiset.sum_eq_zero
    intro _ hz
    obtain ⟨a,ha,rfl⟩ := Multiset.mem_map.mp hz
    rw [ite_eq_right]
    intro k
    simpa [h] using prescriber_some.mpr k
  | some a =>
    obtain ⟨rfl,rfl,rfl⟩ := prescriber_some.mp h
    simp

open ZoomCalc.LiftsOn

theorem Drive.Valid.lifts_goal (hr : R.Valid w) (e) (d : Degree σ) :
    Lifts (Function.uncurry (R.goal e d)) := by
  change Lifts (fun z : Ink b.Wave × Beat => R.goal e d z.1 z.2)
  simp only [goal_sum]
  exact .ms_sum (.fst .id) (.if_then_else
    (.and (.eq (.fst (.fst .id)) (.ms_singleton (.snd .id))) (.and
      (.standard (.post (.snd (.snd .id)) hr.book.lifts_weight)
        (fun w => d = Degree.ofToken (.wave w)))
      (.eq (.const _) (.post (.snd (.snd .id)) hr.book.lifts_side))))
    (.post (.pair (.snd .id) (.snd (.fst .id))) hr.row.lifts_strike)
    (.const _))

theorem Drive.Valid.lifts_velocity (hr : R.Valid w) (e) :
    Lifts (Function.uncurry (R.velocity e)) :=
  .word_dot (.ink_word (.fst .id)) (.if_then_else
    (.eq (.post (.snd .id) hr.book.lifts_side) (.const _))
    (.post (.pair (.snd .id) (.snd (.fst .id))) hr.row.lifts_pace)
    (.const _))

omit [Zoom] [Request] [Design] [Forecast] in
private theorem lifts_option {A U B T : Type} [Reps A U] [Reps B T] (x : B)
    {f : A → B} (hf : Lifts f) :
    Lifts (fun a => Option.elim a x f) := by
  refine ⟨fun z => Option.elim z (rep x) hf.model, ?_⟩
  intro a _ y hy
  cases a with
  | none =>
    exact (Reads.rep x).congr ((reads_none_iff.mp hy).mono fun e => by rw [e]; rfl)
  | some a =>
    obtain ⟨u,hu,e⟩ := reads_some_iff.mp hy
    exact (hf.models trivial hu).congr (e.mono fun k => by rw [k]; rfl)

section
variable [BookTheory]

theorem lifts_slot (hs : s.Valid) (hb : b.Valid s) :
    Lifts (Function.uncurry (slot s b)) :=
  (hb.laws hs).lifts_slot.comp
    (.add (.post (.ink_word (.fst .id)) hb.lifts_charge)
      (.pair (s.lifts_sound (.snd .id)) (.const _)))
    (fun _ _ => (hb.laws hs).charge_sound_mesh _ _)

theorem lifts_reader (hs : s.Valid) (hb : b.Valid s) :
    Lifts (Function.uncurry (reader s b)) :=
  ((lifts_slot hs hb).post
    (lifts_option 1 (.post (.snd (.fst .id)) hb.lifts_side))).congr (by
      intro z _
      simp only [Function.uncurry, reader]
      cases slot s b _ _ <;> rfl)

theorem Engine.lifts_sec [Finite σ] {R : Engine σ s b} (hs : s.Valid) (hb : b.Valid s)
    (h : ∀ e, Lifts (fun z : Ink b.Wave × Beat => (R.casted e d z.1 z.2).2)) (n) :
    Lifts (Function.uncurry (R.solve n |>.sec d)) :=
  (if_then_else ((lifts_reader hs hb).eq (.const 1)) (h 1) (h (-1))).congr (by
    intro z _
    change _ = (R.casted (reader s b z.1 z.2) d z.1 z.2).2
    simp only [Function.uncurry]
    rcases Int.units_eq_one_or (reader s b z.1 z.2) with he | he <;> simp [he])

end

/-! ## Pulse at beat frequency -/

section
variable (s : Stage) (i j : Beat) (X : K4)

theorem lifts_pulse : Lifts (Function.uncurry (pulse s)) :=
  .phase (.mul (s.lifts_sound (.fst .id)) (.post (.snd .id) s.frame.reg_t.lifts))

theorem price_pulse : Price 0 (pulse s i X) := .phase _

theorem flo_pulse :
    Flo (s.frame.lab (s.sound i,0)) (pulse s i) :=
  s.frame.flo_phase _

theorem pulse_zero : pulse s 0 X = 1 := by simp [pulse, s.sound_zero]

theorem pulse_add : pulse s (i+j) X = pulse s i X * pulse s j X := by
  simp only [pulse, s.sound_add, add_mul, KC.phase_add]

theorem pulse_neg : pulse s (-i) X = conj (pulse s i X) := by
  simp only [pulse, s.sound_neg, neg_mul, KC.conj_phase]

theorem pulse_rev : pulse s i (rev X) = pulse s (-i) X := by
  rw [pulse, pulse, s.frame.t_rev, s.sound_neg, neg_mul, mul_neg]

private theorem dt_axis (k : Fin 4) : s.frame.t (Pi.single k 1) = dt s k := by
  simp only [Frame.t, Pi.single_apply, dt, Stage.frame, eq_comm (b := k)]
  split_ifs <;> simp_all

theorem D_pulse [ElemTheory] (k) :
    Cal.D k (pulse s i) X =
      dt s k * KC.I * (s.sound i * pulse s i X) := by
  refine (HasDifZ.id.linear (s.sound i • s.frame.tLin)).phase.difZ.trans ?_
  change pulse s i X * KC.I * ↑(s.sound i * s.frame.t (Pi.single k 1)) = _
  rw [dt_axis, KC.ofK_mul]
  ring

end

theorem price_dt (hs : s.Valid) (k : Fin 4) : Price (-s.fy s.geom) (dt s k) := by
  unfold dt
  split
  · exact ((Price.mon (s.fy _)).mul hs.frame.drift.ct_price).mono (by eprice [s.weight_pos])
  · split
    · exact hs.frame.drift.τ_price
    · exact .zero

theorem uniform_phase [ElemTheory] (hs : s.Valid) {z : K} {w p : ℝ} (hz : Price p z)
    (hw : s.fy s.geom - p ≤ w) :
    UniformZ w (fun X => KC.phase (z * s.frame.t X)) := by
  let l := z • s.frame.tLin
  refine ⟨(s.frame.reg_phase z).lifts, fun X =>
    (hol_phase (l X)).comp (.linear .id l) ?_⟩
  intro Y hY
  change High w (Y-X) at hY
  change High 0 (l Y - l X)
  rw [← map_sub]
  have ht : High (-s.fy s.geom + w) (s.frame.t (Y-X)) :=
    .add ((price_dt hs 0).mul_high (hY.apply 0))
         ((price_dt hs 3).mul_high (hY.apply 3))
  exact (hz.mul_high ht).mono (by linarith)

theorem uniform_pulse [ElemTheory] (hs : s.Valid) (hi : i ∈ s.beats.set) :
    UniformZ (era s) (pulse s i) :=
  uniform_phase hs (hs.price_sound (Stage.price_mem_beats hi)) (by eprice [s.weight_pos])

/-! ## Paved averages in families -/

section
omit [Request] [Design] [Forecast]

variable {A S : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
  [Reps A S] [AddCommGroup S] [Module ℝ S] [RepsCart A S]
variable {B T : Type} [Reps B T] {U : Set B}
variable {p : ℝ} {f : B → K4 → A}
variable [IntegrationTheory]

omit [Module K A] [Prices A] [Arcs A] [Cart A] [Reps A S] [AddCommGroup S] [Module ℝ S]
  [RepsCart A S] [Reps B T] in
private theorem radial_compact (hf : ∀ a ∈ U, ∀ X, f a X ≠ 0 → Price p (X 2)) :
    ∃ u : Set K, CompactZ u ∧ ∀ a ∈ U, ∀ X, f a X ≠ 0 → X 2 ∈ u := by
  have h : Short (fun X (a : U) => f a X) := by
    refine ⟨p, fun X hne => ?_⟩
    by_contra g
    exact hne (funext fun a => of_not_not (mt (hf a a.2 X) g))
  obtain ⟨u, hc, hs⟩ := h.compact
  exact ⟨u, hc, fun a ha X hne => hs X fun h0 => hne (congrFun h0 ⟨a,ha⟩)⟩

variable [GenericTheory]

private theorem liftsOn_nint (hl : LiftsOn (Function.uncurry f) (U ×ˢ Set.univ))
    (hf : ∀ a ∈ U, ∀ X, f a X ≠ 0 → Price p (X 2)) :
    LiftsOn (fun z : B × K => nint (f z.1) (2*K.pi*z.2)) (U ×ˢ unitZ.set) := by
  obtain ⟨u, hc, hs⟩ := radial_compact hf
  exact .integralZ
    (hl.comp (.pair (.fst (.fst .id))
      (liftsOn_section (.snd .id) (.mul (.const _) (.snd (.fst .id)))))
      (fun _ h => ⟨h.1.1, trivial⟩))
    ⟨u, hc, Set.subset_univ _, fun _ h _ _ hx => hs _ h.1 _ hx⟩

theorem liftsOn_pave (hl : LiftsOn (Function.uncurry f) (U ×ˢ Set.univ))
    (hf : ∀ a ∈ U, ∀ X, f a X ≠ 0 → Price p (X 2)) :
    LiftsOn (fun a => pave (f a)) U :=
  .integralZ_finite (liftsOn_nint hl hf)

theorem integralZ_pave {μ : MeasureZ B} [μ.Finite]
    (hl : LiftsOn (Function.uncurry f) (μ.set ×ˢ Set.univ))
    (hf : ∀ a ∈ μ.set, ∀ X, f a X ≠ 0 → Price p (X 2)) :
    (∫ᶻ a, pave (f a) ∂μ) = pave (fun X => ∫ᶻ a, f a X ∂μ) := by
  unfold pave
  refine (integralZ_swap_finite
    (f := fun a s => nint (f a) (2*K.pi*s)) (liftsOn_nint hl hf)).trans ?_
  apply integralZ_congr
  intro s _
  obtain ⟨u, hc, hs⟩ := radial_compact hf
  exact integralZ_swap (f := fun a x => f a (section4 x (2*K.pi*s)))
    (hl.comp (.pair (.fst .id) (liftsOn_section (.snd .id) (.const _)))
      (fun _ h => ⟨h.1, trivial⟩))
    (SupportFamilyZ.uncurry_of_compact
      ⟨u, hc, Set.subset_univ _, fun _ h _ _ hx => hs _ h _ hx⟩ μ.compact_set)

end

/-! ## Readout of wing moments -/

namespace Drive

/-- Integrand for one moment. -/
def chirp (s : Stage) (i : Beat) (e : ℤˣ) (X : K4) (v : Fin 4 → KC) :=
  pulse s (-i) X *
    ((s.α * s.ct) • (wing s e (X 2) • v 0) + s.τ • (wing s e (X 2) • v 3))

def chirpLin (s : Stage) (i : Beat) (e : ℤˣ) (X : K4) : (Fin 4 → KC) →ₗ[KC] KC where
  toFun := chirp s i e X
  map_add' := by
    intro v u
    simp only [chirp, Pi.add_apply, smul_add]
    rw [add_add_add_comm, mul_add]
  map_smul' := by
    intro c v
    simp only [chirp, Pi.smul_apply, smul_comm (_ : K) c, ← smul_add]
    exact mul_left_comm _ _ _

/-- Wing measurement in this cell. -/
def meter (s : Stage) (b : Book) (m : Ink b.Wave) (i : Beat)
    (θ : ℤˣ → K4 → Fin 4 → KC) :=
  if b.Clear m ∧ (tone b m i).1 = 0 then
    ∑ e, pave (fun X => chirp s (tone b m i) e X (θ e X))
  else 0

theorem ww_meter (s : Stage) (θ : Rack σ b (K4 → Fin 4 → KC)) (d m i) :
    ww s θ d m i = meter s b m i (fun e => θ e d m i) := rfl

def meterLin (s : Stage) (b : Book) (m : Ink b.Wave) (i : Beat) :
    (ℤˣ → K4 → Fin 4 → KC) →ₗ[KC] KC where
  toFun := meter s b m i
  map_add' := by
    intro θ φ
    unfold meter
    split
    · rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [← pave_add]
      exact congrArg pave (funext fun X => map_add (chirpLin ..) _ _)
    · simp
  map_smul' := by
    intro c θ
    unfold meter
    split
    · rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [← pave_smul]
      exact congrArg pave (funext fun X => map_smul (chirpLin ..) _ _)
    · simp

theorem meter_cases {θ} (hne : meter s b m i θ ≠ 0) :
    b.Clear m ∧ (tone b m i).1 = 0 ∧ ∃ e, θ e ≠ 0 := by
  have ne : θ ≠ 0 := fun h => hne (h ▸ map_zero (meterLin ..))
  unfold meter at hne
  split at hne
  · next h =>
    refine ⟨h.1, h.2, ?_⟩
    by_contra! k
    exact ne (funext k)
  · exact (hne rfl).elim

end Drive

theorem wing_support {x} (h : wing s e x ≠ 0) : Price (-s.pitchR) x := by
  obtain ⟨lo,hi⟩ := Recovery.wing_bounds h
  have j : Price (-s.pitchR) ((e:ℤ) * x) := by
    apply Price.of_le _ ((mon_pos _).trans lo).le hi.le
    rw [two_mul]
    exact .add (.mon _) (.mon _)
  rcases Int.units_eq_one_or e with rfl|rfl <;> simpa using j

theorem wing_core {X : K4} (h : wing s e (X 2) ≠ 0) : X ∈ Soft.core s :=
  (wing_support h).mono (by eprice [s.weight_pos])

namespace Drive

variable {X : K4} {v : Fin 4 → KC} {p : ℝ}

theorem chirp_wing (h : chirp s i e X v ≠ 0) : wing s e (X 2) ≠ 0 :=
  fun k => h (by simp [chirp, k])

theorem chirp_support (h : chirp s i e X v ≠ 0) : Price (-s.pitchR) (X 2) :=
  wing_support (chirp_wing h)

theorem price_chirp (hs : s.Valid) (hv : X ∈ Soft.core s → Price p v) :
    Price (-s.fy s.geom + p) (chirp s i e X v) := by
  by_cases h : chirp s i e X v = 0
  · exact h ▸ Price.zero
  have u (k) : Price p (wing s e (X 2) • v k) := by
    rw [← zero_add p]
    exact (Recovery.price_wing ..).smul ((hv (wing_core (chirp_wing h))).apply k)
  rw [← zero_add (-s.fy s.geom + p)]
  exact (price_pulse ..).mul (.add ((price_dt hs 0).smul (u 0)) ((price_dt hs 3).smul (u 3)))

section

variable {A S : Type} [Reps A S] {U : Set A}

theorem liftsOn_chirp (s : Stage) {i : A → Beat} {X : A → K4} {v : A → Fin 4 → KC}
    (hi : LiftsOn i U) (hx : LiftsOn X U) (hv : LiftsOn v U) (e : ℤˣ) :
    LiftsOn (fun a => chirp s (i a) e (X a) (v a)) U := by
  have hw := (hx.apply 2).post (Recovery.lifts_wing s e)
  exact ((hi.neg.pair hx).post (lifts_pulse s)).mul
    (.add (.smul (.const _) (hw.smul (hv.apply 0))) (.smul (.const _) (hw.smul (hv.apply 3))))

variable [IntegrationTheory] [GenericTheory]

theorem liftsOn_meter (hs : s.Valid) (hb : b.Valid s)
    {m : A → Ink b.Wave} {i : A → Beat} {θ : A → ℤˣ → K4 → Fin 4 → KC}
    (hm : LiftsOn m U) (hi : LiftsOn i U)
    (hl : ∀ e, LiftsOn (fun z => θ z.1 e z.2) (U ×ˢ Set.univ)) :
    LiftsOn (fun a => meter s b (m a) (i a) (θ a)) U := by
  have ht : LiftsOn (fun a => tone b (m a) (i a)) U :=
    hi.add (hm.post (hb.lifts_cue hs))
  refine if_then_else ((hm.post hb.lifts_clear).and (ht.fst.eq (.const _))) ?_ (.const _)
  apply LiftsOn.sum
  intro e _
  exact liftsOn_pave
    (liftsOn_chirp s (ht.comp (.fst .id) (fun _ h => h.1)) (.snd .id) (hl e) e)
    (fun _ _ _ => chirp_support)

end

variable [IntegrationTheory] [GenericTheory]

theorem meter_fee (hs : s.Valid) {θ : ℤˣ → K4 → Fin 4 → KC} (hl : ∀ e, Lifts (θ e))
    (hp : ∀ e, ∀ X ∈ Soft.core s, Price p (θ e X)) :
    Price (p - discount s / 1000000) (meter s b m i θ) := by
  unfold meter
  split
  · refine .sum (fun e _ => ?_)
    exact (price_pave
      (liftsOn_chirp s (.const _) .id (hl e) e)
      (fun _ => price_chirp hs (hp _ _))
      (fun _ => chirp_support)).mono (by eprice [s.weight_pos])
  · exact .zero

theorem ww_fee (hs : s.Valid) {θ : Rack σ b (K4 → Fin 4 → KC)}
    (hl : ∀ e, Lifts (θ e d m i))
    (hp : ∀ e, ∀ X ∈ Soft.core s, Price p (θ e d m i X)) :
    Price (p - discount s / 1000000) (ww s θ d m i) :=
  meter_fee hs hl hp

theorem ww_sub_fee (hs : s.Valid) {θ φ : Rack σ b (K4 → Fin 4 → KC)}
    (hl : ∀ e, Lifts (θ e d m i - φ e d m i))
    (hp : ∀ e, ∀ X ∈ Soft.core s, Price p (θ e d m i X - φ e d m i X)) :
    Price (p - discount s / 1000000) (ww s θ d m i - ww s φ d m i) := by
  change Price _ (meterLin s b m i (fun e => θ e d m i) -
    meterLin s b m i (fun e => φ e d m i))
  rw [← map_sub]
  exact meter_fee hs hl hp

end Drive

/-! ## Addition of ink and grade -/

section
variable {d' : Degree σ} {m' : Ink b.Wave} {i' : Beat}

omit [Request] [Design] [Forecast] in
theorem Private.add (h : Private b e d m) (h' : Private b e d' m') :
    Private b e (d+d') (m+m') where
  atom a ha := (Multiset.mem_add.mp ha).elim (h.atom a) (h'.atom a)
  pace f hp := by
    by_cases hd : d.grade (.pace f) = 0
    · rw [Degree.grade_add, Pi.add_apply, hd, zero_add] at hp
      obtain ⟨he, hm⟩ := h'.pace _ hp
      exact ⟨he, by simp [hm]⟩
    · obtain ⟨he, hm⟩ := h.pace _ hd
      exact ⟨he, by simp [hm]⟩
  reset hr := by
    by_cases hd : d.grade .reset = 0
    · rw [Degree.grade_add, Pi.add_apply, hd, zero_add] at hr
      exact h'.reset hr
    exact h.reset hd

theorem Stock.add (h : Stock s r w d m i) (h' : Stock s r w d' m' i') :
    Stock s r w (d+d') (m+m') (i+i') where
  count := h.count.add h'.count
  allows := h.allows.add h'.allows
  slow hd hs := by
    rw [Prod.fst_add,
      h.slow (hd.smaller le_self_add) (hs.imp_left (·.smaller le_self_add)),
      h'.slow (hd.smaller le_add_self) (hs.imp_left (·.smaller le_add_self)),
      add_zero]
  dc hd hr := by rw [h.dc (hd.smaller le_self_add) hr, h'.dc (hd.smaller le_add_self) hr, add_zero]
  venue hd := by
    rw [Degree.grade_add, Pi.add_apply, h.venue (hd.smaller le_self_add),
      h'.venue (hd.smaller le_add_self), add_zero]

theorem Inventory.add (h : Inventory s r w e d m i) (h' : Inventory s r w e d' m' i') :
    Inventory s r w e (d+d') (m+m') (i+i') :=
  ⟨h.toStock.add h'.toStock,
    fun hd => (h.side (hd.smaller le_self_add)).add (h'.side (hd.smaller le_add_self))⟩

theorem Inventory.fruit (h : Inventory s r w e d m i) (ne : d ≠ 0) (hc : b.Clear m) :
    Fruit s r w d m i :=
  ⟨h.toStock, (fun hd => ⟨e,h.side hd⟩), ne, hc⟩

end

/-- With an atom completing a clear slow reading, the complementary
ink has the slot of the conjugate atom. -/
theorem slot_complement [BookTheory] (hs : s.Valid) (hb : b.Valid s)
    (hi : s.Allows s.fullWidth i) {a : Atom b}
    (hc : b.Clear (m + {a})) (ht : (tone b (m + {a}) i).1 = 0) :
    slot s b m i = some (b.twin a, tone b (m + {a}) i) := by
  have hu : s.Allows s.fullWidth (tone b (m + {a}) i) :=
    hi.add ((hb.allows_cue _).mono (by eprice [s.weight_pos]))
  refine (hb.laws hs).slot_eq_some.mpr ⟨ht, hu.1, hu.mem_beats le_rfl, ?_⟩
  have ha : b.letterFreq (b.twin a) = -b.letterFreq a := by
    simp [Book.twin, Book.letterFreq]
  apply add_left_cancel (a := b.letterFreq a)
  rw [ha, add_neg_cancel_left, freq, ← add_assoc, add_comm (b.letterFreq a),
    ← b.charge_singleton a, ← b.charge_add, ← Ink.word_add, hb.charge_of_clear hc,
    tone, s.sound_add]
  simp [add_comm]

/-! ## Harvest

All raw measurements are again supported in the allowed frequencies,
with the right counts. For secular payments, there is a one-degree
delay: they see a slot reading at the complementary ink.
-/

omit [Zoom] [Request] [Design] [Forecast] in
private theorem lifts_vary {A S B T C : Type} [Reps A S] [Reps B T] [Reps C C]
    [StandardZ C] {U : Set A} {k : A → C} {f : C → A → B}
    (hk : LiftsOn k U) (hf : ∀ c, LiftsOn (f c) U) :
    LiftsOn (fun a => f (k a) a) U :=
  ⟨fun x => (hf (hk.model x)).model x, fun a ha _ hx =>
    ((hf (k a)).models ha hx).congr
      ((hk.models ha hx).ev_standard.mono fun h => by rw [← h])⟩

theorem Drive.Valid.lifts_pay [GenericTheory] (hr : R.Valid w)
    {sec : Shelf σ b KC} (hl : ∀ k ≤ d, Lifts (Function.uncurry (sec k))) :
    Lifts (fun z : Ink b.Wave × Beat × Atom b => R.pay sec z.2.2 d z.1 z.2.1) := by
  let A := Ink b.Wave × Beat × Atom b
  let m : A → _ := Prod.fst
  let i : A → _ := fun z => z.2.1
  let a : A → _ := fun z => z.2.2
  have hm : Lifts m := .fst .id
  have hi : Lifts i := .fst (.snd .id)
  have ha : Lifts a := .snd (.snd .id)
  have hk := ha.snd.post hr.book.lifts_weight
  have ht := hi.add (hm.post (hr.book.lifts_cue hr.stage))
  refine .if_then_else ((hm.ms_mem ha).and
    ((hk.standard (fun k => Degree.ofToken (.wave k) ≤ d)).and
      ((hm.post hr.book.lifts_clear).and (ht.fst.eq (.const _))))) ?_ (.const _)
  apply integralZ_finite
  apply mul (.post (.pair (.post (.fst .id) ha) (.snd .id)) hr.row.lifts_strike)
  exact lifts_vary (f := fun k z => sec (d - Degree.ofToken (.wave k))
      (m z.1 - {a z.1}) (i z.1 - z.2))
    (.post (.fst .id) hk)
    (fun _ => .post
      (.pair (.post (.fst .id) (hm.ms_sub ha.ms_singleton))
        (.sub (.post (.fst .id) hi) (.snd .id)))
      (hl _ tsub_le_self))

theorem Prism.Valid.bark [BarkTheory] {π : Prism s b} (h : π.Valid) : b.Bark s :=
  BarkTheory.cane h.stage h.book

theorem Canvas.rows {A B : Type} [Zero A] [Arcs A] [Reps A B] [SMul KC A]
    {f : Ink b.Wave → Beat → K4 → A} (h : Canvas s r w e d f) :
    Soft.Rows (Function.uncurry f) Set.univ :=
  h.lifts.comp (.pair (.fst (.fst .id)) (.pair (.snd (.fst .id)) (.snd .id)))
    (Set.mapsTo_univ ..)

namespace Engine

variable [Finite σ] {R : Engine σ s b} {n : ℕ}

theorem casted_eq (R : Engine σ s b) (e d m i) :
    R.casted e d m i = R.cast (lens s d) e m i (R.source e d m i) (R.goal e d m i) := rfl

section
variable [PrismTheory]

omit [PrismTheory] [Request] [Design] [Forecast] in
-- Wrapping both projections lets us align the cast arguments
-- before reduction.
private def CastRows {A T : Type} [Reps A T] (f : A → MF × KC) :=
  Soft.Rows (fun x => (f x).1) Set.univ ∧ Lifts (fun x => (f x).2)

omit [PrismTheory] in
private theorem castRows {π : Prism s b} {L} (C : Prism.CastLaw π L)
    (e) {A T : Type} [Reps A T]
    {m : A → Ink b.Wave} {i : A → Beat} {f : A → MF} {a : A → KC}
    (hm : Lifts m) (hi : Lifts i) (hf : Soft.Rows f Set.univ) (ha : Lifts a)
    (he : ∀ x, Entry s b L (m x) (i x) (f x) (a x)) :
    CastRows (fun x => π.cast L e (m x) (i x) (f x) (a x)) :=
  C.rows_cast e hm hi hf ha (fun x _ => he x)

theorem Step.lifts_casted (h : R.Step w d) (hr : R.Valid w) (e) :
    Soft.Rows (fun z : Ink b.Wave × Beat => (R.casted e d z.1 z.2).1) Set.univ ∧
    Lifts (fun z : Ink b.Wave × Beat => (R.casted e d z.1 z.2).2) := by
  change CastRows (fun z : Ink b.Wave × Beat => R.casted e d z.1 z.2)
  exact castRows (hr.laws.casting (lens_valid s d)) e
    (.fst .id) (.snd .id) (h.source e).rows (hr.lifts_goal e d) (fun _ => h.entry _ _ _)

theorem Step.lifts_sec [BookTheory] (h : R.Step w d) (hr : R.Valid w) (n) :
    Lifts (Function.uncurry (R.solve n |>.sec d)) :=
  Engine.lifts_sec hr.stage hr.book (fun e => (h.lifts_casted hr e).2) n

end

/-- Recurrence facts sufficient for reading the measurements here. -/
structure Ripe (R : Engine σ s b) (w : ℝ) (n : ℕ) (d : Degree σ) : Prop where
  valid : R.Valid w
  size : d.size ≤ s.shelves
  cut : R.Cut w (R.run n)
  step (k) : k ≤ d → R.Step w k
  theta (l e) : Rot s b l → Canvas s R.row w e d ((R.solve n).theta l e d)
  zero (l e) : d = 0 → Rot s b l → (R.solve n).theta l e d = 0
  lifts (l : b.Wave → b.Wave → K) (e) : Lifts (Function.uncurry l) →
    (∀ i, Rot s b (l i)) →
    Lifts (fun z : b.Wave × Ink b.Wave × Beat × K4 =>
      (R.solve n).theta (l z.1) e d z.2.1 z.2.2.1 z.2.2.2)

theorem solve_jump (R : Engine σ s b) (n d m i) :
    (R.solve n).jump d m i = if b.Clear m then
      R.mark m i (R.run n 1 d m i - R.run n (-1) d m i) else 0 := rfl

theorem solve_meter (R : Engine σ s b) (n d m i l) :
    (R.solve n).ww d m i l =
      Drive.meter s b m i (fun e => (R.solve n).theta l e d m i) := rfl

theorem Cut.diff_tine [BarkTheory] {g} (h : R.Cut w g) (hr : R.Valid w)
    (hd : d.size ≤ s.shelves) (m i) :
    Tine s b m i (g 1 d m i - g (-1) d m i) :=
  .sub hr.bark ((h.fine _ _).tine hr.row.width hd _ _)
    ((h.fine _ _).tine hr.row.width hd _ _)

namespace Ripe
variable (h : R.Ripe w n d)
include h

theorem pay_sound [BookTheory] {a} (hne : (R.solve n).pay d m i a ≠ 0) :
    Fruit s R.row w d m i ∧ a ∈ m ∧ (tone b m i).1 = 0 := by
  change R.pay R.wardSlot a d m i ≠ 0 at hne
  obtain ⟨k,m',j,rfl,rfl,hc,ht,hj,hsec⟩ := R.pay_level hne
  have h₁ := h.valid.row.strike_inventory (σ := σ) hj
  have h₂ := (h.step k le_self_add).residual (reader s b m' (i-j)) m' (i-j) hsec
  have u : (tone b (m' + {a}) (i-j)).1 = 0 := by
    simpa [tone, (h.valid.row.strike _ _ hj).2] using ht
  have hr : reader s b m' (i-j) = b.side a.2 := by
    rw [reader, slot_complement h.valid.stage h.valid.book
      (h₂.allows.mono h.valid.row.width.full) hc u]
    rfl
  rw [hr] at h₂
  have hp := h₂.add h₁
  rw [sub_add_cancel] at hp
  exact ⟨hp.fruit (by simp [toll, Degree.ofToken]) hc, by simp, ht⟩

theorem ww_sound {l} (hl : Rot s b l) (hne : (R.solve n).ww d m i l ≠ 0) :
    Fruit s R.row w d m i ∧ (tone b m i).1 = 0 := by
  rw [solve_meter] at hne
  obtain ⟨hc, ht, e, he⟩ := Drive.meter_cases hne
  have hd : d ≠ 0 := by
    intro h0
    rw [h.zero l e h0 hl] at he
    exact he rfl
  exact ⟨((h.theta l e hl).stock m i he).fruit hd hc, ht⟩

variable [PrismTheory]

theorem jump_fruit (hne : (R.solve n).jump d m i ≠ 0) :
    Fruit s R.row w d m i := by
  rw [solve_jump] at hne
  split at hne
  case isFalse => exact (hne rfl).elim
  rename_i hc
  have hm : R.run n 1 d m i ≠ R.run n (-1) d m i := fun g =>
    hne (by rw [g, sub_self, h.valid.laws.mark_zero])
  have hd : d ≠ 0 := by
    rintro rfl
    exact hm (by rw [h.cut.base, h.cut.base]; rfl)
  by_cases g : R.run n (-1) d m i = 0
  · exact ((h.cut.fine 1 d).stock _ _ (g ▸ hm)).fruit hd hc
  · exact ((h.cut.fine (-1) d).stock _ _ g).fruit hd hc

variable [BarkTheory]

theorem jump_shape (m i) :
    Soft.Pad s.bandN ((R.solve n).jump d m i) ∧
      Soft.keep s (tone b m i) ((R.solve n).jump d m i) = (R.solve n).jump d m i := by
  rw [solve_jump]
  split
  · exact h.valid.laws.mark_spec (h.cut.diff_tine h.valid h.size _ _)
  · rw [← h.valid.laws.mark_zero m i]
    exact h.valid.laws.mark_spec (.zero h.valid.bark)

theorem lifts_jump :
    Lifts (fun z : Ink b.Wave × Beat × Soft.Mark => (R.solve n).jump d z.1 z.2.1 z.2.2) := by
  let f := fun z : Ink b.Wave × Beat => R.run n 1 d z.1 z.2 - R.run n (-1) d z.1 z.2
  have hf : Soft.Rows f Set.univ :=
    (h.cut.fine 1 d).rows.sub (h.cut.fine (-1) d).rows
  have hm := h.valid.laws.rows_mark (.fst .id) (.snd .id) hf
    (fun _ _ => h.cut.diff_tine h.valid h.size _ _)
  have hl : Lifts (fun z : Ink b.Wave × Beat × Soft.Mark =>
      R.mark z.1 z.2.1 (f (z.1,z.2.1)) z.2.2) :=
    hm.comp (.pair (.pair (.fst .id) (.fst (.snd .id))) (.snd (.snd .id)))
      (fun _ _ => ⟨trivial,trivial⟩)
  refine (if_then_else (.post (.fst .id) h.valid.book.lifts_clear) hl (.const 0)).congr ?_
  intro z _
  beta_reduce
  refine Eq.trans ?_ (congrFun (R.solve_jump ..).symm _)
  split <;> rfl

theorem harvest [BookTheory] [IntegrationTheory] [GenericTheory] :
    Tree.Harvest s R.row w (R.solve n) d where
  support m i x := by
    cases x with
    | pay a => exact fun _ hne => (h.pay_sound (a := a) hne).1
    | jump a => exact fun _ hne => h.jump_fruit (fun g => hne (congrFun g a))
    | ww l => exact fun hl hne => (h.ww_sound (l := l) hl hne).1
  jump m i := (h.jump_shape m i).1
  free m i := (h.jump_shape m i).2
  pay _ _ _ hne := (h.pay_sound hne).2
  ww _ _ _ hl hne := (h.ww_sound hl hne).2
  lifts_jump := h.lifts_jump
  lifts_pay := h.valid.lifts_pay (sec := (R.solve n).sec)
    (fun k hk => (h.step k hk).lifts_sec h.valid n)
  lifts_ww l hl := by
    simp only [solve_meter]
    exact Drive.liftsOn_meter h.valid.stage h.valid.book (.fst .id) (.snd .id)
      (fun e => (h.theta l e hl).rows)
  lifts_wws l hl hrot := by
    simp only [solve_meter]
    apply Drive.liftsOn_meter h.valid.stage h.valid.book (.fst .id) (.fst (.snd .id))
    intro e
    exact .post (.pair (.snd (.snd (.fst .id)))
      (.pair (.fst (.fst .id)) (.pair (.fst (.snd (.fst .id))) (.snd .id))))
      (h.lifts l e hl hrot)

end Ripe

/-! ## Empty ink and direct script response -/

omit [Finite σ] in
open Drive in
private theorem zero_stub_needle (R : Engine σ s b) (e i) :
    R.stub e (Degree.ofToken .needle : Degree σ) 0 i = 0 := by
  simp [stub, through, constant_def, active_def, exterior, Degree.ofToken]
  rfl

variable [PrismTheory]

open Drive in
theorem Cut.jump_reset (h : R.Cut w (R.run n)) (hr : R.Valid w) (i)
    (hd : d.Dry) (hs : Slim d) :
    (R.solve n).jump d 0 i =
      if d = Degree.ofToken .reset ∧ i = 0 then
        -Soft.keep s 0 (Soft.mid s R.G 0 R.row.reset)
      else 0 := by
  have ne : d ≠ Degree.ofToken .thru := by
    rintro rfl
    simpa [Degree.ofToken] using hs.1
  rw [solve_jump, ite_eq_left Book.Clear.zero, h.slim _ _ hd hs, h.slim _ _ hd hs]
  have diff :
      R.through 1 d 0 i - R.through (-1) d 0 i =
      -(if d = Degree.ofToken .reset ∧ i = 0 then R.row.reset else 0) := by
    simp [through, active_def, constant, exterior, ne]
  rw [diff]
  split
  · next he =>
    obtain ⟨_,rfl⟩ := he
    rw [← neg_one_smul KC R.row.reset, hr.laws.mark_smul _ hr.row.reset,
      neg_one_smul, Prism.mark]
    simp [tone, hr.book.cue_of_word_zero hr.stage (m := 0) rfl]
  · rw [neg_zero, hr.laws.mark_zero]

open Drive in
theorem Step.run_needle (h : R.Step w (Degree.ofToken .needle)) (hr : R.Valid w)
    (hn : 1 ≤ n) (e i) (hz : R.source e (Degree.ofToken .needle) 0 i = 0) :
    R.run n e (Degree.ofToken .needle) 0 i = R.needle e i (R.row.needle i) := by
  let d : Degree σ := Degree.ofToken .needle
  have hd : d ≠ 0 := MI.basis_ne_zero _
  have size : d.size ≤ n := by simpa [d, Degree.ofToken] using hn
  have goal : R.goal e d 0 i = 0 := by
    rcases R.goal_cases e d 0 with h|⟨a,ha,_⟩
    · rw [h]; rfl
    · simp at ha
  have cast : R.casted e d 0 i = 0 := by
    rw [casted_eq, hz, goal, (hr.laws.casting (lens_valid s d)).cast_zero]
  have reply : R.draft (R.prior d) e d 0 i = 0 := by
    rw [h.dry e (dry_ofToken _)]
    exact congrArg Prod.fst cast
  have zero_stub : R.stub e d 0 i = 0 := R.zero_stub_needle _ _
  change R.run n e d 0 i = _
  rw [R.run_stable _ size, R.run_top _ hd, fill, zero_stub, reply, hr.laws.bind_zero,
    zero_add, zero_add, stitch, ite_eq_left ⟨rfl,rfl⟩]

theorem Step.jump_needle (h : R.Step w (Degree.ofToken .needle)) (hr : R.Valid w)
    (hn : 1 ≤ n) (i) (hz : ∀ e, R.source e (Degree.ofToken .needle) 0 i = 0) :
    (R.solve n).jump (Degree.ofToken .needle) 0 i = R.row.needle i := by
  rw [solve_jump, ite_eq_left Book.Clear.zero,
    h.run_needle hr hn _ i (hz _), h.run_needle hr hn _ i (hz _)]
  exact (hr.laws.stitch (hr.row.thread i)).jump

end Engine

/-! ## The equations on recovery halves

Assume any late adjustment to a soft solve does not change the
tangential equation on the half in question (`Braced.soft`).
Then `Barrel` gives the equation satisfied by the defects there.
-/

namespace Engine

variable [Finite σ] {R : Engine σ s b} {n : ℕ} {H : ℤˣ → Set K4}

structure Braced (R : Engine σ s b) (n : ℕ) (H : ℤˣ → Set K4) : Prop where
  half (e : ℤˣ) : H e ⊆ Soft.verge s (e:ℤ)
  reset : Soft.pins s 0 (Soft.mid s R.G 0 R.row.reset) = 0
  needle : 1 ≤ n → ∀ e i, R.source e (Degree.ofToken .needle) 0 i = 0
  hard (e : ℤˣ) (d : Degree σ) (m : Ink b.Wave) (i : Beat) : d.size ≤ n → ¬SoftInk b m →
    R.draft (R.prior d) e d m i = (R.casted e d m i).1
  soft (e : ℤˣ) (d : Degree σ) (m : Ink b.Wave) (i : Beat) : d.size ≤ n → SoftInk b m →
    Set.EqOn
      (keepOff 2 (R.Ld (lens s d) m i (R.draft (R.prior d) e d m i)))
      (keepOff 2 (R.Ld (lens s d) m i (R.casted e d m i).1))
      (H e)

omit [Finite σ] in
private theorem stub_ink (hm : m ≠ 0) : R.stub e d m i = 0 := by
  simp [Drive.stub, Drive.through, Drive.constant_def, Drive.active_def, Drive.exterior, hm]
  rfl

namespace Braced

variable (h : R.Braced n H) (hr : R.Valid w) (hd : d.size ≤ n) (B : R.Barrel w n d)

section
include h hd B

private theorem hard_read (hh : ¬SoftInk b m) (e : ℤˣ) (i : Beat) :
    Light ((R.solve n).g e d m i) ∧
    keepOff 1 (R.defect (R.run n) e d m i) = (R.casted e d m i).2 • R.pin m i ∧
    listen (R.pin m i) ((R.solve n).g e d m i) = R.goal e d m i := by
  have hm : m ≠ 0 := by
    rintro rfl
    exact hh (by simp [SoftInk, b.charge_zero])
  have eq : R.run n e d m i = (R.casted e d m i).1 := by
    rw [B.fill, fill, stub_ink hm, Drive.stitch, ite_eq_right (by simp [hm]),
      zero_add, add_zero, Prism.bind, ite_eq_right hh, h.hard e d m i hd hh]
  change Light (R.run n e d m i) ∧ _ ∧ listen _ (R.run n e d m i) = _
  rw [B.equation, eq, stub_ink hm, sub_zero, add_comm (R.source e d m i)]
  exact (B.exit e m i).glass hh

end

include B in
private theorem sec_live (hne : (R.solve n).sec d m i ≠ 0) :
    Live s b m i ∧ ¬SoftInk b m ∧ slot s b m i ≠ none :=
  (B.exit _ m i).sec hne

omit [Finite σ] in
include hr in
private theorem goal_eq [BookTheory] {a j} (hit : slot s b m i = some (a,j)) :
    R.goal (b.side a.2) d m i =
      if d = toll b a ∧ m = {a} then R.row.strike a i else 0 := by
  split
  · next he => obtain ⟨rfl,rfl⟩ := he; rw [Drive.goal_strike]
  · next he =>
    by_contra hz
    obtain ⟨x,rfl,rfl,_,hx⟩ := Drive.goal_witness hz
    rw [hr.row.strike_slot hr.stage hr.book hx] at hit
    obtain rfl := (Prod.mk.inj (Option.some.inj hit)).1
    exact he ⟨rfl,rfl⟩

variable [PrismTheory]
include h hr hd B

private theorem hard_eq (hh : ¬SoftInk b m) (e : ℤˣ) (i : Beat) :
    Set.EqOn (keepOff 1 (R.defect (R.run n) e d m i))
      ((R.solve n).sec d m i • R.pin m i) (H e) := by
  rw [(h.hard_read hd B hh e i).2.1]
  by_cases hl : Live s b m i
  swap
  · rw [show (R.solve n).sec d m i = 0 from of_not_not fun hn => hl (sec_live B hn).1,
        show (R.casted e d m i).2 = 0 from of_not_not fun hn => hl ((B.exit e m i).sec hn).1]
    exact fun _ _ => rfl
  by_cases he : e = reader s b m i
  · rw [he]; exact fun _ _ => rfl
  intro X hX
  have zero : R.pin m i X = 0 := by
    cases hit : slot s b m i with
    | none => rw [Prism.pin, hit]; rfl
    | some p =>
      rw [reader, hit] at he
      exact hr.laws.verge_pin hl (show _ = some (p.1,p.2) from hit) he (h.half e hX)
  simp only [Pi.smul_apply, zero, smul_zero]

private theorem soft_eq (hh : SoftInk b m) (e : ℤˣ) (i : Beat) :
    Set.EqOn (keepOff 2 (R.defect (R.run n) e d m i)) 0 (H e) := by
  intro X hX
  have hv := h.half e hX
  rw [B.equation]
  by_cases needed : d = Degree.ofToken .needle ∧ m = 0
  · obtain ⟨rfl,rfl⟩ := needed
    have hn : 1 ≤ n := by simpa [Degree.ofToken] using hd
    have hz := h.needle hn e i
    rw [hz, zero_add, B.run_needle hr hn _ _ hz, R.zero_stub_needle, sub_zero]
    have halo := hr.laws.stitch (hr.row.thread i)
    have hz := halo.verge (lens s (Degree.ofToken .needle : Degree σ))
      (dry_ofToken _) e hv
    change _ = 0 at hz
    ext j k : 1
    simp [keepOff_apply, hz]
  rw [B.fill, fill, Drive.stitch, ite_eq_right needed, add_zero, add_sub_cancel_left,
      (B.bound e m i).eqn, add_comm (R.source e d m i), keepOff_add, Pi.add_apply,
      h.soft e d m i hd hh hX, ← Pi.add_apply, ← keepOff_add]
  exact ((B.exit e m i).balsa hh).2 hv

end Braced

variable [PrismTheory]

omit [Finite σ] in
private theorem stub_near (hr : R.Valid w) (X : K4) (hx : |Soft.lane s X| ≤ 2) :
    R.stub e d m i X = R.constant e d m i X + R.active e d m i X := by
  simp [Drive.stub, Drive.through, hr.laws.collar_one hx]

theorem Barrel.equal_normal (B : R.Barrel w n d) (hr : R.Valid w)
    (hh : SoftInk b m) (i) {X : K4} (hx : |Soft.lane s X| ≤ 2) (j) :
    (R.run n 1 d m i - R.run n (-1) d m i) X 2 j = 0 := by
  have side (e) : R.run n e d m i X 2 j = R.constant e d m i X 2 j := by
    have h := B.fall e m i hh X (.inl hx) j
    rw [Pi.sub_apply, Matrix.sub_apply, stub_near hr X hx, sub_eq_zero] at h
    rw [h, Matrix.add_apply, Drive.active_def]
    split <;> simp [hr.row.normal.row]
  rw [Pi.sub_apply, Matrix.sub_apply, side, side, sub_eq_zero]
  rfl

end Engine

/-! ## Reading the jump

At a clear ink the pins of the jump vanish. Thus the readings are
actual sight differences. Check this in a collar of MID.
-/

private theorem pen_gaussian {π : Prism s b} (hr : π.Valid) : π.pen.Gaussian := by
  intro X j
  change penF s.α π.G.g X 2 j = _
  rw [penF_apply, hr.pilot.timber.gaussian]
  split
  · next h =>
    subst j
    change (s.α * s.α / s.α ^ 2) • (1:K) = 1
    rw [← sq, div_self (pow_ne_zero _ (show s.α ≠ 0 from hr.stage.frame.α_pos.ne')), one_smul]
  · rw [smul_zero]

private theorem collar_high [IntegrationTheory] [GenericTheory] (hs : s.Valid) :
    ∃ p, ∀ X : K4, High p (X 2 - 0) → |Soft.lane s X| ≤ 2 := by
  have h : s.toPlane.Valid (s.fy s.geom) := hs.frame.plane
  have hl := h.ξ_reg.lifts.inv fun t _ => (h.ξ_pos t).ne'
  have hc := (boxZ (0:K) (2*K.pi)).compact_set
  rw [boxZ_set_k, Set.uIcc_of_le (mul_pos zero_lt_two K.pi_pos).le] at hc
  obtain ⟨p,hp⟩ := hc.exists_price_image (hl.mono (Set.subset_univ _))
  refine ⟨-p, fun X hX => ?_⟩
  obtain ⟨t, ht, i, hi, eq⟩ := exists_section X
  have eq3 : X 3 = t + i * (2*K.pi) := by rw [← eq, mul_comm i]; rfl
  rw [sub_zero] at hX
  rw [Soft.lane, div_eq_mul_inv, eq3, h.ξ_reg.periodic t i hi]
  apply le_trans _ one_le_two
  simpa using (hX.mul_price (hp t ht)).abs_lt_mon.le

/-- Pin-free data at a beat. -/
private def Mute (s : Stage) (G : Rest) (i : Beat) (f : MF) :=
  Reg f ∧ Soft.pins s i (Soft.mid s G i f) = 0

namespace Mute

variable {G : Rest} (C : Soft.TrackRules (Soft.pen s G))
include C

private theorem pins_add (i) {f g} (hf : Reg f) (hg : Reg g) :
    Soft.pins s i (Soft.mid s G i (f+g)) =
      Soft.pins s i (Soft.mid s G i f) + Soft.pins s i (Soft.mid s G i g) := by
  unfold Soft.mid
  rw [C.add _ _ hf hg]
  funext a
  simp only [Soft.pins, Soft.mask, Pi.add_apply]
  split <;> simp

private theorem zero : Mute s G i 0 :=
  ⟨.zero, by simpa using pins_add C i .zero .zero⟩

private theorem add {f g} (hf : Mute s G i f) (hg : Mute s G i g) : Mute s G i (f+g) :=
  ⟨hf.1.add hg.1, by rw [pins_add C i hf.1 hg.1, hf.2, hg.2, add_zero]⟩

private theorem sub {f g} (hf : Mute s G i f) (hg : Mute s G i g) : Mute s G i (f-g) := by
  refine ⟨hf.1.sub hg.1, ?_⟩
  have h := pins_add C i (hf.1.sub hg.1) hg.1
  rw [sub_add_cancel, hf.2, hg.2, add_zero] at h
  exact h.symm

end Mute

private theorem Stock.fits [Finite σ] (h : Stock s r w d m i) (hw : Width s w) :
    Recovery.Fits s b d m i :=
  ⟨h.count.card_le, hw.tick h.allows⟩

private theorem tables [Finite σ] {n : ℕ} (hw : Width s w)
    {F A : Type} [Reps F A] [Arcs F] [Zero F] [SMul KC F]
    {f : Recovery.Sides σ b (K4 → F)}
    (hf : ∀ e d, d.size ≤ n → Canvas s r w e d (f e d)) :
    Recovery.Tables s n f where
  lifts e d hd := (hf e d hd).lifts
  fits e d hd _ _ hne := ((hf e d hd).stock _ _ hne).toStock.fits hw
  cane e d hd := (hf e d hd).cane
  width e d hd m i := by
    have h := (hf e d hd).uniform m i
    exact ⟨h.lifts, fun x => (h.hol x).mono fun _ hy => High.mono hy (by eprice [s.weight_pos])⟩

namespace Engine.Braced

variable [Finite σ] {R : Engine σ s b} {n : ℕ} {c : Chamber}
variable [PrismTheory] [Soft.Edge] [IntegrationTheory] [GenericTheory]
variable (h : R.Braced n (Recovery.half s c)) (hr : R.Valid w) (vault : R.Vault w n)
include h hr vault

private theorem pins (hd : d.size ≤ n) (hm : SoftInk b m) (i) :
    Soft.pins s (tone b m i) (Soft.mid s R.G (tone b m i)
      (R.run n 1 d m i - R.run n (-1) d m i)) = 0 := by
  have C := Soft.Edge.generic hr.laws.valid_pen (pen_gaussian hr.toValid)
  have B := vault.barrel d hd
  have t0 (j) : tone b 0 j = j := by
    simp [tone, hr.book.cue_of_word_zero hr.stage (m := 0) rfl]
  have active (e) : Mute s R.G (tone b m i) (R.active e d m i) := by
    rw [Drive.active_def]
    split
    · next g =>
      obtain ⟨_,_,rfl,rfl⟩ := g
      rw [t0]
      exact ⟨.of_uniform hr.row.reset.uniform, h.reset⟩
    · exact Mute.zero C
  have stitch (e) : Mute s R.G (tone b m i) (R.stitch e d m i) := by
    unfold Drive.stitch
    split
    · next g =>
      obtain ⟨_,rfl⟩ := g
      rw [t0]
      have k := hr.laws.stitch (hr.row.thread i)
      exact ⟨.of_uniform (k.tine e).uniform, k.pins e⟩
    · exact Mute.zero C
  let f e := R.active e d m i +
    (R.bind (lens s d) m i (R.draft (R.prior d) e d m i) + R.stitch e d m i)
  have mute e : Mute s R.G (tone b m i) (f e) :=
    Mute.add C (active e) (Mute.add C
      ⟨.of_uniform (B.bound e m i).tine.uniform, (B.bound e m i).pins hm⟩ (stitch e))
  have diff := Mute.sub C (mute 1) (mute (-1))
  obtain ⟨p, hp⟩ := collar_high hr.stage
  have reg e : Reg (R.run n e d m i) := .of_uniform (((vault.cut n le_rfl).fine e d).uniform m i)
  refine Eq.trans (congrArg (Soft.pins s (tone b m i))
    (C.local_eq (p := p) _ ((reg 1).sub (reg (-1))) diff.1 ?_)) diff.2
  intro X hx
  have side (e) : R.run n e d m i X = R.constant 1 d m i X + f e X := by
    rw [B.fill, fill, Pi.add_apply, stub_near hr _ (hp X hx), add_assoc]
    rfl
  rw [Pi.sub_apply, side, side, add_sub_add_left_eq_sub]
  rfl

variable [BookTheory]

private theorem cell (hd : d.size ≤ n) (m i) :
    Recovery.Cell s R.G c R.row (R.solve n) (R.defect (R.run n)) d m i := by
  have C := vault.cut n le_rfl
  have B := vault.barrel d hd
  have freq_snd : (freq s b m i).2 = (b.charge m.word).2 := by simp [freq]
  refine {
    sym := fun e => (C.fine e d).sym m i
    symD := fun e => (B.defect e).sym m i
    fits := fun ne => (B.residual _ _ _ ne).toStock.fits hr.row.width
    sector := fun ne => (sec_live B ne).1.sector
    soft := ?_
    hard := ?_
    jump := ?_
    ww := fun _ => rfl
  }
  · rw [freq_snd]
    intro hh
    exact ⟨of_not_not fun ne => (sec_live B ne).2.1 hh, fun e => h.soft_eq hr hd B hh e i,
      fun _ hx => B.equal_normal hr hh i hx⟩
  · rw [freq_snd]
    intro hh
    refine ⟨fun e => (h.hard_read hd B hh e i).1, ?_⟩
    have hard := fun e => h.hard_eq hr hd B hh e i
    split
    · next eq =>
      have hz : (R.solve n).sec d m i = 0 := of_not_not fun ne => (sec_live B ne).2.2 eq
      simp only [hz, zero_smul] at hard
      exact ⟨hz, hard⟩
    · next a j eq =>
      have hit : slot s b m i = some (a,j) := eq
      have y : R.pin m i = Recovery.sticker s R.G b a j := by
        rw [Prism.pin, hit]
        rfl
      rw [← y]
      exact ⟨hard, (h.hard_read hd B hh _ i).2.2.trans (goal_eq hr hit)⟩
  · rw [solve_jump]
    change ite _ _ _ = ite _ (Soft.sight s (tone b m i) (Soft.mid s R.G (tone b m i)
      (R.run n 1 d m i - R.run n (-1) d m i))) 0
    split
    · next hc =>
      have hh : SoftInk b m := by simp [SoftInk, hr.book.charge_of_clear hc]
      rw [Soft.sight, h.pins hr vault hd hh i, zero_add]
      rfl
    · rfl

theorem story :
    Recovery.Story s R.G c R.row n (R.solve n) (R.defect (R.run n)) where
  metric := tables hr.row.width (fun e d _ => ((vault.cut n le_rfl).fine e d).toCanvas)
  defect := tables hr.row.width (fun e d hd => ((vault.barrel d hd).defect e).toCanvas)
  current {l} hl := tables hr.row.width (fun e d hd => (vault.barrel d hd).theta l e hl)
  base e m i := by
    change R.run n e 0 m i = _
    simp only [(vault.cut n le_rfl).base, Drive.constant_def, true_and]
  cell _ hd := h.cell hr vault hd
  sec d hd := (vault.barrel d hd).lifts_sec
  pay_shape a d _ m i ne := by
    change R.pay R.wardSlot a d m i ≠ 0 at ne
    obtain ⟨_,_,_,rfl,rfl,-⟩ := R.pay_level ne
    exact ⟨by simp, le_add_self⟩
  pay a d _ m i := R.pay_add R.wardSlot d m i a

end Engine.Braced

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Pod
