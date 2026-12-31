module

public import OAI.Analysis.AsymptoticField.Hyperfinite.NestedSchedules
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.Asymptotic.Definition
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.Weft
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LaunchDepth.Proof
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LaunchDepth.Slots
import OAI.Analysis.AsymptoticField.Hyperfinite.HyperfiniteSums
import OAI.Analysis.AsymptoticField.Hyperfinite.Hyper.Closed

/-!
# Building a loom

1. Prove `Loom.Laws` for any valid loom (sequence of depth comparisons).
   See `Excursion.Loom` for the definitions.
2. Construct loom with prescribed rates. See `Loom.choose`.

## Comparison spine

* The short path `short (t+1)` is a controlled-depth cycle built by wrapping
  the previous cycle `short t`.
* Specify a long path `long t` to compare with it in a single workspace.
  First in closed (not opened down to the child) form: see `model`. Then
  the actual path, after opening: `graft` followed by `join`.
* The full long path `deep (t+1)`: instead of `graft`, go recursively deeper.
  We verify it still obeys the same time budget (chained joins).
* Each local comparison's discrepancy is a signed word `correction`.
  Under suitable actions, this is equivalent to the symmetric
  `closed` — the form from which the depth rates argument will estimate it.
-/

open OAI.Analysis.AsymptoticField.Hyperfinite
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

namespace VorticityPreparation.LaunchDepth
open Analysis.AsymptoticField

namespace Loom
open Asymptotic.Hyper

section

/-! ### Indexing the spine -/

variable (L : Excursion.Loom)

/-- Budget for the depth of the short path at this stage. Grows by a near window
of 2j chunks (not N) at each comparison. -/
def localLook (t : ℕ) := L.d.w.d * ((Hyper.std t * 2 + 1) * L.d.j)

/-- Symmetric model of the long side (before opening): truly deep sample
(length N), near samples, common anchor. -/
def model (t : ℕ) : Excursion.Schedule Excursion.Spot :=
  (L.d.w.sky (L.short t) L.d.N ++ L.d.w.series (L.short t) L.k 0) ++ L.anchor

/-- Opened excursion suffix, after the loop at the deep launch. -/
def coach (t : ℕ) : Excursion.Schedule Excursion.Spot :=
  (L.d.w.opened (L.short t) L.d.N).drop (L.short t).length

lemma coach_eq (t) :
    (Loom.coach L) t = ⌜(↧L.d.w).train (↧(L.d.w.clock L.d.N)) ↧(L.short t) ↧L.d.N⌝ ∧
    L.graft t ++ (Loom.coach L) t = L.d.w.opened (L.short t) L.d.N := by
  have hs := L.steps_one
  transfer i [hs]
  simp [Excursion.Weft.opened, Weft.length_prepend, hs]

lemma long_eq (t) : L.long t =
    (L.d.w.opened (L.short t) L.d.N ++ L.d.w.series (L.short t) L.k 0) ++ L.anchor := by
  rw [← (Loom.coach_eq L t).2, Excursion.Loom.long, Hyper.append_assoc, Hyper.append_assoc,
    ← Hyper.append_assoc (Loom.coach L t)]
  rfl

lemma span_cap : L.d.cap = 3 * L.span := by transfer i; ring

lemma turnsH_eq : L.turnsH = L.d.w.M.ipow L.d.N := by
  transfer i; exact pow_mul ..

lemma ipow_steps (t) : L.d.w.m.ipow (L.steps t) = L.turnsH ^ t := by
  transfer i; exact pow_mul' ..

lemma ipow_cap :
    L.d.w.m.ipow L.cap = L.turnsH ^ L.passes * L.turnsH ^ 3 := by
  rw [Excursion.Loom.cap, Excursion.Loom.height, Loom.span_cap L]
  transfer i; rw [pow_add, pow_mul', pow_mul' _ 3]

lemma ipow_drum : L.d.w.m.ipow L.d.cap = L.turnsH ^ 3 := by
  rw [Loom.span_cap L]; transfer i; exact pow_mul' ..

lemma localLook_succ (t) :
    (Loom.localLook L) (t + 1) = L.d.w.d * (L.d.j + L.d.j) + (Loom.localLook L) t := by
  transfer i; ring

lemma localLook_le {t} (ht : t ≤ L.passes) : (Loom.localLook L) t ≤ L.look := by
  transfer i; gcongr

lemma le_raw : L.look ≤ L.span + L.look := by transfer i; omega

end

/-! ### Certificates -/

variable [Scale] {L : Excursion.Loom} {H K : Hyper ℕ} {U V : Excursion.Schedule Excursion.Spot}

/-- A scheduled loop suitable for use in building the short and (unopened) long sides. -/
structure Cycle (L : Excursion.Loom) (H : Hyper ℕ)
    (U : Excursion.Schedule Excursion.Spot) : Prop where
  size : Sized H U
  keeps : Hyper.KeepsTime L.tick U
  sym : L.d.w.Sym U
  trace : U.Trace .nil .nil

lemma Cycle.grow (h : (Loom.Cycle L) H U) (l : H ≤ K) : (Loom.Cycle L) K U :=
  { h with size := h.size.grow l }

lemma Cycle.nil : (Loom.Cycle L) H .nil where
  size := ScheduleFits.nil
  keeps _ hx := (Hyper.not_mem_nil _ hx).elim
  sym := by transfer i; exact Weft.Sym.nil
  trace := by transfer i; exact .nil _

lemma Cycle.append (h : (Loom.Cycle L) H U) (k : (Loom.Cycle L) H V) : (Loom.Cycle L) H (U ++ V) where
  size := ScheduleFits.append h.size k.size
  keeps := h.keeps.append k.keeps
  sym := by
    have hu := h.sym
    have hv := k.sym
    transfer i [hu, hv]
    exact Weft.Sym.append hu hv
  trace := h.trace.append k.trace

lemma live_mul {t : Hyper ℝ} (h : Hyper.LiveTime L.tick t) {r : Hyper ℝ}
    (p : 0 < r) (s : r.Slow) (e : ‖r.col‖ = 1) : Hyper.LiveTime L.tick (r * t) where
  pos := mul_pos p h.pos
  slow := s.mul h.slow
  le := by rw [s.moderate.col_mul h.slow.moderate, norm_mul, e, one_mul]; exact h.le

lemma norm_one_unit {r : Hyper ℝ} (p : r ≠ 0) (s : r.Slow) (i : (r⁻¹).Slow) :
    ‖r.col‖ = 1 := by
  have e : ‖r.col‖ * ‖(r⁻¹).col‖ = 1 := by
    rw [← norm_mul, ← s.moderate.col_mul i.moderate, mul_inv_cancel₀ p, Hyper.col_one, norm_one]
  exact le_antisymm s.norm_col (e ▸ mul_le_of_le_one_right (norm_nonneg _) i.norm_col)

/-! ### Depth budget -/

namespace Valid

variable {α σ : Hyper ℝ} (v : L.Valid α σ)
include v

lemma turns_poly : L.turnsH.Poly := (Loom.turnsH_eq L).symm ▸ v.drum.poly

lemma turns_lt : 1 < L.turns := by
  have h := v.drum.M_one
  have j := v.drum.j_le
  have le : L.d.w.M.ipow L.d.j ≤ L.turnsH := by
    rw [turnsH_eq]; transfer i [h, j]
    exact Nat.pow_le_pow_right h j
  exact v.drum.stretch.trans_le (norm_mono
    ((Valid.turns_poly v).mono le).colNat_nonneg ((Valid.turns_poly v).colNat_mono le))

lemma span_pos : 0 < L.span := by
  have hn := v.drum.N_pos
  have h := v.drum.w
  transfer i [h, hn]
  exact mul_pos h.2.1 hn

lemma turns_power (t : ℕ) : ‖(L.turnsH ^ t).colNat‖ = L.turns ^ t := by
  rw [Hyper.colNat, Hyper.up_pow, (Valid.turns_poly v).moderate.col_pow, norm_pow]; rfl

lemma turns_cap : ‖(L.d.w.m.ipow L.cap).colNat‖ = L.turns ^ L.passes * L.turns ^ 3 := by
  rw [Loom.ipow_cap L, ((Valid.turns_poly v).pow _).colNat_mul ((Valid.turns_poly v).pow _),
    norm_mul, Valid.turns_power v, Valid.turns_power v]

/-- The short paths stay shallow relative even to a single comparison. -/
lemma look_le : 4 * L.look ≤ L.span := by
  have h := v.room
  transfer i [h]
  rw [mul_left_comm 4, ← mul_assoc 4]
  exact Nat.mul_le_mul_left _ ((Nat.mul_le_mul_right _ (by omega)).trans h)

lemma look_span : L.look ≤ L.span := by
  have h := Valid.look_le v; transfer i [h]; omega

lemma raw_le : L.span + L.look ≤ L.d.cap := by
  rw [Loom.span_cap L]
  have h := Valid.look_span v; transfer i [h]; omega

lemma look_cap : L.look ≤ L.d.cap := (Loom.le_raw L).trans (Valid.raw_le v)

lemma d_le (t) : L.d.w.d ≤ (Loom.localLook L) t := by
  have h := v.drum.j_big.pos
  transfer i [h]
  exact Nat.le_mul_of_pos_right _ (by positivity)

/-! ### Clock: the bound uses one comparison's winding, not the full winding -/

lemma tick_pos : 0 < L.tick := inv_pos.mpr (pow_pos (zero_lt_one.trans (Valid.turns_lt v)) _)

lemma tick_eq : L.tick = ‖(L.d.w.clock L.d.N).col‖ := by
  have h : (L.turnsH.up ^ 4).col ≠ 0 := by
    rw [(Valid.turns_poly v).moderate.col_pow]
    exact pow_ne_zero _ (norm_pos_iff.mp (zero_lt_one.trans (Valid.turns_lt v)))
  have e : L.d.w.clock L.d.N = (L.turnsH.up ^ 4)⁻¹ := by
    rw [turnsH_eq]
    transfer i
    simp [Excursion.Weft.clock, ← pow_mul, mul_comm]
  rw [e, ((Valid.turns_poly v).moderate.pow 4).col_inv h,
    (Valid.turns_poly v).moderate.col_pow, norm_inv, norm_pow]
  rfl

variable {l : Hyper ℕ}

lemma clock_live (hl : l ≤ L.d.N) : Hyper.LiveTime L.tick (L.d.w.clock l) := by
  have h := (v.drum.clk_slow L.d.N).moderate
  have k := v.drum.clk_slow l
  refine ⟨v.drum.clk_pos _, k, ?_⟩
  rw [Valid.tick_eq v]
  refine norm_mono (h.col_nonneg (v.drum.clk_pos _).le) (h.col_le k.moderate ?_)
  have hp := v.drum.M_one
  transfer i [hl, hp]
  exact pow_le_pow_of_le_one (by positivity)
    (inv_le_one_of_one_le₀ (one_le_pow₀ (by exact_mod_cast hp))) hl

lemma clock_one : ‖(L.d.w.clock 1).col‖ = 1 := by
  refine norm_one_unit (v.drum.clk_pos _).ne' (v.drum.clk_slow _) ?_
  rw [show (L.d.w.clock 1)⁻¹ = L.d.w.M.up ^ 4 by transfer i; simp [Excursion.Weft.clock]]
  exact v.drum.winding_small.slow.pow 4

/-- New event durations have norm equal to that of the clock for the sample
length in question (the trip multiplier is slow), so they're affordable;
old durations are literally retained. -/
lemma burst_keeps (h : Hyper.KeepsTime L.tick U) (hl : l ≤ L.d.N) (i) :
    Hyper.KeepsTime L.tick (burst L.d.w (L.d.w.clock l) U l i) := by
  intro x hx
  rcases dur_burst hx with ⟨y, hy, e⟩ | ⟨r, p, k, e⟩
  · exact e ▸ h y hy
  · have s := (v.drum.q_small.add Hyper.small_one).mono k
    have ru : 0 < r.up := by simpa using (Hyper.up_lt.mpr p)
    rw [e]; exact live_mul (Valid.clock_live v hl) ru s.slow (s.norm_colNat p)

omit [Scale] v in
lemma roomN (L : Excursion.Loom) : L.d.N ≤ L.d.N + L.d.j := by transfer i; omega

/-! ### Wrapping cycles into new cycles -/

lemma sky (h : (Loom.Cycle L) H U) (hl : l ≤ L.d.N) :
    (Loom.Cycle L) (L.d.w.d * l + H) (L.d.w.sky U l) where
  size := Drum.Valid.sized_sky v.drum h.size (hl.trans (roomN L))
  keeps := by rw [sky_eq, ← burst_closed]; exact Valid.burst_keeps v h.keeps hl 0
  sym := by have k := h.sym; transfer i [k]; exact Weft.Sym.sky k _
  trace := by have k := h.trace; transfer i [k]; exact Weft.trace_tower k _ _

lemma anchor : (Loom.Cycle L) L.d.w.d L.anchor := by
  simpa only [mul_one, add_zero, Excursion.Loom.anchor] using
    Valid.sky v (Cycle.nil (H := 0)) (Hyper.pos_one_le v.drum.N_pos)

lemma anchor_chimes : Hyper.Chimes L.anchor := by
  obtain ⟨x, hx, e⟩ : ∃ x ∈ L.anchor, x.dur = L.d.w.clock 1 := by
    have h := v.drum.w
    transfer i [h]; exact Weft.mem_stamp h _ _
  exact ⟨_, hx, by rw [e]; exact Valid.clock_one v⟩

lemma near : L.d.j + L.d.j ≤ L.d.N := by
  apply le_trans _ v.room
  transfer i
  rw [← two_mul]
  exact Nat.mul_le_mul_right _ (by omega)

omit v [Scale] in
lemma dur_series (w : Excursion.HWeft) {P : Excursion.Schedule ℕ} (hp : P.Positive)
    {x} (hx : x ∈ w.series U P 0) :
    ∃ y ∈ P, ∃ z ∈ w.sky U y.atom, x.dur = y.dur * z.dur := by
  rw [series_zero] at hx
  transfer i [hp, hx]
  obtain ⟨y, hy, h⟩ := List.mem_flatMap.mp hx
  rw [Word.signed_of_pos _ (hp y hy)] at h
  obtain ⟨z, hz, e⟩ := List.mem_map.mp h
  rw [← e]
  exact ⟨_, hy, _, hz, rfl⟩

lemma series (h : (Loom.Cycle L) H U) {P} (p : Excursion.ShortSample L.d.j P) :
    (Loom.Cycle L) (L.d.w.d * (L.d.j + L.d.j) + H) (L.d.w.series U P 0) where
  size := by
    have hs : Excursion.ScheduleFits (· ≤ L.d.j + L.d.j) P :=
      ScheduleFits.mono p.fits (fun _ => And.right)
    simpa only [zero_add] using Drum.Valid.sized_series v.drum h.size hs
      (show 0 + _ ≤ _ by rw [zero_add]; exact (Valid.near v).trans (roomN L))
  keeps x hx := by
    obtain ⟨y, hy, z, hz, e⟩ := dur_series _ p.pos hx
    have hp := positive_iff.mp p.pos y hy
    have hs := p.fits.dur hy
    have hz := (Valid.sky v h ((p.fits.atom hy).2.trans (Valid.near v))).keeps z hz
    rw [e]; exact live_mul hz hp hs (norm_one_unit hp.ne' hs (p.inv hy))
  sym := by have k := h.sym; transfer i [k]; exact Weft.Sym.series k _ _
  trace := by
    have k := h.trace
    have hp := p.pos
    transfer i [k, hp]; exact Weft.trace_series k hp _

lemma anchor' : (Loom.Cycle L) (L.span + L.look) L.anchor :=
  (Valid.anchor v).grow ((Valid.d_le v L.passes).trans (Loom.le_raw L))

/-! ### Verifying the spine: short -/

lemma cycle_short (t) : (Loom.Cycle L) (Loom.localLook L t) (L.short t) := by
  induction t with
  | zero => exact (Valid.anchor v).grow (Valid.d_le v _)
  | succ t ih =>
    rw [Excursion.Loom.short]
    refine Cycle.append ?_ ((Valid.anchor v).grow (Valid.d_le v _))
    rw [Loom.localLook_succ L]
    exact Valid.series v ih v.peels.short_h

lemma chimes_short (t) : Hyper.Chimes (L.short t) := by
  cases t with
  | zero => exact Valid.anchor_chimes v
  | succ t => rw [Excursion.Loom.short]; exact (Valid.anchor_chimes v).right

lemma short_perf (t) : (L.short t).Performs L.tick :=
  ⟨(Valid.cycle_short v t).keeps, (Valid.cycle_short v t).size.length,
    Valid.chimes_short v t, Valid.tick_pos v⟩

variable {t : ℕ}

lemma short (ht : t ≤ L.passes) : (Loom.Cycle L) L.look (L.short t) :=
  (Valid.cycle_short v t).grow (Loom.localLook_le L ht)

lemma child (ht : t ≤ L.passes) : L.d.Child (L.short t) :=
  ⟨(Valid.short v ht).size.grow (Valid.look_span v), (Valid.short v ht).sym⟩

/-! ### Verifying the spine: long and recursively long -/

lemma post (ht : t < L.passes) :
    (Loom.Cycle L) (L.span + L.look) (L.d.w.series (L.short t) L.k 0) := by
  refine (Valid.series v (Valid.cycle_short v t) v.peels.short_k).grow ?_
  rw [← (Loom.localLook_succ L)]; exact (Loom.localLook_le L ht).trans (Loom.le_raw L)

lemma model (ht : t < L.passes) : (Loom.Cycle L) (L.span + L.look) (Loom.model L t) :=
  ((Valid.sky v (Valid.short v ht.le) le_rfl).append (Valid.post v ht)).append (Valid.anchor' v)

lemma graft (ht : t < L.passes) : Sized (L.span + L.look) (L.graft t) := by
  simpa only [L.length_stem, L.steps_one, Excursion.Loom.graft] using
    (Valid.short v ht.le).size.prepend (L.stem 1)

lemma trace_graft (t) : (L.graft t).Trace (L.stem 1) (L.stem 1) := by
  simpa only [Hyper.append_nil,
    Excursion.Loom.graft] using (Valid.cycle_short v t).trace.prependAll (L.stem 1)

lemma coach_trace (t) : (Loom.coach L t).Trace (L.stem 1) .nil := by
  have h := (Valid.cycle_short v t).trace
  have hn := v.drum.n_pos
  have he := L.steps_one
  rw [(Loom.coach_eq L t).1]
  transfer i [h, hn, he]; rw [he]
  exact Weft.trace_train hn h _ _

lemma join (ht : t < L.passes) : Sized (L.span + L.look) (L.join t) := by
  have op : Sized (L.span + L.look) (L.d.w.opened (L.short t) L.d.N) := by
    rw [← burst_diagonal]
    exact Drum.Valid.sized_burst v.drum (Valid.short v ht.le).size (v.drum.clk_slow _) (roomN L) _
  exact ScheduleFits.append (ScheduleFits.append (ScheduleFits.drop op _)
    (Valid.post v ht).size) (Valid.anchor' v).size

lemma join_trace (ht : t < L.passes) : (L.join t).Trace (L.stem 1) .nil :=
  ((Valid.coach_trace v t).append (Valid.post v ht).trace).append (Valid.anchor v).trace

lemma join_perf (ht : t < L.passes) : (L.join t).Performs L.tick := by
  refine ⟨?_, (Valid.join v ht).length,
    by unfold Excursion.Loom.join; exact (Valid.anchor_chimes v).right, Valid.tick_pos v⟩
  have op : Hyper.KeepsTime L.tick (L.d.w.opened (L.short t) L.d.N) := by
    rw [← burst_diagonal]
    exact Valid.burst_keeps v (Valid.short v ht.le).keeps le_rfl _
  exact ((op.drop _).append (Valid.post v ht).keeps).append (Valid.anchor v).keeps

lemma deep (ht : t ≤ L.passes) :
    Sized (L.steps t + L.d.cap) (L.deep t) ∧ (L.deep t).Performs L.tick ∧
    (L.deep t).Trace (L.stem t) .nil := by
  have le (i) : L.d.cap ≤ L.steps i + L.d.cap := by transfer j; omega
  induction t with
  | zero =>
    rw [Excursion.Loom.deep, L.stem_zero]
    exact ⟨(Valid.short v ht).size.grow ((Valid.look_cap v).trans (le 0)),
      Valid.short_perf v _, (Valid.short v ht).trace⟩
  | succ t ih =>
    obtain ⟨s, p, tr⟩ := ih (Nat.le_of_succ_le ht)
    rw [Excursion.Loom.deep, show L.stem (t + 1) = _ from (Nat.add_comm t 1) ▸ (L.stem_add 1 t)]
    refine ⟨ScheduleFits.append ?_ ((Valid.join v ht).grow ((Valid.raw_le v).trans (le _))),
      (p.prependAll _).append (Valid.join_perf v ht), ?_⟩
    · rw [L.steps_succ, add_comm _ L.span, add_assoc]
      simpa only [L.length_stem, L.steps_one] using s.prepend (L.stem 1)
    · have tr := tr.prependAll (L.stem 1)
      rw [Hyper.append_nil] at tr
      exact tr.append (Valid.join_trace v ht)

/-! ### Action equivalences -/

omit v [Scale] in
lemma closed_eq (L : Excursion.Loom) (t) : L.closed t =
    L.d.w.series (L.short t) L.h 0 ++
    (L.d.w.sky (L.short t) L.d.N ++ L.d.w.series (L.short t) L.k 0).back := by
  simp only [Excursion.Loom.closed, series_zero]
  transfer i
  rw [Word.subst_append, Word.subst_back, Word.subst_append]
  congr 3
  simp [Excursion.Word.unit, Excursion.Word.subst]

lemma fit_long (ht : t < L.passes) : L.d.Fits (L.long t) :=
  Sized.grow (ScheduleFits.append (Valid.graft v ht) (Valid.join v ht)) (Valid.raw_le v)

lemma fit_model (ht : t < L.passes) : L.d.Fits (Loom.model L t) :=
  (Valid.model v ht).size.grow (Valid.raw_le v)

variable {X I : Type} {a : Excursion.Action Excursion.Spot X I}

omit v in
/-- Trim a common suffix without affecting the discrepancy. -/
lemma trim {w x y} (A : a.Laws) (hx : a.Fits (x ++ w)) (hy : a.Fits (y ++ w)) :
    a.Same ((x ++ w) ++ (y ++ w).back) (x ++ y.back) := by
  rw [show (y ++ w).back = w.back ++ y.back by transfer i; exact Word.back_append ..,
    Hyper.append_assoc, ← Hyper.append_assoc w]
  refine Action.Laws.same_append A (ScheduleFits.left hx) (ScheduleFits.append
    (ScheduleFits.append (ScheduleFits.right hx) (ScheduleFits.back (ScheduleFits.right hx)))
    (ScheduleFits.back (ScheduleFits.left hy))) (ScheduleFits.left hx)
    (ScheduleFits.back (ScheduleFits.left hy)) (Action.same_refl a _) ?_
  simpa only [Hyper.nil_append] using Action.Laws.same_append A
    (ScheduleFits.append (ScheduleFits.right hx) (ScheduleFits.back (ScheduleFits.right hx)))
    (ScheduleFits.back (ScheduleFits.left hy))
    ScheduleFits.nil (ScheduleFits.back (ScheduleFits.left hy))
      (Action.Laws.same_cancel A (ScheduleFits.right hx)) (Action.same_refl a _)

open Drum.Valid (fits_iff)

lemma same_model (ha : a.allowed = L.d.allowed) (A : a.Laws)
    (ht : t < L.passes) :
    a.Same (L.long t) (Loom.model L t) := by
  have h := (fits_iff ha _).mpr (Valid.fit_long v ht)
  have m := (fits_iff ha _).mpr (Valid.fit_model v ht)
  simp only [long_eq, Loom.model] at h m ⊢
  exact Action.Laws.same_append A (ScheduleFits.left h)
    (ScheduleFits.right h) (ScheduleFits.left m) (ScheduleFits.right m)
    (Action.Laws.same_append A (ScheduleFits.left (ScheduleFits.left h))
      (ScheduleFits.right (ScheduleFits.left h))
      (ScheduleFits.left (ScheduleFits.left m)) (ScheduleFits.right (ScheduleFits.left m))
     (Drum.Valid.same_opened v.drum ha A (Valid.child v ht.le) (roomN L)) (Action.same_refl a _))
    (Action.same_refl a _)

/-- Replace the long side with its model (symmetrize); trim the anchor.
Leaves precisely `closed`: h samples, then reversal of length-N and k samples. -/
lemma same (ha : a.allowed = L.d.allowed) (A : a.Laws)
    (ht : t < L.passes) : a.Same (L.correction t) (L.closed t) := by
  have s := (fits_iff ha _).mpr ((Valid.short v ht).size.grow (Valid.look_cap v))
  have l := (fits_iff ha _).mpr (Valid.fit_long v ht)
  have m := (fits_iff ha _).mpr (Valid.fit_model v ht)
  have eq := Valid.same_model v ha A ht
  rw [Excursion.Loom.correction, closed_eq]

  refine Action.Same.trans (Action.Laws.same_append A s (ScheduleFits.back l) s
    (ScheduleFits.back m) (Action.same_refl a _) (Action.Laws.same_back A l m eq)) ?_
  rw [Excursion.Loom.short] at s ⊢
  unfold Loom.model at m ⊢
  exact trim A s m

/-! ### Summary -/

public lemma laws : L.Laws where
  span_pos := Valid.span_pos v
  cap := by rw [Loom.ipow_cap L]; exact ((Valid.turns_poly v).pow _).mul ((Valid.turns_poly v).pow _)
  turns_lt := Valid.turns_lt v
  turns_steps _ := by rw [Loom.ipow_steps L]; exact Valid.turns_power v _
  turns_cap := Valid.turns_cap v
  turns_drum := by rw [Loom.ipow_drum L]; exact Valid.turns_power v _
  look_le := Valid.look_le v
  upper_short ht := (Valid.short v ht).size.upper
  upper_join ht := (Valid.join v ht).upper
  symmetrize ht := ⟨_, Valid.fit_model v ht, (Valid.model v ht).sym,
    fun _ ha A => Valid.same_model v ha A ht⟩
  child := Valid.child v
  short ht := ⟨(Valid.short v ht).size.grow (Valid.look_cap v),
    Valid.short_perf v _, (Valid.short v ht).trace⟩
  join ht := ⟨(Valid.join v ht).grow (Valid.raw_le v), Valid.join_perf v ht, Valid.join_trace v ht⟩
  graft ht := ⟨(Valid.graft v ht).grow (Valid.raw_le v),
    (Valid.short_perf v _).prependAll _, Valid.trace_graft v _⟩
  deep ht := ⟨(Valid.deep v ht).1.upper, (Valid.deep v ht).2⟩
  same _ ha A := Valid.same v ha A

end Valid
end Loom

/-!
## Choosing a loom

First split the Laurent spectrum at the near scale `j` of any valid
drum. At that scale all unit rates still have norm one on passage to
the Col limit, and the contracting rate has positive norm < 1.
So the splitting of *roots* has enough margin for peeling. This use
of a probe scale rather than just taking Col limits of the roots helps
with near-unit rates, and we do not need roots on the same side to be
separated from one another.

Then actually select a drum, obtain signatures by peeling and make
a valid loom.
-/

open Asymptotic.Wind Asymptotic.Hyper
variable [Scale]

lemma slow_of_ipow {x : Hyper ℝ} {n : Hyper ℕ} (p : 0 ≤ x) (hn : n.Big)
    (m : (x.ipow n).Moderate) : x.Slow := by
  rcases le_total x 1 with h | h
  · exact Hyper.slow_one.of_le p h
  · refine Hyper.slow_of_all_pow_le p m fun k => ?_
    have hk := hn k
    transfer i [h, hk]; exact pow_le_pow_right₀ h hk

namespace Alphabet

/-- Rate at probe depth n (in chunks). -/
structure Pulse (n : Hyper ℕ) (x : Hyper ℝ) (a : ℝ) : Prop where
  pos : 0 < x
  moderate : (x.ipow n).Moderate
  norm : ‖(x.ipow n).col‖ = a
  cost : 0 < a

variable {n : Hyper ℕ}
namespace Pulse
variable {x y : Hyper ℝ} {a b : ℝ}

lemma slow (h : Pulse n x a) (hn : n.Big) : x.Slow :=
  slow_of_ipow h.pos.le hn h.moderate

lemma one : Pulse n 1 1 := by
  constructor <;> simp [show (1 : Hyper ℝ).ipow n = 1 by transfer i; simp]
  exact Hyper.slow_one.moderate

lemma mul (h : Pulse n x a) (k : Pulse n y b) : Pulse n (x * y) (a * b) := by
  have e : (x * y).ipow n = x.ipow n * y.ipow n := by transfer i; exact mul_pow ..
  refine ⟨mul_pos h.pos k.pos, e.symm ▸ h.moderate.mul k.moderate, ?_, mul_pos h.cost k.cost⟩
  rw [e, h.moderate.col_mul k.moderate, norm_mul, h.norm, k.norm]

lemma inv (h : Pulse n x a) : Pulse n x⁻¹ a⁻¹ := by
  have ne := norm_pos_iff.mp (h.norm.symm ▸ h.cost : 0 < ‖(x.ipow n).col‖)
  have e : (x⁻¹).ipow n = (x.ipow n)⁻¹ := by transfer i; exact inv_pow ..
  refine ⟨inv_pos.mpr h.pos, e.symm ▸ h.moderate.inv ne, ?_, inv_pos.mpr h.cost⟩
  rw [e, h.moderate.col_inv ne, norm_inv, h.norm]

lemma pow (h : Pulse n x a) (k : ℕ) : Pulse n (x ^ k) (a ^ k) := by
  induction k with
  | zero => rw [pow_zero, pow_zero]; exact one
  | succ k ih => rw [pow_succ, pow_succ]; exact ih.mul h

lemma zpow (h : Pulse n x a) (k : ℤ) : Pulse n (x.ipow (Hyper.std k)) (a ^ k) := by
  rw [Hyper.ipow_std]
  cases k with
  | ofNat k => exact h.pow k
  | negSucc k => rw [zpow_negSucc, zpow_negSucc]; exact (h.pow (k + 1)).inv

lemma mono (h : Pulse n x a) (k : Pulse n y b) (l : x ≤ y) : a ≤ b := by
  have p := h.pos
  have s : 0 ≤ x.ipow n ∧ x.ipow n ≤ y.ipow n := by
    transfer i [p, l]
    exact ⟨by positivity, pow_le_pow_left₀ p.le l _⟩
  rw [← h.norm, ← k.norm]
  exact norm_mono (h.moderate.col_nonneg s.1) (h.moderate.col_le k.moderate s.2)

lemma lt (h : Pulse n x a) (k : Pulse n y b) (l : a < b) : x < y :=
  lt_of_not_ge (fun e => l.not_ge (k.mono h e))

lemma unit (p : 1 ≤ x) (h : (x.ipow n).Slow) : Pulse n x 1 := by
  have le : 1 ≤ (x.ipow n).col := by
    rw [← Hyper.col_one]
    exact Hyper.slow_one.moderate.col_le h.moderate (by transfer i [p]; exact one_le_pow₀ p)
  exact ⟨zero_lt_one.trans_le p, h.moderate, le_antisymm h.norm_col
    (by simpa using norm_mono zero_le_one le), zero_lt_one⟩

end Pulse

structure Rates (n : Hyper ℕ) (r : Excursion.Alphabet) (a : ℝ) : Prop where
  A : Pulse n r.A a
  S : Pulse n r.S 1
  B : Pulse n r.B 1
  lt : a < 1
  two : Pulse n 2 1
  big : n.Big

namespace Rates
variable {r : Excursion.Alphabet} {a : ℝ} (h : Rates n r a)
include h

lemma mono (i j k : ℤ) : Pulse n (r.mono i j k) (a ^ i) := by
  simpa only [one_zpow, mul_one, Excursion.Alphabet.mono] using
    ((h.A.zpow i).mul (h.S.zpow j)).mul (h.B.zpow k)

lemma low {x} (hx : x ∈ r.neg) : ∃ b < 1, Pulse n x b := by
  obtain ⟨i, j, k, p, rfl⟩ := hx
  exact ⟨_, zpow_lt_one₀ h.A.cost h.lt p, h.mono i j k⟩

lemma high {x} (hx : x ∈ r.nonneg) : ∃ b, 1 ≤ b ∧ Pulse n x b := by
  obtain ⟨i, j, k, p, rfl⟩ := hx
  exact ⟨_, one_le_zpow_of_nonpos₀ h.A.cost h.lt.le p, h.mono i j k⟩

lemma separated : Excursion.SeparatedRoots r.neg r.nonneg := by
  have ct := Set.countable_range (fun t : ℤ × ℤ × ℤ => r.mono t.1 t.2.1 t.2.2)
  constructor
  · exact ct.mono (by rintro _ ⟨i, j, k, _, rfl⟩; exact ⟨(i, j, k), rfl⟩)
  · exact ct.mono (by rintro _ ⟨i, j, k, _, rfl⟩; exact ⟨(i, j, k), rfl⟩)
  · intro x hx
    obtain ⟨b, l, p⟩ := h.low hx
    rw [abs_of_pos p.pos]
    exact ((h.two.mul p).lt Pulse.one (by simpa)).le
  · intro x hx
    obtain ⟨_, _, p⟩ := h.high hx
    exact p.slow h.big

  · intro x hx y hy
    obtain ⟨b, l, p⟩ := h.low hx
    obtain ⟨c, u, q⟩ := h.high hy
    have e := p.lt q (l.trans_le u)
    have e' := (h.two.mul p).lt q (by rw [one_mul]; exact l.trans_le u)
    have bound : y / 2 ≤ y - x := by linarith
    have bh := inv_anti₀ (by have := q.pos; positivity) bound
    rw [inv_div, div_eq_mul_inv] at bh
    exact ⟨e.ne, ((h.two.mul q.inv).slow h.big).of_le
      (inv_nonneg.mpr (sub_nonneg.mpr e.le)) bh⟩

end Rates

end Alphabet
open Alphabet

lemma Drum.Valid.rates {d : Excursion.Drum} {s : Single} (v : d.Valid) (m : d.w.m = s.m) :
    ∃ a, Rates d.j (d.alphabet s.α s.σ) a := by
  let r := d.alphabet s.α s.σ
  have h : Polar.Accord d s := ⟨v, m⟩
  have fit := h.fits (show d.j ≤ d.N + d.j by transfer i; omega)
  have len : 1 < ‖s.len (d.w.d * d.j)‖ := by
    rw [Single.len, h.m_pow]; exact v.stretch

  let k := d.w.d * d.j
  have ea : r.A.ipow d.j = s.α.ipow k := by transfer i; exact (pow_mul ..).symm
  have es : r.S.ipow d.j = s.σ.ipow k := by transfer i; exact (pow_mul ..).symm
  have eb : r.B.ipow d.j = (d.w.scheme.count.ipow d.j).up := by transfer i; simp
  refine ⟨‖s.wid k‖, ⟨s.α_pow_pos _, ea.symm ▸ (s.α_slow k).moderate,
    by rw [ea]; rfl, norm_pos_iff.mpr (s.wid_pos fit).ne'⟩,
    Pulse.unit (s.one_le_σ_pow _) (es.symm ▸ fit.σ_slow),
    Pulse.unit ?_ (eb.symm ▸ (v.trips_small (by transfer i; omega)).slow),
    s.norm_wid_lt fit len, Pulse.unit (by norm_num) ?_, v.j_big⟩
  · have hp := v.count_pos
    transfer i [hp]; exact_mod_cast hp
  have wd := v.d_pos
  have le : d.j ≤ k := by transfer i [wd]; exact Nat.le_mul_of_pos_left _ wd
  exact (fit.mono le).fixed_slow (by norm_num : (0 : ℝ) ≤ 2)

/-! ### Depth calibration -/

namespace Loom.Selection
variable {m n : Hyper ℕ} {δ : ℝ}

/-- Diagonal depth. Use the same slowly growing integer for the signature order
and the short probe length. -/
lemma diagonal_step (hm : m.Small) (hn : n.Small) (c : ℕ) :
    ∃ j : Hyper ℕ, j.Big ∧ j.Small ∧ (m.ipow (Hyper.std c * j)).Small ∧
      (((n * 2).ipow j).ipow (Hyper.std c * j)).Small := by
  let P (j : Hyper ℕ) := j.Small ∧ (m.ipow (Hyper.std c * j)).Small ∧
      (((n * 2).ipow j).ipow (Hyper.std c * j)).Small
  have cl (k : ℕ) : Hyper.Closed (fun j => Hyper.std k ≤ j ∧ P j) := by hyper_closed
  obtain ⟨j, h⟩ := Hyper.diagonal cl (by
    intro s
    let k := s.sup id
    refine ⟨Hyper.std k, fun i hi => ⟨?_, Hyper.small_std k, ?_, ?_⟩⟩
    · transfer l; exact Finset.le_sup (f := id) hi
    · convert hm.pow (c * k) using 1; transfer l; rfl
    · convert ((hn.mul (Hyper.small_std 2)).pow k).pow (c * k) using 1; transfer l; rfl)
  exact ⟨j, fun k => (h k).1, (h 0).2⟩

lemma choose_drum (mb : m.Big) (hm : m.Small) (np : 0 < n) (hn : n.Small)
    {c : ℕ} (pc : 0 < c) (hδ : 1 < δ) :
    ∃ d : Excursion.Drum, d.Valid ∧ d.w.m = m ∧ d.w.scheme.n = n ∧ d.N = Hyper.std c * d.j ∧
      ‖(d.w.M.ipow d.N).colNat‖ = δ := by
  obtain ⟨j, jb, js, s, t⟩ := diagonal_step hm hn c
  let N := Hyper.std c * j
  have jn : j ≤ N := by transfer i; exact Nat.le_mul_of_pos_left _ pc
  have Nb := jb.mono jn
  have Np := Nb.pos
  have mp : 1 < m := mb.gt 1
  have p : 1 < m.ipow N := by transfer i [mp, Np]; exact one_lt_pow₀ mp Np.ne'
  obtain ⟨d, dp, poly, e⟩ := calibrate p s hδ.le
  let w : Excursion.HWeft := ⌜⟨↧m, ↧d, ⟨↧j, ↧n⟩⟩⌝
  have eq : (m.ipow N).ipow d = w.M.ipow N := by transfer i; exact pow_right_comm ..
  rw [eq] at poly e
  have q : w.scheme.q = j := by transfer i; rfl
  have me : w.m = m := by transfer i; rfl
  have Ms : w.M.Small := by
    refine slow_of_ipow (Hyper.up_nonneg _) Nb ?_
    rw [show w.M.up.ipow N = (w.M.ipow N).up by transfer i; simp]
    exact poly.moderate
  let D : Excursion.Drum := ⟨w, j, N⟩
  refine ⟨D, ?_, me, by transfer i; rfl, rfl, e⟩

  have qb : w.scheme.q.Big := by rw [q]; exact jb
  have qs : w.scheme.q.Small := by rw [q]; exact js
  refine ⟨?_, qb, qs, (Hyper.small_std c).mul js, Ms.mono ?_, Ms, ?_, jb, jn, poly, ?_⟩
  · transfer i [mp, dp, np]; exact ⟨mp, dp, np⟩
  · transfer i [mp]
    exact Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left mp _)
  · convert t using 1
    transfer i; simp [Excursion.Scheme.count, mul_pow]
  · have pos : 0 < w.M := by transfer i [mp]; exact pow_pos (zero_lt_one.trans mp) _
    have poly' : (w.M.ipow j).Poly :=
      poly.mono (by transfer i [pos, jn]; exact Nat.pow_le_pow_right pos jn)
    have ne : w.M.ipow N = w.M.ipow j ^ c := by transfer i; exact pow_mul' ..
    rw [ne, Hyper.colNat, Hyper.up_pow, poly'.moderate.col_pow, norm_pow] at e
    by_contra! h
    exact hδ.not_ge (e.symm.trans_le (pow_le_one₀ (norm_nonneg _) h))

end Loom.Selection

/-- Install any positive number of comparisons, each turning at
the specified (sharp) rate. The rotation-grid count can be prescribed
in advance by the memory. -/
public theorem Loom.choose
    (s : Single) {n : Hyper ℕ} (np : 0 < n) (ns : n.Small)
    {p : ℕ} {δ : ℝ} (pp : 0 < p) (hδ : 1 < δ) :
    ∃ L : Excursion.Loom, L.Valid s.α s.σ ∧ L.d.w.m = s.m ∧ L.d.w.scheme.n = n ∧
      L.passes = p ∧ L.turns = δ := by
  obtain ⟨d, v, m, nEq, N, T⟩ := Selection.choose_drum s.m_big s.m_small np ns
    (show 0 < 8 * (p + 1) by omega) hδ
  obtain ⟨_, r⟩ := Drum.Valid.rates v m
  obtain ⟨w, h, k, sv, g⟩ := Peeling.works r.separated v.j_big v.j_le v.chunks_small
  refine ⟨⟨d, w, h, k, p⟩, ⟨pp, ?_, v, sv, g⟩, m, nEq, rfl, ?_⟩
  · transfer i [N]; exact N.ge
  · rw [Excursion.Loom.turns, Loom.turnsH_eq]; exact T

end VorticityPreparation.LaunchDepth

end

end OAI.MathematicalPhysics.NavierStokes
