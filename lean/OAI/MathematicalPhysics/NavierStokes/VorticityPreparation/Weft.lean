module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LaunchDepth.GapFormula
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LaunchDepth.Symmetrization
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LaunchDepth.Action.Filtered
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.Laws

/-!
# Schedule identities

* Continue the finite word combinatorics of `Cycles`. Open through many levels;
  size of `burst` (tower partially opened). Trace (endpoint compatibility) for
  the forward traversals, closed or fully opened. How rotations act on a blocking.
* Move to schedules (hyperfinite). Derive action identities by symmetrization.
  Establish the budget (number of events, depth of events, durations) needed
  to apply them.
* Main outputs are `Drum.Valid.same_opened` (telescoping along the sequence
  of openings is legitimate), `same_cyclic`, `series`, `gap`.
-/

open OAI.Analysis.AsymptoticField Hyperfinite
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

/-! ## Partial opening -/

namespace VorticityPreparation.LaunchDepth
open Analysis.AsymptoticField

namespace Weft
open Word
variable (w : Excursion.Weft)

/-- Zero stem over Singles. -/
def trunk (h : ℕ) : List Ang := List.replicate h 0

/-- Word for a trip in a wrapping: descent (scaled by the trip multiplier),
child at the next level, ascent, all at this trip's rotation.
Multiplier zero means the descent is simply omitted. -/
def loop (t : ℝ) (U : Excursion.Word Excursion.Spot)
    (r : Excursion.Trip) : Excursion.Word Excursion.Spot :=
  r.word (fun i => Weft.spin w 0 i (w.down t)) (fun i => Weft.spin w 0 i (w.ret t U))

/-- In an open wrapping the descent is skipped precisely in the first trip;
what remains after the first child? -/
lemma flap_open {w : Excursion.Weft} (hn : 0 < w.scheme.n) (t U) :
    w.wrap t U true = U.prepend (trunk w.d) ++ w.flap t U ∧
    ∃ L : List Excursion.Trip, (∀ r ∈ L, 0 < Excursion.Trip.k r) ∧
      w.flap t U = w.up t ++ L.flatMap (Weft.loop w t U) := by
  obtain ⟨L, hL, pos⟩ := Scheme.head_trips hn true
  have start : (Weft.loop w) t U ⟨0, 0⟩ = w.ret t U := by
    simp [loop, Excursion.Trip.word, spin_zero]
  have eq : w.wrap t U true = U.prepend (trunk w.d) ++
      (w.up t ++ L.flatMap (Weft.loop w t U)) := by
    change (w.scheme.trips true).flatMap (Weft.loop w t U) = _
    rw [hL, ite_eq_left rfl, List.flatMap_cons, start, Excursion.Weft.ret, List.append_assoc]
    rfl
  have drop : w.flap t U = w.up t ++ L.flatMap (Weft.loop w t U) := by
    rw [Excursion.Weft.flap, eq, List.drop_left']
    exact length_recolor ..
  exact ⟨by rw [drop, eq], L, pos, drop⟩

/-- On the first descent, open through up to i of the l chunk levels.

Skips descents and also adjusts timings on subsequent trips, as specified
by the scheme. In a recursive step, the first child is replaced by its
opened version, leaving the flap unchanged. -/
def burst (t : ℝ) (C : Excursion.Word Excursion.Spot) : ℕ → ℕ → Excursion.Word Excursion.Spot
  | 0, _ => C
  | l + 1, 0 => w.tower t C (l + 1)
  | l + 1, i + 1 => (burst t C l i).prepend (trunk w.d) ++ w.flap t (w.tower t C l)

lemma burst_closed (t C l) : (Weft.burst w) t C l 0 = w.tower t C l := by
  cases l <;> rfl

lemma burst_diagonal (t C l) :
    (Weft.burst w) t C l l = C.prepend (trunk (w.d * l)) ++ w.train t C l := by
  induction l with
  | zero =>
    simp only [burst, Nat.mul_zero, trunk, List.replicate_zero,
      prepend_nil, Excursion.Weft.train, List.append_nil]
  | succ l ih =>
    rw [burst, ih, (prepend_hom _).append, List.append_assoc, prepend_prepend,
      Nat.mul_succ, Nat.add_comm _ w.d, Excursion.Weft.train]
    unfold trunk
    rw [List.replicate_add]

/-- A step of opening towards deeper launch. -/
def Opens (X Y : Excursion.Word Excursion.Spot) : Prop :=
  ∃ F G V, X = w.scheme.word false F G ++ V ∧ Y = w.scheme.word true F G ++ V

variable {w}

lemma Opens.map {X Y} (h : (Weft.Opens w) X Y)
    {φ : Excursion.Word Excursion.Spot → Excursion.Word Excursion.Spot} (hφ : Hom φ) :
    (Weft.Opens w) (φ X) (φ Y) := by
  obtain ⟨F, G, V, rfl, rfl⟩ := h
  rw [hφ.append, hφ.append, hφ.word, hφ.word]
  exact ⟨_, _, _, rfl, rfl⟩

lemma Opens.append {X Y} (h : (Weft.Opens w) X Y) (Z) : (Weft.Opens w) (X ++ Z) (Y ++ Z) := by
  obtain ⟨F, G, V, rfl, rfl⟩ := h
  exact ⟨_, _, _, List.append_assoc .., List.append_assoc ..⟩

/-- Adjacent partial openings differ by a *single* opening (at the front
of the word). -/
lemma opens_burst (hn : 0 < w.scheme.n) (t C) {l i} (hi : i < l) :
    (Weft.Opens w) (Weft.burst w t C l i) (Weft.burst w t C l (i + 1)) := by
  induction l generalizing i with
  | zero => omega
  | succ l ih =>
    cases i with
    | zero =>
      rw [burst, burst, burst_closed, ← (flap_open hn ..).1, Excursion.Weft.tower]
      simp only [wrap_eq]
      exact ⟨_, _, [], (List.append_nil ..).symm, (List.append_nil ..).symm⟩
    | succ i => exact ((ih (by omega)).map (prepend_hom _)).append _

/-! ## Quantitative bounds -/

lemma length_prepend (U : Excursion.Word Excursion.Spot) (a) : (U.prepend a).length = U.length :=
  length_recolor ..

lemma length_spin (U : Excursion.Word Excursion.Spot) (a i) : (Weft.spin w a i U).length = U.length :=
  length_recolor ..

lemma length_loop (t U r) : (Weft.loop w t U r).length ≤ U.length + 2 * w.d := by
  rw [loop, Excursion.Trip.word, List.length_append]
  refine (Nat.add_le_add_right (length_signed_le ..) _).trans ?_
  simp only [length_spin, Excursion.Weft.ret, List.length_append,
    length_prepend, Excursion.Weft.down, Excursion.Weft.up, List.length_map,
    List.length_range, List.length_reverse]
  omega

lemma length_wrap (t U o) : (w.wrap t U o).length ≤ w.scheme.count * (U.length + 2 * w.d) := by
  change ((w.scheme.trips o).flatMap (Weft.loop w t U)).length ≤ _
  rw [← Scheme.length_trips w.scheme o]
  induction w.scheme.trips o with
  | nil => exact Nat.zero_le _
  | cons r L ih =>
    rw [List.length_cons, Nat.succ_mul, Nat.add_comm, List.flatMap_cons, List.length_append]
    exact Nat.add_le_add (length_loop ..) ih

lemma length_burst (hn : 0 < w.scheme.n) (t C l i) :
    (Weft.burst w t C l i).length ≤ w.scheme.count ^ l * (C.length + 2 * w.d * l) := by
  have pos : 0 < w.scheme.count := lt_of_lt_of_le (Nat.succ_pos _) (Scheme.succ_q_le_count hn)
  induction l generalizing i with
  | zero => simp [burst]
  | succ l ih =>
    let b := w.scheme.count ^ l * (C.length + 2 * w.d * l)
    apply le_trans (b := w.scheme.count * (b + 2 * w.d))
    · have old : (w.tower t C l).length ≤ b := by rw [←burst_closed]; exact ih 0
      cases i with
      | zero =>
        exact (length_wrap ..).trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right old _))
      | succ i =>
        rw [burst, List.length_append, length_prepend]
        have k := length_wrap t (w.tower t C l) true (w := w)
        rw [(flap_open hn ..).1, List.length_append, length_prepend] at k
        -- With slack x for the closed child we have count*x slack in k;
        -- spend at most x for replacing the first child by its burst.
        obtain ⟨x, hx⟩ := Nat.exists_eq_add_of_le old
        apply le_trans (Nat.add_le_add_right (show _ ≤ b from ih i) _)
        rw [hx, add_right_comm _ x, add_right_comm _ x, Nat.mul_add]
        exact Nat.add_le_add k (Nat.le_mul_of_pos_left x pos)
    · rw [pow_succ', mul_assoc, Nat.mul_succ, ← add_assoc,
        Nat.mul_add (w.scheme.count ^ l)]
      exact Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.le_mul_of_pos_left _ (pow_pos pos l)) b)

/-- Event classification after adding d levels (here d counts *Singles*).

* deeper: originates in C with a new address (depth translated by d) but
  duration untouched;
* shallower: new event during a trip; duration is a bounded positive
  integer multiple of the chunk time unit t.
-/
def Adds (w : Excursion.Weft) (C : Excursion.Word Excursion.Spot)
    (t : ℝ) (d : ℕ) (U : Excursion.Word Excursion.Spot) : Prop :=
  ∀ e ∈ U, (∃ x ∈ C, e.atom.depth = d + x.atom.depth ∧ e.dur = x.dur) ∨
    e.atom.depth < d ∧ ∃ k : ℕ, 0 < k ∧ k ≤ w.scheme.q + 1 ∧ e.dur = k * t

namespace Adds

variable {U V C : Excursion.Word Excursion.Spot} {t : ℝ} {d : ℕ}

lemma append (h : (Weft.Adds w) C t d U) (k : (Weft.Adds w) C t d V) : (Weft.Adds w) C t d (U ++ V) :=
  fun e he => (List.mem_append.mp he).elim (h e) (k e)

lemma prepend (h : (Weft.Adds w) C t d U) :
    (Weft.Adds w) C t (w.d + d) (U.prepend (trunk w.d)) := by
  intro e he
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp he
  simpa only [Evt.recolor_atom, Evt.recolor_dur, Excursion.Spot.depth_prepend, trunk,
    List.length_replicate, Nat.add_assoc, Nat.add_lt_add_iff_left, Nat.add_right_inj] using h x hx

lemma spin (h : (Weft.Adds w) C t d U) (i) : (Weft.Adds w) C t d (Weft.spin w 0 i U) := by
  intro e he
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp he
  simpa only [Evt.recolor_atom, Evt.recolor_dur, Excursion.Spot.depth_twist] using h x hx

lemma wrap (h : (Weft.Adds w) C t d U) (o) :
    (Weft.Adds w) C t (w.d + d) (w.wrap t U o) := by
  have le := Nat.le_add_right w.d d
  have up : (Weft.Adds w) C t (w.d + d) (w.up t) := by
    intro e he
    refine .inr ⟨(Weft.upper_up w _ _ he).trans_le le, 1, Nat.one_pos, by omega, ?_⟩
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp he
    simp
  intro e he
  obtain ⟨r, hr, he⟩ := List.mem_flatMap.mp he
  have down : (Weft.Adds w) C t (w.d + d) ((Weft.spin w 0 r.rot (w.down t)).signed r.k) := by
    rw [← (Weft.spin_hom w ..).signed]
    apply spin
    rcases Nat.eq_zero_or_pos r.k with eq | pos
    · simp [eq, Adds]
    rw [signed_of_pos _ (Nat.cast_pos.mpr pos)]
    intro e he
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp he
    refine .inr ⟨(Weft.upper_down w _ _ hx).trans_le le, r.k, pos, Scheme.trips_k_le hr, ?_⟩
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx
    rfl
  exact down.append ((h.prepend.append up).spin r.rot) e he

end Adds

lemma adds_burst (t C l i) : (Weft.Adds w) C t (w.d * l) (Weft.burst w t C l i) := by
  induction l generalizing i with
  | zero => exact fun e he => .inl ⟨_, he, by simp, rfl⟩
  | succ l ih =>
    have tower := ih 0
    rw [burst_closed] at tower
    rw [Nat.mul_succ, Nat.add_comm _ w.d]
    cases i with
    | zero => exact tower.wrap false
    | succ i =>
      exact (ih i).prepend.append
        (fun e he => tower.wrap true e (List.mem_of_mem_drop he))

lemma upper_burst {H} {C : Excursion.Word Excursion.Spot} (h : C.Upper H) (t l i) :
    (Weft.burst w t C l i).Upper (w.d * l + H) := by
  intro e he
  rcases adds_burst t C l i e he with ⟨x, hx, hi, _⟩ | ⟨hi, _⟩
  · rw [hi]; exact Nat.add_lt_add_left (h x hx) _
  · exact hi.trans_le (Nat.le_add_right ..)

lemma mem_stamp (hv : w.Valid) (t U) : ∃ e ∈ w.wrap t U false, e.dur = t := by
  obtain ⟨L, hL, _⟩ := Scheme.head_trips hv.2.2 false
  have eq : (Weft.loop w) t U ⟨0, 1⟩ =
    w.down t ++ w.ret t U := by simp [loop, Excursion.Trip.word, spin_zero]
  change ∃ e ∈ (w.scheme.trips false).flatMap (Weft.loop w t U), _
  rw [hL, ite_eq_right (by decide), List.flatMap_cons, eq]
  exact ⟨_, List.mem_append_left _ (List.mem_append_left _
    (List.mem_map.mpr ⟨0, List.mem_range.mpr hv.2.1, rfl⟩)), rfl⟩

end Weft

/-! ## Endpoint compatibility -/

lemma Word.Trace.flatMap {a : List Ang} {α : Type}
    {L : List α} {f : α → Excursion.Word Excursion.Spot}
    (h : ∀ x ∈ L, Excursion.Word.Trace a (f x) a) : Excursion.Word.Trace a (L.flatMap f) a := by
  apply Excursion.Word.Trace.flatten
  simpa

namespace Weft
open Word
variable (w : Excursion.Weft)

lemma trace_down (t) : Excursion.Word.Trace [] (w.down t) (trunk w.d) := by
  unfold Excursion.Weft.down trunk
  induction w.d with
  | zero => exact .nil _
  | succ d ih =>
    rw [List.range_succ, List.map_append, List.replicate_add]
    exact ih.append (.cons ⟨⟨trunk d, 0, true⟩, t⟩ (.nil _))

lemma trace_up (t) : Excursion.Word.Trace (trunk w.d) (w.up t) [] := by
  unfold Excursion.Weft.up trunk
  induction w.d with
  | zero => exact .nil _
  | succ d ih =>
    rw [List.range_succ, List.reverse_append, List.map_append, List.replicate_add]
    exact .cons ⟨⟨trunk d, 0, false⟩, t⟩ ih

variable {w} {U : Excursion.Word Excursion.Spot}

lemma trace_ret (h : Excursion.Word.Trace [] U []) (t) :
    Excursion.Word.Trace (trunk w.d) (w.ret t U) [] := by
  have child := h.prepend (trunk w.d)
  rw [List.append_nil] at child
  exact child.append (Weft.trace_up w t)

lemma trace_loop (h : Excursion.Word.Trace [] U []) (t) {r : Excursion.Trip} (hr : 0 < r.k) :
    Excursion.Word.Trace [] (Weft.loop w t U r) [] := by
  rw [loop, Excursion.Trip.word, signed_of_pos _ (Nat.cast_pos.mpr hr)]
  exact (((Weft.trace_down w t).twist _).dil _).append ((trace_ret h t).twist _)

lemma trace_tower (h : Excursion.Word.Trace [] U [])
    (t l) : Excursion.Word.Trace [] (w.tower t U l) [] := by
  induction l with
  | zero => exact h
  | succ l ih =>
    exact Trace.flatMap (fun _ hr => trace_loop ih t (Scheme.trips_k_pos hr))

lemma trace_flap (hn : 0 < w.scheme.n) (h : Excursion.Word.Trace [] U []) (t) :
    Excursion.Word.Trace (trunk w.d) (w.flap t U) [] := by
  obtain ⟨L, pos, eq⟩ := (flap_open hn t U).2
  rw [eq]
  exact (Weft.trace_up w t).append (Trace.flatMap (fun _ hr => trace_loop h t (pos _ hr)))

lemma trace_train (hn : 0 < w.scheme.n) (h : Excursion.Word.Trace [] U []) (t l) :
    Excursion.Word.Trace (trunk (w.d * l)) (w.train t U l) [] := by
  induction l with
  | zero => rw [Nat.mul_zero]; exact .nil _
  | succ l ih =>
    have k := ih.prepend (trunk w.d)
    rw [List.append_nil] at k
    rw [Nat.mul_succ, Nat.add_comm _ w.d, trunk, List.replicate_add]
    exact k.append (trace_flap hn (trace_tower h t l) t)

lemma trace_series (h : Excursion.Word.Trace [] U []) {P : Excursion.Word ℕ} (hp : P.Positive) (l) :
    Excursion.Word.Trace [] (w.series U P l) [] := by
  apply Trace.flatMap
  intro e he
  rw [signed_of_pos _ (hp e he)]
  exact (trace_tower h ..).dil _

end Weft

/-! ## Acting on cyclic blocks -/

namespace Weft
open Word

variable {w : Excursion.Weft}

lemma Cyclic.parts {a U} (h : w.Cyclic a U) :
    ∃ L : List (Excursion.Word Excursion.Spot), L.flatten = U ∧ L.length ≤ U.length ∧
      ∀ X ∈ L, w.Block a X := by
  refine Cyclic.induction h ?_ ?_
  · intro X hx
    cases X with
    | nil => exact ⟨[], by simp⟩
    | cons x X => exact ⟨[x :: X], by simpa⟩
  · rintro X Y _ _ ⟨L, rfl, l, h⟩ ⟨M, rfl, m, k⟩
    exact ⟨L ++ M, List.flatten_append ..,
      by simpa only [List.length_append] using Nat.add_le_add l m,
      fun Z hz => (List.mem_append.mp hz).elim (h Z) (k Z)⟩

lemma shift_inch (hn : 0 < w.scheme.n) (a X i) :
    (Weft.spin w a i X).twist (w.shift a w.inch) = (Weft.spin w) a ((1 + i) % w.scheme.n) X := by
  have period : w.scheme.n • w.inch = 0 := by
    rw [Excursion.Weft.inch, ← AddCircle.coe_nsmul, nsmul_eq_mul, mul_inv_cancel₀ (by positivity)]
    exact AddCircle.coe_period _
  have turn (j : ℕ) : (j % w.scheme.n) • w.inch = j • w.inch := by
    conv_rhs => rw [← Nat.mod_add_div j w.scheme.n]
    rw [add_smul, mul_comm, mul_smul, period, smul_zero, add_zero]
  rw [spin, spin, twist_twist, turn, add_smul, one_smul]
  congr 1
  funext j
  simp only [Pi.add_apply, Excursion.Weft.shift]
  split
  · exact (smul_add ..).symm
  · exact add_zero _

/-- Rotation of a ring through one notch, the relation to which we'll apply the
cyclic identity. -/
def RotStep (s : Excursion.Scheme) (U V : Excursion.Word Excursion.Spot) : Prop :=
  ∃ f g f' g', U = s.word false f g ∧ V = s.word false f' g' ∧
    (∀ i, f' i = f ((1 + i) % s.n)) ∧ (∀ i, g' i = g ((1 + i) % s.n))

lemma rotStep_ring (hn : 0 < w.scheme.n) (a X Y) :
    RotStep w.scheme (w.ring a X Y false)
      ((w.ring a X Y false).twist (w.shift a w.inch)) := by
  rw [ring_eq, (twist_hom _).word]
  exact ⟨_, _, _, _, rfl, rfl, shift_inch hn a X, shift_inch hn a Y⟩

lemma Block.turn {a U} (h : w.Block a U) (hn : 0 < w.scheme.n) :
    let V := U.twist (w.shift a w.inch)
    V = U ∨ RotStep w.scheme U V ∨ RotStep w.scheme U.back V.back := by
  dsimp only
  rcases h with h | ⟨X, Y, _, _, rfl | rfl⟩
  · refine .inl (Word.recolor_self U (fun e he => ?_))
    refine (e.atom.twist_congr (δ₂ := 0) ?_).trans e.atom.twist_zero
    exact fun i hi => ite_eq_right (fun l => (hi.trans_lt (h e he)).not_ge l.1)
  · exact .inr (.inl (rotStep_ring hn ..))
  · rw [(twist_hom _).back, back_back, back_back]
    exact .inr (.inr (rotStep_ring hn ..))

end Weft
end VorticityPreparation.LaunchDepth

/-! ## Lift to schedules; equivalence at one opening step -/

namespace VorticityPreparation.Asymptotic.Hyper
open LaunchDepth

section Opening

variable (w : Excursion.HWeft)

def burst (t : Hyper ℝ) (C : Excursion.Schedule Excursion.Spot)
    (l i : Hyper ℕ) : Excursion.Schedule Excursion.Spot :=
  ⌜(Weft.burst (↧w)) ↧t ↧C ↧l ↧i⌝

def tower (t : Hyper ℝ) (C : Excursion.Schedule Excursion.Spot)
    (l : Hyper ℕ) : Excursion.Schedule Excursion.Spot :=
  ⌜(↧w).tower ↧t ↧C ↧l⌝

lemma burst_closed (t C l) : (burst w) t C l 0 =
    (tower w) t C l := by
  transfer i; exact Weft.burst_closed ..

lemma burst_diagonal (C l) : (burst w) (w.clock l) C l l = w.opened C l := by
  transfer i; exact Weft.burst_diagonal ..

lemma sky_eq (C l) : w.sky C l = (tower w) (w.clock l) C l := by transfer i; rfl

lemma series_eq (C P l) :
    w.series C P l = P.subst ⌜fun x => (↧w).sky ↧C (↧l + x)⌝ := by transfer i; rfl

lemma series_zero (C P) :
    w.series C P 0 = P.subst ⌜(↧w).sky ↧C⌝ := by transfer i; simp [Excursion.Weft.series]

lemma dur_burst {w : Excursion.HWeft} {t C l i e} (he : e ∈ (burst w) t C l i) :
    (∃ x ∈ C, x.dur = e.dur) ∨
    ∃ k : Hyper ℕ, 0 < k ∧ k ≤ w.scheme.q + 1 ∧ e.dur = k.up * t := by
  transfer j [he]
  rcases Weft.adds_burst _ _ _ _ _ he with ⟨x, hx, _, eq⟩ | ⟨_, h⟩
  · exact .inl ⟨x, hx, eq.symm⟩
  · exact .inr h

def Opens (w : Excursion.HWeft) (U V : Excursion.Schedule Excursion.Spot) :
    Prop := ⌜(Weft.Opens (↧w)) ↧U ↧V⌝.truth

variable {w} {U V : Excursion.Schedule Excursion.Spot}

/-- Adjacent partial openings differ by a *single* opening (at the front
of the word). -/
lemma opens_burst (hn : 0 < w.scheme.n) (t C) {l i} (hi : i < l) :
    (Opens w) (burst w t C l i)
      (burst w t C l (i + 1)) := by
  transfer j [hn, hi]
  exact Weft.opens_burst hn _ _ hi

lemma Opens.same [Scale] {X I : Type} {b : Excursion.Action Excursion.Spot X I}
    (h : (Opens w) U V) (ready : SchemeReady w.scheme) (L : b.Laws)
    (hu : b.Fits U) (hv : b.Fits V) : b.Same U V := by
  obtain ⟨F, G, B, rfl, rfl⟩ : ∃ F G B, U = w.scheme.word false F G ++ B ∧
      V = w.scheme.word true F G ++ B := by transfer i [h]; exact h
  exact Action.Laws.same_append L (ScheduleFits.left hu)
    (ScheduleFits.right hu) (ScheduleFits.left hv) (ScheduleFits.right hv)
    (Action.Same.symm (Symmetrization.opened L ready (ScheduleFits.left hu))) (Action.same_refl b _)

end Opening

/-! ## Invariance under cyclic symmetry -/

def RotStep (s : Excursion.HScheme) (U V : Excursion.Schedule Excursion.Spot) : Prop :=
  ⌜Weft.RotStep ↧s ↧U ↧V⌝.truth

def Turn (s : Excursion.HScheme) (U V : Excursion.Schedule Excursion.Spot) : Prop :=
  V = U ∨ (RotStep s) U V ∨ (RotStep s) U.back V.back

lemma Cyclic.parts {w : Excursion.HWeft} {a U} (h : w.Cyclic a U) (hn : 0 < w.scheme.n) :
    ∃ L : Hyper (List (Excursion.Word Excursion.Spot)), L.flatten = U ∧ L.length ≤ U.length ∧
      ∀ X ∈ L, Turn w.scheme X (X.twistAll (w.shift a w.inch)) := by
  unfold Turn
  transfer i [h, hn]
  obtain ⟨L, he, hl, h⟩ := Weft.Cyclic.parts h
  exact ⟨L, he, hl, fun X hx => Weft.Block.turn (h X hx) hn⟩

lemma twist_flatten (L : Hyper (List (Excursion.Word Excursion.Spot))) (δ) :
    L.flatten.twistAll δ = L.bind ⌜Excursion.Word.twist ↧δ⌝ := by
  transfer i
  conv_lhs => rw [← List.flatMap_id, (Word.twist_hom _).flatMap]
  rfl

lemma flatten_bind (L : Hyper (List (Excursion.Word Excursion.Spot))) : L.flatten = L.bind ⌜id⌝ := by
  transfer i; exact List.flatMap_id.symm

lemma Cyclic.take {w : Excursion.HWeft} {a U} (h : w.Cyclic a U) {i} (hi : i < U.length)
    (hd : (U.get i).atom.depth < w.d * a) : w.Cyclic a (U.take i) := by
  transfer j [h, hi, hd]
  exact Weft.Cyclic.take h _ hi (by simpa [hi] using hd)

variable [Scale] {s : Excursion.HScheme} {X I : Type} {b : Excursion.Action Excursion.Spot X I}
  (L : b.Laws) {U V : Excursion.Schedule Excursion.Spot}
include L

lemma RotStep.same (h : (RotStep s) U V) (ready : SchemeReady s)
    (hu : b.Fits U) : b.Same V U := by
  have hex : ∃ f g f' g', U = s.word false f g ∧ V = s.word false f' g' ∧
      (∀ i, f' i = f ⌜(1 + ↧i) % (↧s).n⌝) ∧ (∀ i, g' i = g ⌜(1 + ↧i) % (↧s).n⌝) := by
    transfer i [h]; exact h
  obtain ⟨f, g, f', g', rfl, rfl, hf, hg⟩ := hex
  exact Symmetrization.cyclic L ready hu 1 (fun i _ => hf i) (fun i _ => hg i)

lemma Turn.same (h : (Turn s) U V) (ready : SchemeReady s)
    (hu : b.Fits U) (hv : b.Fits V) : b.Same V U := by
  rcases h with rfl | h | h
  · exact Action.same_refl b _
  · exact h.same L ready hu
  · simpa using Action.Laws.same_back L (ScheduleFits.back hv)
      (ScheduleFits.back hu) (h.same L ready (ScheduleFits.back hu))

/-- Twisting the entire word by one notch here has no effect on the action.
Use the block decomposition; to compose equivalences we need a polynomial
bound on the number of blocks (hence the length assertion in `Cyclic.parts`). -/
lemma Cyclic.same {w : Excursion.HWeft} {a} (h : w.Cyclic a U)
    (ready : SchemeReady w.scheme) (hu : b.Fits U)
    (hv : b.Fits (U.twistAll (w.shift a w.inch))) :
    b.Same (U.twistAll (w.shift a w.inch)) U := by
  obtain ⟨P, rfl, len, h⟩ := Cyclic.parts h ready.pos
  have poly := (hu.length.mono len).poly
  rw [twist_flatten] at hv ⊢
  rw [flatten_bind] at hu ⊢
  refine Action.Laws.same_bind L hv hu poly
    (fun Y hy => Turn.same L ?_ ready (ScheduleFits.of_bind hu hy) (ScheduleFits.of_bind hv hy))
  convert h Y hy using 1 <;> transfer i <;> rfl

end VorticityPreparation.Asymptotic.Hyper

/-! ## Budget and certificates for the schedules -/

namespace VorticityPreparation.LaunchDepth
open Analysis.AsymptoticField Asymptotic.Hyper

section

variable [Scale]

/-- Sized with depth bound. -/
abbrev Sized (H : Hyper ℕ) := Excursion.ScheduleFits (fun s : Excursion.HSpot => s.depth < H)

namespace Sized

variable {C : Excursion.Schedule Excursion.Spot} {H K : Hyper ℕ}

lemma upper (h : Sized H C) : C.UpperDepth H := Hyper.upperDepth_iff.mpr fun _ he => h.atom he

lemma grow (h : Sized H C) (hk : H ≤ K) : Sized K C :=
  ScheduleFits.mono h fun _ hs => hs.trans_le hk

lemma twist (h : Sized H C) (δ) : Sized H (C.twistAll δ) := by
  have eq : C.twistAll δ = C.recolor ⌜Excursion.Spot.twist ↧δ⌝ := by transfer i; rfl
  rw [eq]
  refine ScheduleFits.recolor h (fun s hs => ?_)
  transfer i [hs]; simpa

lemma prepend (h : Sized H C) (a) : Sized (a.length + H) (C.prependAll a) := by
  have eq : C.prependAll a = C.recolor ⌜Excursion.Spot.prepend ↧a⌝ := by transfer i; rfl
  rw [eq]
  refine ScheduleFits.recolor h (fun s hs => ?_)
  transfer i [hs]; simpa

end Sized

namespace Drum.Valid

variable {d : Excursion.Drum} (v : d.Valid)
include v

lemma ready : SchemeReady d.w.scheme := by
  refine ⟨v.n_pos, v.q_big, v.trips.mono ?_⟩
  have h := v.N_pos
  transfer i [h]; exact Nat.le_self_pow h.ne' _

variable {C : Excursion.Schedule Excursion.Spot} {H s l : Hyper ℕ}

/-- Budget closure under as many wrappings as we need (also covers partial
opening). The relevant multiplicity for length is slow by `trips_small`. -/
lemma sized_burst {t : Hyper ℝ} (h : Sized H C) (ht : t.Slow) (hl : l ≤ d.N + d.j) (i) :
    Sized (d.w.d * l + H) (burst d.w t C l i) := by
  have step := ((Hyper.small_std 2).mul v.steps_small).mul (v.total_small.mono hl)
  refine ⟨((v.trips_small hl).mul (h.length.add step)).mono ?_, ?_, ?_⟩
  · have hn := v.n_pos
    transfer j [hn]; exact Weft.length_burst hn ..
  · intro e he
    rcases dur_burst he with ⟨x, hx, eq⟩ | ⟨k, _, hk, eq⟩
    · exact eq ▸ h.dur hx
    · rw [eq]; exact ((v.q_small.add Hyper.small_one).mono hk).slow.mul ht
  · have hu := h.upper
    transfer j [hu]; exact Weft.upper_burst hu _ _ _

lemma sized_tower {t : Hyper ℝ} (h : Sized H C) (ht : t.Slow) (hl : l ≤ d.N + d.j) :
    Sized (d.w.d * l + H) (tower d.w t C l) := by
  rw [← burst_closed]; exact Valid.sized_burst v h ht hl 0

lemma sized_sky (h : Sized H C) (hl : l ≤ d.N + d.j) :
    Sized (d.w.d * l + H) (d.w.sky C l) := by
  rw [sky_eq]; exact Valid.sized_tower v h (v.clk_slow l) hl

lemma sized_series (h : Sized H C) {P} (hp : Excursion.ScheduleFits (· ≤ s) P)
    (hl : l + s ≤ d.N + d.j) : Sized (d.w.d * (l + s) + H) (d.w.series C P l) := by
  rw [series_eq]
  refine ScheduleFits.subst hp (fun x hx => ?_)
  have le : l + x ≤ l + s := by transfer i [hx]; omega
  convert (Valid.sized_sky v h (le.trans hl)).grow
    (show d.w.d * (l + x) + H ≤ d.w.d * (l + s) + H by transfer i [le]; gcongr) using 1
  transfer i; rfl

lemma cap_ok (hl : l ≤ d.N + d.j) : d.w.d * l + d.w.d * d.N ≤ d.cap := by
  have hj := v.j_le
  transfer i [hl, hj]; rw [← Nat.mul_add]; exact Nat.mul_le_mul_left _ (by omega)

lemma series (h : d.Child C) {P} (hp : Excursion.ScheduleFits (· ≤ s) P) (hl : l + s ≤ d.N + d.j) :
    d.Fits (d.w.series C P l) ∧ d.w.Sym (d.w.series C P l) := by
  refine ⟨(Valid.sized_series v h.fits hp hl).grow (Valid.cap_ok v hl), ?_⟩
  have hs := h.sym
  transfer i [hs]; exact Weft.Sym.series hs _ _

lemma fits_seriesGap (h : d.Child C) {P} (hp : Excursion.ScheduleFits (· ≤ s) P) {f k g : Hyper ℕ}
    (hf : f ≤ l) (hk : k.Small) (hg : l + g + s ≤ d.N + d.j) :
    d.Fits (d.w.seriesGap C P l f k g) := by
  have eq : d.w.seriesGap C P l f k g =
      P.subst ⌜fun s => (↧d.w).skyGap ↧C (↧l + s) ↧f ↧k ↧g⌝ := by transfer i; rfl
  rw [eq]
  refine ScheduleFits.subst hp (fun x hx => ?_)
  have le : l + x + g ≤ d.N + d.j := by transfer i [hg, hx]; omega
  have hd : l + x - f ≤ d.N + d.j := by transfer i [le]; omega
  have hf' : f ≤ d.N + d.j := by transfer i [le, hf]; omega
  let p : Hyper (List Ang) := ⌜List.replicate ↧(d.w.d * g) 0⌝
  have ht := v.clk_slow (l + x + g)
  -- In a compressed sky, depth still counts the gap, but nothing more.
  have inner := Valid.sized_tower v h.fits ht hd
  have outer := Valid.sized_tower v (Sized.prepend (ScheduleFits.repeatN inner hk) p) ht hf'
  have dep : d.w.d * f + (p.length + (d.w.d * (l + x - f) + d.w.d * d.N)) ≤ d.cap := by
    apply le_trans _ (Valid.cap_ok v le)
    transfer i [hf]
    rw [List.length_replicate, ← add_assoc, ← add_assoc, ← Nat.mul_add, ← Nat.mul_add]
    exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (by omega)) _
  convert outer.grow dep using 1
  · rfl
  transfer i; rfl

omit v in
lemma fits_iff {X I} {b : Excursion.Action Excursion.Spot X I} (ha : b.allowed = d.allowed) (U) :
    b.Fits U ↔ d.Fits U := by rw [Excursion.Action.Fits, ha]

/-- Telescoping the equivalences along the chain of partial openings;
all intermediate schedules are within budget for the identity. -/
lemma same_opened
    {X I : Type} {b : Excursion.Action Excursion.Spot X I}
    (ha : b.allowed = d.allowed) (L : b.Laws)
    {C} (h : d.Child C) {l} (hl : l ≤ d.N + d.j) :
    b.Same (d.w.opened C l) (d.w.sky C l) := by
  rw [← burst_diagonal, sky_eq, ← burst_closed]
  let f (i) := burst d.w (d.w.clock l) C l i
  have fit (i) : b.Fits (f i) :=
    (fits_iff ha _).mpr ((Valid.sized_burst v h.fits (v.clk_slow l) hl i).grow
      (Valid.cap_ok v hl))
  have poly := (v.total_small.mono hl).poly
  exact Action.Same.symm (Action.Laws.same_chain L
    (f := f) poly (by unfold f; ni_hyper) (fun i _ => fit i)
    (fun _ hi => (opens_burst v.n_pos _ _ hi).same (Valid.ready v) L (fit _) (fit _)))

/-- Cyclic invariance under a one-notch twist. -/
lemma same_cyclic {X I : Type} (b : Excursion.Action Excursion.Spot X I)
    (L : b.Laws) (ha : d.allowed = b.allowed)
    {a W} (h : d.w.Cyclic a W) (hw : d.Fits W) :
    b.Same (W.twistAll (d.w.shift a d.w.inch)) W :=
  Cyclic.same (h := h) L (Valid.ready v)
    ((fits_iff ha.symm _).mpr hw)
    ((fits_iff ha.symm _).mpr (Sized.twist hw _))

lemma gap {C P s l f} (h : d.Child C) (hp : Excursion.ScheduleFits (· ≤ s) P) (hf : f ≤ l) :
    d.GapLaws C P s l f where
  mute g := by transfer i [hf]; exact Weft.mute_series _ _ _ _ hf
  adapted k := by transfer i; exact Gap.Family.adapted ..
  echo g := by
    transfer i
    exact (Gap.Echo.seriesGap _ _ _ _ _ _).imp (fun _ he => congrFun he)
  cyclic k g a ha := by
    have hs := h.sym
    transfer i [hs, ha]; exact Weft.Sym.seriesGap hs _ _ _ _ _ ha
  fits _ _ hk hg := Valid.fits_seriesGap v h hp hf hk hg

end Drum.Valid

end

end VorticityPreparation.LaunchDepth

end

end OAI.MathematicalPhysics.NavierStokes
