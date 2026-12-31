module

public import OAI.MathematicalPhysics.NewtonianGravity.Four.Spec
public import OAI.MathematicalPhysics.NewtonianGravity.One.Target
import OAI.MathematicalPhysics.NewtonianGravity.Input
import OAI.MathematicalPhysics.NewtonianGravity.One.Rates.Alternating
import OAI.MathematicalPhysics.NewtonianGravity.Four.Streams.Information
import OAI.MathematicalPhysics.NewtonianGravity.NC.CommonArith
import OAI.MathematicalPhysics.NewtonianGravity.NC.RunsQ
import OAI.MathematicalPhysics.NewtonianGravity.Normalization
import OAI.MathematicalPhysics.NewtonianGravity.Four.Lifetime
import OAI.MathematicalPhysics.NewtonianGravity.Four.Scheduler.Commands

/-!
# Realizing power pairs by playing effective command streams

Final assembly of the streams constructions. For each program:

* encode its commands as tuples of naturals;
* schedule them on the ghost tape, playing them at clock ticks;
* apply the tent construction driven by the scheduler's outputs;
* verify exact rational height readability in NC — besides
  scheduler access this uses simple rational and natural operations,
  powers with polynomially bounded exponents, and two bounded
  parallel searches (slot index and withdrawal target);
* apply blocks and our power/lifetime analysis.

Two contexts:

* Through-end activities for fixed data: produce `Target`s,
  using the height-profile budget guarantee across all slowdowns.
* Uniform lower volume bound as power targets depend on tape:
  via compact construction and the mirror.
-/

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Four.Streams

open Set Filter OAI.MathematicalPhysics.NewtonianGravity.One One.Rates NC
variable {N d : ℕ} {m : Mass (Fin N)}
variable {k : Kind} {a b : ℚ}

open Scheduler (Wheel Driven RunsCmd)

/-! ## Rendering profiles from the ghost tape -/

/-- We can render slot data in NC within the ghost bandwidth. -/
def Readable (P : Ghost → Track) : Prop :=
  ∀ {α : Type} {C : Ctx α} {τ j}, Slot C j → Hears C τ j 2 →
    RunsQ .nc C (fun v => (P (τ v)).y (j v)) ∧
    RunsQ .nc C (fun v => (P (τ v)).finish (j v))

section

variable {α β : Type} {C : Ctx α} {D : Ctx β} {j : α → ℕ} {p : β → α}

lemma plus (h : Slot C j) : Slot C (fun v => j v + 1) :=
  ⟨h.runs.succ, h.poly.succ⟩

lemma predSlot (h : Slot C j) : Slot C (fun v => j v - 1) :=
  ⟨h.runs.sub (Runs.const _), h.poly.sub _⟩

lemma indexSlot (hj : Slot C j) (e : Ext C D p)
    {i} (hi : Runs .nc D i) (h : ∀ᶠ v in D.l, i v < j (p v) + 1) : Slot D i :=
  ⟨hi, (e.poly hj.poly).mono (h.mono fun _ => Nat.le_of_lt_succ)⟩

lemma greatestSlot (h : Slot C j) {P : α → ℕ → Prop} [∀ v, DecidablePred (P v)]
    (hp : Each .nc C (fun v => j v + 1) P) :
    Slot C (fun v => Nat.findGreatest (P v) (j v)) := by
  refine ⟨(plus h).runs.of_least (plus h).poly
    (p := fun v i => ∀ k ≤ j v, P v k → k ≤ i) ?_ (Eventually.of_forall fun v => ?_),
    h.poly.mono (Eventually.of_forall fun _ => Nat.findGreatest_le _)⟩
  · intro δ D p e i hi _
    exact (h.runs.lift e).forall_le (e.poly h.poly)
      fun g _ hk hb => (hp (e.trans g) hk hb).imp (hk.le (hi.lift g))
  · refine ⟨Nat.lt_succ_iff.mpr (Nat.findGreatest_le _), fun _ => Nat.le_findGreatest,
      fun i _ hi => ?_⟩
    by_contra! h
    exact h.not_ge (hi _ (Nat.findGreatest_le _)
      (Nat.findGreatest_of_ne_zero rfl (Nat.ne_zero_of_lt h)))

lemma runs_base (F : Frame k a b) (h : Slot C j) :
    Runs .nc C (fun v => F.base (j v)) := by
  unfold Frame.base
  nc [h.runs, h.poly]

lemma runs_ticket (F : Frame k a b) (h : Slot C j) :
    Runs .nc C (fun v => F.ticket (j v)) := by
  have eq (t) : F.ticket t = if t = 0 then 0 else F.aim (t-1) := by cases t <;> rfl
  simp only [eq, Frame.aim]
  nc [h.runs, runs_base F (predSlot h)]

lemma slotSlot (F : Frame k a b) (h : Slot C j) :
    Slot C (fun v => F.slot (j v)) := by
  unfold Frame.slot
  apply greatestSlot h
  intro δ D p e i hi hb
  exact (runs_base F (indexSlot h e hi hb)).le (h.runs.lift e)

@[local nc] lemma runs_sign : RunsQ .nc C (fun _ => sign k) := by
  cases k <;> simp only [sign] <;> nc

@[local nc] lemma runs_incline {x : α → ℝ} (hx : RunsQ .nc C x) :
    RunsQ .nc C (fun v => incline k (x v)) := by
  unfold incline
  nc

variable {P : Ghost → Track} {τ : α → Ghost}

lemma earlier (h : Hears C τ j 2) {i} (hi : Slot C i) (le : ∀ v, i v ≤ j v) :
    Hears C τ i 2 :=
  h.weaker hi.runs (Eventually.of_forall fun v =>
    Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.size_le_size (le v))) _)

lemma Readable.start (h : Readable P) (hj : Slot C j) (r : Hears C τ j 2) :
    RunsQ .nc C (fun v => (P (τ v)).start (j v)) := by
  have eq z t : (P z).start t = if t = 0 then 0 else (P z).finish (t-1) := by cases t <;> rfl
  have prev := h (predSlot hj) (earlier r (predSlot hj) (fun _ => Nat.sub_le ..))
  simp only [eq]
  nc [hj.runs, prev.2]

lemma Suitable.cap {F : Frame k a b} (hs : Suitable N d F) : ∃ c : ℚ, F.cap = c := by
  cases k
  · exact hs.L_rat
  · exact ⟨0, Rat.cast_zero.symm⟩

-- Query at bit-block j. Find slot t (≤ j) in NC.
-- Render current and previous slot data; then heights use
-- only frame constants, cell indices and rational algebra.
lemma Readable.signed {F : Frame k a b} {G}
    (h : Readable P) (hs : Suitable N d F) :
    ChatQ m G (fun _ τ => F.signed (P τ)) := by
  refine ⟨2, ?_⟩
  intro α C z τ j _ hj r
  have t := slotSlot F hj
  have rt := earlier r t (fun _ => (F.strict_base.id_le _).trans (F.slot_left _))
  obtain ⟨ry, rf⟩ := h t rt
  obtain ⟨l, hl⟩ := hs.L_rat
  obtain ⟨u, hu⟩ := hs.U_rat
  obtain ⟨c, hc⟩ := hs.cap
  simp only [Frame.signed, Frame.height, Frame.tent, Frame.chase, hl, hu, hc]
  nc [hj.runs, runs_base F t, runs_base F (plus t), h.start t rt]

-- The bandwidth covers scheduler access even at the next slot.
lemma hears_next (h : Hears C τ j 2) {i} (hi : Slot C i)
    (hle : ∀ᶠ v in C.l, i v ≤ j v + 1) :
    Runs .nc C (fun v => (τ v).take (i v).size) := by
  refine h.take hi.runs.size (hle.mono fun v hv =>
    ((Nat.size_le_size hv).trans (size_add ..)).trans ?_)
  rw [bandwidth, Nat.size_one]
  omega

end

/-- A family of tracks (one for each input and clock) is playable if:
there's a computable family of command streams; and, using any wheel
driven from ghost tape, we can read track data with the needed bandwidth,
producing exactly the intended tracks (including the slowdown) whenever
that wheel plays one of the streams. -/
def Playable {X : Type} [Rep X] (o : Oracle) (p : X → (ℕ → ℕ) → Track) : Prop :=
  ∃ (r : ℕ) (cmd : X → Fin r → ℕ → ℕ), Comp o cmd ∧
    ∀ (A : Ghost → Wheel r), Driven A →
      ∃ P, Readable P ∧ ∀ {x τ}, RunsCmd (A τ) (cmd x) → P τ = p x (A τ).count

variable {X : Type} [Rep X] {o : Oracle}

section Codec

-- Fields: two numerator parts, denominator, level.
def pack (y : ℕ → ℚ) (l : ℕ → ℕ) (f : Fin 4) (i : ℕ) : ℕ :=
  if f = 0 then (y i).num.toNat
  else if f = 1 then (-(y i).num).toNat
  else if f = 2 then (y i).den
  else l i

lemma pack_comp : Comp o pack := by unfold pack; effective

def tune (a : ℚ) (w : Wheel 4) (t : ℕ) : ℝ :=
  if w.count t = 0 then a else ((w.msg 0 t : ℝ) - w.msg 1 t) / w.msg 2 t

variable {y : ℕ → ℚ} {l : ℕ → ℕ} {w : Wheel 4}

lemma tune_pack (a : ℚ) (h : RunsCmd w (pack y l)) :
    tune a w = held a w.count (fun i => y i) := by
  have eq (q : ℚ) : ((q.num.toNat : ℝ) - (-q.num).toNat) / q.den = (q : ℝ) := by
    rw [Rat.cast_def q]
    congr 1
    exact_mod_cast Int.toNat_sub_toNat_neg q.num
  funext t
  simp only [tune, held, h.msg]
  split
  · rfl
  · exact eq _

lemma level_pack (h : RunsCmd w (pack y l)) (hl : l 0 = 0) :
    w.msg 3 = fun t => l (w.count t - 1) := by
  funext t
  rw [h.msg]
  split
  next he => rw [he]; exact hl.symm
  · rfl

variable {A : Ghost → Wheel 4} {α : Type} {C : Ctx α} {τ : α → Ghost} {t : α → ℕ}

lemma runs_tune (a : ℚ) (h : Driven A) (ht : Slot C t) (r : Hears C τ t 2) :
    RunsQ .nc C (fun v => tune a (A (τ v)) (t v)) := by
  obtain ⟨rk, rm⟩ := h ht (hears_next r ht (Eventually.of_forall fun _ => Nat.le_succ _))
  unfold tune
  nc [rm 0, rm 1, rm 2]

lemma target_slot (h : Driven A) (ht : Slot C t) (r : Hears C τ t 2) :
    Slot C (fun v => target ((A (τ v)).msg 3) (t v)) := by
  refine ⟨?_, (plus ht).poly.mono (Eventually.of_forall fun _ => target_le)⟩
  have m := (h ht (hears_next r ht (Eventually.of_forall fun _ => Nat.le_succ _))).2 3
  have n := (h (plus ht) (hears_next r (plus ht) (Eventually.of_forall fun _ => le_rfl))).2 3
  unfold target
  refine (m.lt n).ite (plus ht).runs (greatestSlot ht ?_).runs
  intro β D p e i hi hb
  have s := indexSlot ht e hi hb
  have rp : Hears D (fun v => τ (p v)) (fun v => t (p v)) 2 := Runs.lift r e
  exact ((h s (hears_next rp s (hb.mono fun _ => le_of_lt))).2 3).eq (n.lift e)

end Codec

attribute [local effective] pack_comp

lemma play_stream (F : Frame k a b)
    {y : X → ℕ → ℚ} (cy : Comp o y) :
    Playable o (fun x j => F.stream (held a j (fun t => y x t))) := by
  refine ⟨_, fun x => pack (y x) (fun _ => 0), by effective,
    fun A h => ⟨fun τ => F.stream (tune a (A τ)), ?_, fun play =>
      congrArg _ (tune_pack a play)⟩⟩
  intro α C τ t ht r
  have ry := runs_tune a h ht r
  exact ⟨ry, (runs_incline ry).mul (RunsQ.natCast (runs_base F (plus ht)))⟩

def Frame.replay (F : Frame k a b) (y : ℕ → ℚ) (l j : ℕ → ℕ) :=
  F.revise (fun t => l (j t - 1)) (held a j (fun t => y t))

lemma play_revise (F : Frame k a b)
    {y : X → ℕ → ℚ} {l : X → ℕ → ℕ} (cy : Comp o y) (cl : Comp o l)
    (hl : ∀ x, l x 0 = 0) :
    Playable o (fun x => F.replay (y x) (l x)) := by
  refine ⟨_, fun x => pack (y x) (l x), by effective,
    fun A h => ⟨fun τ => F.revise ((A τ).msg 3) (tune a (A τ)), ?_, fun play => ?_⟩⟩
  · intro α C τ t ht r
    exact ⟨runs_tune a h ht r, RunsQ.natCast (runs_ticket F (target_slot h ht r))⟩
  · exact congrArg₂ F.revise (level_pack play (hl _)) (tune_pack _ play)

-- For pulse requests read a message only at a clock tick.
def stroke (w : Wheel 1) (t : ℕ) :=
  if w.count t = w.count (t+1) then 0 else w.msg 0 (t+1)

lemma stroke_play {w : Wheel 1} {p : ℕ → ℕ} (h : RunsCmd w (fun _ => p)) :
    stroke w = emit w.count p := by
  funext t
  rw [stroke, emit, h.msg]
  rcases (h.pace.mono t.le_succ).eq_or_lt with e | lt
  · rw [ite_eq_left e, ite_eq_left e]
  · rw [ite_eq_right lt.ne, ite_eq_right (Nat.ne_zero_of_lt lt), ite_eq_right lt.ne,
    (h.pace.step t).antisymm lt]
    rfl

lemma play_pulse (F : Frame .expl a b) {p : X → ℕ → ℕ} (cp : Comp o p) :
    Playable o (fun x j => F.pulse (emit j (p x))) := by
  refine ⟨1, fun x _ => p x, by effective,
    fun A h => ⟨fun τ => F.pulse (stroke (A τ)), ?_, fun play => congrArg _ (stroke_play play)⟩⟩
  intro α C τ t ht r
  have m := (h ht (hears_next r ht (Eventually.of_forall fun _ => Nat.le_succ _))).1
  obtain ⟨n, rm⟩ := h (plus ht) (hears_next r (plus ht) (Eventually.of_forall fun _ => le_rfl))
  have rs : Runs .nc C (fun v => stroke (A (τ v)) (t v)) :=
    (m.eq n).ite (Runs.const _) (rm 0)
  have eq (x : ℝ) (u : ℕ) :
      Frame.dip x u = if u = 0 then x else min x ((u-1 : ℕ) : ℝ) := by cases u <;> rfl
  refine ⟨RunsQ.ratCast a, ?_⟩
  simp only [Frame.pulse, eq]
  nc [runs_ticket F ht]

/-! ## Scores

We now give the playable tracks meeting power prescriptions,
based on the appropriate cuts (uniform in an optional input).
-/

structure Works (m : Mass (Fin N)) (F : Frame k a b) (P : Track) (c : ℝ)
    (goal : Aim N d) : Prop where
  ok : F.OK N P
  charge : Charge (Frame.due P (Real.log 2)) c
  hit {s x time} (obs : Reads m s x 1 (F.signed P) time) : goal s x

/-- Schedule data to realize end prescriptions indexed by x.
All clocks allowed; fixed parameters, admissible and rational;
fixed budget bound c for slot dues. -/
def Score (m : Mass (Fin N)) (o : Oracle) (goal : X → Aim N d) : Prop :=
  ∃ (k : Kind) (a b : ℚ) (F : Frame k a b), ∃ p c,
    Suitable N d F ∧ Playable o p ∧
    ∀ x j, Clock j → Works m F (p x j) c (goal x)

variable {r s : ℝ}

-- First reciprocate the cuts and apply the limit lemma.
-- Then slowdown preserves the bounds (Span.held).
-- Play the resulting stream in a suitable frame.
lemma finiteScore [Sharp X] (m : Mass (Fin N))
    (hd : d = 2 ∨ d = 3) (hrs : r ≤ s) (hi : Icc r s ⊆ k.interior N d)
    {f g : X → ℝ} (h : ∀ x, r ≤ f x ∧ f x ≤ g x ∧ g x ≤ s)
    (cf : Comp (jump o) (fun x => lower (f x)))
    (cg : Comp (jump o) (fun x => upper (g x))) :
    Score (d := d) m o (fun x => k.Powers (f x) (g x) m) := by
  obtain ⟨a, b, band, hb⟩ := exists_band hrs hi
  have le x := (h x).2.1
  have fh x := hb _ ⟨(h x).1, (le x).trans (h x).2.2⟩
  have gh x := hb _ ⟨(h x).1.trans (le x), (h x).2.2⟩
  obtain ⟨y, cy, hy⟩ := exists_stream (EffReal.lower_inv cg (fun x => (gh x).1))
    (EffReal.upper_inv cf (fun x => (fh x).1))
    (fun x => ⟨(gh x).2.1, (fh x).2.2, inv_anti₀ (fh x).1 (le x)⟩)
  obtain ⟨F, hf⟩ := band.frame hd
  refine ⟨_, _, _, F, _, cost tiny 0, hf, play_stream F cy, fun x j hj => ?_⟩
  have h' := (hy x).held hj
  refine ⟨⟨F.stream_valid h'.mem, fun _ _ => rfl⟩,
    F.stream_cost h'.mem _ Frame.log_pos, fun obs => ?_⟩
  simpa only [inv_inv] using F.stream_result (inv_pos.mpr (gh x).1)
    (inv_pos.mpr (fh x).1) h' obs

lemma Frame.OK.six (hn : 6 ≤ N) {F : Frame k a b} {P} (h : F.Valid P) :
    F.OK N P := ⟨h, fun h => (h.not_ge hn).elim⟩

def reviseCap := 1 + cost tiny 0 * 2

lemma revise_works (hn : 6 ≤ N) (F : Frame k a b)
    {u : ℝ} {l : ℕ → ℕ} {y : ℕ → ℚ} (hu : 0 < u)
    (hy : Revisions a b u⁻¹ l (fun t => y t))
    (mono : k = .super → Monotone l) {j} (hj : Clock j) :
    Works (d := d) m F (F.replay y l j) reviseCap (k.Powers u ⊤ m) := by
  have hmono (he : k = .super) : Monotone (fun t => l (j t - 1)) :=
    (mono he).comp hj.pred.mono
  have h' := hy.held hj
  refine ⟨Frame.OK.six hn (F.revise_valid h'.mem hmono),
    F.revise_cost h'.toStair _ Frame.log_pos, fun obs => ?_⟩
  simpa only [inv_inv] using F.revise_result hmono (inv_pos.mpr hu) h' obs

-- For infinite upper power use a revisable sequence
-- (without drops in the superhyperbolic case).
lemma mixed_sequences [Sharp X] {f : X → ℝ}
    (cf : Comp (if k = .expl then jump (jump o) else jump o) (fun x => upper (f x)))
    (hf : ∀ x, f x ∈ Icc (a : ℝ) b) :
    ∃ (l : X → ℕ → ℕ) (y : X → ℕ → ℚ), Comp o l ∧ Comp o y ∧
      (∀ x, Revisions a b (f x) (l x) (fun t => y x t)) ∧
      (∀ x, k = .super → Monotone (l x)) := by
  cases k with
  | expl =>
    obtain ⟨l, y, cl, cy, hy⟩ := exists_revisions (o := o) cf hf
    exact ⟨l, y, cl, cy, hy, by simp⟩
  | super =>
    -- No withdrawal before slowdown.
    obtain ⟨y, cy, hy⟩ := exists_stream (o := o) (l := fun _ => a)
      (by effective) cf (fun x => ⟨le_rfl, (hf x).2, (hf x).1⟩)
    exact ⟨fun _ i => i, y, by effective, cy,
      fun x => ⟨⟨rfl, fun _ => le_rfl, tendsto_id⟩, (hy x).mem,
        fun c hc => ((hy x).upper c hc).mono fun _ h _ => h,
        (hy x).high.mono fun _ h => ⟨fun _ h => h, h⟩⟩, fun _ _ => monotone_id⟩

lemma mixedScore [Sharp X] (m : Mass (Fin N))
    (hd : d = 2 ∨ d = 3) (hn : k = .super → 6 ≤ N)
    (hrs : r ≤ s) (hi : Icc r s ⊆ k.interior N d)
    {f : X → ℝ} (h : ∀ x, f x ∈ Icc r s)
    (cf : Comp (if k = .expl then jump (jump o) else jump o) (fun x => lower (f x))) :
    Score (d := d) m o (fun x => k.Powers (f x) ⊤ m) := by
  obtain ⟨a, b, band, hb⟩ := exists_band hrs hi
  have six : 6 ≤ N := by cases k; exact band.six; exact hn rfl
  have pos x := (hb _ (h x)).1
  obtain ⟨l, y, cl, cy, hy, mono⟩ := mixed_sequences (EffReal.upper_inv cf pos)
    (fun x => (hb _ (h x)).2)
  obtain ⟨F, hf⟩ := band.frame hd
  exact ⟨_, _, _, F, _, reviseCap, hf, play_revise F cy cl (fun x => (hy x).start),
    fun x _ => revise_works six F (pos x) (hy x) (mono x)⟩

/-! ## Fixed-input theorem -/

@[expose] public def joined (m : Mass (Fin N)) (z : ℝ) := ojoin (massOracle m) (realCode z)

/-- At fixed (centered invariant plus 2) `z`. For any
intermediate oracle `B` between mass oracle and mass oracle joined
with `z`, we produce a `Target` (for Paper I palette blocks),
for any of the three goals `sol`, `powers`, `degree`.
This is for just one end; lifetime conclusions are conditional
on the augmented launch oracle being able to compute `z`,
as it can on a centered joint with that invariant. We work here
in raw units (this will be applied after normalization). -/
public structure Fixed (m : Mass (Fin N)) (d : ℕ) (z : ℝ) (B : Oracle) : Prop where
  dim : d = 2 ∨ d = 3
  mass : Comp B m
  base : Comp (joined m z) B

namespace Fixed

variable {z : ℝ} {B : Oracle} {x : Phase (Fin N) d}
variable (H : Fixed m d z B)
include H

-- For a fixed input we use programs ignoring
-- a dummy input (specialize at 0). Each faithful ghost both produces a
-- track and determines the clock it corresponds to.
-- Apply the profile theorem to these tracks.
lemma run {F : Frame k a b} (hs : Suitable N d F)
    {p : ℕ → (ℕ → ℕ) → Track} (play : Playable B p)
    (c : ℝ) {goal : Aim N d}
    (ok : ∀ j, Clock j → Fast (joined m z) j → Works m F (p 0 j) c goal) :
    Target m z goal := by
  obtain ⟨r, cmd, cc, hp⟩ := play
  obtain ⟨A, dA, match_, g, cg, hg⟩ := Scheduler.wheelFixed m z
    ((cc.app (Comp.nat_val 0)).mono H.base)
  obtain ⟨P, read, eq⟩ := hp A dA
  have works τ (ht : Echo.Faithful m z τ) : Works m F (P τ) c goal := by
    rw [eq (match_ τ ht)]
    have pace := (match_ τ ht).pace
    exact ok _ pace ⟨g, cg, fun _ _ h => (hg τ ht _).trans (pace.mono h)⟩
  exact Target.of_profile _ (read.signed hs) hs.bottom hs.top
    (fun τ ht => (works τ ht).ok.steps)
    ⟨_, fun τ ht => (works τ ht).ok.budget (works τ ht).charge⟩
    (fun τ ht _ _ _ obs => (works τ ht).hit obs)

lemma of_score {goal : Aim N d} (h : Score m B (fun _ : ℕ => goal)) :
    Target m z goal := by
  obtain ⟨_, _, _, _, _, c, hs, play, ok⟩ := h
  exact H.run hs play c fun j hj _ => ok 0 j hj

lemma mass_X : Comp (launchOracle B x) m := H.mass.mono Comp.launch_base

lemma joined_X (cz : Comp (launchOracle B x) z) :
    Comp (launchOracle B x) (joined m z) :=
  (Comp.massOracle_iff.mpr H.mass_X).join cz.realCode_of_real

public lemma sol {α : ℝ} (hn : 6 ≤ N) (cα : Comp B (lower α)) :
    Target (d := d) m z (fun s x =>
      Kind.expl.Powers ⊤ ⊤ m s x ∧
      (Comp (launchOracle B x) z →
        Sol (launchOracle B x) ((m.vf d).life s x).toReal α)) := by
  obtain ⟨F, hs⟩ := (single_band hn).frame H.dim
  obtain ⟨w, cw, sw, compare⟩ := pulse_requests F cα
  refine H.run hs (play_pulse F cw.const)
    (1 + (cost tiny 0 + (∑' i, weight (w i)))) (fun j hj fj => ?_)
  have em := hj.hasSum_emit sw
  have se := em.summable
  have charge := F.pulse_cost se
  rw [em.tsum_eq] at charge
  have h := F.pulse_valid (emit j w)
  refine ⟨Frame.OK.six hn h, charge, fun obs => ?_⟩
  have sum := (F.pulse_total se).1
  refine ⟨⟨obs.explosive sum, obs.powers_top sum (F.pulse_not_small se)⟩, fun cz => ?_⟩
  exact ((h.life H.mass_X Comp.launch_state charge.summable obs).trans
    (compare Comp.launch_base hj (fj.mono (H.joined_X cz)))).sol

variable {u v : EReal}

public lemma powers (h : k.Range N d u v) (cuts : k.PowerCuts B u v) :
    Target (d := d) m z (k.Powers u v m) := by
  obtain ⟨a, ha, rfl⟩ | ⟨hn, rfl⟩ := h.1
  · have ca := cuts.1 (EReal.coe_ne_top _)
    obtain ⟨b, hb, rfl⟩ | ⟨hn, rfl⟩ := h.2.1
    · have le := EReal.coe_le_coe_iff.mp h.2.2
      rw [ite_eq_right (fun h => EReal.coe_ne_top _ h.2)] at ca
      exact H.of_score (finiteScore m H.dim le
        (Kind.interior_ordConnected.out ha hb)
        (fun _ => ⟨le_rfl, le, le_rfl⟩) ca.const (cuts.2 (EReal.coe_ne_top _)).const)
    · simp only [and_true] at ca
      exact H.of_score (mixedScore m H.dim (fun _ => hn) le_rfl
        (Kind.interior_ordConnected.out ha ha) (fun _ => ⟨le_rfl, le_rfl⟩) ca.const)
  · obtain rfl := top_unique h.2.2
    cases k with
    | expl => exact (H.sol (α := 0) hn (by effective)).mono fun _ _ => And.left
    | super =>
      exact (build_exp hn H.dim m z).mono fun _ _ h => ⟨h.1, h.2.1, h.2.2.1⟩

variable {C : Oracle}

omit H in
lemma degree_of_iff {X : Oracle} {T : ℝ}
    (h : ∀ o, Comp o X → (Comp o T ↔ Comp o C)) : Deg X T C :=
  ⟨(h _ Comp.ojoin_left).mp (Comp.realCode_iff'.mp Comp.ojoin_right),
    ((h _ Comp.ojoin_left).mpr Comp.ojoin_right).realCode_of_real⟩

lemma degree_mixed (hn : 6 ≤ N) {r : ℝ} (hr : r ∈ Kind.expl.interior N d)
    (h : Ce B C) (cr : Comp (jump (ojoin B C)) (lower r)) :
    Target (d := d) m z (fun s x =>
      Kind.expl.Powers r ⊤ m s x ∧
      (Comp (launchOracle B x) z →
        Deg (launchOracle B x) ((m.vf d).life s x).toReal C)) := by
  obtain ⟨a, b, band, hb⟩ := exists_band le_rfl (Kind.interior_ordConnected.out hr hr)
  obtain ⟨pos, hr'⟩ := hb _ ⟨le_rfl, le_rfl⟩
  have cut := (EffReal.upper_inv cr.const (fun _ => pos)).app (Comp.nat_val 0)
  obtain ⟨l, y, cl, cy, hy, fast⟩ := Priority.degree_revisions h hr' cut
  obtain ⟨F, hs⟩ := band.frame H.dim
  refine H.run hs (play_revise F cy.const cl.const (fun _ => hy.start)) reviseCap
    (fun j hj fj => ?_)
  have works := revise_works (m := m) (d := d) hn F pos hy (by simp) hj
  refine ⟨works.ok, works.charge, fun obs =>
    ⟨works.hit obs, fun cz => degree_of_iff fun o co => ?_⟩⟩
  have cb := Comp.launch_base.mono co
  exact (Frame.revise_life (H.mass.mono cb) (Comp.launch_state.mono co)
    hj.pred (fj.pred.mono ((H.joined_X cz).mono co))
    hy.toStair (cl.mono cb) (hy.held hj).mem obs).trans (fast cb)

-- Mixed case by revisions as above; both infinite via Solovay;
-- both finite needs no further construction since lifetime computable.
public lemma degree (hn : 6 ≤ N) (h : Kind.expl.Range N d u v) (cuts : DegreeCuts B C u v) :
    Target (d := d) m z (fun s x =>
      Kind.expl.Powers u v m s x ∧
      (Comp (launchOracle B x) z →
        Deg (launchOracle B x) ((m.vf d).life s x).toReal C)) := by
  by_cases hv : v = ⊤
  · rw [DegreeCuts, ite_eq_left hv] at cuts
    subst v
    obtain ⟨r, hr, rfl⟩ | ⟨-, rfl⟩ := h.1
    · exact H.degree_mixed hn hr cuts.1 (cuts.2 (EReal.coe_ne_top _))
    · obtain ⟨α, -, cα, eq⟩ := cuts.1.real
      exact (H.sol hn cα).mono fun _ _ ht =>
        ⟨ht.1, fun cz => (ht.2 cz).sameDegree.trans (eq.mono Comp.launch_base)⟩
  · rw [DegreeCuts, ite_eq_right hv] at cuts
    refine (H.powers h cuts.2).mono fun _ _ ht => ⟨ht, fun _ => degree_of_iff fun o co => ?_⟩
    exact iff_of_true (Comp.life_real_of_finite_upper
      (H.mass_X.mono co) (Comp.launch_state.mono co) ht.1
      (ht.2.2.trans_lt (lt_top_iff_ne_top.mpr hv)))
      (cuts.1.mono (Comp.launch_base.mono co))

end Fixed

/-! ## Variable-input probability theorem -/

open MeasureTheory

variable {n : ℕ} {lev : Level d} {μ : Measure (Phase (Fin N) d)}

abbrev Tape := ℕ → Bool

def tape (z : ℝ) : Tape := binary (mirror z)

lemma tape_comp : CompOn o tape reflected := by
  apply Comp.comp_binary
  · unfold mirror
    effective
  · rintro ⟨_, _hz, hirr⟩ ⟨n, k, he⟩
    exact hirr ⟨k / 2^n, by
      push_cast
      exact (div_eq_iff (by positivity)).mpr he.symm⟩

lemma tape_eq {z} (hz : z ∈ reflected) : fraction (tape z) = mirror z :=
  (fraction_binary _).trans (Int.fract_eq_self.mpr ⟨hz.1.1.le, hz.1.2⟩)

variable (pb : PaletteBlocks)
  (hex : VariableExperiment m lev μ) (hn : 5 ≤ N) (R : Readings N d n) (w : ℕ)

def unanimous (m : Mass (Fin N)) (R : Readings N d n) (w : ℕ) :=
  R.agree m w ∩ {x | (m.vf d).life .past x = ⊤}

section
include pb hex hn

-- Now x is the tape with fraction the mirrored input scalar.
-- Use anchored readings and volume comparison.
-- All clocks allowed again; no budget condition needed.
lemma run_variable {F : Frame k a b} (hs : Suitable N d F)
    {p : Tape → (ℕ → ℕ) → Track} (play : Playable (massOracle m) p)
    (ok : ∀ x j, Clock j → F.OK N (p x j)) :
    ∃ c : ℝ, 0 < c ∧ ∀ r s : ℝ, Ioo r s ⊆ Ioo 0 1 → ∀ E,
      (∀ x, fraction x ∈ Ioo r s → ∀ j, Clock j →
        ∀ z ∈ unanimous m R w, Anchored m .future z 1 (F.signed (p x j)) c → z ∈ E) →
      c * (s-r) ≤ μ.real E := by
  obtain ⟨_, cmd, cc, hp⟩ := play
  obtain ⟨A, dA, match_⟩ := Scheduler.wheelVariable m
    (cmd := fun z => cmd (tape z)) (cc.comp tape_comp)
  obtain ⟨P, read, eq⟩ := hp A dA
  obtain ⟨c, hc, reflect⟩ := hex.reflect pb hn R w _ (read.signed hs) hs.bottom hs.top
    (fun z hz τ ht =>
      have play := match_ z hz τ ht
      (eq play).symm ▸ (ok _ _ play.pace).steps)
  refine ⟨c, hc, fun r s h E hE => reflect r s h E (fun z hz hz' τ ht => ?_)⟩
  have play := match_ z hz τ ht
  rw [eq play]
  exact hE _ ((tape_eq hz).symm ▸ hz') _ play.pace

lemma of_score (goal : ℝ → Aim N d)
    (h : Score m (massOracle m) (fun t => goal (fraction t))) :
    ∃ c : ℝ, 0 < c ∧ ∀ r s : ℝ, Ioo r s ⊆ Ioo 0 1 →
      c * (s-r) ≤ μ.real {z | z ∈ unanimous m R w ∧ ∃ x ∈ Ioo r s, goal x .future z} := by
  obtain ⟨_, _, _, _, _, _, hs, play, ok⟩ := h
  obtain ⟨c, hc, hit⟩ := run_variable pb hex hn R w hs play
    (fun _ _ hj => (ok _ _ hj).ok)
  exact ⟨c, hc, fun r s h => hit r s h _ (fun _ hx _ hj _ hz ⟨_, obs, _⟩ =>
    ⟨hz, _, hx, (ok _ _ hj).hit obs⟩)⟩

lemma realizeAt : RealizeAt m μ (unanimous m R w) := by
  constructor
  · intro k r s f g hi h hf hg
    have le := ((h 0).1.trans (h 0).2.1).trans (h 0).2.2
    exact of_score pb hex hn R w (fun x => k.Powers (f x) (g x) m)
      (finiteScore m hex.dim le hi (fun t => h (fraction t))
        (hf.comp Comp.comp_fraction) (hg.comp Comp.comp_fraction))
  · intro r s f hi h hf
    have le := (h 0).1.trans (h 0).2
    exact of_score pb hex hn R w (fun x => Kind.expl.Powers (f x) ⊤ m)
      (mixedScore m hex.dim (by simp) le hi (fun t => h (fraction t)) (hf.comp Comp.comp_fraction))
  · intro six A cA
    obtain ⟨p, cp, hp⟩ := delay_weights (cA.comp Comp.comp_fraction)
    obtain ⟨F, hs⟩ := (single_band six).frame hex.dim
    obtain ⟨c, hc, hit⟩ := run_variable pb hex hn R w hs
      (play_pulse F cp) (fun _ _ _ => Frame.OK.six six (F.pulse_valid _))
    refine ⟨c, hc, fun l r s h fail => hit r s h _ (fun t ht j hj z hz anchor => ?_)⟩
    obtain ⟨e, he, sum⟩ := hp t (fail _ ht).1
    have le : l < e := lt_of_not_ge fun ge => he ((fail _ ht).2 e ge)
    have em := hj.hasSum_emit sum.summable
    obtain ⟨hs, total⟩ := F.pulse_total em.summable
    rw [em.tsum_eq, sum.tsum_eq] at total
    have delay := (mul_le_mul_of_nonneg_left ((Nat.cast_le.mpr le.le).trans total) hc.le).trans
      (anchor.delay hs)
    obtain ⟨_, obs, -⟩ := anchor
    exact ⟨hz, obs.explosive hs, delay⟩

end

/-- Uniform lower volume bounds with prescription of powers
(or of long delays). -/
public theorem realize (pb : PaletteBlocks) : RealizeSpec := by
  intro N d m lev μ h hn n R w
  exact realizeAt pb h hn R w

end OAI.MathematicalPhysics.NewtonianGravity.Four.Streams
