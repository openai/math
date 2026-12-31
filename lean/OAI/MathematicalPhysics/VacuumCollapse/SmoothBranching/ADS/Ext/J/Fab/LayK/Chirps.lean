module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Fab.LayK.Canvas
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Fab.LoomChoir

/-!
# Choosing the music

1. `prelude`: the draft has sufficient accuracy and repetition,
   and the scores are playable.
2. `chirps`: now we can chirp and have a sheet satisfying
   `Track.Music`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Fab.LayK

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

/-!
## The first score sheet

We keep a global sheet of reeds (`Track`). This gives local
scores for probes and locks, at their respective sites. Eventually
we will use chime readout on these scores.

This file goes up to the **pre-chirp** sheet. After the loom drafts
the frequencies and initial levels, we have:

* playable scores, because of the templates on the canvas;
* accuracy with respect to the macroscopic plan (including at pivot
  legs, where the conservation laws help);
* exact copies covering the probe campaigns and the core significant
  lock expansions.

See `Track.Raw` and `prelude`. The sheet is ready for chirps.
-/

section
noncomputable section
open Det Det.Tanner Fab.Code Det.Code Macro ZoomCalc

variable [Zoom] [Request] [Design] [Forecast] {s : Stage} {h : Header s} {t : Ticket h}

-- Avoid expanding the large hardware sizes during unification.

attribute [local irreducible] mass Cab.extra

variable {N : ℕ} {τ : ℝ} {w : Wiring t}

@[expose] public section

/-! ### Score conventions -/

section
omit [Request] [Design] [Forecast]
variable {r r' : Reed}

theorem reed_eq (b : r.B = r'.B) (q : r.q = r'.q)
    (spin : r.spin = r'.spin) (level : r.level = r'.level) :
    r = r' :=
  Prod.ext (Prod.ext b q) (Prod.ext spin level)

/-- Orient. -/
def signed (k : ℤˣ) (r : Reed) : Reed :=
  if k = 1 then r else r.opp

theorem signed_valid (k : ℤˣ) (hr : r.Valid) : (signed k r).Valid := by
  unfold signed
  split
  · exact hr
  · refine ⟨?_, hr.int, hr.nonneg⟩
    change -r.spin = 1 ∨ -r.spin = -1
    rcases hr.spin with h | h <;> simp [h]

theorem signed_local (k : ℤˣ) (r : Reed) (d : K) :
    signed k (localReed d r) = localReed d (signed k r) := by
  simp only [signed]
  split
  · rfl
  · refine reed_eq ?_ rfl rfl rfl
    change -(r.B - d * r.q) = -r.B - d * -r.q
    rw [mul_neg, sub_neg_eq_add, neg_sub', sub_neg_eq_add]

theorem signed_price (k : ℤˣ) {p : ℝ} (h : Price p (r - r')) :
    Price p (signed k r - signed k r') := by
  unfold signed
  split
  · exact h
  · refine ⟨?_, ?_, h.snd.snd⟩
    · change Price _ (-r.1 - -r'.1)
      rw [← neg_sub']; exact h.fst.neg
    · change Price _ (-r.spin - -r'.spin)
      rw [← neg_sub']; exact h.snd.fst.neg

/-- Level-only update. -/
def bend (r : Reed) (v : K) : Reed := (r.1, r.spin, r.level + v)

theorem bend_add (r : Reed) (v : K) : bend r v = r + (0, 0, v) :=
  Prod.ext (add_zero _).symm (Prod.ext (add_zero _).symm rfl)

theorem bend_zero (r : Reed) : bend r 0 = r :=
  reed_eq rfl rfl rfl (add_zero _)

theorem signed_bend (k : ℤˣ) (r : Reed) (v : K) :
    signed k (bend r v) = bend (signed k r) v := by
  unfold signed
  split <;> rfl

variable {A R : Type} [Reps A R] {S : Set A} {f : A → Reed}

theorem signed_lifts {k : A → ℤˣ} (hk : LiftsOn k S) (hf : LiftsOn f S) :
    LiftsOn (fun a => signed (k a) (f a)) S :=
  (hk.eq (.const 1)).if_then_else hf
    (hf.fst.neg.pair (hf.snd.fst.neg.pair hf.snd.snd))

end

theorem signed_leg (k : ℤˣ) (r : Reed) :
    asLeg s (signed k r) = orient k (asLeg s r) := by
  rcases Int.units_eq_one_or k with rfl | rfl
  · rw [orient_one]; rfl
  · rw [orient_neg]; exact asLeg_opp _ _

/-! ### Sheets -/

/-- A pod port (false: probe, true: buddy). -/
abbrev leaf (w : Wiring t) (x : t.Ex) (j : Bool) : w.Port := (w.pod x, j)

/-- Its occurrences. -/
abbrev note (w : Wiring t) (x : t.Ex) (j : Bool)
    (i : Quire ((format t x.1).n j)) : w.Wave :=
  w.leg (leaf w x j) i

theorem seat_false (c : Cab s) (i) : (c.seat false i).2 = false := by
  cases i using tailCases
  · rw [Cab.seat_old]
  · rw [Cab.seat_last]

structure Track (w : Wiring t) where
  reed : w.Wave → Reed

namespace Track

variable (r : Track w)

def there (d : K) (i : w.Wave) : Reed := localReed d (r.reed i)

/-- Reed at its site. -/
def own (i : w.Wave) := r.there (w.pos i) i

def score (d : K) (u : Stave N w.Wave) : Score N :=
  fun i => signed (u i).1 (r.there d (u i).2)

def lock (l : w.Lock) := r.score (N := N) (w.checkPos l.1)

def probe (x : t.Ex) : Score (len t x.1) :=
  r.score (w.site x) (w.portList (leaf w x false))

theorem probe_eq (x i) :
    r.probe x i = signed (markSign i) (r.own (note w x false i)) := rfl

def add (v : w.Wave → K) : Track w := ⟨fun i => bend (r.reed i) (v i)⟩

theorem add_own (v i) : (r.add v).own i = bend (r.own i) (v i) := rfl

theorem lifts_add {v} (hr : Lifts r.reed) (hv : Lifts v) : Lifts (r.add v).reed :=
  hr.fst.pair (hr.snd.fst.pair (hr.snd.snd.add hv))

theorem lifts_there {A R : Type} [Reps A R] {S : Set A} {d : A → K} {i : A → w.Wave}
    (hr : Lifts r.reed) (hd : LiftsOn d S) (hi : LiftsOn i S) :
    LiftsOn (fun a => r.there (d a) (i a)) S :=
  have h := hi.post hr
  ((h.fst.fst.sub (hd.mul h.fst.snd)).pair h.fst.snd).pair h.snd

theorem lifts_own (hw : w.Valid) (hr : Lifts r.reed) : Lifts r.own :=
  r.lifts_there hr hw.weave.pos_lifts .id

/-! ### Pre-chirp specification -/

/-- Accuracy for tagging: spins global, actions global, and buddy
charges exact. Validity and site bounds. -/
structure InTune (p : Plan t) : Prop where
  valid (i) : (r.reed i).Valid
  tall (i) : Tall s (r.own i)
  spin (i) : (r.reed i).spin = (p.sketch w i).spin
  action (i) : Price (s.ny 0.5) ((asLeg s (r.reed i)).I - (p.sketch w i).I)
  charge (x i) :
    let j := note w x true i
    (asLeg s (r.reed j)).q = (p.sketch w j).q

structure Raw [Stencil] (p : Plan t) : Prop extends r.InTune p where
  lifts : Lifts r.reed
  copy {i j} : w.Copy i j → (p.sketch w i).I = (p.sketch w j).I → r.own i = r.own j
  probe (x) : (r.probe x).Playable s
  accuracy (x) : Price (s.ny 0.5) ((r.probe x).shape s - p.probe x.1 x.2.1)
  lock {N l} {u : Stave N _} : Script w l u → (r.lock l u).Playable s

variable {r} {p : Plan t}

theorem valid_score (hr : ∀ i, (r.reed i).Valid) (d) (u : Stave N _) (i) :
    (r.score d u i).Valid :=
  signed_valid _ (localReed_valid _ (hr _))

theorem InTune.shift (hr : r.InTune p) (hs : s.Valid) {v} (hv : ∀ i, Step s (v i)) :
    (r.add v).InTune p := by
  have close (i) : Price (s.ny 0.5) (asLeg s ((r.add v).own i) - asLeg s (r.own i)) := by
    rw [add_own, bend_add]
    exact (hr.tall i).chirp (hv i)
  have tall (i) := (hr.tall i).change ((close i).high (ny_pos s (by norm_num)))
  exact
    { valid i := ⟨(hr.valid i).spin, (hr.valid i).int.add ((hv i).int hs), (tall i).level_pos.le⟩
      tall := tall
      spin := hr.spin
      action i := Price.sub_trans (b := (asLeg s (r.reed i)).I) (close i).snd (hr.action i)
      charge := hr.charge }

theorem score_add (r : Track w) (v d) (u : Stave N _) (i) :
    (r.add v).score d u i = bend (r.score d u i) (v (u i).2) :=
  signed_bend _ (r.there d (u i).2) _

theorem Raw.lock_add [Stencil] [StencilLaw] (hr : r.Raw p) (hs : s.Valid)
    {v} (hv : ∀ i, Step s (v i)) {l} {u : Stave N _} (hu : Script w l u) :
    ((r.add v).lock l u).Playable s := by
  have ok := hr.lock hu
  refine ok.change (valid_score (hr.toInTune.shift hs hv).valid _ _) ?_
  refine Price.high (p := s.ny 0.5) ?_ (ny_pos s (by norm_num))
  intro i
  change Price _ (asLeg s ((r.add v).score _ _ i) - asLeg s (r.lock l u i))
  rw [score_add, bend_add]
  exact (ok.tall hs i).chirp (hv _)

end Track

/-- Draft on the sheet. -/
def Plan.track (p : Plan t) (w : Wiring t) (d : Loom.Draft w.shop) : Track w :=
  ⟨fun i => (d.x i, (p.sketch w i).spin, d.level i)⟩

end

/-! ### The input and its standards -/

variable [Stencil] {p : Plan t} {f : w.Wave → Leg ℝ} {d : Loom.Draft w.shop}

/-- Hardware, canvas and first draft, all fitting the plan. -/
structure Backing (τ : ℝ) (p : Plan t) (f : w.Wave → Leg ℝ)
    (d : Loom.Draft w.shop) : Prop where
  wiring : w.Valid
  plan : p.Valid τ
  canvas : p.Canvas w τ f
  draft : d.Valid s w.weave (p.art w f)

namespace Backing

variable (a : Backing τ p f d)
include a

theorem lifts : Lifts (p.track w d).reed :=
  a.draft.lifts.pair (a.canvas.art.lifts_spin.pair a.draft.lifts_level)

theorem valid (i) : ((p.track w d).reed i).Valid :=
  ⟨a.canvas.art.spin i, (a.draft.level i).2, (a.draft.level i).1⟩

theorem pitch (i) (z) :
    (asLeg s ((p.track w d).there z i)).y = (d.x i).pitch - z :=
  Coord.site_pitch (a.draft.positive i).ne' z

theorem action (i) :
    Price (s.ny 0.5) ((asLeg s ((p.track w d).reed i)).I - (p.sketch w i).I) := by
  change Price _ ((_ + _) / |(d.x i).q| - _)
  rw [abs_of_pos (a.draft.positive i)]
  exact (a.draft.fine_action i).mono ((ny_mono s (by norm_num)).le)

theorem shadow (i) {z} (hz : Shadows (w.pos i - z) 0) :
    Shadows (asLeg s ((p.track w d).there z i)) (f i) := by
  have act : Shadows (asLeg s ((p.track w d).reed i)).I (f i).I :=
    shadows_carry (a.canvas.art.shadow_action i) ((a.action i).high (ny_pos s (by norm_num)))
  have y : Shadows (asLeg s ((p.track w d).there z i)).y (f i).y := by
    rw [a.pitch, ← sub_add_sub_cancel _ (w.pos i) z]
    rw [← add_zero (f i).y]
    exact (a.draft.shadow_y i).add hz
  exact ((a.draft.shadow_q i).pair (y.pair (a.canvas.spin i))).pair act

theorem tall (i) : Tall s ((p.track w d).own i) :=
  ⟨f i, a.shadow i (by rw [sub_self]; exact .zero),
    (a.canvas.art.positive i).ne', a.canvas.art.action i⟩

theorem playable (z) (u : Stave N w.Wave)
    (tem : Template s.model (onStave f u))
    (near : ∀ i, Shadows (w.pos (u i).2 - z) 0) :
    ((p.track w d).score z u).Playable s := by
  refine ⟨Track.valid_score a.valid z u, _, tem, Shadows.pi fun i => ?_⟩
  rw [Score.shape, Track.score, signed_leg]
  exact orient_shadows _ (a.shadow _ (near i))

theorem probe (x) : ((p.track w d).probe x).Playable s :=
  a.playable _ _ (a.canvas.probe x) (fun _ => by
    change Shadows (w.site x - w.site x) _
    rw [sub_self]; exact .zero)

theorem lock {l} {u : Stave N _} (hu : Script w l u) :
    ((p.track w d).lock l u).Playable s :=
  a.playable _ _ (a.canvas.lock hu) (fun i => a.wiring.lock_near (hu.mem i))

theorem own_B (i) :
    ((p.track w d).own i).B = d.y w.weave i * (d.x i).q :=
  have y : ((p.track w d).own i).B / (d.x i).q = d.y w.weave i :=
    a.pitch i (w.pos i)
  (div_eq_iff (a.draft.positive i).ne').mp y

theorem copy {i j} (e : w.Copy i j)
    (g : (p.sketch w i).I = (p.sketch w j).I) :
    (p.track w d).own i = (p.track w d).own j := by
  have q := a.draft.repeat_q i j e
  have charge : (d.x i).q = (d.x j).q :=
    (div_left_inj' (n_pos s).ne').mp q
  refine reed_eq ?_ charge (a.canvas.art.repeat_spin i j e) (a.draft.repeat_level q g)
  rw [a.own_B, a.own_B, charge, a.draft.repeat_y i j e]

end Backing

/-! ### Using conservation at a pivot

If the port dot product is accurate to an additive subgroup's
tolerance and so are all nonpivot occurrences, so is the pivot.
Take the trivial group for exactness.
-/

section
omit [Request] [Design] [Forecast] [Stencil]

def tolerance (p : ℝ) : AddSubgroup K where
  carrier := {x | Price p x}
  zero_mem' := show Price p (0 : K) from Price.zero
  add_mem' {x y} := Price.add (p := p) (a := x) (b := y)
  neg_mem' {x} := Price.neg (p := p) (a := x)

theorem accurate {A : Type} (u : Stave N A) (G : AddSubgroup K)
    {v w : A → K} (dot : u.word.dot v - u.word.dot w ∈ G) (k : Quire N)
    (free : ∀ i, i ≠ k → v (u i).2 - w (u i).2 ∈ G) (i : Quire N) :
    v (u i).2 - w (u i).2 ∈ G := by
  by_cases e : i = k
  · subst i
    rw [← Word.dot_sub, u.dot, ← Finset.add_sum_erase _ _ (Finset.mem_univ k)] at dot
    have center := (G.add_mem_cancel_right (G.sum_mem
      (fun i hi => G.zsmul_mem (free i (Finset.mem_erase.mp hi).1) _))).mp dot
    have c := G.zsmul_mem center (u k).1⁻¹.val
    rwa [← mul_smul, Units.inv_mul, one_smul] at c
  · exact free i e

/-- Extract normalized charge, site moment. -/
def charge (n : K) : Coord →+ K where
  toFun z := z.q / n
  map_zero' := zero_div n
  map_add' _ _ := add_div ..

def site (n z : K) : Coord →+ K where
  toFun x := (x.site z).b / n
  map_zero' := by
    change (0 - z * 0) / _ = _
    simp
  map_add' x y := by
    change (x.b + y.b - z * (x.q + y.q)) / n = _
    rw [mul_add, add_sub_add_comm, add_div]
    rfl

end

namespace Backing

variable (a : Backing τ p f d)
include a

theorem totals : w.Totals d.x :=
  a.wiring.totals _ a.draft.readout

theorem fixed (x j i) : w.color (note w x j i) = none :=
  (a.wiring.scene.fixed _).mpr ⟨x, _, rfl⟩

theorem free (x j i) (hi : i ≠ .inl 0) : Loom.Free w.shop (note w x j i) := by
  refine (a.wiring.free_arm ..).mpr ?_
  intro b e
  obtain rfl : j = b := (format t x.1).seat_eq e
  exact hi ((format t x.1).seat_injective j e)

/-! #### Exact pod charges -/

theorem dot_charge (x j) :
    (w.port (leaf w x j)).dot (d.q s) =
      (w.port (leaf w x j)).dot (fun i => (p.sketch w i).q) := by
  let u := w.portList (leaf w x j)
  refine (Word.map_dot _ (charge s.n) d.x).symm.trans
    (Eq.trans ?_ (dot_q (p.sketch w) u).symm)
  cases j
  · change ((w.probe x).dot d.x).q / s.n = _
    rw [(a.totals.tiny x).1, zero_div]
    exact (a.plan.probe x.1 x.2.1).charge.symm
  · change (((w.dummy x).dot d.x).site (w.site x)).q / s.n = _
    rw [a.totals.buddy x]
    exact (mul_div_assoc ..).trans (a.plan.buddy x.1 x.2.1).symm

theorem charges (x j i) : d.q s (note w x j i) = (p.sketch w (note w x j i)).q :=
  sub_eq_zero.mp (accurate (w.portList (leaf w x j)) ⊥
    (sub_eq_zero.mpr (a.dot_charge x j)) (.inl 0)
    (fun k e => sub_eq_zero.mpr (a.draft.exact_q _ (a.fixed ..) (a.free _ _ k e))) i)

/-! #### Probe pitches -/

variable (x : t.Ex)

theorem dot_site :
    Price (s.ny 0.5) ((w.probe x).dot (fun i => site s.n (w.site x) (d.x i)) -
      (w.probe x).dot (fun i => moment (p.sketch w i))) := by
  have plan : (w.probe x).dot (fun i => moment (p.sketch w i)) = 0 :=
    (dot_b _ (w.portList (leaf w x false))).trans (a.plan.probe x.1 x.2.1).pitch
  erw [plan, sub_zero, ← Word.map_dot]
  change Price _ ((((w.probe x).dot d.x).b - _ * ((w.probe x).dot d.x).q) / s.n)
  rw [(a.totals.tiny x).1, mul_zero, sub_zero]
  exact ((a.totals.tiny x).2.div (n_price s).low).mono (by eprice [s.weight_pos])

theorem delta (i) :
    let u := note w x false i
    site s.n (w.site x) (d.x u) - moment (p.sketch w u)
      = d.q s u * (d.y w.weave u - (p.sketch w u).y) := by
  intro u
  rw [mul_sub, moment, ← a.charges]
  congr 1
  change ((p.track w d).own u).B / s.n = _
  rw [a.own_B, mul_div_assoc, mul_comm]
  rfl

theorem exact_q (i) : ExactPrice 0 (d.q s i) :=
  (a.draft.shadow_q i).exactPrice (a.canvas.art.positive i).ne'

omit a [Stencil] in
theorem first (i) : w.first (note w x false i) = true := by
  change (!((format t x.1).seat false i).2) = true
  rw [seat_false]; rfl

theorem free_site (i) (hi : i ≠ .inl 0) :
    Price (s.ny 0.5) (site s.n (w.site x) (d.x (note w x false i)) -
        moment (p.sketch w (note w x false i))) := by
  rw [a.delta x]
  have y := a.draft.fine_y _ (a.free x false i hi) (first x i)
  exact ((a.exact_q _).price.mul y).mono (zero_add _).ge

theorem pitches (i) :
    Price (s.ny 0.5) (d.y w.weave (note w x false i) -
        (p.sketch w (note w x false i)).y) := by
  let u := note w x false i
  have pr : Price (s.ny 0.5) (site s.n (w.site x) (d.x u) -
      moment (p.sketch w u)) :=
    accurate (w.portList (leaf w x false)) (tolerance _)
      (a.dot_site x) (.inl 0) (a.free_site x) i
  rw [a.delta x] at pr
  have z := pr.div (a.exact_q u).low
  rwa [sub_zero, mul_div_cancel_left₀ _ (a.exact_q u).ne_zero] at z

theorem accuracy :
    Price (s.ny 0.5) (((p.track w d).probe x).shape s - p.probe x.1 x.2.1) := by
  intro i
  let u := note w x false i
  change Price _ (asLeg s ((p.track w d).probe x i) - orient (markSign i) (p.sketch w u))
  rw [Track.probe_eq, signed_leg]
  refine ⟨⟨?_, ?_, ?_⟩, a.action u⟩
  · change Price _ (_ * d.q s u - _ * (p.sketch w u).q)
    rw [a.charges, sub_self]
    exact .zero
  · change Price _ ((asLeg s ((p.track w d).there _ u)).y - (p.sketch w u).y)
    rw [a.pitch]
    exact a.pitches x i
  · change Price _ (_ * (p.sketch w u).spin - _ * (p.sketch w u).spin)
    rw [sub_self]
    exact .zero

theorem raw : (p.track w d).Raw p where
  valid := a.valid
  tall := a.tall
  spin _ := rfl
  action := a.action
  charge x := a.charges x true
  lifts := a.lifts
  copy := a.copy
  probe := a.probe
  lock := a.lock
  accuracy := a.accuracy

end Backing

/-- The pre-chirp sheet is ready. -/
public theorem prelude (hp : p.Valid τ) (hw : w.Valid) (hf : p.Canvas w τ f)
    (hd : d.Valid s w.weave (p.art w f)) :
    (p.track w d).Raw p :=
  Backing.raw ⟨hw, hp, hf, hd⟩

end
end

/-!
## Chirping both probes and locks

Given a pre-chirp sheet (`Track.Raw`), find small level steps on all
waves to prepare a new sheet (`Track.Music`):

* First choose chirps to sound the probes, grouping by batch, sharing
  chirps by Latin cell. This affects principal probe slots only.
* We also need **replay**: for favored chirps, a full copy of a batch
  with those chirps. This uses our clone assignments. Every step table
  on the cells was nominated by a clone; all variants on each line,
  including in the clone, had identical scores and so share the cut.
  Thus for good pings, the nomination was used!
* This already gives campaigns on this sheet, which will be augmented
  with precise matching properties later.
* Next choose chirps to sound the locks. These feel the probe steps
  through boundary legs; no problem for playability. We group by graph
  check, combining significant checks across experiments in a batch.
  Share chirps by principal deck hue.
* This ensures exact copies on significant check hardware. We also
  get exact pairs of probe legs across repeating Latin cells, and
  exact copies of non-pod significant primary legs.

See `chirps`. Cf. ADS jfabric, end of "Congruences and level cubes";
here we do this for Latin tests.
-/

noncomputable section
open Det Det.Tanner Fab.Code Det.Code Macro ZoomCalc

variable [Zoom] [Request] [Design] [Forecast] {s : Stage} {h : Header s} {t : Ticket h}

-- Avoid expanding the large hardware sizes during unification.

attribute [local irreducible] mass Cab.extra

variable {w : Wiring t}

@[expose] public section

namespace Track

variable (r : Track w)

/-- Identical at both bonded slots, in each wave's own site. -/
def Dyad (i j : w.Wave) : Prop :=
  r.own i = r.own j ∧ r.own (w.bond i) = r.own (w.bond j)

/-- A batch exhibits a tuple of scores (using the reference
variant on each line). -/
inductive Exhibits (accept : t.Batch → Prop) : ∀ N, (Line → Score N) → Prop
| batch (b) : accept b →
    Exhibits accept (len t b) (fun l => r.probe (b, l, 0))

variable [Stencil] [Chime]

/-- Specifications on the port part of the sheet. -/
structure Songs (p : Plan t) : Prop where
  probe (x) : (r.probe x).Sounded s
  pod (b l l' v v' i) : Rhymes l l' i →
    r.Dyad (note w (b, l, v) false i) (note w (b, l', v') false i)
  spill {x y : t.Ex} (k z) : x.1 = y.1 → Cab.light (none : Cab s) z = true →
    r.own (w.arm (w.lit x (some k)) z) = r.own (w.arm (w.lit y (some k)) z)
  campaign (layer tone) : s.Need layer tone → ∀ bin place,
    Campaign s (r.Exhibits (p.For layer tone bin place))

/-- The post-chirp sheet. -/
structure Music (p : Plan t) : Prop extends r.InTune p, r.Songs p where
  lock {N l} {u : Stave N _} : Script w l u → (r.lock l u).Sounded s
  patch {x y : t.Ex} (k z) : x.1 = y.1 →
    r.own (w.wire (w.row x k) z) = r.own (w.wire (w.row y k) z)

end Track
end

variable {τ : ℝ} {p : Plan t} {r : Track w} {N : ℕ}

section
omit [Request] [Design] [Forecast]

/-- Reading a score through a length mask. -/
def resize (n : ℕ) (g : Score N) : Score n :=
  if h : N = n then h ▸ g else 0

theorem resized (g : Score N) : resize N g = g := dite_eq_left rfl

theorem lifts_resize {A R : Type} [Reps A R] {S : Set A} {g : A → Score N}
    (hg : LiftsOn g S) (n : ℕ) :
    LiftsOn (fun a => resize n (g a)) S := by
  by_cases h : N = n
  · subst n; simpa only [resized]
  · exact (LiftsOn.const 0).congr fun _ _ => by rw [resize, dite_eq_right h]

end

/-- The actual chirping at any performance event gives a sounded score. -/
theorem sounds [Stencil] [StencilLaw] [Chime] {I G : Tablet} {J : Type}
    {c : Choir I G J} {u cut} (e : c.Performance s cut u)
    (hs : s.Valid) (i : I) (hi : c.length i = N) :
    ((c.score N i).chirp (u (c.group i) ∘ c.key i)).Sounded s :=
  ⟨_, (e.plays hi).chirp hs fun _ => e.step ..,
    (e.ping hi).mono (ny_mono s (by norm_num)).le⟩

/-- Steps on arms, on wires, and combined. -/
abbrev Tap (w : Wiring t) := w.Pair × Panel s → K
abbrev Buzz (w : Wiring t) := w.Check × h.deck.Patch → K
def blend (a : Tap w) (b : Buzz w) : w.Wave → K := Sum.elim a b

/-! ### Probe choir -/

def front (p : Plan t) (r : Track w) : Choir (Tablet.of t.Ex) t.Batch Cell where
  group x := x.1
  length x := len t x.1
  score n x := resize n (r.probe x)
  key x := x.2.1.cell
  nominate := p.nom

/-- Reading at an externally specified format. -/
def reading (r : Track w) (c : Cab s) (x : t.Ex) : Score (c.n false) :=
  fun i => signed (markSign i) (r.own (w.arm (w.pod x) (c.seat false i)))

theorem lifts_read (c : Cab s) (hr : Lifts r.own) : Lifts (reading r c) := by
  have pair : Lifts w.pod := (LiftsOn.id.pair (.const _)).inl
  refine LiftsOn.pi fun i => signed_lifts (.const _) (((pair.pair (.const _)).inl).post hr)

theorem read_at (p : Plan t) (r : Track w) {x : t.Ex} {c : Cab s}
    (hc : format t x.1 = c) :
    (front p r).length x = c.n false ∧
    (front p r).score (c.n false) x = reading r c x := by
  subst c
  exact ⟨rfl, resized (r.probe x)⟩

theorem front_valid [Stencil]
    (hw : w.Valid) (hp : p.Valid τ) (hr : r.Raw p) :
    (front p r).Valid s where
  group := LiftsOn.id.fst
  finite b := (Set.finite_range (Prod.mk b)).subset fun x hx =>
    ⟨x.2, Prod.ext hx.symm rfl⟩
  length := (LiftsOn.id.fst.post hp.ticket.layer).standard
    (fun i => Cab.n (some i) false)
  score n := by
    have k : Lifts (fun x : t.Ex => format t x.1) :=
      (LiftsOn.id.fst.post hp.ticket.layer).opt_some
    suffices Lifts ((front p r).score n) from this.mono (Set.subset_univ _)
    refine by_key k fun c =>
      ((lifts_resize (lifts_read c (r.lifts_own hw hr.lifts)) n).mono
        (Set.subset_univ _)).congr ?_
    rintro x ⟨_, rfl⟩
    rfl
  playable := by
    rintro n x rfl
    change (resize (len t x.1) _).Playable s
    rw [resized]
    exact hr.probe x
  key i j := LiftsOn.id.snd.fst.standard fun l => Line.cell l i = j
  injective _ := Line.injective _
  nominate := hp.lifts_nom.apply
  step := hp.nom

/-! ### Putting the probe chirps on the hardware -/

section
variable (w)

/-- Injection of the principal probe slots. -/
def button (x : t.Ex × Fin 5) : w.Pair × Panel s :=
  (w.pod x.1, (format t x.1.1).seat false (.inl x.2))

theorem button_inj : Function.Injective (button w) := by
  rintro ⟨x, i⟩ ⟨y, j⟩ e
  obtain rfl : x = y := congrArg Prod.fst (Sum.inl.inj (congrArg Prod.fst e))
  obtain rfl : i = j :=
    Sum.inl.inj ((format t x.1).seat_injective false (congrArg Prod.snd e))
  rfl

theorem button_lifts (ht : t.Valid) : Lifts (button w) :=
  ((LiftsOn.id.fst.pair (.const _)).inl).pair
    (((LiftsOn.id.fst.fst.post ht.layer).pair LiftsOn.id.snd).standard
      fun z => Cab.seat (some z.1) false (.inl z.2))

variable (u : t.Batch → Cell → K)

/-- Principal steps selected by cell; zero on the other port waves. -/
def tap : Tap w :=
  Function.extend (button w) (fun x => u x.1.1 (x.1.2.1.cell x.2)) (fun _ => 0)

theorem tap_on (x) : tap w u (button w x) = u x.1.1 (x.1.2.1.cell x.2) :=
  (button_inj w).extend_apply _ _ _

theorem tap_off {j} (hj : j ∉ Set.range (button w)) : tap w u j = 0 :=
  Function.extend_apply' _ _ _ hj

theorem tap_lifts (ht : t.Valid) (hu : Lifts u) : Lifts (tap w u) := by
  refine lifts_extend (button_lifts w ht) (button_inj w) ?_ (.const 0)
  have k : Lifts (fun x : t.Ex × Fin 5 => x.1.2.1.cell x.2) :=
    (LiftsOn.id.fst.snd.fst.pair LiftsOn.id.snd).standard (Function.uncurry Line.cell)
  exact (entry (LiftsOn.id.fst.fst.post hu) k :)

theorem tap_step (hu : ∀ b j, Step s (u b j)) (i) : Step s (tap w u i) := by
  by_cases h : i ∈ Set.range (button w)
  · obtain ⟨_, rfl⟩ := h
    rw [tap_on]; exact hu ..
  · rw [tap_off _ _ h]; exact zero_step s

variable {w} (v : Buzz w)

def pulse := blend (tap w u) v

theorem press (x i) :
    pulse u v (note w x false (.inl i)) = u x.1 (x.2.1.cell i) :=
  tap_on w u (x, i)

theorem extra (x i) : pulse u v (note w x false (.inr i)) = 0 := by
  refine tap_off w u ?_
  rintro ⟨⟨y, j⟩, e⟩
  obtain rfl : y = x := congrArg Prod.fst (Sum.inl.inj (congrArg Prod.fst e))
  have : (Sum.inl j : Quire (len t y.1)) = .inr i :=
    (format t y.1).seat_injective false (congrArg Prod.snd e)
  contradiction

theorem mate (x i) : pulse u v (w.bond (note w x false i)) = 0 := by
  refine tap_off w u ?_
  rintro ⟨_, e⟩
  have h : false = (!((format t x.1).seat false i).2) :=
    congrArg Prod.snd (congrArg Prod.snd e)
  rw [seat_false] at h
  contradiction

theorem spill (x k z) : pulse u v (w.arm (w.lit x (some k)) z) = 0 := by
  refine tap_off w u ?_
  rintro ⟨_, e⟩
  have := Sum.inl.inj (congrArg Prod.fst e)
  cases this

/-- Compatibility with score chirping. -/
theorem probes (r : Track w) (x) :
    (r.add (pulse u v)).probe x = (r.probe x).chirp (u x.1 ∘ x.2.1.cell) := by
  funext i
  rw [Track.probe_eq, Track.add_own, signed_bend, ← Track.probe_eq]
  cases i
  · rw [press, bend_add]; rfl
  · rw [extra, bend_zero]; rfl

end

/-! #### The copies and rhyme scheme -/

section

variable [Stencil] (hp : p.Valid τ) (hr : r.Raw p) (u : t.Batch → Cell → K) (v : Buzz w)

include hp in
theorem mate_action (x i) :
    (p.sketch w (w.bond (note w x false i))).I = (p.sketch w (note w x false i)).I :=
  let z := (format t x.1).seat false i
  (hp.pod x.1 x.2.1).1.action z.1 (!z.2) z.2

include hr

theorem spill_copy {x y : t.Ex} (k : w.bin) (z)
    (e : x.1 = y.1) (g : Cab.light (none : Cab s) z = true) :
    (r.add (pulse u v)).own (w.arm (w.lit x (some k)) z) =
    (r.add (pulse u v)).own (w.arm (w.lit y (some k)) z) := by
  simp only [Track.add_own, spill, bend_zero]
  exact hr.copy (.arm (.inl e) g) rfl

include hp

theorem pod_copy (hw : w.Valid) (b l l' a a' i) (g : Rhymes l l' i) :
    (r.add (pulse u v)).Dyad
      (note w (b, l, a) false i) (note w (b, l', a') false i) := by
  let j := note w (b, l, a) false i
  let j' := note w (b, l', a') false i
  have c : w.Copy j j' :=
    .arm (.inl rfl) ((format t b).light_seat i)
  have act : (p.sketch w j).I = (p.sketch w j').I := hp.cell b l l' i g
  constructor
  · rw [Track.add_own, Track.add_own, hr.copy c act]
    congr 1
    cases i
    · rw [press, press]
      exact congrArg (u b) g
    · rw [extra, extra]
  · rw [Track.add_own, Track.add_own, mate, mate, bend_zero, bend_zero]
    refine hr.copy (hw.weave.bond_copy c) ?_
    rw [mate_action hp, mate_action hp]
    exact act

/-- Before chirping, clone copies at each probe seat. -/
theorem clone_read {b b'} (e : t.clone b b') (l : Line) (a) :
    reading r (format t b) (b', l, a) = r.probe (b, l, 0) := by
  symm
  funext i
  rw [Track.probe_eq, reading]
  refine congrArg _ (hr.copy
    (.arm (.inr ⟨rfl, e⟩) ((format t b).light_seat i)) ?_)
  exact congrArg (fun f => (f l ((format t b).seat false i)).I) (hp.clones e).2.2

end

/-! ### Replay -/

theorem peeks (p : Plan t) (r : Track w) (x) :
    (front p r).score (len t x.1) x = r.probe x :=
  resized (r.probe x)

/-- Exhibit the chirped readings, in any matching format. -/
theorem exhibit {accept : t.Batch → Prop} {b c} (hc : format t b = c)
    (hb : accept b) (r : Track w) (u v) :
    (r.add (pulse u v)).Exhibits accept (c.n false)
      (fun l => (reading r c (b, l, 0)).chirp (u b ∘ l.cell)) := by
  subst c
  have e := (Track.Exhibits.batch (r := r.add (pulse u v)) (accept := accept) b hb)
  simp only [probes] at e
  exact e

section
variable [Stencil] [Chime] (hp : p.Valid τ) (hr : r.Raw p)
    {cut : t.Ex → K} {u : t.Batch → Cell → K}
    (hu : (front p r).Performance s cut u)

include hu

theorem front_plays (x) : (r.probe x).Plays s (cut x) :=
  (peeks p r x) ▸ hu.plays rfl

theorem front_sounds [StencilLaw] (hs : s.Valid) (v : Buzz w) (x) :
    ((r.add (pulse u v)).probe x).Sounded s := by
  rw [probes, ← peeks p r x]
  exact sounds hu hs x rfl

include hp hr

/-- The score to replay is identical on each variant of the clone,
so the cut is also identical there. Thus commands with good pings
are followed by the whole clone batch. -/
theorem follow {b b'} (e : t.clone b b')
    (good : ∀ l : Line, Low 0 (ping s
      ((r.probe (b, l, 0)).chirp (p.nom b' ∘ l.cell)) (cut (b, l, 0)))) :
    u b' = p.nom b' := by
  have c : format t b' = format t b :=
    congrArg some (hp.ticket.copy e).1.symm
  refine hu.prefer b' ?_
  rintro n ⟨z, l, a⟩ hz hn
  change z = b' at hz
  subst z
  obtain ⟨length, read⟩ := read_at p r (x := (b', l, a)) c
  rw [clone_read hp hr e] at read
  have same : cut (b', l, a) = cut (b, l, 0) :=
    hu.same length rfl (read.trans (peeks ..).symm)
  rw [hn.symm.trans length, read, same]
  exact good l

variable {layer : ℕ} {tone : Beat} {bin : p.roster.Bin} {place : Pin s}

omit hu hr [Chime] in
theorem accepts {b b'} (e : t.clone b b') :
    p.For layer tone bin place b → p.For layer tone bin place b' := by
  obtain ⟨i, j⟩ := hp.ticket.copy e
  obtain ⟨k, m, _⟩ := hp.clones e
  unfold Plan.For
  rw [i, j, k, m]
  exact id

theorem replay {b} (hb : p.For layer tone bin place b)
    (v : Buzz w) {f : Cell → K} (hf : ∀ j, Step s (f j))
    (good : ∀ l : Line, Low 0 (ping s
      ((r.probe (b, l, 0)).chirp (f ∘ l.cell)) (cut (b, l, 0)))) :
    (r.add (pulse u v)).Exhibits (p.For layer tone bin place) (len t b)
      (fun l => (r.probe (b, l, 0)).chirp (f ∘ l.cell)) := by
  obtain ⟨b', e, rfl⟩ := hp.replay b f hf
  have c : format t b' = format t b :=
    congrArg some (hp.ticket.copy e).1.symm
  have y := exhibit c (accepts hp e hb) r u v
  simp only [follow hp hr hu e good, clone_read hp hr e] at y
  exact y

theorem songs [StencilLaw] (hw : w.Valid) (hs : s.Valid) (v : Buzz w) :
    (r.add (pulse u v)).Songs p where
  probe := front_sounds hu hs v
  pod := pod_copy hp hr u v hw
  spill := spill_copy hr u v
  campaign layer tone need bin place := by
    refine (hp.shows _ _ need bin place).panels.mono ?_
    intro _ _ _ g _ _ covers
    cases covers with
    | batch b _ hb near =>
      refine ⟨_, _, fun l => front_plays hu (b, l, 0), ?_, ?_⟩
      · intro l
        exact ((hr.accuracy (b, l, 0)).mono (ny_mono s (by norm_num)).le).sub_trans
          ((near l).mono (ny_mono s (by norm_num)).le)
      · intro f hf d good
        refine ⟨_, replay hp hr hu hb v hf good, ?_, ?_⟩
        · exact fun l => (hr.probe _).chirp hs fun _ => hf _
        · intro l; rw [sub_self]; exact .zero

end

/-! ### Lock choir

Each lock `l` consists of a graph check and a vertex. Group by
check, suppressing the line and variant on significant checks.
-/

omit [Request] [Design] [Forecast] in
public theorem optional
    {A R B S D U : Type} [Reps A R] [Reps B S] [Reps D U]
    [Tabular B]
    {o : A → Option B} {f : A → D} {g : A → B → D}
    (ho : Lifts o) (hf : Lifts f) (hg : Lifts (Function.uncurry g)) :
    Lifts (fun a => (o a).elim (f a) (g a)) := by
  refine LiftsOn.table_split (P := fun p => o p.1 = some p.2) ?_ ?_ ?_
  · exact (LiftsOn.id.fst.post ho).eq LiftsOn.id.snd.opt_some
  · exact (hg.mono (Set.subset_univ _)).congr fun _ ha => by rw [ha.2]; rfl
  · refine (hf.mono (Set.subset_univ _)).congr fun a ha => ?_
    cases e : o a
    · rfl
    · exact (ha.2 ⟨_, e⟩).elim

abbrev Zone (w : Wiring t) := t.Batch × w.bin ⊕ w.idle

def zone : w.Check → Zone w
  | .inl (x, k) => .inl (x.1, k)
  | .inr i => .inr i

theorem lifts_zone : Lifts (zone (w := w)) :=
  .sum_cases (LiftsOn.id.fst.fst.pair LiftsOn.id.snd).inl LiftsOn.id.inr

theorem finite_zone (z : Zone w) : Set.Finite {e | zone e = z} := by
  rcases z with ⟨b, k⟩ | i
  · refine (Set.finite_range (fun lv : Line × Fin 3 => w.row (b, lv) k)).subset ?_
    rintro (⟨⟨_, lv⟩, _⟩|_) h
    · cases h; exact ⟨lv, rfl⟩
    · contradiction
  · refine (Set.finite_singleton (.inr i)).subset ?_
    rintro (_ | _) h
    · contradiction
    · cases h; rfl

def rear (r : Track w) : Choir (Tablet.of w.Lock) (Tablet.of (Zone w)) (Fin 5) where
  group l := zone l.1
  length l := (w.edge l).elim (Ha s) (fun _ => Ha s + 1)
  score n l := (w.edge l).elim (resize n (r.lock l (w.core l)))
    (fun a => resize n (r.lock l (w.full l a)))
  key _ := id
  nominate _ _ := 0

theorem script_score (r : Track w) {l} {u : Stave N _} (g : Script w l u) :
    (rear r).length l = N ∧ (rear r).score N l = r.lock l u := by
  unfold rear
  dsimp only
  cases g with
  | short e => rw [e]; exact ⟨rfl, resized _⟩
  | long a e => rw [e]; exact ⟨rfl, resized _⟩

theorem core_lifts (hw : w.Valid) (hr : Lifts r.reed) :
    Lifts (fun l => r.lock l (w.core l)) := by
  refine LiftsOn.pi fun i => ?_
  have sign : Lifts (fun l : w.Lock => h.deck.sign l.2 i) :=
    LiftsOn.id.snd.standard fun v => h.deck.sign v i
  have lamp : Lifts (fun l => w.lamp l i) :=
    (LiftsOn.id.fst.pair (LiftsOn.id.snd.standard (fun v => h.deck.lamp v i))).inr
  exact signed_lifts sign (r.lifts_there hr (LiftsOn.id.fst.post hw.scene.lifts_check) lamp)

theorem full_lifts (hw : w.Valid) (hr : Lifts r.reed) :
    Lifts (fun p : w.Lock × w.Edge => r.lock p.1 (w.full p.1 p.2)) := by
  refine LiftsOn.pi ?_
  intro i
  cases i using tailCases with
  | old i =>
    simp only [Track.lock, Track.score, Rack.full, snoc_old]
    exact (LiftsOn.id.fst.post (core_lifts hw hr)).apply i
  | last =>
    simp only [Track.lock, Track.score, Rack.full, snoc_last]
    exact signed_lifts LiftsOn.id.snd.fst
      (r.lifts_there hr (LiftsOn.id.fst.fst.post hw.scene.lifts_check)
        LiftsOn.id.snd.snd.inl)

theorem rear_valid [Stencil] (hw : w.Valid) (hr : Lifts r.reed)
    (play : ∀ {n l} {u : Stave n _}, Script w l u → (r.lock l u).Playable s) :
    (rear r).Valid s where
  group := LiftsOn.id.fst.post lifts_zone
  finite z :=
    ((finite_zone z).prod (Set.finite_univ : (Set.univ : Set (Fin h.deck.v)).Finite)).subset
      fun _ h => ⟨h, Set.mem_univ _⟩
  length := optional hw.scene.lifts_edge (.const _) (.const _)
  score n := by
    suffices Lifts ((rear r).score n) from this.mono (Set.subset_univ _)
    exact optional hw.scene.lifts_edge (lifts_resize (core_lifts hw hr) n)
      (lifts_resize (full_lifts hw hr) n)
  playable := by
    intro n l hn
    obtain ⟨_, u, g⟩ := script w l
    obtain ⟨len, read⟩ := script_score r g
    rw [hn.symm.trans len, read]
    exact play g
  key i j := .const (i = j)
  injective _ := Function.injective_id
  nominate _ := .const 0
  step _ _ := zero_step s

/-! ### Putting the lock chirps on hardware -/

section

variable (b : Zone w → Fin 5 → K)

/-- On each lock wire use the step selected by choir group and
deck hue, only for principal hues. We can apply it to both arms. -/
def buzz : Buzz w := fun z =>
  Sum.elim (b (zone z.1)) (fun _ => 0) (h.deck.hue z.2.1)

theorem buzz_lifts (hb : ∀ j, Lifts fun e => b e j) : Lifts (buzz b) := by
  let g (e) : Keys s → K := Sum.elim (b e) (fun _ => 0)
  have hg : Lifts g := by
    apply LiftsOn.pi
    rintro (i|_)
    · exact hb i
    · exact .const 0
  have hue : Lifts (fun z : w.Check × h.deck.Patch => h.deck.hue z.2.1) :=
    LiftsOn.id.snd.fst.standard _
  exact (entry ((LiftsOn.id.fst.post lifts_zone).post hg) hue :)

theorem buzz_step (hb : ∀ z i, Step s (b z i)) (j) : Step s (buzz b j) := by
  unfold buzz
  cases h.deck.hue j.2.1
  · exact hb ..
  · exact zero_step s

/-- Wire-only shift. -/
def hum := blend 0 (buzz b)

theorem lamp (l i) :
    hum b (w.lamp l i) = Sum.elim (b (zone l.1)) (fun _ => 0) i := by
  change Sum.elim _ _ (h.deck.hue (h.deck.lamp l.2 i).1) = _
  rw [h.deck.hue_lamp]

theorem hums {l} {u : Stave N _} (g : Script w l u) (i) :
    hum b (u i).2 = Sum.elim (b (zone l.1)) (fun _ => 0) i := by
  cases g with
  | short => exact lamp ..
  | long a =>
    cases i using tailCases with
    | old i =>
      rw [Rack.full, snoc_old]
      cases i
      · exact lamp b l (.inl _)
      · exact lamp b l (.inr _)
    | last => rw [Rack.full, snoc_last]; rfl

theorem locks (r : Track w) {l} {u : Stave N _} (g : Script w l u) :
    (r.add (hum b)).lock l u = (r.lock l u).chirp (b (zone l.1)) := by
  funext i
  rw [Track.lock, Track.score_add, hums b g i]
  cases i
  · exact bend_add ..
  · exact bend_zero ..

theorem order_steps (r : Track w) (a : Tap w) :
    r.add (blend a (buzz b)) = (r.add (blend a 0)).add (hum b) := by
  unfold Track.add
  congr 1
  funext i
  cases i
  · exact (bend_zero _).symm
  · exact congrArg (fun x => bend x _) (bend_zero _).symm

theorem wires [Stencil] (a : Tap w) (hr : r.Raw p)
    {x y : t.Ex} (k z) (e : x.1 = y.1) :
    (r.add (blend a (buzz b))).own (w.wire (w.row x k) z) =
    (r.add (blend a (buzz b))).own (w.wire (w.row y k) z) := by
  rw [Track.add_own, Track.add_own, hr.copy (.wire k z e) rfl]
  congr 1
  change buzz b (w.row x k, z) = buzz b (w.row y k, z)
  change Sum.elim (b (.inl (x.1, k))) _ _ = _
  rw [e]
  rfl

end

/-! ### Sheet assembly -/

variable [Stencil] [StencilLaw] [Chime]

theorem rear_sounds {cut b} (e : (rear r).Performance s cut b)
    (hs : s.Valid) {l} {u : Stave N _} (g : Script w l u) :
    ((r.add (hum b)).lock l u).Sounded s := by
  obtain ⟨len, heard⟩ := script_score r g
  rw [locks b r g, ← heard]
  exact sounds e hs l len

/-- Choose the chirps. -/
public theorem chirps [ChoirTheory]
    (hs : s.Valid) (hw : w.Valid) (hp : p.Valid τ) (hr : r.Raw p) :
    ∃ v, Lifts v ∧ (∀ i, Step s (v i)) ∧ (r.add v).Music p := by
  obtain ⟨_, u, hu⟩ := ChoirTheory.perform _ hs (front_valid hw hp hr)
  let a := tap w u
  have ha : Lifts a := tap_lifts w u hp.ticket (LiftsOn.pi hu.lifts)
  have astep (i) : Step s (a i) := tap_step w u hu.step i
  have trial : Lifts (blend a 0) := LiftsOn.sum_cases ha (.const 0)
  have trialstep (i) : Step s (blend a 0 i) := by
    cases i
    · exact astep _
    · exact zero_step s
  have ready := rear_valid hw (r.lifts_add hr.lifts trial) (fun g => hr.lock_add hs trialstep g)
  obtain ⟨_, b, hb⟩ := ChoirTheory.perform _ hs ready
  have step (i) : Step s (blend a (buzz b) i) := by
    cases i
    · exact astep _
    · exact buzz_step b hb.step _
  refine ⟨_, LiftsOn.sum_cases ha (buzz_lifts b hb.lifts), step,
    { toInTune := hr.toInTune.shift hs step
      toSongs := songs hp hr hu hw hs _
      patch := wires b a hr
      lock := ?_ }⟩
  intro _ _ _ g
  rw [order_steps]
  exact rear_sounds hb hs g

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Fab.LayK
