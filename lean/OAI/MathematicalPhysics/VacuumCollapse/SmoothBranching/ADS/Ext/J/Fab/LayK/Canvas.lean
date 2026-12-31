module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Fab.Code.Wiring
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Fab.Macro.Palette
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.DetLayout

/-!
# Ordering and painting a Tanner fleet

Preparation of all the macroscopic data for a stage.

1. `order`: plan and sample for laying out experiments across
   port pairs; order the hardware.
2. After the hardware has been assigned, `canvas`: complete the
   assignment to the hardware and restore templates for the locks.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Fab.LayK

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

/-!
## Order the Tanner fleet

The first part of the Tanner fabric layout (ADS, jfabric). Fix a
valid stage; all prices and experiments refer to it. Before wiring
the hardware together, we have a `Header` with some constants. We
must now plan the layout and sampling grids. Here we define and build:

* `Plan`: a macroscopic plan to go with a ticket (a fleet order for
  the coding hardware). It assigns preliminary wave parameters to the
  hardware, including sampling over the macros of interest. Also includes
  provision for sampling chirps.
* `order`: a ticket and plan meeting the requirements. The construction
  uses the finite palette. Each palette entry already supplies a grid
  and lines; we add tagging variations of the hooks, and replication.

This is **before** choosing the precise frequencies or even the graph
and wiring. The subsequent stages will maintain various different
types of control relative to the plan; in particular:

* Accuracy of probe occurrences.
* Accuracy of buddy charges and actions (not necessarily pitches).
* Repetition within and across batches, critical for the Latin
  cancellations.
-/

section
noncomputable section
open Det Det.Tanner Fab.Code Det.Code Macro ZoomCalc

variable [Zoom] [Request] [Design] [Forecast] {s : Stage} {h : Header s} {t : Ticket h}

-- Avoid expanding the large hardware sizes during unification.

attribute [local irreducible] mass Cab.extra

@[expose] public section

/-! ### The plan -/

/-- Pod format for the probes of a batch. -/
abbrev format (t : Ticket h) (b : t.Batch) : Cab s := some (t.layer b)

/-- Probe-format size index. -/
abbrev len (t : Ticket h) (b : t.Batch) := (format t b).n false

/-- Buddy hook targeted in a plan; all the other legs match the
fixed background. Use unsigned (i.e., wave) parameters. -/
structure Labels (c : Cab s) (x : Pack s K) (f : Card) (spin q I : K) : Prop where
  tint (i) : (x (c.seat true i)).spin = spin
  charge : (x (c.seat true Quire.last)).q = q
  action : (x (c.seat true Quire.last)).I = I
  sign : f.sign = 1
  index : ∃ e : Fin f.M ≃ Quire (c.extra true), ∀ j,
    f.signs j = markSign (e j) ∧
    f.q j = (x (c.seat true (e j).old)).q ∧
    f.I j = (x (c.seat true (e j).old)).I

/-- Genericity test bound from the loom. -/
abbrev testSize (s : Stage) := s.storeCap * (1 + depth s)

/-- Standard-part and internal pairing requirements. -/
def Laid [Stencil] (c : Cab s) (D : Set (ℝ × ℝ)) (τ ε : ℝ) (x : Pack s K) : Prop :=
  Mated x ∧ ∃ y, Shadows x y ∧ Plumb c (testSize s) D τ ε y

/-- Macroscopic plan. `pod` plans the port pair of each experiment
(same for all three amplitude variants). `spare` is for all the
non-pod pairs in the Tanner graph. Tiles are by lock hue. `nom`
nominates the desired chirps in the batch (later we can realize
these if favorable). -/
structure Plan (t : Ticket h) where
  roster : Roster t.Batch
  pod : t.Batch → Line → Pack s K
  spare : Pack s K
  tile : Keys s → Bool → Leg ℝ
  D : Set (ℝ × ℝ)
  ε : ℝ
  nom : t.Batch → Cell → K

namespace Plan

variable (p : Plan t)

/-- Pattern on the probe. -/
def probe (b : t.Batch) (l : Line) : Shape K (len t b) :=
  face (format t b) false (p.pod b l)

/-- Pattern on its buddy. -/
def buddy (b : t.Batch) (l : Line) :=
  face (format t b) true (p.pod b l)

/-- Batches for a particular tone test. -/
def For (layer : ℕ) (tone : Beat) (bin : p.roster.Bin) (place : Pin s) (b : t.Batch) : Prop :=
  (t.layer b).val = layer ∧ t.tone b = tone ∧ p.roster.assign b = bin ∧ t.place b = place

/-- A batch covers a panel to precision. -/
inductive Covers (accept : t.Batch → Prop) : ∀ N, (Line → Shape K N) → Prop
| batch (b) (u) : accept b → (∀ l, Price (s.ny 0.2) (p.probe b l - u l)) →
    Covers accept (len t b) u

variable [Stencil]

/-- Panels and tags for a test. -/
structure Shows (accept : t.Batch → Prop) : Prop where
  panels : Panels s (fun N _ _ => p.Covers accept N)
  tags (spin) : SpinOK spin →
    ∃ (f : Card) (q I : Node s → K), f.Loaded ∧ Roomy q ∧ Roomy I ∧
      ∀ i j, ∃ b l, accept b ∧ Labels (format t b) (p.pod b l) f spin (q i) (I j)

/-- All requirements for the layout plan at bond scale τ. -/
structure Valid (τ : ℝ) : Prop where
  ticket : t.Valid
  roster : p.roster.Valid s
  count : Price (headcount s) (tabCard t.Batch)
  lifts_pod : Lifts p.pod
  pod (b l) : Laid (format t b) p.D τ p.ε (p.pod b l)
  probe (b l) : (p.probe b l).Balanced
  buddy (b l) : ∑ i, (p.buddy b l i).q = (t.tag b).val * (h.q / s.n)
  stack (b l l' z) : (p.pod b l z).1 = (p.pod b l' z).1
  cell (b l l' i) : Rhymes l l' i →
    (p.pod b l ((format t b).seat false i)).I = (p.pod b l' ((format t b).seat false i)).I
  spare : Laid none p.D τ p.ε p.spare
  tiles : TileRule markSign s.model p.D τ p.ε h.deck.v p.tile
  lifts_nom : Lifts p.nom
  nom (b j) : Step s (p.nom b j)
  clones {b b'} : t.clone b b' → t.place b = t.place b' ∧
    p.roster.assign b = p.roster.assign b' ∧ p.pod b = p.pod b'
  replay (b) (f : Cell → K) : (∀ j, Step s (f j)) →
    ∃ b', t.clone b b' ∧ p.nom b' = f
  shows (layer tone) : s.Need layer tone → ∀ bin place, p.Shows (p.For layer tone bin place)

end Plan
end

/-! ### Some finite table helpers -/

public section
omit [Zoom] [Request] [Design] [Forecast]

variable {A R B S ι J : Type} [Reps A R] [Reps B S] [Reps ι J]
variable [DiscreteZ ι] [Finite ι] [Nonempty ι] {U : Set A} {k : A → ι}

theorem by_key {f : A → B} (hk : LiftsOn k U)
    (h : ∀ i, LiftsOn f {a ∈ U | k a = i}) : LiftsOn f U := by
  classical
  let := Fintype.ofFinite ι
  suffices ∀ s : Finset ι, LiftsOn f {a ∈ U | k a ∈ s} from
    (this Finset.univ).mono fun _ ha => ⟨ha, Finset.mem_univ _⟩
  intro s
  induction s using Finset.induction_on with
  | empty =>
    exact (h (Classical.ofNonempty)).mono fun _ ha => (Finset.notMem_empty _ ha.2).elim
  | @insert i s _ ih =>
    refine ((hk.eq (.const i)).mono (fun _ ha => ha.1)).split
      ((h i).mono fun _ ha => ⟨ha.1.1, ha.2⟩)
      (ih.mono fun _ ha => ⟨ha.1.1, (Finset.mem_insert.mp ha.1.2).resolve_left ha.2⟩)

theorem lookup (hk : LiftsOn k U) (g : ι → B) :
    LiftsOn (fun a => g (k a)) U :=
  by_key hk fun i => (LiftsOn.const (g i)).congr fun _ ha => congrArg g ha.2.symm

theorem entry {g : A → ι → B} (hg : LiftsOn g U) (hk : LiftsOn k U) :
    LiftsOn (fun a => g a (k a)) U :=
  by_key hk fun i =>
    ((hg.apply i).mono fun _ ha => ha.1).congr fun _ ha => congrArg _ ha.2.symm
end

open scoped ZoomCalc.Tablet

section
omit [Request] [Design] [Forecast]

public theorem finite_price (A : Type) {R : Type} [Reps A R] [Tabular A] [Fintype A] :
    Price 0 (tabCard A) := by rw [tabCard_fintype]; exact .natCast _

/-- A tablet with appointed price. -/
abbrev Span (p : ℝ) := (Zed.floor (mon p)).set

theorem size_span (p : ℝ) (hp : p ≤ 0) :
    ExactPrice p (tabCard (Span p)) := by
  have hn : 0 ≤ (Zed.floor (mon p)).val := show (0 : Zed) ≤ _ from Zed.le_floor.mpr (mon_pos _).le
  have v := ExactPrice.mon p
  have c := v.price.of_le hn (K.floor_le _)
  rw [Zed.card_set, max_eq_left (by positivity)]
  refine ⟨(c.add c).add (Price.one.mono hp), v.low.of_abs_le ?_⟩
  rw [abs_of_pos (mon_pos _)]
  refine le_trans (K.lt_floor_add_one _).le ?_
  exact (add_le_add_left (le_add_of_nonneg_left hn) _).trans (le_abs_self _)

end

/-! ### The tone menu -/

/-- Cheap enumeration in a single tablet at all layers. -/
structure Tones (s : Stage) where
  index : Tablet
  beat : Layer s × index → Beat
  price : Price (s.ny (-3)) (tabCard index)
  lifts : Lifts beat
  valid (l i) : s.Need l.val (beat (l, i))
  all (l v) : s.Need l.val v → ∃ i, beat (l, i) = v

theorem need_zero (l : Layer s) : s.Need l 0 :=
  have h : |(0 : Zed)| ≤ s.cutoff l :=
    (abs_zero (α := Zed)).symm ▸ (show (0 : Zed) ≤ _ from Zed.le_floor.mpr (mon_pos _).le)
  ⟨Nat.lt_succ_iff.mp l.isLt, .inr ⟨rfl, le_rfl⟩, fun _ => rfl, h, h⟩

theorem lifts_need {A R : Type} [Reps A R] {l : A → Layer s} {v : A → Beat}
    (hl : Lifts l) (hv : Lifts v) :
    Lifts (fun a => s.Need (l a) (v a)) := by
  have x := hv.fst
  have y := hv.snd
  have z := hl.standard fun i => s.cutoff i
  have u := (Zed.lifts_lt (.const 0) x).or ((x.eq (.const 0)).and (Zed.lifts_le (.const 0) y))
  have p := (LiftsOn.const (s.slow = 0)).imp (y.eq (.const 0))
  have b := (Zed.lifts_le (Zed.lifts_abs x) z).and (Zed.lifts_le (Zed.lifts_abs y) z)
  exact (hl.standard (fun i => i.val ≤ s.finale)).and (u.and (p.and b))

theorem width_le (j : ℕ) (hj : j ≤ s.finale + 1) : s.width j ≤ s.ny 1 := by
  have hj' : (j : ℝ) ≤ s.finale + 1 := by exact_mod_cast hj
  have le : (1.2 : ℝ) + 0.4 * j / (s.finale + 2) ≤ 2 := by
    rw [← le_sub_iff_add_le', div_le_iff₀ (by positivity)]
    linarith only [hj', Nat.cast_nonneg (α := ℝ) j]
  exact (mul_le_mul_of_nonneg_right le
    (show 0 ≤ s.fy s.b' by eprice [s.weight_pos])).trans (by eprice [s.weight_pos])

theorem cutoff_le (l : Layer s) : s.cutoff l ≤ Zed.floor (mon (-(s.ny 1))) :=
  Zed.le_floor.mpr ((K.floor_le _).trans
    (mon_strictAnti.antitone (neg_le_neg
      (avg (width_le _ l.isLt.le) (width_le _ l.isLt)))))
where
  avg {a b c : ℝ} (i : a ≤ c) (j : b ≤ c) : (a+b)/2 ≤ c := by linarith only [i, j]

theorem tones (s : Stage) : Nonempty (Tones s) := by
  classical
  let p := -(s.ny 1)
  let X := (Span p : Type)
  let v (a : Layer s × X × X) : Beat := (a.2.1.val, a.2.2.val)
  have hv : Lifts v := (LiftsOn.id.snd.fst).pair (LiftsOn.id.snd.snd)
  refine ⟨Tablet.of (X × X), fun a => if s.Need a.1 (v a) then v a else 0, ?_, ?_, ?_, ?_⟩
  · have i := (size_span p (neg_nonpos.mpr (ny_pos s one_pos).le)).price
    change Price _ (tabCard (X × X))
    rw [tabCard_prod]
    exact (i.mul i).mono (by unfold p; eprice [s.weight_pos])
  · exact (lifts_need LiftsOn.id.fst hv).if_then_else hv (.const _)
  · intro l i
    split
    · assumption
    · exact need_zero l
  · intro l b h
    exact ⟨(⟨b.1, h.2.2.2.1.trans (cutoff_le l)⟩, ⟨b.2, h.2.2.2.2.trans (cutoff_le l)⟩),
      ite_eq_left h⟩

/-! ### Tag shifts

For tagging trials we need to move the parameters of just one
leg of a dummy. We move the action of the mark bond, and the charge
of the buddy mark (which determines the tag). No other slot changes.
These shifts have no effect at standard part, and the balance of
the primary survives exactly.
-/

/-- Add the charge and action offsets. -/
def shift (x : Pack s K) (q I : K) : Pack s K
  | (none, j) =>
    let u := x (none, j)
    (((if j then u.q + q else u.q), u.1.2), u.I + I)
  | z => x z

theorem shift_zero (x : Pack s K) : shift x 0 0 = x := by
  apply funext
  rintro ⟨_|_, _|_⟩
  · dsimp [shift]; rw [add_zero]
  · dsimp [shift]; rw [add_zero, add_zero]
  all_goals rfl

variable {c : Cab s} {D : Set (ℝ × ℝ)} {τ ε : ℝ}

theorem shift_laid [Stencil] {q I : K} {x : Pack s K}
    (hx : Laid c D τ ε x) (hq : Shadows q 0) (hi : Shadows I 0) :
    Laid c D τ ε (shift x q I) := by
  obtain ⟨m, y, sh, p⟩ := hx
  refine ⟨?_, y, Shadows.pi ?_, p⟩
  · constructor
    · rintro ⟨_|_, _⟩ <;> exact m.spin _
    · rintro (_|_) i j <;> exact m.pitch _ i j
    · rintro (_|_) i j <;> exact m.partners _ i j
    · rintro (_|_) i j
      · exact congrArg (· + I) (m.action none i j)
      · exact m.action _ i j
  · rintro ⟨_|_, j⟩
    · have u := sh.apply (none, j)
      have a := u.fst.fst.add hq
      have b := u.snd.add hi
      rw [add_zero] at a b
      cases j
      · exact u.fst.pair b
      · exact (a.pair u.fst.snd).pair b
    · exact sh.apply _

section
variable (x : Pack s K) (q I : K)

theorem shift_balanced (hx : (face c false x).Balanced) :
    (face c false (shift x q I)).Balanced := by
  have e (i) : (face c false (shift x q I) i).1 = (face c false x i).1 := by
    cases i using tailCases
    · simp only [face, Cab.seat_old]; rfl
    · simp only [face, Cab.seat_last]; rfl
  constructor
  · simp only [Leg.spin, e]
    exact hx.spin
  · simp only [Leg.q, e]
    exact hx.charge
  · simp only [Leg.q, Leg.y, e]
    exact hx.pitch

theorem shift_charge (hx : (face c true x).Balanced) :
    ∑ i, (face c true (shift x q I) i).q = q := by
  have e := hx.charge
  rw [sum_tail] at e ⊢
  simp only [face, Cab.seat_old, Cab.seat_last, markSign_last, orient_one] at e ⊢
  exact (add_assoc _ _ q).symm.trans ((congrArg (· + q) e).trans (zero_add q))

theorem shift_stack (x' : Pack s K) (z : Panel s) (e : (x z).1 = (x' z).1) :
    (shift x q I z).1 = (shift x' q I z).1 := by
  rcases z with ⟨_|_, _⟩
  · simp only [shift, Leg.q, e]
  · exact e

theorem shift_cell (x' : Pack s K) (z : Panel s) (e : (x z).I = (x' z).I) :
    (shift x q I z).I = (shift x' q I z).I := by
  rcases z with ⟨_|_, _⟩
  · exact congrArg (· + I) e
  · exact e

end

theorem shift_lifts {A R : Type} [Reps A R] {x : A → Pack s K} {q I : A → K}
    (hx : Lifts x) (hq : Lifts q) (hi : Lifts I) :
    Lifts (fun a => shift (x a) (q a) (I a)) := by
  apply LiftsOn.pi
  rintro ⟨_|_, j⟩
  · have u := hx.apply (none, j)
    cases j
    · exact u.fst.pair (u.snd.add hi)
    · exact ((u.fst.fst.add hq).pair u.fst.snd).pair (u.snd.add hi)
  · exact hx.apply _

/-! #### The tags and their backgrounds -/

/-- Both tag grids use the same microscopic pitch. -/
def offset (h : Header s) (i : Pin s) : K := i.val * (h.q / s.n)

theorem small_offset (hh : h.Valid) (i : Pin s) : Shadows (offset h i) 0 := by
  simpa only [offset, mul_zero] using (Shadows.natCast i.val).mul hh.small

theorem roomy (hh : h.Valid) {a : K} (ha : Price 0 a) :
    Roomy (fun i => a + offset h i) where
  price i := ha.add (small_offset hh i).price
  gap := by
    intro i j hij
    dsimp only [offset]
    rw [add_sub_add_left_eq_sub, ← sub_mul]
    have d := Roomy.natCast.gap (Fin.val_injective.ne hij)
    simpa only [add_zero] using d.mul hh.price.low

/-- Use some of the pins as detector nodes. -/
@[expose] public def nodes (s : Stage) : Node s ↪ Pin s :=
  Fin.castLEEmb (by eprice [])

omit [Zoom] [Request] [Design] [Forecast] in
theorem mark_sum (N : ℕ) :
    ∑ i : Quire N, (markSign i : ℤ) = 1 + N := by
  rw [Fintype.sum_sum_type, Fin.sum_univ_succ]
  simp [Fin.sum_univ_succ, markSign]

section
variable (c : Cab s) (x : Pack s K)
variable {n : ℕ} (e : Fin n ≃ Quire (c.extra true))

def background : Card where
  M := n
  sign := 1
  signs j := markSign (e j)
  q j := (x (c.seat true (e j).old)).q
  I j := (x (c.seat true (e j).old)).I

theorem loaded : (background c x e).Loaded := by
  change 1 + ∑ j, (markSign (e j) : ℤ) ≠ 0
  rw [e.sum_comp (fun i => (markSign i : ℤ)), mark_sum]
  positivity

theorem labels {spin : K} (hx : ∀ i, (x (c.seat true i)).spin = spin)
    (q I : K) :
    Labels c (shift x q I) (background c x e) spin ((x (none, true)).q + q)
      ((x (none, true)).I + I) where
  tint i := by
    have z (u) : (shift x q I u).spin = (x u).spin := by rcases u with ⟨_|_, _⟩ <;> rfl
    exact (z _).trans (hx i)
  charge := by rw [Cab.seat_last]; rfl
  action := by rw [Cab.seat_last]; rfl
  sign := rfl
  index := by
    refine ⟨e, fun j => ?_⟩
    dsimp only [background]
    rw [Cab.seat_old, Cab.seat_old]
    exact ⟨rfl, rfl, rfl⟩

end

/-! ### Coverage criterion -/

omit [Request] [Design] [Forecast] in
theorem choose_tint {spin : K} (h : SpinOK spin) : ∃ σ : ℤˣ, spin = ((σ : ℤ) : K) := by
  rcases h with rfl | rfl
  · exact ⟨1, by simp⟩
  · exact ⟨-1, by simp⟩

variable [Stencil] {dr : Drum s}

/-- Palette with parameters as dictated by the stage and deck. -/
abbrev StockPalette (h : Header s) (τ : ℝ) (dr : Drum s) :=
  Palette dr (testSize s) τ h.deck.v

/-- If every shifted grid square of a given format is represented by
an acceptable batch, we have panel and tag coverage there. For the
panels use the unshifted grids. For tags fix a palette entry (for
the given spin), digit and line, then run through the shifts. -/
theorem coverage (pal : StockPalette h τ dr) (hh : h.Valid)
    {p : Plan t} {accept : t.Batch → Prop} (c : Cab s)
    (reach : ∀ σ k d i j, ∃ b, accept b ∧ format t b = c ∧
      ∀ l, p.pod b l = shift (pal.grid c σ k d l) (offset h i) (offset h j)) :
    p.Shows accept where
  panels θ := by
    let z : Pin s := ⟨0, by eprice []⟩
    have zero : offset h z = 0 := by simp only [offset, z, Nat.cast_zero, zero_mul]
    obtain ⟨k, w, e, w₀, tar, eq, bal, sh, hit⟩ := pal.covers c 1 θ
    refine ⟨_, w, e, w₀, tar, eq, bal, sh, ?_⟩
    intro v I bv sv extra matrix
    obtain ⟨d, hd⟩ := hit v I bv sv extra matrix
    obtain ⟨b, a, rfl, x⟩ := reach 1 k d z z
    refine .batch b _ a fun l => ?_
    rw [Plan.probe, x, zero, shift_zero]
    exact hd l
  tags spin sp := by
    obtain ⟨σ, rfl⟩ := choose_tint sp
    obtain ⟨k⟩ := pal.badge
    obtain ⟨d⟩ := dr.nonempty
    let l : Line := (false, 0)
    let x := pal.grid c σ k d l
    let e := (Fintype.equivFin (Quire (c.extra true))).symm
    obtain ⟨_, sh, _⟩ := (pal.rule c σ k).shadow d l
    have hx : Price 0 (x (none, true)) := (sh.apply _).price
    refine ⟨_, _, _, loaded c x e,
      (roomy hh hx.fst.fst).comp (nodes s).injective,
      (roomy hh hx.snd).comp (nodes s).injective, ?_⟩
    intro i j
    obtain ⟨b, a, f, v⟩ := reach σ k d (nodes s i) (nodes s j)
    refine ⟨b, l, a, ?_⟩
    rw [f, v]
    exact labels c x e ((pal.rule c σ k).tint d l) ..

/-! ### The fleet -/

structure Factory (h : Header s) (τ : ℝ) where
  valid : h.Valid
  tones : Tones s
  drum : Drum s
  pal : StockPalette h τ drum

omit [Stencil] in
public theorem zero_step (s : Stage) : Step s 0 :=
  ⟨by rw [zero_div]; exact .zero, by rw [abs_zero]; exact K.sqrt_nonneg _⟩

namespace Factory

abbrev Bin (s : Stage) := Span (-repFee s)

omit [Stencil] in
theorem bin_size (s : Stage) : ExactPrice (-repFee s) (tabCard (Bin s)) :=
  size_span _ (by eprice [s.weight_pos])

variable (w : Factory h τ)

/-- The (ordinary) finite flags: test layer, buddy spin, palette
index; venue, charge tag, action tag. -/
abbrev Flag :=
  (Layer s × ℤˣ × Fin w.pal.n) × (Pin s × Pin s × Pin s)

theorem flag : Nonempty w.Flag :=
  have z : Pin s := ⟨0, by eprice []⟩
  ⟨(0, 1, w.pal.badge.some), z, z, z⟩

/-- The pre-nomination data. -/
abbrev Run := (w.Flag × w.drum.Digit) × Bin s × w.tones.index

abbrev Batch := w.Run × w.drum.Chirp

/-- The ticket. Replicate the whole grid at every test, venue and
bin. Replicate again with one batch per possible nomination, asking
that all these be clones. -/
def ticket : Ticket h :=
  have := w.flag
  { Batch := Tablet.of w.Batch
    layer := fun b => b.1.1.1.1.1
    tone := fun b => w.tones.beat (b.1.1.1.1.1, b.1.2.2)
    place := fun b => b.1.1.1.2.1
    tag := fun b => b.1.1.1.2.2.1
    clone := fun b b' => b.1 = b'.1 }

theorem count : Price (headcount s) (tabCard w.ticket.Batch) := by
  change Price _ (tabCard w.Batch)
  rw [tabCard_prod, tabCard_prod, tabCard_prod,
    tabCard_prod (A := Bin s)]
  exact ((((finite_price w.Flag).mul w.drum.size).mul
    ((bin_size s).price.mul w.tones.price)).mul w.drum.size_chirp).mono
    (by eprice [s.weight_pos])

theorem lifts_layer : Lifts w.ticket.layer := LiftsOn.id.fst.fst.fst.fst.fst

theorem ticket_valid : w.ticket.Valid where
  layer := w.lifts_layer
  tone := (w.lifts_layer.pair LiftsOn.id.fst.snd.snd).post w.tones.lifts
  place := LiftsOn.id.fst.fst.fst.snd.fst
  tag := LiftsOn.id.fst.fst.fst.snd.snd.fst
  size := w.count.mono (by eprice [s.weight_pos])
  need _ := w.tones.valid ..
  symm h := Eq.symm h
  copy := by
    rintro ⟨a, _⟩ ⟨a', _⟩ (e : a = a')
    subst a'
    exact ⟨rfl, rfl⟩

/-- Moved grids. -/
def grid (f : w.Flag) (d : w.drum.Digit) (l : Line) : Pack s K :=
  shift (w.pal.grid (some f.1.1) f.1.2.1 f.1.2.2 d l) (offset h f.2.2.1) (offset h f.2.2.2)

theorem grid_lifts (f : w.Flag) : Lifts (w.grid f) :=
  .pi fun l => shift_lifts ((w.pal.rule _ _ _).lifts.apply l) (.const _) (.const _)

def plan : Plan w.ticket where
  roster := ⟨Tablet.of (Bin s), fun b => b.1.2.1⟩
  pod b := w.grid b.1.1.1 b.1.1.2
  spare := w.pal.grid none 1 w.pal.badge.some w.drum.nonempty.some (false, 0)
  tile := w.pal.tile
  D := w.pal.D
  ε := w.pal.ε
  nom b := w.drum.step b.2

theorem lifts_pod : Lifts w.plan.pod := by
  have := w.flag
  have g : Lifts (fun b : w.Batch => fun f => w.grid f b.1.1.2) :=
    .pi fun f => LiftsOn.id.fst.fst.snd.post (w.grid_lifts f)
  exact (entry g LiftsOn.id.fst.fst.fst :)

theorem shows (layer tone) (need : s.Need layer tone) (bin place) :
    w.plan.Shows (w.plan.For layer tone bin place) := by
  let l : Layer s := ⟨layer, Nat.lt_succ_iff.mpr need.1⟩
  obtain ⟨ix, hx⟩ := w.tones.all l tone need
  obtain ⟨idle, _⟩ := w.drum.step_covers (fun _ => 0) (fun _ => zero_step s)
  apply coverage w.pal w.valid (some l)
  intro σ k d i j
  let f : w.Flag := ((l, σ, k), place, i, j)
  exact ⟨(((f, d), bin, ix), idle), ⟨rfl, hx, rfl, rfl⟩, rfl, fun _ => rfl⟩

theorem grid_laid (c σ k d l) : Laid c w.plan.D τ w.plan.ε (w.pal.grid c σ k d l) :=
  ⟨(w.pal.rule c σ k).mated d l, (w.pal.rule c σ k).shadow d l⟩

theorem plan_valid : w.plan.Valid τ where
  ticket := w.ticket_valid
  roster := ⟨LiftsOn.id.fst.snd.fst, bin_size s⟩
  count := w.count
  lifts_pod := w.lifts_pod
  pod _ _ := shift_laid (w.grid_laid ..) (small_offset w.valid _) (small_offset w.valid _)
  probe _ _ := shift_balanced _ _ _ ((w.pal.rule _ _ _).balanced ..)
  buddy _ _ := shift_charge _ _ _ ((w.pal.rule _ _ _).balanced ..)
  stack _ _ _ _ := shift_stack _ _ _ _ _ ((w.pal.rule _ _ _).stack ..)
  cell _ _ _ _ h := shift_cell _ _ _ _ _ ((w.pal.rule _ _ _).cell _ _ _ _ h)
  spare := w.grid_laid ..
  tiles := w.pal.tiles
  lifts_nom := LiftsOn.id.snd.post w.drum.step_lifts
  nom _ _ := w.drum.step_ok ..
  clones := by
    rintro ⟨a, _⟩ ⟨a', _⟩ (e : a = a')
    subst a'
    exact ⟨rfl, rfl, rfl⟩
  replay b f hf := by
    obtain ⟨i, hi⟩ := w.drum.step_covers f hf
    exact ⟨(b.1, i), rfl, hi⟩
  shows := w.shows

end Factory

/-- Place the order, with macroscopic plan. -/
public theorem order [StencilLaw] [DrumTheory]
    (hs : s.Valid) (hh : h.Valid) (ht : 0 < τ) :
    ∃ (t : Ticket h) (p : Plan t), p.Valid τ := by
  obtain ⟨m⟩ := tones s
  obtain ⟨d⟩ := DrumTheory.roll s hs
  obtain ⟨p⟩ := palette (patterns hs) d (testSize s) ht h.deck.v
  let w : Factory h τ := ⟨hh, m, d, p⟩
  exact ⟨w.ticket, w.plan, w.plan_valid⟩

end
end

/-!
## Canvas for the Tanner hardware

Preparation of macros for the loom (ADS "Simultaneous choice of
the waves"). Now we have the wiring for our ticket. We apply our
plan to the whole graph, getting the input sketches and constructing
a consistent standard-part model for the loom. In particular:

* Ports balanced in charge and first moment.
* Decks tiled with small imbalance, even with boundary legs attached.
* Projection to correct for this imbalance at pivots. Headroom,
  mating the pitches, and recovering the required templates at locks.
* Bounded-coefficient independence property.

We call the resulting model a canvas. Plays of both probes and locks
will use its templates. See:

* `Script`, describing exactly the signed list of waves in each lock;
* `Plan.sketch`, the internal preliminary assignment for all waves;
* `canvas`, giving a shade (real model) with suitably adjusted
  standard parts, to serve jointly with that sketch as loom art.

The template estimates exploit smallness: even parts of port pairs
not in the campaigns needed the tight tolerances of the palette,
because of possible use as boundary legs.
-/

noncomputable section
open Det Det.Tanner Fab.Code Det.Code Macro ZoomCalc

variable [Zoom] [Request] [Design] [Forecast] {s : Stage} {h : Header s} {t : Ticket h}

-- Avoid expanding the large hardware sizes during unification.

attribute [local irreducible] mass Cab.extra

variable {N : ℕ} {τ : ℝ}

@[expose] public section

/-! ### Lock scripts -/

variable (w : Wiring t)

/-- The stave of a lock. -/
inductive Script (l : w.Lock) : {N : ℕ} → Stave N w.Wave → Prop
  | short : w.edge l = none → Script l (w.core l)
  | long (a) : w.edge l = some a → Script l (w.full l a)

theorem script (l : w.Lock) : ∃ N, ∃ u : Stave N w.Wave, Script w l u := by
  cases e : w.edge l
  · exact ⟨_, _, .short e⟩
  · exact ⟨_, _, .long _ e⟩

variable {w} {l : w.Lock} {u : Stave N w.Wave}

theorem Script.word (hs : Script w l u) : u.word = w.lock l := by
  cases hs with
  | short e => exact (w.lock_short e).symm
  | long _ e => exact (w.lock_long e).symm

theorem Script.simple (hs : Script w l u) : u.Simple := by
  cases hs
  · exact w.core_simple _
  · exact w.full_simple ..

theorem Script.mem (hs : Script w l u) (i) : (u i).2 ∈ (w.lock l).support := by
  rw [← hs.word]
  exact hs.simple.mem.mpr ⟨i, rfl⟩

/-- Read a stencil on a stave. -/
def onStave {F A : Type} [Field F] (f : A → Leg F) (u : Stave N A) : Shape F N :=
  fun i => orient (u i).1 (f (u i).2)

/-- The full lock's core legs read exactly as on the core. -/
theorem onStave_old {F : Type} [Field F] (f : w.Wave → Leg F) (a : w.Edge) (i) :
    onStave f (w.full l a) i.old = onStave f (w.core l) i := by
  simp only [onStave, Rack.full, snoc_old]

/-! ### Specification -/

namespace Plan

variable (p : Plan t) (w)

/-- The planned packs for all pairs. -/
def pack : w.Pair → Pack s K
  | .inl (x, none) => p.pod x.1 x.2.1
  | _ => p.spare

def tileAt (z : h.deck.Patch) : Leg ℝ :=
  p.tile (h.deck.hue z.1) z.2

/-- Preliminary macros. -/
def sketch : w.Wave → Leg K
  | .inl (r, z) => p.pack w r z
  | .inr (_, z) => promote (p.tileAt z)

def art (shade : w.Wave → Leg ℝ) : Loom.Art w.shop where
  q i := (p.sketch w i).q
  y i := (p.sketch w i).y
  spin i := (p.sketch w i).spin
  action i := (p.sketch w i).I
  Q i := (shade i).q
  Y i := (shade i).y
  I i := (shade i).I

/-- Suitability for the loom and templates for sounding. -/
structure Canvas [Stencil] (τ : ℝ) (shade : w.Wave → Leg ℝ) : Prop where
  art : (p.art w shade).Valid s w.weave τ
  spin (i) : Shadows (p.sketch w i).spin (shade i).spin
  probe (x) : Template s.model (onStave shade (w.portList (w.pod x, false)))
  lock {l : w.Lock} {N : ℕ} {u : Stave N w.Wave} : Script w l u → Template s.model (onStave shade u)

end Plan
end

/-! ### The sketch -/

namespace Plan
variable {p : Plan t}

theorem pack_lifts (w : Wiring t) (hp : Lifts p.pod) : Lifts (p.pack w) := by
  refine .sum_cases ?_ (.const p.spare)
  have h : Lifts (fun z : t.Ex × w.Slot => p.pod z.1.1 z.1.2.1) :=
    (entry (A := t.Ex × w.Slot) (LiftsOn.id.fst.fst.post hp) LiftsOn.id.fst.snd.fst :)
  have mask : Lifts (fun z : t.Ex × w.Slot => z.2 = none) :=
    LiftsOn.id.snd.eq (.const _)
  classical
  refine (mask.if_then_else h (.const p.spare)).congr ?_
  rintro ⟨_, _|_⟩ _
  · exact ite_eq_left rfl
  · exact ite_eq_right (Option.some_ne_none _)

theorem sketch_lifts (w : Wiring t) (hp : Lifts p.pod) : Lifts (p.sketch w) := by
  refine .sum_cases ?_ ?_
  · exact (entry (A := w.Pair × Panel s) (LiftsOn.id.fst.post (pack_lifts w hp)) LiftsOn.id.snd :)
  · exact LiftsOn.id.snd.standard fun z => promote (p.tileAt z)

variable [Stencil] {w : Wiring t} (hp : p.Valid τ)
include hp

theorem pack_laid (r) : Laid (w.cab r) p.D τ p.ε (p.pack w r) := by
  rcases r with ⟨x, _|_⟩|_
  · exact hp.pod ..
  · exact hp.spare
  · exact hp.spare

theorem sketch_spin (i) : SpinOK (p.sketch w i).spin := by
  rcases i with ⟨r, z⟩|⟨_, k, j⟩
  · exact (pack_laid hp r).1.spin z
  · change SpinOK (K.real (p.tile (h.deck.hue k) j).spin)
    rcases (hp.tiles.pairs (h.deck.hue k)).spin j with e|e
    · exact .inl (by rw [e, map_one])
    · exact .inr (by rw [e, map_neg, map_one])

theorem sketch_mate (i) :
    (p.sketch w (w.bond i)).spin = (p.sketch w i).spin ∧
    (p.sketch w (w.bond i)).I = (p.sketch w i).I := by
  rcases i with ⟨r, k, j⟩|⟨_, k, j⟩
  · have m := (pack_laid hp r).1
    exact ⟨m.partners .., m.action ..⟩
  · have m := hp.tiles.pairs (h.deck.hue k)
    exact ⟨congrArg K.real (m.same_spin (!j) j), congrArg K.real (m.same_action (!j) j)⟩

theorem repeat_pack {x y : t.Ex} {k : w.Slot} (e : w.twin x y k) (z) :
    (p.pack w (w.lit x k) z).1 = (p.pack w (w.lit y k) z).1 := by
  cases k
  · have h : p.pod x.1 = p.pod y.1 :=
      e.elim (congrArg p.pod) fun h => (hp.clones h.2).2.2
    change (p.pod x.1 x.2.1 z).1 = _
    rw [h]
    exact hp.stack ..
  · rfl

theorem repeat_sketch {i j} (e : w.Copy i j) :
    (p.sketch w i).1 = (p.sketch w j).1 := by
  cases e with
  | arm h => exact repeat_pack hp h _
  | wire => rfl

end Plan

section
omit [Zoom] [Request] [Design] [Forecast]

variable {F A : Type} [Field F] (f : A → Leg F) (u : Stave N A)

public theorem dot_q :
    u.word.dot (fun i => (f i).q) = ∑ i, (onStave f u i).q := by
  simp only [u.dot, zsmul_eq_mul]
  rfl

public theorem dot_b :
    u.word.dot (fun i => moment (f i)) = ∑ i, moment (onStave f u i) := by
  simp only [u.dot, zsmul_eq_mul, onStave, orient, Leg.q, Leg.y, moment, mul_assoc]

end

/-! ### Underlay: macro assignment on the graph -/

variable {w : Wiring t}

theorem occupied_lamp (v : Fin h.deck.v) (i) :
    Occupied i (h.deck.lamp v i).2 := by
  rintro _ rfl
  exact h.deck.principal ..

variable [Stencil]

/-- The ingredients for a canvas. -/
structure Base (τ : ℝ) (p : Plan t) (w : Wiring t) where
  pack : w.Pair → Pack s ℝ
  shadow (r) : Shadows (p.pack w r) (pack r)
  plumb (r) : Plumb (w.cab r) (testSize s) p.D τ p.ε (pack r)
  kit : PatternKit s.model
  plan : p.Valid τ
  wiring : w.Valid

namespace Base
variable {p : Plan t} (a : Base τ p w)

/-- The raw assignment. -/
def ink : w.Wave → Leg ℝ
  | .inl (r, z) => a.pack r z
  | .inr (_, z) => p.tileAt z

theorem shadows : ∀ i, Shadows (p.sketch w i) (a.ink i)
  | .inl (r, z) => (a.shadow r).apply z
  | .inr _ => promote_shadows _

def q (i) := (a.ink i).q
def b (i) := moment (a.ink i)

theorem port (u) : (onStave a.ink (w.portList u)).Balanced :=
  (a.plumb u.1).balanced u.2

theorem port_q (u) : (w.port u).dot a.q = 0 :=
  (dot_q a.ink _).trans (a.port u).charge

theorem port_b (u) : (w.port u).dot a.b = 0 :=
  (dot_b a.ink _).trans (a.port u).pitch

theorem paints (l) :
    Painted markSign p.tile (flipSign (h.deck.lamps l.2)) (onStave a.ink (w.core l)) := by
  intro i
  refine ⟨_, occupied_lamp l.2 i, ?_⟩
  have k := h.deck.hue_lamp l.2 i
  change orient _ (p.tile (h.deck.hue _) _) = _
  rw [k]
  rfl

include a in
theorem half (l) (f) (core : |(w.core l).word.dot f| ≤ p.ε/2)
    (arms : ∀ r z, |f (w.arm r z)| ≤ p.ε/2) : |(w.lock l).dot f| ≤ p.ε := by
  have tail (o) : |(w.tailWord o).dot f| ≤ p.ε/2 := by
    rcases o with _ | ⟨k, r, z⟩
    · rw [Rack.tailWord, Word.zero_dot, abs_zero]
      exact (half_pos a.plan.tiles.small).le
    · rw [Rack.tailWord, Word.single_dot]
      change |(k : ℤ) • f _| ≤ _
      rcases Int.units_eq_one_or k with rfl|rfl <;> simpa using arms r z
  rw [Wiring.lock, Rack.vertex, Word.add_dot]
  exact (abs_add_le ..).trans ((add_le_add core (tail _)).trans (add_halves _).le)

theorem lock (l) : |(w.lock l).dot a.q| ≤ p.ε ∧ |(w.lock l).dot a.b| ≤ p.ε := by
  obtain ⟨core_q, core_b⟩ := a.plan.tiles.start (a.paints l)
  rw [← dot_q] at core_q
  rw [← dot_b] at core_b
  exact ⟨a.half l _ core_q fun r z => ((a.plumb r).narrow z).q.le,
    a.half l _ core_b fun r z => ((a.plumb r).narrow z).b.le⟩

/-! ### Charge and moment projection -/

def Q := w.rig.project a.q
def B := w.rig.project a.b

theorem fixed_arm (r z) :
    a.Q (w.arm r z) = a.q (w.arm r z) ∧ a.B (w.arm r z) = a.b (w.arm r z) :=
  ⟨a.wiring.project_arm a.q a.port_q r z, a.wiring.project_arm a.b a.port_b r z⟩

theorem small (i) :
    |a.Q i - a.q i| ≤ h.deck.v * p.ε ∧ |a.B i - a.b i| ≤ h.deck.v * p.ε :=
  have e := a.plan.tiles.small.le
  ⟨a.wiring.console.project_small _ _ e a.port_q (fun l => (a.lock l).1) i,
   a.wiring.console.project_small _ _ e a.port_b (fun l => (a.lock l).2) i⟩

theorem fixed {i} (h : Loom.Free w.shop i) : a.Q i = a.q i ∧ a.B i = a.b i :=
  have t (f : w.Wave → ℝ) : w.rig.project f i = f i := by
    erw [a.wiring.rig.project_eq, Pi.sub_apply, w.rig.post_out _ h, sub_zero]
  ⟨t _, t _⟩

include a in
theorem free_mate (e k) : Loom.Free w.shop (w.wire e (k, true)) :=
  fun ⟨_, he⟩ => Bool.noConfusion (a.wiring.pivot_wire he).2

include a in
theorem free_extra (e) {k} (k' : ∀ i, h.deck.hue k ≠ .inl i) :
    Loom.Free w.shop (w.wire e (k, false)) := by
  rintro ⟨_, he⟩
  obtain ⟨i, hi⟩ := (a.wiring.pivot_wire he).1
  exact k' i hi

include a in
theorem wire_tile (e k) : LegPair τ (fun j => a.ink (w.wire e (k, j))) :=
  a.plan.tiles.pairs (h.deck.hue k)

theorem wire_positive (e k) :
    0 < a.Q (w.wire e (k, false)) ∧
    StepUp τ (a.Q (w.wire e (k, false))) (a.Q (w.wire e (k, true))) := by
  rw [(a.fixed (a.free_mate e k)).1]
  by_cases h : ∃ i, h.deck.hue k = .inl i
  · obtain ⟨i, hi⟩ := h
    have r := a.plan.tiles.give i
    rw [← hi] at r
    exact r _ (a.small (w.wire e (k, false))).1
  · rw [(a.fixed (a.free_extra e (not_exists.mp h))).1]
    exact ⟨(a.wire_tile e k).positive _, (a.wire_tile e k).ratio⟩

/-! ### Completing the shade

The projection moved charge and moment at pivots. On each wire
pair we use both new charges, and assign **both** pitches using the
first arm's new moment, to restore pairing. The second arm may not
then have the projected moment, but if it occurs in a lock it was
not paired with a pivot and neither arm changed. -/

def Y (e k) := a.B (w.wire e (k, false)) / a.Q (w.wire e (k, false))

def shade : w.Wave → Leg ℝ
  | .inl (r, z) => a.pack r z
  | .inr (e, k, j) =>
    let i := w.wire e (k, j)
    ((a.Q i, a.Y e k, (a.ink i).spin), (a.ink i).I)

theorem charge : ∀ i, (a.shade i).q = a.Q i
  | .inl (r, z) => (a.fixed_arm r z).1.symm
  | .inr _ => rfl

theorem fixed_Y {e k} (f : Loom.Free w.shop (w.wire e (k, false))) (j) :
    a.Y e k = (a.ink (w.wire e (k, j))).y := by
  rw [Y, (a.fixed f).1, (a.fixed f).2]
  have t := a.wire_tile e k
  exact (mul_div_cancel_left₀ _ (t.positive false).ne').trans (t.same_y false j)

theorem wire_moment (e k j) (o : Occupied (h.deck.hue k) j) :
    moment (a.shade (w.wire e (k, j))) = a.B (w.wire e (k, j)) := by
  change a.Q _ * a.Y e k = _
  cases j
  · exact mul_div_cancel₀ _ (a.wire_positive e k).1.ne'
  · have f := a.fixed (a.free_mate e k)
    rw [f.1, f.2, a.fixed_Y (a.free_extra e (fun i e => Bool.noConfusion (o i e))) true]
    rfl

theorem fixed_y (i) (f : Loom.Free w.shop i) (hf : w.first i = true) :
    (a.shade i).y = (a.ink i).y := by
  rcases i with _ | ⟨_, _, _|_⟩
  · rfl
  · exact a.fixed_Y f _
  · contradiction

theorem wire_pairs (e k) : LegPair τ (fun j => a.shade (w.wire e (k, j))) where
  positive := by
    intro j
    obtain ⟨s, g⟩ := a.wire_positive e k
    cases j
    · exact s
    · exact s.trans (sub_pos.mp g.1)
  spin := (a.wire_tile e k).spin
  action := (a.wire_tile e k).action
  ratio := (a.wire_positive e k).2
  same_y _ _ := rfl
  same_spin := (a.wire_tile e k).same_spin
  same_action := (a.wire_tile e k).same_action

theorem arm_pairs (r k) : LegPair τ (fun j => a.shade (w.arm r (k, j))) :=
  (a.plumb r).pairs k

theorem positive : ∀ i, 0 < (a.shade i).q
  | .inl (r, k, j) => (a.arm_pairs r k).positive j
  | .inr (e, k, j) => (a.wire_pairs e k).positive j

theorem spin : ∀ i, (a.shade i).spin = (a.ink i).spin
  | .inl _ => rfl
  | .inr _ => rfl

/-! ### Balance -/

variable {l : w.Lock} {u : Stave N w.Wave}

theorem lamp_moment (l i) :
    moment (a.shade (w.lamp l i)) = a.B (w.lamp l i) := by
  refine a.wire_moment _ (h.deck.lamp l.2 i).1 (h.deck.lamp l.2 i).2 ?_
  rw [h.deck.hue_lamp]
  exact occupied_lamp _ _

theorem script_moment (hs : Script w l u) (i) :
    moment (a.shade (u i).2) = a.B (u i).2 := by
  cases hs with
  | short => exact a.lamp_moment ..
  | long z =>
    cases i using tailCases
    · rw [Rack.full, snoc_old]
      exact a.lamp_moment ..
    · rw [Rack.full, snoc_last]
      exact (a.fixed_arm z.2.1 z.2.2).2.symm

theorem charge_balance : w.rig.readout (fun i => (a.shade i).q) = 0 := by
  simp only [charge]
  exact a.wiring.rig.readout_project _

theorem moment_balance : w.rig.readout (fun i => moment (a.shade i)) = 0 := by
  rw [a.wiring.console.null_iff]
  constructor
  · intro z
    exact (dot_b a.shade (w.portList z)).trans (a.port z).pitch
  · intro l
    have null : w.rig.readout a.B = 0 := a.wiring.rig.readout_project _
    rw [← ((a.wiring.console.null_iff _).mp null).2 l]
    obtain ⟨_, u, hs⟩ := script w l
    rw [← hs.word, u.dot, u.dot]
    simp only [a.script_moment hs]

theorem script_balanced (hs : Script w l u) : (onStave a.shade u).Balanced where
  spin i := by
    refine orient_spin _ ?_
    rcases (u i).2 with ⟨_, _, _⟩|⟨_, _, _⟩
    · exact (a.arm_pairs ..).spin _
    · exact (a.wire_pairs ..).spin _
  charge := by
    rw [← dot_q, hs.word]
    exact ((a.wiring.console.null_iff _).mp a.charge_balance).2 l
  pitch := by
    rw [← dot_b, hs.word]
    exact ((a.wiring.console.null_iff _).mp a.moment_balance).2 l

/-! ### Templates and tuners -/

theorem repaints (l) :
    Repainted markSign p.tile (h.deck.v * p.ε) (flipSign (h.deck.lamps l.2))
      (onStave a.shade (w.core l)) := by
  intro i
  refine ⟨_, a.shade (w.lamp l i), occupied_lamp l.2 i, ?_, rfl⟩
  have t : a.ink (w.lamp l i) = p.tile i (h.deck.lamp l.2 i).2 := by
    change p.tile (h.deck.hue _) _ = _
    rw [h.deck.hue_lamp]
  rw [← t]
  exact ⟨(a.small (w.lamp l i)).1, by rw [a.lamp_moment]; exact (a.small _).2,
    rfl, rfl⟩

theorem template (hs : Script w l u) : Template s.model (onStave a.shade u) := by
  have b := a.script_balanced hs
  cases hs with
  | short => exact a.plan.tiles.keep (a.repaints _) b
  | long z =>
    have e : onStave a.shade (w.full l z) ∘ Quire.old = onStave a.shade (w.core l) :=
      funext fun _ => onStave_old ..
    refine a.plan.tiles.append (e.symm ▸ a.repaints _) ?_ ?_ b
    · rw [onStave, Rack.full, snoc_last]
      exact ((a.plumb z.2.1).narrow z.2.2).signed _
    · exact mul_ne_zero (Int.cast_ne_zero.mpr (Units.ne_zero _)) (a.positive _).ne'

theorem tuner_inj (i) : Function.Injective fun k => (a.shade (w.rig.tuner i k)).y := by
  suffices ∃ M, ∃ v : Stave M w.Wave,
      (Function.Injective fun j => (onStave a.shade v j).y) ∧
      ∀ k, ∃ j, (v j).2 = w.rig.tuner i k by
    obtain ⟨_, v, inj, cover⟩ := this
    intro k k' eq
    obtain ⟨j, e⟩ := cover k
    obtain ⟨j', e'⟩ := cover k'
    have h : j = j' := inj (by
      change (a.shade (v j).2).y = (a.shade (v j').2).y
      rw [e, e']
      exact eq)
    subst j'
    exact (a.wiring.rig.tuner_inj.mp (e.symm.trans e')).2
  cases e : w.rig.early i
  · obtain ⟨l, _, _, lamps⟩ := a.wiring.console.lamps i e
    obtain ⟨_, v, hs⟩ := script w l
    refine ⟨_, v, (a.kit.arranged (a.template hs)).pitch, ?_⟩
    intro k
    obtain ⟨j, ej⟩ := lamps k
    cases hs
    · exact ⟨j, ej⟩
    · exact ⟨j.old, by rw [Rack.full, snoc_old]; exact ej⟩
  · obtain ⟨z, _, _, ports⟩ := a.wiring.console.ports i e
    exact ⟨_, w.portList z, (a.plumb z.1).pitch z.2, ports⟩

/-! ### Genericity

In a close cluster the fixed waves (color none) all come
from one pod. There is no low-complexity charge relation
on its free arms, by the genericity of the palette.
-/

omit [Zoom] [Request] [Design] [Forecast] [Stencil] in
theorem on_panel {Z A : Type} [Fintype Z] (v : Word A) (q : A → ℝ)
    {f : Z → A} (hf : Function.Injective f)
    (hs : ∀ i ∈ v.support, i ∈ Set.range f) :
    v.dot q = ∑ z, (v (f z) : ℝ) * q (f z) := by
  classical
  have sub : v.support ⊆ Finset.univ.image f :=
    fun i hi => by simpa using hs i hi
  rw [Word.dot, Finsupp.sum_of_support_subset v sub (fun i k => k • q i)
    (fun _ _ => zero_smul ..),
    Finset.sum_image hf.injOn]
  simp only [zsmul_eq_mul]

theorem generic : (p.art w a.shade).Generic s w.weave := by
  intro v eq bounded allowed close
  apply Finsupp.ext
  intro i
  change v i = 0
  by_contra bad
  have hi := Finsupp.mem_support_iff.mpr bad
  have pod (i) (hi : i ∈ v.support) := (a.wiring.scene.fixed i).mp (allowed i hi).1
  obtain ⟨x, z, rfl⟩ := pod i hi
  let f := w.arm (w.pod x)
  have inj : Function.Injective f :=
    fun _ _ e => congrArg Prod.snd (Sum.inl.inj e)
  have cover (j) (hj : j ∈ v.support) : j ∈ Set.range f := by
    obtain ⟨y, b, rfl⟩ := pod j hj
    have e := a.wiring.scene.apart (close _ hi _ hj)
    subst y
    exact ⟨b, rfl⟩
  have zero : (fun b => v (f b)) = 0 := by
    refine (a.plumb (w.pod x)).free _ (fun _ => bounded _) ?_ ?_
    · exact (on_panel v (p.art w a.shade).Q inj cover).symm.trans eq
    · intro j
      by_contra ne
      have free := (allowed _ (Finsupp.mem_support_iff.mpr ne)).2
      exact (a.wiring.free_arm ..).mp free j rfl
  exact bad (congrFun zero z)

/-! ### Canvas assembly -/

open Plan

theorem art : (p.art w a.shade).Valid s w.weave τ :=
  have g := sketch_lifts w a.plan.lifts_pod
  { lifts_q := g.fst.fst
    lifts_y := g.fst.snd.fst
    lifts_spin := g.fst.snd.snd
    lifts_action := g.snd
    spin := sketch_spin a.plan
    spin_bond i := (sketch_mate a.plan i).1
    action_bond i := (sketch_mate a.plan i).2
    repeat_q _ _ e := congrArg Prod.fst (repeat_sketch a.plan e)
    repeat_y _ _ e := congrArg (fun x => x.2.1) (repeat_sketch a.plan e)
    repeat_spin _ _ e := congrArg (fun x => x.2.2) (repeat_sketch a.plan e)
    shadow_q i f := by
      change Shadows _ (a.shade i).q
      erw [a.charge, (a.fixed f).1]
      exact (a.shadows i).fst.fst
    shadow_y i f hf := by
      change Shadows _ (a.shade i).y
      rw [a.fixed_y i f hf]
      exact (a.shadows i).fst.snd.fst
    shadow_action i := by
      cases i
      · exact (a.shadows (.inl _)).snd
      · exact (a.shadows (.inr _)).snd
    positive := a.positive
    action := by
      rintro (⟨_, _, _⟩|⟨_, _, _⟩)
      · exact (a.arm_pairs ..).action _
      · exact (a.wire_pairs ..).action _
    ratio := by
      rintro (⟨_, _, _|_⟩|⟨_, _, _|_⟩) hf
      · exact (a.arm_pairs ..).ratio
      · contradiction
      · exact (a.wire_pairs ..).ratio
      · contradiction
    bond := by
      rintro (⟨_, _, j⟩|⟨_, _, j⟩)
      · exact (a.arm_pairs ..).same_y (!j) j
      · rfl
    injective := a.tuner_inj
    balance_q := a.charge_balance
    balance_b := by
      have e : (fun i => moment (a.shade i)) =
          (fun i => (p.art w a.shade).Y i * (p.art w a.shade).Q i) :=
        funext fun _ => mul_comm ..
      exact e ▸ a.moment_balance
    generic := a.generic }

theorem canvas : p.Canvas w τ a.shade where
  art := a.art
  spin i := by
    rw [a.spin]
    exact (a.shadows i).fst.snd.snd
  probe x := (a.plumb (w.pod x)).primary
  lock := a.template

end Base

/-- Having received the hardware we can prepare the inputs to the
loom, retaining the stencil guarantees. -/
public theorem canvas [StencilLaw] {p : Plan t} (hs : s.Valid)
    (hp : p.Valid τ) (hw : w.Valid) :
    ∃ shade, p.Canvas w τ shade := by
  choose f shadow plumb using fun r : w.Pair => (Plan.pack_laid hp r).2
  let a : Base τ p w := ⟨f, shadow, plumb, patterns hs, hp, hw⟩
  exact ⟨_, a.canvas⟩

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Fab.LayK
