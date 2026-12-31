module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Wallet.FacetHinge
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Wallet.FacetKnife
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KArith

/-!
# Seeing the scores

The facets (for sweep panels; see `Eaves`) are aggregates of the
glimpses offered by the various slots. Show how, in good conditions,
a facet reports the data for a **single** slot exactly.

Then show the scores, including these aggregate data, are suitably
represented on both levels: at a zoom (also with a spectator viewing
the data) and raw. And consider symmetries of these scores.

See `Clasp` for the aims and `Hinge` for the criteria on the
individual slots.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Wallet

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open scoped KArith

open Ultra ZoomCalc

open Zinc Silo
open Room (Pin)

variable [Request] [Design] [Forecast] [Zoom] [PiecerAll]

/-! ## The facet sees one slot -/

abbrev raylet (b : Brochure) (v : K) (P : Panel) (X : Token) :=
  ((slotK b.print (b.ledger v)) X).panel P

abbrev single (g : Token → Glimpse K) (x : KV 4) : Prop :=
  ∀ ⦃X Y : Token⦄, X.Valid → Y.Valid → 0.3 ≤ (g X).eye x → 0.3 ≤ (g Y).eye x → X = Y

/-- Detecting exposure from a facet.

* `awake` if depth not certainly low, at least one eye shows.
* `deep` if there's also no ambiguity, a slot has at least as
  high a depth as the facet (exclude the fallback level -1).
* `exact_slot` on full visibility without ambiguity. -/
structure Pupil (f : Facet K) (g : Token → Glimpse K) (x : KV 4) : Prop where
  eye {a} : 0 < a → (a ≤ f.eye x ↔ ∃ X : Token, X.Valid ∧ a ≤ (g X).eye x)
  awake : -1 < f.depth x → 0.3 ≤ f.eye x
  deep : single g x → -1 < f.depth x →
    ∃ X : Token, X.Valid ∧ 0.3 ≤ (g X).eye x ∧ f.depth x ≤ (g X).depth x
  exact_slot {X : Token} : single g x → X.Valid → 0.4 ≤ (g X).eye x →
    f.eye x = (g X).eye x ∧ f.depth x = (g X).depth x ∧
    f.retreat x = (g X).retreat x ∧ f.normal x = (g X).normal x

section
variable {g : Token → Glimpse K} {x : KV 4} {X : Token}

omit [Request] [Design] [Forecast] [PiecerAll] in
private theorem weight_zero {a : K} (h : a < 0.3) : weight a = 0 :=
  max_eq_left (min_le_of_right_le (by karith [h]))

private theorem facet_eye {a} (t : 0 < a) :
    a ≤ (faceted g).eye x ↔ ∃ X : Token, X.Valid ∧ a ≤ (g X).eye x := by
  change a ≤ mmax _ _ _ ↔ _
  simp only [le_mmax_iff, mem_tokens, not_le.mpr t, false_or]

private theorem facet_awake (h : -1 < depth g x) : 0.3 ≤ (faceted g).eye x := by
  rw [facet_eye (by karith)]
  by_contra! b
  have w (Y) (hy : Y ∈ tokens) := weight_zero (b Y (mem_tokens.mp hy))
  have f : fallback g x = 1 := by
    rw [fallback, Finset.sum_eq_zero w, sub_zero, max_eq_right zero_le_one]
  rw [depth, f, Finset.sum_eq_zero (fun Y hy => by rw [w Y hy, zero_mul])] at h
  karith [h]

private theorem central (s : single g x) (hx : X.Valid) (h : 0.3 ≤ (g X).eye x) :
    let w := weight ((g X).eye x)
    (faceted g).eye x = (g X).eye x ∧
    depth g x = w * (g X).depth x - (1 - w) ∧
    retreat g x = w * (g X).retreat x + (1 - w) ∧
    normal g x = w • (g X).normal x := by
  have m := mem_tokens.mpr hx
  have b Y (hy : Y ∈ tokens) (n : Y ≠ X) : (g Y).eye x < 0.3 :=
    lt_of_not_ge fun i => n (s (mem_tokens.mp hy) hx i h)
  have z Y hy n := weight_zero (b Y hy n)
  have t : weight ((g X).eye x) ≤ 1 := max_le zero_le_one (min_le_left ..)
  have f : fallback g x = 1 - weight ((g X).eye x) := by
    rw [fallback, Finset.sum_eq_single_of_mem X m z,
      max_eq_right (sub_nonneg.mpr t)]
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine le_antisymm (mmax_le_iff.mpr ⟨by karith [h], ?_⟩)
      (le_mmax_iff.mpr (.inr ⟨X,m,le_rfl⟩))
    intro Y hy
    obtain rfl|n := eq_or_ne Y X
    · exact le_rfl
    exact (b Y hy n).le.trans h
  · rw [depth, f, Finset.sum_eq_single_of_mem X m]
    intro Y hy n
    rw [z Y hy n, zero_mul]
  · rw [retreat, f, Finset.sum_eq_single_of_mem X m]
    intro Y hy n
    rw [z Y hy n, zero_mul]
  · rw [normal, Finset.sum_eq_single_of_mem X m]
    intro Y hy n
    rw [z Y hy n, zero_smul]

omit [Request] [Design] [Forecast] [PiecerAll] in
private theorem deep_avg {w d : K} (l : 0 ≤ w) (u : w ≤ 1) (h : -1 < w*d-(1-w)) :
    w*d-(1-w) ≤ d := by
  have : 0 < d+1 := pos_of_mul_pos_right (by karith [h]) l
  karith [this * u]

private theorem pupil_facet : Pupil (faceted g) g x where
  eye := facet_eye
  awake := facet_awake
  deep s h := by
    obtain ⟨X,hx,u⟩ := (facet_eye (by karith)).mp (facet_awake h)
    refine ⟨X,hx,u,?_⟩
    change depth g x ≤ _
    change -1 < depth g x at h
    rw [(central s hx u).2.1] at h ⊢
    exact deep_avg (le_max_left ..) (max_le zero_le_one (min_le_left ..)) h
  exact_slot {X} s hx h := by
    have w : weight ((g X).eye x) = 1 := by
      rw [weight, min_eq_left (by karith [h]), max_eq_right zero_le_one]
    have c := central s hx (by karith [h])
    simp only [w, one_mul, sub_self, sub_zero, add_zero, one_smul] at c
    exact c

end

section
variable [Block] [Grain] [Peaks] [Loom] [Facia] [HarmonyLoom]

theorem relief_facet (b v P) : relief b v P = faceted (raylet b v P) := by
  rw [HarmonyLoom.facia_eq]; rfl

theorem pupil (b v P x) : Pupil (relief b v P) (raylet b v P) x := by
  rw [relief_facet]
  exact pupil_facet

end

/-! ## Abstracting from a valid event

Collect some of what we need to reason about the scores: slot
criteria, how the scores arise, and some non-vanishing and
representation facts. See `Clasp` for context.
-/

abbrev hand (b : Brochure) (v : K) := slotK b.print (b.ledger v)
abbrev brad (b : Brochure) := b.slip.width.wide

structure Mold [Block] [Grain] [Peaks] [Loom] [Facia] (b : Brochure) : Prop where
  well {X : Token} : X.Valid → Well X.role b X.index
  page (v) : chart b v = atlas b.hall (brad b) (hand b v) cut
  renewal (v) : reliefX b v = treat b.hall (brad b) (chart b v)
  pane (v P) : relief b v P = faceted (raylet b v P)
  d : b.hall.d ≠ 0
  s : b.hall.s ≠ 0
  brad_ne : brad b ≠ 0
  link : b.hall.Link b.print.hall
  brad_reads : Reads (brad b) b.print.year.width.wide

section
variable [Block] [Grain] [Peaks] [Loom] [Facia] {b : Brochure}
variable (m : Mold b)
include m

theorem Mold.eye (v P x) : (relief b v P).eye x ∈ Set.Icc 0 1 := by
  rw [m.pane]
  constructor
  · exact le_mmax_iff.mpr (.inl le_rfl)
  · exact mmax_le_iff.mpr ⟨zero_le_one, fun _ hx =>
      (((m.well (mem_tokens.mp hx)).panel P).eye v x).2⟩

theorem Mold.retreat (v P x) : 0 < (relief b v P).retreat x := by
  let w X := weight ((raylet b v P X).eye x)
  let r X := (raylet b v P X).retreat x
  have lw X : 0 ≤ w X := le_max_left ..
  have lr X (hx : X ∈ tokens) : 0 < r X :=
    ((m.well (mem_tokens.mp hx)).panel P).retreat v x
  have term X hx := mul_nonneg (lw X) (lr X hx).le
  rw [m.pane]
  change 0 < (∑ X ∈ tokens, w X * r X) + max 0 (1 - ∑ X ∈ tokens, w X)
  by_cases h : ∃ X ∈ tokens, 0 < w X
  · obtain ⟨X,hx,l⟩ := h
    exact add_pos_of_pos_of_nonneg
      (Finset.sum_pos' term ⟨X,hx,mul_pos l (lr X hx)⟩) (le_max_left ..)
  push Not at h
  exact add_pos_of_nonneg_of_pos (Finset.sum_nonneg term)
    ((sub_pos.mpr ((Finset.sum_nonpos h).trans_lt zero_lt_one)).trans_le (le_max_right ..))

theorem Mold.score (v P x) :
    (relief b v P).score x = (relief b v P).depth x / (relief b v P).retreat x := by
  rw [m.pane]; rfl

theorem Mold.visible {X : Token} (hx : X.Valid) (P) :
    Visible b (fun v => raylet b v P X) :=
  (m.well hx).panel P

theorem Mold.back_cut (v) : back b v = cut := by
  funext x
  rw [back, m.page]
  exact sub_sub_cancel _ _

end

section
/-! ## Lifting and representation

Both aims here reduce to one slot-level premise: for this viewer
the slots model some raw slots (omit apron). For joint lifting
we'll use raw slots fabricated from individual joint lifts.
-/

omit [Request] [Design] [Forecast] [PiecerAll] in
private theorem lift_pair {A R : Type} [Reps A R] {f : K → KV 4 → A}
    (g : Hy (ℝ → V 4 → R)) (h : ∀ {v} {u : Hy ℝ}, Reads v u → Models (f v) (g u)) :
    Lifts (fun x : Pin => f x.1 x.2) :=
  ⟨fun y => g y.1 y.2, fun _ _ _ ry => h ry.fst (Set.mem_univ _) ry.snd⟩

private structure Mirror (b : Brochure) (v : K) (r : Hy (Token → Sleeve ℝ)) : Prop where
  panel {X : Token} : X.Valid → ∀ P, (raylet b v P X).Link ((r X).panel P)
  val {X : Token} : X.Valid → ∀ a, Models ((hand b v X).val a) ((r X).val a)

/- Witnesses for joint lifting. -/

section
variable {A R : Type} [Reps A R] [Zero R]

open Classical in
private def drawPair (f : Pin → A) : Hy (ℝ × V 4 → R) :=
  if h : Lifts f then h.choose else 0

omit [Request] [Design] [Forecast] [PiecerAll] in
private theorem draw_models {v : K} {u : Hy ℝ} (ru : Reads v u) {f : Pin → A}
    (h : Lifts f) : Models (fun x => f (v,x)) (fun y => drawPair f (u,y)) := by
  intro x _ y ry
  simp only [drawPair, dite_eq_left h]
  exact h.choose_spec (Set.mem_univ _) (ru.pair ry)

end

private def rawSlots (b : Brochure) [UIdx] (u : ℝ) (X : Token) : Sleeve ℝ where
  val a y := drawPair (fun x => (hand b x.1 X).val a x.2) (u,y)
  apron := 0
  panel P := {
    depth := fun y => drawPair (fun x => (raylet b x.1 P X).depth x.2) (u,y)
    retreat := fun y => drawPair (fun x => (raylet b x.1 P X).retreat x.2) (u,y)
    eye := fun y => drawPair (fun x => (raylet b x.1 P X).eye x.2) (u,y)
    normal := fun y => drawPair (fun x => (raylet b x.1 P X).normal x.2) (u,y)
  }

private theorem raw_mirror [Block] [Grain] [Peaks] [Loom] [Facia]
    {b : Brochure} (m : Mold b) {v : K} {u : Hy ℝ} (ru : Reads v u) :
    Mirror b v (rawSlots b u) where
  val hx a := draw_models ru ((m.well hx).lifts a)
  panel hx P :=
    have z := m.visible hx P
    { depth := draw_models ru z.lifts_depth
      retreat := draw_models ru z.lifts_retreat
      eye := draw_models ru z.lifts_eye
      normal := draw_models ru z.lifts_normal }

/- Representation building blocks. -/

section
omit [Request] [Design] [Forecast] [PiecerAll]

private theorem mmax_reads {a : K} {a' : Hy ℝ} {f : Token → K} {f' : Hy (Token → ℝ)}
    {l : Finset Token} (r : Reads a a') (h : ∀ X ∈ l, Reads (f X) (f' X)) :
    Reads (mmax a l f) (mmax a' l f') := by
  unfold mmax
  simp only [← Finset.mem_toList] at h
  generalize l.toList = xs at h ⊢
  induction xs with
  | nil => exact r
  | cons X t ih => exact (h X (by simp)).max (ih fun Y hy => h Y (List.mem_cons_of_mem _ hy))

private theorem weight_reads {x : K} {y : Hy ℝ} (h : Reads x y) :
    Reads (weight x) (weight y) :=
  Reads.zero.max (.min .one (.sub ((Reads.ofNat _).mul h) (.ofNat _)))

private theorem clip_reads {x : K} {y : Hy ℝ} (h : Reads x y) :
    Reads (clip x) (clip y) :=
  (Reads.ofNat _).min ((Reads.ofNat _).neg.max h)

private theorem loosen_reads {x : K} {y : Hy ℝ} (h : Reads x y) :
    Reads (loosen x) (loosen y) :=
  h.min (digit.mul h)

end

private theorem faceted_link {g : Token → Glimpse K} {r : Hy (Token → Glimpse ℝ)}
    (h : ∀ X ∈ tokens, (g X).Link (r X)) (p : ∀ x, 0 < retreat g x) :
    (faceted g).Link (faceted r) := by
  have w X hx {x} {y : Hy (V 4)} (ry : Reads x y) :=
    weight_reads ((h X hx).eye (Set.mem_univ _) ry)
  have f : Models (fallback g) (fallback r) := by
    intro x _ y ry
    exact Reads.zero.max (.sub .one (.sum fun X hx => w X hx ry))
  have d : Models (depth g) (depth r) := by
    intro x hx y ry
    exact Reads.sub (.sum fun X hx' => (w X hx' ry).mul ((h X hx').depth hx ry)) (f hx ry)
  have t : Models (retreat g) (retreat r) := by
    intro x hx y ry
    exact Reads.add (.sum fun X hx' => (w X hx' ry).mul ((h X hx').retreat hx ry)) (f hx ry)
  exact {
    depth := d
    retreat := t
    score := fun _ hx _ ry => (d hx ry).div (t hx ry) (p _).ne'
    normal := fun _ hx _ ry => .sum fun X hx' => (w X hx' ry).smul ((h X hx').normal hx ry)
    eye := fun _ hx _ ry => mmax_reads .zero (fun X hx' => (h X hx').eye hx ry)
  }

variable {b : Brochure} {v : K} {r : Hy (Token → Sleeve ℝ)}

private theorem Mirror.thru (h : Mirror b v r) (a j) :
    Models (through (hand b v) a j) (through r a j) := by
  intro x hx y ry
  unfold through
  refine (Reads.ofNat _).min (mmax_reads (Reads.ofNat _).neg ?_)
  intro X hX
  exact h.val (mem_tokens.mp (Finset.mem_filter.mp hX).1) a hx ry

variable [Block] [Grain] [Peaks] [Loom] [Facia] (m : Mold b)
include m

private theorem panes_link (h : Mirror b v r) (P) :
    (relief b v P).Link (faceted fun X => (r X).panel P) := by
  have u := m.retreat v P
  rw [m.pane] at u ⊢
  exact faceted_link (fun X hx => h.panel (mem_tokens.mp hx) P) u

private theorem water_models : Models (water b.hall) (water b.print.hall) := by
  intro x hx y ry
  have t := m.link.ann
  have l : Reads (b.hall.level x) (b.print.hall.level y) :=
    t.a.mul ((t.pitch hx ry).sub t.pdag)
  have d := m.link.d.pow (s 630)
  exact (Reads.ofNat _).mul ((d.sub l).div d (pow_ne_zero _ m.d))

variable [AxK.Theory] [Peaks.OK]

private theorem sep_models :
    Models (fun x => b.hall.R x - cut x) (fun x => b.print.hall.R x - cutRaw x) := by
  intro x hx y ry
  exact (((AxK.model_srad hx ry).sub (.ofNat _)).div m.link.s m.s).sub (models_cut hx ry)

private def tableau (p : Print) (g : Token → Sleeve ℝ) :=
  atlas p.hall p.year.width.wide g cutRaw

private theorem page_link (h : Mirror b v r) :
    (chart b v).Link (tableau b.print r) := by
  have w := water_models m
  have q {x} hx {y : Hy (V 4)} (ry : Reads x y) :=
    (sep_models m hx ry).div (m.link.d.pow (s 272)) (pow_ne_zero _ m.d)
  rw [m.page]
  unfold tableau
  exact {
    through := h.thru false
    hi := fun _ hx _ ry =>
      clip_reads (((h.thru _ _ hx ry).max (w hx ry)).max (q hx ry).neg)
    lo := fun _ hx _ ry =>
      clip_reads (((h.thru _ _ hx ry).max (w hx ry)).max (q hx ry))
    wide := fun _ hx _ ry =>
      clip_reads (((h.thru _ _ hx ry).max (w hx ry)).max (q hx ry).neg)
    twin := fun _ hx _ ry =>
      clip_reads (((loosen_reads (h.thru _ _ hx ry)).max (w hx ry)).max
        (((sep_models m hx ry).div m.brad_reads m.brad_ne).sub (.ofNat _)))
    sep := sep_models m
  }

private def tray (p : Print) (g : Token → Sleeve ℝ) :=
  treat p.hall p.year.width.wide (tableau p g)

private theorem renewal_link (h : Mirror b v r) :
    Models (reliefX b v) (tray b.print r) := by
  rw [m.renewal]
  intro x hx y ry
  have t := (page_link m h).twin hx ry
  exact clip_reads
    (((((m.link.off hx ry).sub digit).div m.brad_reads m.brad_ne).sub (.ofNat _)).max
      (t.min (((digit.sub (AxK.model_srad hx ry)).div m.brad_reads m.brad_ne).sub (.ofNat _))))

/- Both aims now follow. -/

theorem Mold.linked [HarmonyLoom] {l : Hy (Ledger ℝ)} (h : (b.ledger v).Link l) :
    Reprint b v l := by
  have mir : Mirror b v (slotRaw b.print l) :=
    ⟨fun hx => (m.well hx).link_panel h, fun hx => (m.well hx).link_val h⟩
  have a := page_link m mir
  have g := panes_link m mir
  have t := renewal_link m mir
  constructor
  · rw [HarmonyLoom.loom_eq] at a ⊢
    exact a
  · rw [HarmonyLoom.facia_eq] at g ⊢
    exact g
  · rw [HarmonyLoom.facia_eq] at t ⊢
    exact t

theorem Mold.lifts : Reprints b := by
  let a [UIdx] u := tableau b.print (rawSlots b u)
  let g [UIdx] u P := faceted fun X => (rawSlots b u X).panel P
  have ha {v} {u : Hy ℝ} (r : Reads v u) : (chart b v).Link (a u) :=
    page_link m (raw_mirror m r)
  have hg {v} {u : Hy ℝ} (r : Reads v u) (P) : (relief b v P).Link (g u P) :=
    panes_link m (raw_mirror m r) P
  exact {
    through j := lift_pair (fun u => (a u).through j) fun r => (ha r).through j
    hi := lift_pair (fun u => (a u).hi) fun r => (ha r).hi
    lo := lift_pair (fun u => (a u).lo) fun r => (ha r).lo
    twin := lift_pair (fun u => (a u).twin) fun r => (ha r).twin
    wide := lift_pair (fun u => (a u).wide) fun r => (ha r).wide
    sep := lift_pair (fun u => (a u).sep) fun r => (ha r).sep
    depth P := lift_pair (fun u => (g u P).depth) fun r => (hg r P).depth
    retreat P := lift_pair (fun u => (g u P).retreat) fun r => (hg r P).retreat
    eye P := lift_pair (fun u => (g u P).eye) fun r => (hg r P).eye
    score P := lift_pair (fun u => (g u P).score) fun r => (hg r P).score
    normal P := lift_pair (fun u => (g u P).normal) fun r => (hg r P).normal
    treat := lift_pair (fun u => tray b.print (rawSlots b u))
      fun r => renewal_link m (raw_mirror m r)
  }

end

/-! ## Symmetries -/

open AxK

omit [Request] [Design] [Forecast] [PiecerAll] in
private theorem mmax_congr {a : K} {l : Finset Token} {f g : Token → K}
    (h : ∀ X ∈ l, f X = g X) : mmax a l f = mmax a l g := by
  apply eq_of_forall_ge_iff
  intro y
  rw [mmax_le_iff, mmax_le_iff]
  exact and_congr Iff.rfl (forall_congr' fun X => forall_congr' fun hx => by rw [h X hx])

variable [Block] [Grain] [Peaks]

/-- Elementary coincidences of positions in a symmetry. -/
structure Coincide (b : Brochure) (x y : KV 4) : Prop where
  level : b.hall.level y = b.hall.level x
  rad : Hall.radius y = Hall.radius x
  off : b.hall.off y = b.hall.off x
  cut : cut y = cut x

section
omit [PiecerAll]
variable {b : Brochure} {x y : KV 4} (h : Coincide b x y)
include h
omit [Block] in
private theorem Coincide.R : b.hall.R y = b.hall.R x := by unfold Hall.R; rw [h.rad]
private theorem Coincide.water : water b.hall y = water b.hall x := by unfold Zinc.water; rw [h.level]
end

variable [Loom] [Facia] {b : Brochure} {v w : K} {x y : KV 4} (m : Mold b)
include m

private theorem twin_agree (h : Coincide b x y)
    (e : through (hand b w) false 8 y = through (hand b v) false 8 x) :
    (chart b w).twin y = (chart b v).twin x ∧ reliefX b w y = reliefX b v x := by
  have t : (chart b w).twin y = (chart b v).twin x := by
    simp only [m.page, atlas, h.water, h.R, h.cut, e]
  exact ⟨t, by simp only [m.renewal, treat, h.rad, h.off, t]⟩

section
variable {t : K} (tick : Tick b v w t)

include tick

private theorem time_thru (x) (a j) :
    through (hand b w) a j (shiftT t x) = through (hand b v) a j x :=
  congrArg (min 20) (mmax_congr fun _ hx =>
    (m.well (mem_tokens.mp (Finset.mem_filter.mp hx).1)).echo tick a x)

private theorem time_pane (x) (P) :
    let y := shiftT t x
    let f := relief b v P
    let g := relief b w P
    g.depth y = f.depth x ∧ g.retreat y = f.retreat x ∧
    g.eye y = f.eye x ∧ g.score y = f.score x ∧ g.normal y = f.normal x := by
  simp only [m.pane, faceted]
  have s (X) (hx : X ∈ tokens) := m.visible (mem_tokens.mp hx) P
  have u X hx := congrArg weight ((s X hx).echo_eye tick x)
  have f : fallback (raylet b w P) (shiftT t x) = fallback (raylet b v P) x :=
    congrArg (fun z => max 0 (1-z)) (Finset.sum_congr rfl u)
  have d : depth (raylet b w P) (shiftT t x) = depth (raylet b v P) x :=
    congrArg₂ (·-·) (Finset.sum_congr rfl (fun X hx =>
      congrArg₂ (·*·) (u X hx) ((s X hx).echo_depth tick x))) f
  have r : retreat (raylet b w P) (shiftT t x) = retreat (raylet b v P) x :=
    congrArg₂ (·+·) (Finset.sum_congr rfl (fun X hx =>
      congrArg₂ (·*·) (u X hx) ((s X hx).echo_retreat tick x))) f
  exact ⟨d, r, mmax_congr (fun X hx => (s X hx).echo_eye tick x),
    congrArg₂ (·/·) d r,
    Finset.sum_congr rfl fun X hx => congrArg₂ (· • ·) (u X hx) ((s X hx).echo_normal tick x)⟩

theorem Mold.time [AxK.Theory] {p : ℝ} (s : b.hall.Sound p) (x) :
    Echoes b v w x (shiftT t x) := by
  have h : Coincide b x (shiftT t x) :=
    ⟨s.level_time t x, srad_shiftT t x, s.off_time t x, (peak_cut_time t x).2⟩
  have e := time_thru m tick x
  have u := twin_agree m h (e false 8)
  have f := time_pane m tick x
  exact {
    through := by simp only [m.page, atlas]; exact e false
    hi := by simp only [m.page, atlas, e, h.water, h.R, h.cut]
    lo := by simp only [m.page, atlas, e, h.water, h.R, h.cut]
    wide := by simp only [m.page, atlas, e, h.water, h.R, h.cut]
    sep := by simp only [m.page, atlas, h.R, h.cut]
    twin := u.1
    treat := u.2
    depth P := (f P).1
    retreat P := (f P).2.1
    eye P := (f P).2.2.1
    score P := (f P).2.2.2.1
    normal P := (f P).2.2.2.2 }

end

/- For rotations and reversal use through rank eight; and for
the lower panel we also exploit the absence of the polar layer
in certain positions. -/

omit m in
private def cached_vals (b : Brochure) (v : K) (x y : KV 4) : Prop :=
  ∀ X : Token, X.Valid → X.role ≠ .pole →
    cached X.role b v x ((hand b v X).val false y)

omit m [Block] [Loom] [Facia] [Grain] [Peaks] in
private theorem cached_vals_le (c : cached_vals b v x y) {j} (hj : j ≤ 8) :
    through (hand b v) false j y ≤ through (hand b v) false j x := by
  have l := through_le_iff.mp (le_refl (through (hand b v) false j x))
  refine through_le_iff.mpr (l.imp id fun u => ⟨u.1, ?_⟩)
  intro X hx hr
  have n : X.role ≠ .pole := by
    intro e
    have h := hr.trans hj
    rw [Token.rank, e] at h
    exact (by decide : ¬(9:ℤ) ≤ 8) h
  obtain ⟨i,hi,eq⟩ := c X hx n
  exact eq.ge.trans (u.2 ⟨X.role,i⟩ hi hr)

private theorem low_thru (h : b.hall.R x ≤ 0.112) :
    max (-10) (through (hand b v) false 9 x) = max (-10) (through (hand b v) false 8 x) := by
  apply le_antisymm _ (max_le_max_left _ (through_mono (by decide)))
  apply max_le (le_max_left ..)
  have l := through_le_iff.mp (le_max_right (-10) (through (hand b v) false 8 x))
  refine through_le_iff.mpr (l.imp id fun u => ⟨u.1, ?_⟩)
  intro X hx _
  by_cases n : X.role = .pole
  · exact ((m.well hx).pole n v x h).trans ((show (-11:K) ≤ -10 by karith).trans (le_max_left ..))
  exact u.2 X hx (by unfold Token.rank; revert n; cases X.role <;> decide)

private theorem soft (h : Coincide b x y)
    (to_x : cached_vals b v x y) (to_y : cached_vals b v y x) : SoftEcho b v x y := by
  have e {j} (hj : j ≤ 8) := le_antisymm (cached_vals_le to_x hj) (cached_vals_le to_y hj)
  have u := twin_agree m h (e le_rfl)
  refine ⟨?_, u.1, u.2, ?_⟩
  · simpa only [m.page, atlas] using @e
  intro hx
  have hy := h.R.le.trans hx
  have key (a w q : K) :
      max (-10) (clip (max (max a w) q)) =
        min 20 (max (max (max (-10) a) w) q) := by
    rw [clip, max_min_distrib_left, max_eq_right (by karith),
      ← max_assoc, max_eq_left (show (-20:K) ≤ -10 by karith)]
    simp only [max_assoc]
  simp only [m.page, atlas, key]
  rw [low_thru m hy, low_thru m hx, h.water, h.R, h.cut, e le_rfl]

variable [AxK.Theory]

theorem Mold.rot {p : ℝ} (s : b.hall.Sound p) (still : Still b) (v z x) :
    SoftEcho b v x (rot z x) := by
  have h : Coincide b x (AxK.rot z x) :=
    ⟨s.level_rot z x, srad_rot z x, s.off_rot z x, (peak_cut_rot z x).2⟩
  have c x z : cached_vals b v x (AxK.rot z x) := fun _ hx n =>
    (m.well hx).rot n still v z x
  exact soft m h (c x z) (by simpa only [rot_neg_rot] using c (AxK.rot z x) (-z))

theorem Mold.rev
    (l : ∀ x, b.hall.level (rev x) = b.hall.level x)
    (o : ∀ x, b.hall.off (rev x) = b.hall.off x)
    (still : Still b) (v x) : SoftEcho b v x (rev x) := by
  have h : Coincide b x (AxK.rev x) :=
    ⟨l x, srad_rev x, o x, (peak_cut_rev x).2⟩
  have c x : cached_vals b v x (AxK.rev x) := fun _ hx n =>
    (m.well hx).rev n still v x
  exact soft m h (c x) (by simpa only [rev_rev] using c (AxK.rev x))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Wallet
