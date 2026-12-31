module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Crown.Calendar
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Pen.BLinkChief
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Score.Raw

/-!
# Ledger of wave packets

Part of the exterior compact iteration (ADS breact). We prepare
ordinary packets with `Crown` and issue layered invoices with
`Score`. The ledger is what remains when we've forgotten the
formal series, grades and grammar certificates.

* `Panel`: one ordinary packet, fixed in a zoom.
* `Ledger`: a list of these and/or single-note guest packets, denoting
  a tree `bill` of raw receipts.
* `Answer`: the resulting effective relation between three fields
  (input metric, output effective vacuum density, output optical Hamiltonian).

Different formal solves can give answers for **the same ledger**.
We will get Lipschitz control on their differences, and divergence
gain for recovery, by conditions checked on the ledger or the individual
packets. There's even a comparison between *different* ledgers,
via a flexible relation `Align` that lets us edit programs, forget
expensive waves and restrict the domain.

Here is the language for these conditions and guarantees.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

section
namespace Score.World

open ZoomCalc
variable [Zoom]

/-! ## Restricting the aperture or ignoring optics -/

variable (W : World)

/-- Restrict to spacetime region and new price threshold. -/
def loc (U : Set K4) (q : ℝ) : World :=
  { W with Ω := W.Ω ∩ (Prod.fst ⁻¹' U), e := q }

/-- Ignore optics. -/
def dark (q : ℝ) : World := { W with Ω := ∅, e := q }

theorem views_univ : W.Views Set.univ :=
  fun _ _ => Set.mem_univ _

theorem wide_univ : W.Wide Set.univ :=
  fun _ _ => Set.subset_univ _

theorem loc_views (U q) : (W.loc U q).Views U := fun _ hx => hx.2

theorem dark_views (q U) : (W.dark q).Views U := fun _ hx => hx.elim

theorem refines_loc (U) {q} (h : q ≤ W.e) : W.Refines (W.loc U q) :=
  ⟨rfl, Set.inter_subset_left, le_rfl, le_rfl, h⟩

theorem refines_dark {q} (h : q ≤ W.e) : W.Refines (W.dark q) :=
  ⟨rfl, Set.empty_subset _, le_rfl, le_rfl, h⟩

variable {W} {p : ℝ} {U : Set K4}

theorem loc_wide (ho : Avg.Wide p W.Ω) (hu : Avg.Wide p U) (q) :
    Avg.Wide p (W.loc U q).Ω :=
  fun _ hx _ hz => ⟨ho _ hx.1 hz, hu _ hx.2 (High.fst hz)⟩

theorem OK.loc (h : W.OK) (hu : W.Wide U) (q) : (W.loc U q).OK :=
  ⟨h.pos, h.lt, h.reserve, loc_wide h.wide hu q, h.lambda,
    fun z hz => h.momentum z hz.1⟩

theorem OK.dark (h : W.OK) (q) : (W.dark q).OK :=
  ⟨h.pos, h.lt, h.reserve, fun _ hz => hz.elim, h.lambda, fun _ hz => hz.elim⟩

end Score.World
end

namespace Invoice

open ZoomCalc Pen
open Score hiding Ink

variable [Request] [Design] [Forecast] [Zoom]

/-- One ordinary wave packet. Its operator, angular data and seed
prices are fixed; no reference to other packets or years. -/
structure Panel where
  year : Year
  cell : Year.Cell
  stage : Crown.Stage K
  ink : Ink K KC

namespace Panel

variable (p : Panel)

abbrev menu := p.year.menu
abbrev key := p.year.key p.cell
abbrev staff := Pen.Print.staff p.menu
abbrev leaflet := p.stage.leaflet
abbrev lobby := p.stage.lobby
abbrev drum := p.leaflet.drum p.menu p.cell

/-- Width shelf and fee for ideal play. -/
abbrev w := p.key.w
abbrev fee := p.w 900000

/-- Rate for one wave. -/
abbrev cost (l : p.staff.Lane) : ℝ := p.year.batchFare p.cell (p.staff.batch l)

abbrev cheap : ℝ := p.year.cheap p.cell.rank

/-- Same year, cell and setup; irrelevant lobby fields may differ. -/
structure Same (r : Panel) : Prop where
  year : p.year = r.year
  cell : p.cell = r.cell
  leaflet : p.leaflet = r.leaflet
  base : p.lobby.base = r.lobby.base
  stave : p.lobby.stave p.cell = r.lobby.stave r.cell
  glass : p.lobby.glass p.cell = r.lobby.glass r.cell

theorem ext {p r : Panel} (y : p.year = r.year) (a : p.cell = r.cell)
    (s : p.stage = r.stage) (i : p.ink = r.ink) : p = r := by
  cases p; cases r; cases y; cases a; cases s; cases i; rfl

theorem Same.refl : p.Same p := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem Same.symm {p r : Panel} (h : p.Same r) : r.Same p :=
  ⟨h.year.symm, h.cell.symm, h.leaflet.symm, h.base.symm, h.stave.symm, h.glass.symm⟩

theorem Same.trans {p r s : Panel} (h : p.Same r) (k : r.Same s) : p.Same s :=
  ⟨h.year.trans k.year, h.cell.trans k.cell, h.leaflet.trans k.leaflet,
   h.base.trans k.base, h.stave.trans k.stave, h.glass.trans k.glass⟩

variable [Press]

abbrev snap := p.stage.snap p.menu p.cell

/-- Checks on the panel itself. -/
structure Good : Prop where
  leaflet : p.leaflet.Good p.year
  ready : p.snap.Ready p.key
  periodic : p.snap.Periodic p.ink
  pays : p.ink.Pays p.staff 0

/-! ### Site tests -/

/-- Recovery criterion on a spacetime region: clean face and solo
drive derivative small along the ruling. -/
structure Clean (U : Set K4) (q : ℝ) : Prop where
  wide : Avg.Wide (p.w 0) U
  pale : ∀ x ∈ U, p.snap.Pale (q + p.fee) p.ink p.drum x

/-- Comparison criterion for direct (nonerased) packets:
the region should be closed under moves to read the field.
This concerns the pilot; to compare panels we also check their
seeds (which may depend on distant ink samples). -/
structure Gated (U : Set K4) : Prop where
  wide : Avg.Wide (p.w 0) U
  stable : p.snap.Stable U

/-- Test that every wave has high price, by lane or muting. Only
faces through the region matter, including their ruling ink read. -/
def Hushed (U : Set K4) (q : ℝ) : Prop :=
  ∀ e z a, (p.snap.stave.wing e).hit z a ∈ U → p.snap.stave.Face e z a →
    ∀ l : p.staff.Lane, q ≤ p.cost l - p.fee ∨
      (p.staff.muted l = true ∧ ∀ t, Price (q - p.cost l + p.fee)
        (p.ink l e t (z, (p.snap.stave.wing e).chart.pos a)))

/-- Test that the seed difference has high price. Again only faces
through the region, but a transaction can read a nonlocal sample;
here we ask a price difference globally on such a lane. For a more
local criterion one can use `GlyphDiff`. -/
def HushedDiff (r : Panel) (U : Set K4) (q : ℝ) : Prop :=
  ∀ e z a, (p.snap.stave.wing e).hit z a ∈ U → p.snap.stave.Face e z a →
    ∀ (l : p.staff.Lane) t ζ, (p.staff.solo l = true →
        ζ = (z, (p.snap.stave.wing e).chart.pos a)) →
      Price (q - p.cost l + p.fee) (p.ink l e t ζ - r.ink l e t ζ)

theorem Gated.univ : p.Gated Set.univ :=
  ⟨fun _ _ => Set.subset_univ _, fun _ _ _ _ => Set.mem_univ _⟩

section

variable {p} {U V : Set K4} {q q' : ℝ}

theorem Clean.mono (h : p.Clean U q) (hq : q' ≤ q) : p.Clean U q' :=
  ⟨h.wide, fun x hx => (h.pale x hx).mono (add_le_add_left hq _)⟩

theorem Clean.restrict (h : p.Clean U q) (sub : V ⊆ U)
    (wide : Avg.Wide (p.w 0) V) : p.Clean V q :=
  ⟨wide, fun x hx => h.pale x (sub hx)⟩

theorem Hushed.global (h : ∀ l : p.staff.Lane, q ≤ p.cost l - p.fee ∨
    (p.staff.muted l = true ∧ ∀ e t ζ, Price (q - p.cost l + p.fee)
      (p.ink l e t ζ))) : p.Hushed Set.univ q :=
  fun _ _ _ _ _ l => (h l).imp_right fun e => ⟨e.1, fun _ => e.2 ..⟩

theorem HushedDiff.global {r : Panel} (h : ∀ (l : p.staff.Lane) e t ζ,
    Price (q - p.cost l + p.fee) (p.ink l e t ζ - r.ink l e t ζ)) :
    p.HushedDiff r Set.univ q :=
  fun _ _ _ _ _ _ _ _ _ => h ..

end

variable [Chief]

abbrev device := p.snap.device p.key

/-- More local seed-difference test; pay just on the actual read
by any glyph that could contribute to the sum here. -/
def GlyphDiff (r : Panel) (U : Set K4) (q : ℝ) : Prop :=
  ∀ ct cm ch, ∀ x ∈ U, ∀ n : Nib p.staff, n.Active →
    let g := p.device.page ct cm ch x n
    g.base ≠ 0 → g.flare ≠ 0 →
    ∀ t, Price (q - p.cost n.lane + p.fee)
      (p.ink n.lane n.wing t g.take - r.ink n.lane n.wing t g.take)

/-! ### Seed and expense -/

/-- Canonical hard seed: modulation series cut off at a fixed depth
regardless of what grade caps a solve uses. -/
def seed (ct cm : K) : MP (Fin 23) :=
  p.device.play ct cm 0 p.drum p.ink p.year.tests

def ExpensiveOn (U : Set K4) (q : ℝ) : Prop :=
  ∀ ct cm, Raw.Above U q (p.seed ct cm)

abbrev Expensive (q : ℝ) := p.ExpensiveOn Set.univ q

def SeedDiff (r : Panel) (U : Set K4) (q : ℝ) : Prop :=
  ∀ ct cm, Raw.Above U q (p.seed ct cm - r.seed ct cm)

/-- Same pilots (with same indexing of clocks). -/
structure Pilots (r : Panel) : Prop where
  tile : p.device.tile = r.device.tile
  mask : p.device.mask = r.device.mask
  hard : p.device.hard = r.device.hard

theorem Pilots.refl : p.Pilots p := ⟨rfl, rfl, rfl⟩

theorem SeedDiff.of_eq {p r : Panel} {U q} (h : p.seed = r.seed) :
    p.SeedDiff r U q := by
  intro ct cm; rw [h, sub_self]
  exact fun _ _ => Price.zero

theorem SeedDiff.refl (U q) : p.SeedDiff p U q := .of_eq rfl

theorem Same.same_seed {p r : Panel} (h : p.Same r) :
    p.Pilots r ∧
    r.seed = fun ct cm => p.device.play ct cm 0 p.drum r.ink p.year.tests := by
  rcases p with ⟨y, a, ⟨l, m⟩, d⟩
  rcases r with ⟨y', a', ⟨l', m'⟩, d'⟩
  rcases h with ⟨hy, ha, hl, hb, hs, hg⟩
  change y = y' at hy
  change a = a' at ha
  change l = l' at hl
  subst y' a' l'
  have he : m.snap l y.menu a = m'.snap l y.menu a := by
    unfold Lobby.snap
    rw [show m.base = m'.base from hb, show m.stave a = m'.stave a from hs,
      show m.glass a = m'.glass a from hg]
  let P : Panel := ⟨y, a, ⟨l, m⟩, d⟩
  let R : Panel := ⟨y, a, ⟨l, m'⟩, d'⟩
  have e : P.device = R.device :=
    congrArg (fun s => Snap.device P.key s) he
  refine ⟨⟨congrArg Device.tile e, congrArg Device.mask e, congrArg Device.hard e⟩, ?_⟩
  exact funext fun ct => funext fun cm =>
    congrArg (fun (g : Device P.staff) => g.play ct cm 0 P.drum R.ink P.year.tests) e.symm

theorem Same.pilots {p r : Panel} (h : p.Same r) : p.Pilots r :=
  h.same_seed.1

theorem Same.seed_eq {p r : Panel} (h : p.Same r) (hd : p.ink = r.ink) : p.seed = r.seed := by
  rw [h.same_seed.2, ← hd]
  rfl

variable {p} {r : Panel} {U V : Set K4} {q q' : ℝ}

theorem ExpensiveOn.mono (h : p.ExpensiveOn U q) (hq : q' ≤ q) : p.ExpensiveOn U q' :=
  fun ct cm => (h ct cm).mono hq

theorem ExpensiveOn.restrict (h : p.ExpensiveOn U q) (sub : V ⊆ U) : p.ExpensiveOn V q :=
  fun ct cm z hz => h ct cm z (sub hz)

theorem Expensive.on (h : p.Expensive q) (U) : p.ExpensiveOn U q :=
  h.restrict (Set.subset_univ _)

theorem SeedDiff.mono (h : p.SeedDiff r U q) (hq : q' ≤ q) : p.SeedDiff r U q' :=
  fun ct cm => (h ct cm).mono hq

theorem SeedDiff.restrict (h : p.SeedDiff r U q) (sub : V ⊆ U) : p.SeedDiff r V q :=
  fun ct cm z hz => h ct cm z (sub hz)

/-! ### Receipts -/

variable (p)

def tile : Receipt (Fin 1) where
  pilot := p.device.tile
  seed := 0
  allow b := b = 0

def mask (ct : K) : Receipt (Fin 1) where
  pilot := p.device.mask ct
  seed := 0
  allow b := b = 0

def hard (ct cm : K) : Receipt (Fin 23) where
  pilot := p.device.hard ct cm
  seed := p.seed ct cm
  allow := p.device.Well ct cm 0 p.drum p.ink

def push (b : Bill) : Bill :=
  .push 1 p.tile fun ct =>
    .push 1 (p.mask (ct 0)) fun cm =>
      .push 23 (p.hard (ct 0) (cm 0)) fun _ => b

structure All (P : Bill.Test) : Prop where
  tile : P p.tile
  mask (ct) : P (p.mask ct)
  hard (ct cm) : P (p.hard ct cm)

/-! ### Credentials at a world -/

/-- The aperture is thick enough for optical comparisons.
Costs entry width. -/
def Visible (W : World) : Prop := Avg.Wide (p.w 0) W.Ω

/-- Requirements we carry for all comparisons **including on
narrow regions** and using apertures narrowed appropriately.
These requirements persist under refinement to a weaker world. -/
structure Valid (W : World) : Prop extends p.Good where
  width : p.w 999000 ≤ W.w
  lambda : Price (-(p.w 0)) W.Λ
  pilot : ∀ V, W.Refines V → V.OK → p.Visible V →
    p.All (fun _ r => r.pilot.Lit V)

/-- Can pair with this other panel to compare over the region
(when `W.Views U`). We use visibility on the left only. This gives
packet-level comparison when both panels are valid. -/
structure Pair (r : Panel) (W : World) (U : Set K4) : Prop where
  gated : p.Gated U
  visible : p.Visible W
  pilots : p.Pilots r
  diff : p.SeedDiff r U W.e

variable {p} {W V' : World}

theorem Valid.weaken (h : p.Valid W) (k : W.Refines V') : p.Valid V' where
  toGood := h.toGood
  width := h.width.trans k.w
  lambda := k.lambda ▸ h.lambda
  pilot _ hx := h.pilot _ (k.trans hx)

theorem Valid.lit (h : p.Valid W) (hw : W.OK) (hv : p.Visible W) :
    p.All fun _ r => r.pilot.Lit W :=
  h.pilot W (.refl _) hw hv

theorem Pair.refl (g : p.Gated U) (v : p.Visible W) :
    p.Pair p W U :=
  ⟨g, v, .refl _, .refl _ _ _⟩

theorem Same.pair (h : p.Same r) (ink : p.ink = r.ink)
    (g : p.Gated U) (v : p.Visible W) : p.Pair r W U :=
  ⟨g, v, h.pilots, .of_eq (h.seed_eq ink)⟩

omit [Press] [Chief] in
theorem Visible.loc (h : p.Visible W) (hu : Avg.Wide (p.w 0) U) (q) :
    p.Visible (W.loc U q) := World.loc_wide h hu q

omit [Press] [Chief] in
theorem Visible.empty (h : W.Ω = ∅) : p.Visible W :=
  fun _ hx => (Set.notMem_empty _ (h ▸ hx)).elim

variable {P Q : Bill.Test}

theorem All.mono (h : p.All P)
    (k : ∀ ⦃n⦄ ⦃r : Receipt (Fin n)⦄, P r → Q r) : p.All Q :=
  ⟨k h.tile, fun _ => k (h.mask _), fun _ _ => k (h.hard ..)⟩

theorem All.push (h : p.All P) {b : Bill} (hb : b.All P) :
    (p.push b).All P :=
  Bill.all_push.mpr ⟨h.tile, fun _ =>
    Bill.all_push.mpr ⟨h.mask _, fun _ =>
      Bill.all_push.mpr ⟨h.hard .., fun _ => hb⟩⟩⟩

theorem ExpensiveOn.all (h : p.ExpensiveOn U q) :
    p.All fun _ r => Raw.Above U q r.seed :=
  ⟨.zero, fun _ => .zero, h⟩

end Panel

/-! ## Ordering -/

section

omit [Request] [Design] [Forecast] [Zoom]

variable {α β γ : Type} [LinearOrder α]

/-- Map a set to a list in sorted order. -/
@[no_expose] def sortedMap (s : Finset α) (f : ∀ a ∈ s, β) : List β :=
  (s.sort (· ≤ ·)).pmap f (fun _ => (Finset.mem_sort _).mp)

namespace sortedMap

variable {s t u : Finset α} {f : ∀ a ∈ s, β}

theorem mem {b : β} : b ∈ sortedMap s f ↔ ∃ a, ∃ h : a ∈ s, f a h = b := by
  rw [sortedMap, List.mem_pmap]
  exact ⟨fun ⟨a, ha, e⟩ => ⟨a, (Finset.mem_sort _).mp ha, e⟩,
    fun ⟨a, ha, e⟩ => ⟨a, (Finset.mem_sort _).mpr ha, e⟩⟩

theorem pairwise {S : β → β → Prop} (h : ∀ a b ha hb, a < b → S (f a ha) (f b hb)) :
    (sortedMap s f).Pairwise S :=
  s.sortedLT_sort.pairwise.pmap _ fun _ ha _ hb => h _ _ ha hb

theorem map (g : β → γ) :
    (sortedMap s f).map g = sortedMap s (fun a ha => g (f a ha)) :=
  List.map_pmap _

theorem congr {g : ∀ a ∈ t, β} (e : s = t) (h : ∀ a ha ha', f a ha = g a ha') :
    sortedMap s f = sortedMap t g := by
  subst t
  rw [show f = g from funext fun _ => funext fun _ => h ..]

private theorem pmap {l : List α} (e : s.sort (· ≤ ·) = l) (H : ∀ a ∈ l, a ∈ s) :
    sortedMap s f = l.pmap f H := by
  subst l; rfl

theorem empty {f : ∀ a ∈ (∅ : Finset α), β} : sortedMap ∅ f = [] :=
  pmap (Finset.sort_empty _) (by simp)

theorem singleton {a : α} {f : ∀ x ∈ ({a} : Finset α), β} :
    sortedMap {a} f = [f a (Finset.mem_singleton_self a)] :=
  pmap (Finset.sort_singleton _ _) (by simp)

theorem append {g : ∀ a ∈ t, β} {k : ∀ a ∈ u, β} (e : s = t ∪ u)
    (hlt : ∀ a ∈ t, ∀ b ∈ u, a < b)
    (hg : ∀ a ha ha', f a ha = g a ha') (hk : ∀ a ha ha', f a ha = k a ha') :
    sortedMap s f = sortedMap t g ++ sortedMap u k := by
  have e' : s.sort (· ≤ ·) = t.sort (· ≤ ·) ++ u.sort (· ≤ ·) :=
    s.sortedLT_sort.pairwise.eq_of_mem_iff
      (List.pairwise_append.mpr ⟨t.sortedLT_sort.pairwise, u.sortedLT_sort.pairwise,
        by simpa only [Finset.mem_sort] using hlt⟩)
      (by simp [e])
  rw [pmap e' (by simp [e]), List.pmap_append]
  exact congrArg₂ (· ++ ·)
    (List.pmap_congr_left _ (fun a _ => hg a))
    (List.pmap_congr_left _ (fun a _ => hk a))

private def scan (s : Finset α) (f : ∀ a ∈ s, β) (l : List α) : List β :=
  (l.filter (· ∈ s)).pmap f (by simp)

private theorem eq_scan {l : List α} (hl : l.Pairwise (· < ·)) (h : ∀ a ∈ s, a ∈ l) :
    sortedMap s f = scan s f l :=
  pmap
    (s.sortedLT_sort.pairwise.eq_of_mem_iff (hl.filter _) fun _ => by
      simp only [Finset.mem_sort, List.mem_filter, decide_eq_true_eq]
      exact ⟨fun ha => ⟨h _ ha, ha⟩, And.right⟩)
    _

private theorem scan_cons (a : α) (l : List α) :
    scan s f (a :: l) = (if h : a ∈ s then [f a h] else []) ++ scan s f l := by
  by_cases h : a ∈ s <;> simp [scan, h]

theorem relate (R : List β → List γ → Prop) (nil : R [] [])
    (cat : ∀ {l r l' r'}, R l r → R l' r' → R (l ++ l') (r ++ r'))
    {g : ∀ a ∈ t, γ}
    (left : ∀ a ha, a ∉ t → R [f a ha] [])
    (right : ∀ a ha, a ∉ s → R [] [g a ha])
    (both : ∀ a ha ha', R [f a ha] [g a ha']) :
    R (sortedMap s f) (sortedMap t g) := by
  have h (l : List α) : R (scan s f l) (scan t g l) := by
    induction l with
    | nil => exact nil
    | cons a l ih =>
      rw [scan_cons, scan_cons]
      apply cat _ ih
      split <;> split
      · exact both ..
      · exact left _ _ ‹_›
      · exact right _ _ ‹_›
      · exact nil
  have hl := (s ∪ t).sortedLT_sort.pairwise
  rw [eq_scan hl (fun _ ha => by simp [ha]), eq_scan hl (fun _ ha => by simp [ha])]
  exact h _

end sortedMap
end

/-! ## Entries -/

/-- Packet to bill. An ordinary three-note panel, or an
extra one-note occupant. -/
inductive Entry
  | pen (p : Panel)
  | guest (keys : ℕ) (receipt : Receipt (Fin keys))

variable {W V : World} {U : Set K4} {q q' : ℝ} {P Q : Bill.Test}

namespace Entry

variable [Press] [Chief]

def push (e : Entry) (b : Bill) : Bill :=
  match e with
  | .pen p => p.push b
  | .guest _ r => .push _ r fun _ => b

def All (e : Entry) (P : Bill.Test) : Prop :=
  match e with
  | .pen p => p.All P
  | .guest _ r => P r

/-- Unrestricted comparison credentials, without any localized
criteria or actual visibility. -/
def Valid (e : Entry) (W : World) : Prop :=
  match e with
  | .pen p => p.Valid W
  | .guest _ r => r.pilot.Firm W Set.univ

def Visible (e : Entry) (W : World) : Prop :=
  match e with
  | .pen p => p.Visible W
  | .guest _ r => r.pilot.Lit W

def ExpensiveOn (e : Entry) (U : Set K4) (q : ℝ) : Prop :=
  match e with
  | .pen p => p.ExpensiveOn U q
  | .guest _ r => Raw.Above U q r.seed

abbrev Expensive (e : Entry) (q : ℝ) := e.ExpensiveOn Set.univ q

/-! ### Recovery -/

def Clean (e : Entry) (W : World) (U : Set K4) (q : ℝ) : Prop :=
  match e with
  | .pen p => p.Clean U q
  | .guest _ r => (r.step W).RecInv U q W.w

/-- Recovery criterion. Where not clean to required depth — for
example a fast wave we haven't yet paid for — we must have
margin in both the world threshold and the seed. -/
def Pure (e : Entry) (W : World) (U : Set K4) (q : ℝ) : Prop :=
  e.Clean W U q ∨
    q + 10^6 * W.w ≤ W.e ∧ e.Expensive (q + 10^6 * W.w)

/-! ### Comparison

Comparison criteria are used over a region `U` and an aperture
contained over it, at least wide at world width.

Notes about locality and visibility:

* A pair of panels costs **entry width** of region and aperture,
  and stability of the region under reading out fields.
* For local skipping (locally expensive seed) one still pays the
  same requirements on region, not on aperture.
* Expensive globally? No additional local requirements at all!
-/

def Gated (e : Entry) (W : World) (U : Set K4) : Prop :=
  match e with
  | .pen p => p.Gated U
  | .guest _ r => r.pilot.Firm W U

/-- Skip this packet. -/
inductive Skip (W : World) (U : Set K4) : Entry → Prop
  | expensive {e : Entry} : e.Expensive W.e → Skip W U e
  | gated {e : Entry} : e.Gated W U → e.ExpensiveOn U W.e → Skip W U e
  | guest {n} {r : Receipt (Fin n)} : r.Skippable W U → Skip W U (.guest n r)

/-- Compare these packets. For guests one can use the same
credential as panels (gating, same pilot, comparable seeds, and
visibility if optical), or just use matching receipts directly. -/
inductive Pair (W : World) (U : Set K4) : Entry → Entry → Prop
  | pen {p p' : Panel} :
      p.Pair p' W U → Pair W U (.pen p) (.pen p')
  | guest {n} {r r' : Receipt (Fin n)} :
      r.pilot.Firm W U → (r.pilot.Lit W ∨ W.Ω = ∅) →
      r.pilot = r'.pilot → Raw.Above U W.e (r.seed - r'.seed) →
      Pair W U (.guest n r) (.guest n r')
  | matched {n} {r r' : Receipt (Fin n)} :
      r.Match r' W U → Pair W U (.guest n r) (.guest n r')

variable {e : Entry}

theorem Valid.weaken (h : e.Valid W) (k : W.Refines V) : e.Valid V := by
  cases e with
  | pen => exact Panel.Valid.weaken h k
  | guest => exact Pilot.Firm.weaken h k

theorem Valid.gated (h : e.Valid W) : e.Gated W Set.univ := by
  cases e with
  | pen => exact Panel.Gated.univ _
  | guest => exact h

omit [Press] [Chief] in
theorem Visible.changeE (h : e.Visible W) (q) : e.Visible (W.changeE q) := by
  cases e <;> exact h

theorem ExpensiveOn.mono (h : e.ExpensiveOn U q) (hq : q' ≤ q) :
    e.ExpensiveOn U q' := by
  cases e with
  | pen => exact Panel.ExpensiveOn.mono h hq
  | guest => exact Raw.PriceOn.mono h hq

omit [Chief] in
theorem Clean.mono (h : e.Clean W U q) (hq : q' ≤ q) : e.Clean W U q' := by
  cases e with
  | pen => exact Panel.Clean.mono h hq
  | guest =>
    unfold Clean at *
    intro g Y B t v ht
    exact h v (ht.trans hq)

theorem Clean.pure (h : e.Clean W U q) : e.Pure W U q :=
  .inl h

theorem Expensive.pure (h : e.Expensive q') (hq : q + 10^6 * W.w ≤ q')
    (margin : q + 10^6 * W.w ≤ W.e) : e.Pure W U q :=
  .inr ⟨margin, h.mono hq⟩

theorem Pure.mono (h : e.Pure W U q) (hq : q' ≤ q) : e.Pure W U q' :=
  Or.imp
    (fun c => Clean.mono c hq)
    (fun c => ⟨(add_le_add_left hq _).trans c.1, ExpensiveOn.mono c.2 (add_le_add_left hq _)⟩) h

theorem Pair.refl (g : e.Gated W U) (v : e.Visible W ∨ W.Ω = ∅) :
    Pair W U e e := by
  cases e with
  | pen => exact .pen (.refl g (v.elim id Panel.Visible.empty))
  | guest => exact .guest g v rfl (by rw [sub_self]; exact .zero)

theorem All.mono (h : e.All P)
    (k : ∀ ⦃n⦄ ⦃r : Receipt (Fin n)⦄, P r → Q r) : e.All Q := by
  cases e with
  | pen => exact Panel.All.mono h k
  | guest => exact k h

theorem All.push (h : e.All P) {b : Bill} (hb : b.All P) :
    (e.push b).All P := by
  cases e with
  | pen => exact Panel.All.push h hb
  | guest => exact Bill.all_push.mpr ⟨h, fun _ => hb⟩

theorem ExpensiveOn.all (h : e.ExpensiveOn U q) :
    e.All fun _ r => Raw.Above U q r.seed := by
  cases e with
  | pen => exact Panel.ExpensiveOn.all h
  | guest => exact h

theorem Valid.lit (h : e.Valid W) (hw : W.OK) (v : e.Visible W) :
    e.All fun _ r => r.pilot.Lit W := by
  cases e with
  | pen => exact Panel.Valid.lit h hw v
  | guest => exact v

end Entry

/-! ## Ledgers -/

/-- A ledger is a list of entries, ordered fast-to-slow. As a program it
is small; as a bill it expands into a branching tree of receipts. -/
abbrev Ledger := List Entry

namespace Ledger

/-- Entries indexed by cells in the standard order. -/
abbrev cells (s : Finset Year.Cell) (f : ∀ a ∈ s, Entry) : Ledger :=
  sortedMap s f

/-- Annual ledger of ordinary packets. -/
abbrev year (y : Year) (stage : Crown.Stage K) (s : Finset Year.Cell)
    (ink : Year.Cell → Ink K KC) : Ledger :=
  cells s fun a _ => .pen ⟨y, a, stage, ink a⟩

section

variable {s t u : Finset Year.Cell} {f : ∀ a ∈ s, Entry}

theorem mem_cells {e : Entry} :
    e ∈ cells s f ↔ ∃ a, ∃ h : a ∈ s, f a h = e :=
  sortedMap.mem

theorem forall_cells {P : Entry → Prop} :
    (∀ e ∈ cells s f, P e) ↔ ∀ a ha, P (f a ha) := by
  simp only [mem_cells]
  exact ⟨fun h _ ha => h _ ⟨_, ha, rfl⟩, by rintro h _ ⟨_, _, rfl⟩; exact h ..⟩

theorem cells_congr {g : ∀ a ∈ t, Entry} (e : s = t)
    (h : ∀ a ha ha', f a ha = g a ha') : cells s f = cells t g :=
  sortedMap.congr e h

theorem cells_append {g : ∀ a ∈ t, Entry} {k : ∀ a ∈ u, Entry} (e : s = t ∪ u)
    (hlt : ∀ a ∈ t, ∀ b ∈ u, a < b)
    (hg : ∀ a ha ha', f a ha = g a ha') (hk : ∀ a ha ha', f a ha = k a ha') :
    cells s f = cells t g ++ cells u k :=
  sortedMap.append e hlt hg hk

variable (y : Year) (stage : Crown.Stage K) (ink : Year.Cell → Ink K KC)

theorem mem_year {e : Entry} :
    e ∈ year y stage s ink ↔ ∃ a ∈ s, .pen ⟨y, a, stage, ink a⟩ = e := by
  simp only [year, mem_cells, exists_prop]

theorem year_empty : year y stage ∅ ink = [] := sortedMap.empty

theorem year_append (e : s = t ∪ u) (hlt : ∀ a ∈ t, ∀ b ∈ u, a < b) :
    year y stage s ink = year y stage t ink ++ year y stage u ink :=
  cells_append e hlt (fun _ _ _ => rfl) (fun _ _ _ => rfl)

end

variable [Press] [Chief]

def bill (l : Ledger) : Bill :=
  l.foldl (fun b e => e.push b) .base

def Valid (l : Ledger) (W : World) : Prop :=
  ∀ e ∈ l, e.Valid W

def Visible (l : Ledger) (W : World) : Prop :=
  ∀ e ∈ l, e.Visible W

def Pure (l : Ledger) (W : World) (U : Set K4) (q : ℝ) : Prop :=
  ∀ e ∈ l, e.Pure W U q

theorem bill_nil : bill [] = .base := rfl

theorem bill_append (l : Ledger) (e : Entry) : bill (l ++ [e]) = e.push l.bill := by
  rw [bill, List.foldl_append]
  rfl

variable {l r : Ledger}

theorem bill_all (h : ∀ e ∈ l, e.All P) : l.bill.All P := by
  induction l using List.reverseRecOn with
  | nil => rw [bill_nil]; exact Bill.all_base
  | append_singleton l e ih =>
    rw [bill_append]
    exact (h _ (by simp)).push (ih fun _ he => h _ (List.mem_append_left _ he))

theorem valid_append :
    Valid (l ++ r) W ↔ Valid l W ∧ Valid r W := by
  simp only [Valid, List.mem_append, or_imp, forall_and]

omit [Press] [Chief] in
theorem visible_append :
    Visible (l ++ r) W ↔ Visible l W ∧ Visible r W := by
  simp only [Visible, List.mem_append, or_imp, forall_and]

theorem pure_append :
    Pure (l ++ r) W U q ↔ Pure l W U q ∧ Pure r W U q := by
  simp only [Pure, List.mem_append, or_imp, forall_and]

theorem Valid.weaken (h : l.Valid W) (k : W.Refines V) : l.Valid V :=
  fun _ he => (h _ he).weaken k

theorem Valid.lit (h : l.Valid W) (hw : W.OK) (v : l.Visible W) :
    l.bill.Lit W :=
  bill_all fun _ he => (h _ he).lit hw (v _ he)

omit [Press] [Chief] in
theorem Visible.changeE (h : l.Visible W) (q) : l.Visible (W.changeE q) :=
  fun _ he => (h _ he).changeE q

theorem Pure.mono (h : l.Pure W U q) (hq : q' ≤ q) : l.Pure W U q' :=
  fun _ he => (h _ he).mono hq

end Ledger

/-! ## Answers -/

variable [Press] [Chief]

/-- Answer credential at a ledger. Think of the effective density `F` and
optical Hamiltonian `H` as what we would compute for proposed metric
`g`, after eliminating the wave packets on the ledger.
There can be many answers given by different solves; this is about
the resulting fields, and doesn't mention the solve itself. -/
structure Answer (l : Ledger) (W : World) (g F : MF) (H : OH) : Prop where
  ok : W.OK
  valid : l.Valid W
  patch (x) : Raw.Patch W.w g x
  layer : l.bill.layer W g F H

variable {l r : Ledger}

namespace Answer

variable [RawTheory] {g F : MF} {H : OH}

theorem weaken (h : Answer l W g F H) (hv : V.OK) (k : W.Refines V) :
    Answer l V g F H :=
  ⟨hv, h.valid.weaken k, fun x => (h.patch x).mono k.w,
    l.bill.weaken k _ _ _ h.layer⟩

theorem changeE (h : Answer l W g F H) (hq : q ≤ W.e) :
    Answer l (W.changeE q) g F H :=
  h.weaken (h.ok.changeE q) (W.refines_changeE hq)

theorem loc (h : Answer l W g F H) (hu : W.Wide U) (hq : q ≤ W.e) :
    Answer l (W.loc U q) g F H :=
  h.weaken (h.ok.loc hu q) (W.refines_loc _ hq)

theorem dark (h : Answer l W g F H) (hq : q ≤ W.e) :
    Answer l (W.dark q) g F H :=
  h.weaken (h.ok.dark q) (W.refines_dark hq)

end Answer

/-! ## Aligning ledgers -/

/-- Compare by pairing (in either orientation) and skipping.
See `Align.cells` for a typical way to build this relation. -/
inductive Align (W : World) (U : Set K4) : Ledger → Ledger → Prop
  | nil : Align W U [] []
  | append_left {l r e} : Align W U l r → Entry.Skip W U e →
      Align W U (l ++ [e]) r
  | append_right {l r e} : Align W U l r → Entry.Skip W U e →
      Align W U l (r ++ [e])
  | append_pair {l r e e'} : Align W U l r →
      (Entry.Pair W U e e' ∨ Entry.Pair W U e' e) →
      Align W U (l ++ [e]) (r ++ [e'])

namespace Align

theorem symm (h : Align W U l r) : Align W U r l := by
  induction h with
  | nil => exact .nil
  | append_left _ s ih => exact ih.append_right s
  | append_right _ s ih => exact ih.append_left s
  | append_pair _ p ih => exact ih.append_pair p.symm

theorem append {l' r'} (h : Align W U l r) (h' : Align W U l' r') :
    Align W U (l ++ l') (r ++ r') := by
  induction h' with
  | nil => rwa [List.append_nil, List.append_nil]
  | append_left _ s ih => rw [← List.append_assoc]; exact ih.append_left s
  | append_right _ s ih => rw [← List.append_assoc]; exact ih.append_right s
  | append_pair _ p ih =>
    rw [← List.append_assoc, ← List.append_assoc]
    exact ih.append_pair p

theorem pair {e e'} (p : Entry.Pair W U e e') : Align W U [e] [e'] :=
  nil.append_pair (.inl p)

theorem skip {e e'} (h : Entry.Skip W U e) (h' : Entry.Skip W U e') :
    Align W U [e] [e'] :=
  (nil.append_left h).append_right h'

theorem delete (s : ∀ e ∈ l, Entry.Skip W U e) : Align W U l [] := by
  induction l using List.reverseRecOn with
  | nil => exact .nil
  | append_singleton l e ih =>
    exact (ih fun _ he => s _ (List.mem_append_left _ he)).append_left (s _ (by simp))

theorem refl (g : ∀ e ∈ l, e.Gated W U) (v : l.Visible W ∨ W.Ω = ∅) :
    Align W U l l := by
  induction l using List.reverseRecOn with
  | nil => exact .nil
  | append_singleton l e ih =>
    rw [Ledger.visible_append] at v
    exact (ih (fun _ he => g _ (List.mem_append_left _ he)) (v.imp_left And.left)).append_pair
      (.inl (.refl (g _ (by simp)) (v.imp_left fun c => c.2 _ (by simp))))

theorem univ (h : l.Valid W) (v : l.Visible W ∨ W.Ω = ∅) :
    Align W Set.univ l l :=
  refl (fun _ he => (h _ he).gated) v

/-- Check alignment cell-by-cell. For `both`, one can use `Align.pair`,
`Align.symm`, or `Align.skip`. -/
theorem cells {s t : Finset Year.Cell} {f : ∀ a ∈ s, Entry} {g : ∀ a ∈ t, Entry}
    (left : ∀ a ha, a ∉ t → Entry.Skip W U (f a ha))
    (right : ∀ a ha, a ∉ s → Entry.Skip W U (g a ha))
    (both : ∀ a ha ha', Align W U [f a ha] [g a ha']) :
    Align W U (Ledger.cells s f) (Ledger.cells t g) :=
  sortedMap.relate _ .nil append (fun _ _ h => nil.append_left (left _ _ h))
    (fun _ _ h => nil.append_right (right _ _ h)) both

theorem cells_pair {s : Finset Year.Cell} {f g : ∀ a ∈ s, Entry}
    (h : ∀ a ha, Entry.Pair W U (f a ha) (g a ha)) :
    Align W U (Ledger.cells s f) (Ledger.cells s g) :=
  cells (fun _ ha he => (he ha).elim) (fun _ ha he => (he ha).elim) (fun _ _ _ => pair (h _ _))

end Align

end Invoice

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext
