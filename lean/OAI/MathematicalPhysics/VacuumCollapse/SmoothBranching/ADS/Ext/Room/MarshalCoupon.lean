module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Marshal.Theory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSiloInvoiceBasic
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Crown.Program
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSiloCounterTally

/-!
# Comparing effective calls

The synthetic WKB library provides coupons for comparison
and recovery:

* `Docket.Ready.edit`: compare operators through editing the
  active cells by inserting or deleting cheap-to-ignore waves.
* `advance`: compare through renewal, dropping old cells.
* `crop`: compare through changes of the active waves away from
  our zone (e.g., private apertures).
* `foreign`: also crop with respect to WKB calls from other
  libraries.
* `free`: recovery gain.
* `cheap`: absolute estimates.

The comparisons include Hamiltonians. They gain for loads
(both equations). They also control direct outputs; there's
a debit for comparing densities.

See `Room.CouponTheory`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
section
namespace Marshal

open Ultra ZoomCalc Radial Crown
open Raw (PriceOn)

section
variable [Zoom]

/-- A snapshot of real effective quantities. -/
structure CallTicket where
  bed : MetricSlice K
  estate : MetricSlice K
  energy : Energy K
  lam : K

def CallTicket.load (t : CallTicket) := t.estate - ein t.lam t.bed

def CallTicket.wave (t : CallTicket) : Energy K :=
  fun z => t.energy z - quadForm (t.bed z.1) z.2

abbrev over (U : Set K4) := phase ∩ Prod.fst ⁻¹' U

structure Light (U : Set K4) (q : ℝ) (t : CallTicket) : Prop where
  load : PriceOn U q t.load
  wave : PriceOn (over U) q t.wave

/-- Price through `q` given bed difference of price `p`.
Gain on wave loads; debit on densities. -/
structure Difference (U : Set K4) (q win tax p : ℝ) (a b : CallTicket) : Prop where
  load : PriceOn U (min q (p + win)) (a.load - b.load)
  wave : PriceOn (over U) (min q (p + win)) (a.wave - b.wave)
  estate : PriceOn U (min q (p - tax)) (a.estate - b.estate)
  energy : PriceOn (over U) (min q p) (a.energy - b.energy)

def Compare (U : Set K4) (q win tax : ℝ) (a b : CallTicket) : Prop :=
  ∀ ⦃p⦄, PriceOn U p (a.bed - b.bed) → Difference U q win tax p a b

/-- No ruling gets here. -/
def Expired (s : Stave K) (U : Set K4) : Prop :=
  ∀ e z a, s.Face e z a → (s.wing e).hit z a ∉ U

end

/-! ## Inspection -/

variable [Request] [Design] [Forecast] [Zoom]
open Invoice (Panel)

/-- Global high-price test. -/
def Dear (s : Panel) (q : ℝ) : Prop :=
  q ≤ 0.99 * s.cheap ∨
    ∀ l : s.staff.Lane, q ≤ 0.99 * s.cost l ∨ (s.staff.muted l = true ∧ s.ink l = 0)

/-- One can omit this panel for comparison. -/
def Omittable (s : Panel) (U : Set K4) (q : ℝ) : Prop :=
  Expired (s.lobby.stave s.cell) U ∨ Dear s q

structure Identical (s t : Panel) : Prop extends s.Same t where
  ink : s.ink = t.ink

theorem Identical.refl (s : Panel) : Identical s s := ⟨.refl _, rfl⟩

/-- Aperture criterion at one panel for a crop. Pairings,
readings and optical through the area. -/
structure Alike (s t : Panel) (U : Set K4) : Prop where
  leaflet : s.leaflet = t.leaflet
  cell : Rotate.CellMatch .ident U (over U) 1 s.year s.leaflet s.cell false false s.lobby t.lobby
  ink : Rotate.InkMatch .ident U (s.year.pen s.cell 20000) false false
    (s.lobby.stave s.cell) (t.lobby.stave s.cell) s.staff s.ink t.ink

/-- Recovery criterion. -/
def Pristine [Pen.Press] (s : Panel) (U : Set K4) (q : ℝ) : Prop :=
  (∀ x ∈ U, s.snap.Pale (q + s.fee) s.ink s.drum x) ∨ Dear s q

/-! ## For crops to other libraries

Credential via a call to the crown. It's enough to know that
it's an eligible call. We disallow guest and tone and require
zero veil (screen). No invoice required.
-/

structure Foreign extends CallTicket where
  cells : Cells
  m : Counter.Mileage
  stage : Stand → Crown.Stage K
  prog : Program K KC

namespace Foreign

variable (t : Foreign)

def panel (s : Stand) (a : Year.Cell) : Panel :=
  ⟨s.year t.m, a, t.stage s, t.prog s a⟩

def card : Card t.cells.plan K KC where
  Λ := t.lam
  stage j := t.stage j.stand
  pen j := t.prog j.stand j.cell

abbrev film [Pen.Press] [Pen.Chief] : MF × OH :=
  screen t.cells.no_tone t.m t.card (fun h => (t.cells.no_guest h).elim)
    (Crew.complexify t.bed)

variable [Pen.Press]

structure Credit {σ β ρ : Type} [Finite σ] (a : Agency t.cells.plan σ β ρ) (u : User a)
    (f : Screenplay t.cells.plan β ρ) (c : Score.Cases β ρ) : Prop where
  licensed : a.Licensed
  stamps : a.stamps.Badged
  domain : a.D = {n | n.size ≤ a.cap}
  mileage : a.m = t.m
  phase : a.Ω c = Marshal.phase
  booking : u.Booking
  use : u.Use f.plays
  card : f.card a c = t.card
  bed : f.bed c = Crew.complexify t.bed

structure Holds [Pen.Chief] : Prop where
  credit : ∃ (σ β ρ : Type) (_ : Finite σ) (a : Agency t.cells.plan σ β ρ), ∃ u f c,
    Finite ρ ∧ t.Credit a u f c
  estate (x) : t.estate x = (t.film.1 x).map KC.re
  energy (z) : t.energy z = (t.film.2 z).re
  symm (x) : (t.bed x).IsSymm
  width : UniformZ t.m.y.B0 t.bed
  bound : Price 0 t.bed
  det_neg (x) : (t.bed x).det < 0
  det_low (x) : Low 0 (t.bed x).det
  close (s) : (t.cells s).Nonempty →
    Price (s.year t.m).tol (t.bed - (t.stage s).lobby.base)
  nom (s) : (t.cells s).Nonempty → UniformZ t.m.y.B0 (t.stage s).lobby.base

end Foreign

/-! ## Comparing dockets -/

namespace Docket

variable (d d' : Docket) (i i' : Ink) (v v' : K)

def panel (s : Stand) (a : Year.Cell) : Panel where
  year := d.year s
  cell := a
  stage := (d.scene s).stage ((), fun _ => v)
  ink := i v s a

/-- Same billing mileage is available (in particular a long mileage). -/
structure Peers : Prop where
  year : d.y = d'.y
  ifBoth : d.ahead.isSome → d'.ahead.isSome → d.z = d'.z
  lam : d.lam = d'.lam

variable [Pen.Press]

abbrev snap (s : Stand) (a : Year.Cell) := (d.panel 0 v s a).snap

def Stable (U : Set K4) : Prop :=
  ∀ s, ∀ a ∈ d.cells s, (d.snap v s a).Stable U

/-- Edit by leaving some cells unchanged and omitting other cells. -/
structure Edit (U : Set K4) (q : ℝ) (keep : Cells) : Prop where
  peers : d.Peers d'
  wide : Avg.Wide d.top U
  left : keep ≤ d.cells
  right : keep ≤ d'.cells
  stable : (d.sparse keep).Stable v U
  identical (s) : ∀ a ∈ keep s, Identical (d.panel i v s a) (d'.panel i' v' s a)
  erase (s) : ∀ a ∈ d.cells s, a ∉ keep s → Omittable (d.panel i v s a) U q
  erase' (s) : ∀ a ∈ d'.cells s, a ∉ keep s → Omittable (d'.panel i' v' s a) U q

/-- For advancing the calendar we erase old cells. We want to work
on a region possibly only wide enough for future apertures. So we
also ask for a bigger region in which to do the erasure. -/
structure Advance (U : Set K4) (q : ℝ) : Prop where
  future : d.ahead = some d'.y
  solo : d'.ahead = none
  lam : d.lam = d'.lam
  wide : Avg.Wide d'.top U
  cells : d.cells .ahead = d'.cells .now
  stable : ∀ a ∈ d.cells .ahead, (d.snap v .ahead a).Stable U
  identical : ∀ a ∈ d.cells .ahead,
    Identical (d.panel i v .ahead a) (d'.panel i' v' .now a)
  platform : ∃ V, U ⊆ V ∧ Avg.Wide d.top V ∧
    (∀ a ∈ d.cells .ahead, (d.snap v .ahead a).Stable V) ∧
    (∀ a ∈ d.cells .now, Omittable (d.panel i v .now a) V q)

/-- Same cells, local comparison. -/
structure Crop (U : Set K4) : Prop where
  peers : d.Peers d'
  wide : Avg.Wide d.top U
  cells : d.cells = d'.cells
  stable : d.Stable v U
  alike (s) : ∀ a ∈ d.cells s, Alike (d.panel i v s a) (d'.panel i' v' s a) U

structure CropForeign (U : Set K4) (t : Foreign) : Prop where
  year : d.y = t.m.y
  bills : d.Bills t.m.z
  lam : d.lam = t.lam
  wide : Avg.Wide d.top U
  cells : d.cells = t.cells
  stable : d.Stable v U
  alike : ∃ V, U ⊆ V ∧ Avg.Wide d.top V ∧
    ∀ s, ∀ a ∈ d.cells s, Alike (d.panel i v s a) (t.panel s a) V

variable [Pen.Chief]

abbrev ticket (g : Sheet) : CallTicket where
  bed := slice g v
  estate := slice (d.estate i g) v
  energy := d.energy i g v
  lam := d.lam

/-- Lipschitz comparison of raw calls. Use on the patched beds
to compare actual operators. -/
def Coupled (U : Set K4) (q win tax : ℝ) : Prop :=
  ∀ ⦃g g' p⦄, d.Trusted g → d'.Trusted g' → PriceOn U p (slice g v - slice g' v') →
    Difference U q win tax p (d.ticket i v g) (d'.ticket i' v' g')

/-- Coupled with gain and tax from the current year on the left. -/
abbrev Bridges (U : Set K4) (q : ℝ) :=
  d.Coupled d' i i' v v' U q d.y.crewWin d.y.crewTax

end Docket
end Marshal
end

section

open ZoomCalc Radial Crown
open Marshal (Docket)

variable [Request] [Design] [Forecast] [Pen.Press] [Pen.Chief]

class CouponTheory : Prop where
  snap [Zoom] {d : Docket} : d.Ready → ∀ (v : K) ⦃s a⦄, a ∈ d.cells s →
    (d.snap v s a).Ready ((d.year s).key a)
  free [Zoom] {d : Docket} {i v x q} :
    d.Ready → d.Bedside → d.Charged i → q ≤ d.y.crewCut →
    (∀ s, ∀ a ∈ d.cells s, Marshal.Pristine (d.panel i v s a) (disc d.top x) q) →
    (∀ y ∈ disc d.top x, d.alpha (v, y) = 1) →
    (d.office i).FreeAt v x q
  cheap [Zoom] {d : Docket} {i v U q g} :
    d.Ready → d.Usable i → q ≤ d.y.crewCut → Avg.Wide d.top U →
    (∀ s, ∀ a ∈ d.cells s, Marshal.Omittable (d.panel i v s a) U q) →
    d.Trusted g → Marshal.Light U q (d.ticket i v g)
  edit [Zoom] {d d' : Docket} {i i' v v' U q cs} :
    d.Ready → d'.Ready → d.Usable i → d'.Usable i' → q ≤ d.y.crewCut →
    d.Edit d' i i' v v' U q cs → d.Bridges d' i i' v v' U q
  advance [Zoom] {d d' : Docket} {i i' v v' U q} :
    d.Ready → d'.Ready → d.Usable i → d'.Usable i' → q ≤ d.y.crewCut →
    d.Advance d' i i' v v' U q → d.Bridges d' i i' v v' U q
  crop [Zoom] {d d' : Docket} {i i' v v' U} :
    d.Ready → d'.Ready → d.Usable i → d'.Usable i' →
    d.Crop d' i i' v v' U → d.Bridges d' i i' v v' U d.y.crewCut
  foreign [Zoom] {d : Docket} {i v U} {t : Marshal.Foreign} {g} :
    d.Ready → d.Usable i → t.Holds → d.CropForeign i v U t → d.Trusted g →
    Marshal.Compare U d.y.crewCut d.y.crewWin d.y.crewTax (d.ticket i v g) t.toCallTicket

namespace Marshal.Docket.Ready
export CouponTheory (snap free cheap edit advance crop foreign)
end Marshal.Docket.Ready

end

namespace Marshal

open ZoomCalc Radial Crown
open Raw (PriceOn)
variable [Zoom]

/-! ## Price helpers -/

variable {a b c : CallTicket} {U V : Set K4} {q win tax p q' win' tax' p' : ℝ}

namespace Difference

theorem refl (U q win tax p a) : Difference U q win tax p a a := by
  constructor <;> rw [sub_self] <;> exact .zero

theorem symm (h : Difference U q win tax p a b) : Difference U q win tax p b a :=
  ⟨h.load.sub_symm, h.wave.sub_symm, h.estate.sub_symm, h.energy.sub_symm⟩

theorem trans (h : Difference U q win tax p a b) (k : Difference U q win tax p b c) :
    Difference U q win tax p a c :=
  ⟨h.load.sub_trans k.load, h.wave.sub_trans k.wave,
    h.estate.sub_trans k.estate, h.energy.sub_trans k.energy⟩

theorem restrict (h : Difference U q win tax p a b) (s : V ⊆ U) :
    Difference V q win tax p a b :=
  let s' : over V ⊆ over U := fun _ hz => ⟨hz.1, s hz.2⟩
  ⟨h.load.subset s, h.wave.subset s', h.estate.subset s, h.energy.subset s'⟩

theorem weaken (h : Difference U q win tax p a b) (hq : q' ≤ q) (hw : win' ≤ win)
    (ht : tax ≤ tax') (hp : p' ≤ p) :
    Difference U q' win' tax' p' a b :=
  let l := min_le_min hq (add_le_add hp hw)
  ⟨h.load.mono l, h.wave.mono l,
    h.estate.mono (min_le_min hq (sub_le_sub hp ht)), h.energy.mono (min_le_min hq hp)⟩

end Difference

theorem Compare.refl (U q win tax a) : Compare U q win tax a a :=
  fun _ _ => .refl ..

theorem Compare.symm (h : Compare U q win tax a b) : Compare U q win tax b a :=
  fun _ hp => (h hp.sub_symm).symm

theorem Compare.weaken (h : Compare U q win tax a b) (hq : q' ≤ q) (hw : win' ≤ win)
    (ht : tax ≤ tax') : Compare U q' win' tax' a b :=
  fun _ hp => (h hp).weaken hq hw ht le_rfl

theorem Compare.congr (h : Compare U q win tax a b) (e : Set.EqOn a.bed b.bed U) (p : ℝ) :
    Difference U q win tax p a b :=
  h fun _ hx => by rw [Pi.sub_apply, e hx, sub_self]; exact Price.zero

/-! ## Inspection helpers -/

theorem Expired.restrict {s} (h : Expired s U) (sub : V ⊆ U) : Expired s V :=
  fun _ _ _ hf hx => h _ _ _ hf (sub hx)

section
variable {s : Pen.Staff} {t : Pen.Snap s K}

theorem Expired.stable (h : Expired t.stave U) : t.Stable U := by
  rintro _ _ hx ⟨_, _, _, _, _, rfl, _, ⟨hf,_⟩, _⟩
  exact (h _ _ _ hf hx).elim

theorem Expired.clean (h : Expired t.stave U) {x} (hx : x ∈ U) : t.Clean x := by
  rintro _ _ _ rfl hf
  exact (h _ _ _ hf hx).elim

theorem Expired.pale (h : Expired t.stave U) {x} (hx : x ∈ U) (w i d) : t.Pale w i d x :=
  ⟨h.clean hx, by rintro _ _ _ rfl hf; exact (h _ _ _ hf hx).elim⟩

theorem pale_blank {x} (h : t.Clean x) (w d) : t.Pale w 0 d x := by
  refine ⟨h, fun _ _ _ _ _ _ _ _ => ⟨⟨0, Hol.const 0⟩, ?_⟩⟩
  rw [show t.drive 0 _ _ _ _ _ = fun _ => 0 from rfl, difZ_const, mul_zero]
  exact Price.zero

end

variable [Request] [Design] [Forecast]
open Invoice (Panel)

theorem pristine_blank [Pen.Press] {s : Panel} (h : ∀ x ∈ U, s.snap.Clean x)
    (blank : s.ink = 0) (q) : Pristine s U q :=
  .inl fun x hx => by rw [blank]; exact pale_blank (h x hx) _ _

theorem Expired.pristine [Pen.Press] {s : Panel} (h : Expired s.snap.stave U)
    (q) : Pristine s U q :=
  .inl fun _ hx => h.pale hx _ _ _

theorem Roster.Valid.snap_width {r : Roster} (h : r.Valid) (s : Stand) (a : Year.Cell) :
    r.top ≤ ((r.year s).key a).w 0 :=
  le_trans (b := (r.year s).B0)
    (mul_le_mul_of_nonneg_right (by cases s; exact h.bills.mileage.x_mono; exact le_rfl) (by positivity))
    ((r.year s).width_bounds _ _).1

namespace Docket

variable {d d' : Docket} {v v' : K} {g g' : Sheet} {i i' : Ink}

/-! ## Patches -/

/-- Same patch (through our region). -/
def PatchMatch (d d' : Docket) (v v' : K) (U : Set K4) : Prop :=
  ∀ x ∈ U, d.alpha (v, x) = d'.alpha (v', x) ∧
    (d.alpha (v, x) = 1 ∨ d.wall (v, x) = d'.wall (v', x))

theorem PatchMatch.refl (d v U) : PatchMatch d d v v U :=
  fun _ _ => ⟨rfl, .inr rfl⟩

theorem PatchMatch.one (h : ∀ x ∈ U, d.alpha (v, x) = 1)
    (h' : ∀ x ∈ U, d'.alpha (v', x) = 1) :
    d.PatchMatch d' v v' U :=
  fun x hx => ⟨(h x hx).trans (h' x hx).symm, .inl (h x hx)⟩

theorem PatchMatch.price (h : d.PatchMatch d' v v' U) (b : d.Bedside)
    (hp : PriceOn U p (slice g v - slice g' v')) :
    PriceOn U p (slice (d.patch g) v - slice (d'.patch g') v') := by
  intro x hx
  rcases h x hx with ⟨a, e|e⟩
  · change Price _ (d.patch g _ - d'.patch g' _)
    rw [patch_eq e, patch_eq (a.symm.trans e)]
    exact hp x hx
  · change Price p ((d.wall (v,x) + d.alpha (v,x) • (slice g v x - d.wall (v,x))) -
        (d'.wall (v',x) + d'.alpha (v',x) • (slice g' v' x - d'.wall (v',x))))
    rw [← a, ← e, add_sub_add_left_eq_sub, ← smul_sub, sub_sub_sub_cancel_right]
    simpa only [zero_add, Pi.sub_apply] using (b.alpha (v,x)).smul (hp x hx)

variable [Pen.Press] [Pen.Chief]

theorem ticket_load (d : Docket) (i v g) : (d.ticket i v g).load = slice (d.load i g) v :=
  rfl

namespace Coupled

variable (h : d.Coupled d' i i' v v' U q win tax)
include h

theorem symm : d'.Coupled d i' i v' v U q win tax :=
  fun _ _ _ hg' hg hp => (h hg hg' hp.sub_symm).symm

theorem compare (hg : d.Trusted g) (hg' : d'.Trusted g') :
    Compare U q win tax (d.ticket i v g) (d'.ticket i' v' g') :=
  fun _ hp => h hg hg' hp

theorem weaken (hq : q' ≤ q) (hw : win' ≤ win) (ht : tax ≤ tax') :
    d.Coupled d' i i' v v' U q' win' tax' :=
  fun _ _ _ hg hg' hp => (h hg hg' hp).weaken hq hw ht le_rfl

theorem mono (hq : q' ≤ q) : d.Coupled d' i i' v v' U q' win tax :=
  h.weaken hq le_rfl le_rfl

theorem patch (b : d.Bedside) (b' : d'.Bedside) (e : d.PatchMatch d' v v' U)
    (hg : (d.office i).Standing g) (hg' : (d'.office i').Standing g')
    (hp : PriceOn U p (slice g v - slice g' v')) :
    Difference U q win tax p (d.ticket i v (d.patch g)) (d'.ticket i' v' (d'.patch g')) :=
  h (b.patch hg) (b'.patch hg') (e.price b hp)

theorem cross (b : d.Bedside) (b' : d'.Bedside) (e : d.PatchMatch d' v v' U) :
    (d.office i).Cross (d'.office i') v v' U q win := by
  intro g g' p hg hg' hp x hx
  rw [load_eq, load_eq]
  exact (h.patch b b' e hg hg' hp).load x hx

omit h in
/-- Grow the second docket from its sparse restriction. -/
theorem grow {cs} (h : d.Coupled (d'.sparse cs) i i' v v' U q win tax)
    (s : cs ≤ d'.cells) (k : d'.Coupled (d'.sparse cs) i' i' v' v' U q win tax) :
    d.Coupled d' i i' v v' U q win tax := by
  intro g g' p hg hg' hp
  have t := hg'.sparse s
  exact (h hg t hp).trans ((k.compare hg' t).congr (fun _ _ => rfl) p).symm

end Coupled

/-! ## Erasing -/

variable {cs cs' : Cells}

/-- Can erase down to cells `cs` for a comparison. -/
structure Erasure (d : Docket) (i : Ink) (v : K) (U : Set K4) (q : ℝ) (cs : Cells) : Prop where
  sub : cs ≤ d.cells
  stable : (d.sparse cs).Stable v U
  omit_cell (s) : ∀ a ∈ d.cells s, a ∉ cs s → Omittable (d.panel i v s a) U q

omit [Pen.Chief] in
theorem Erasure.edit (e : d.Erasure i v U q cs) (wide : Avg.Wide d.top U) :
    d.Edit (d.sparse cs) i i v v U q cs where
  peers := ⟨rfl, fun _ _ => rfl, rfl⟩
  wide := wide
  left := e.sub
  right := le_rfl
  stable := e.stable
  identical _ _ _ := .refl _
  erase := e.omit_cell
  erase' _ _ ha h := (h ha).elim

variable [CouponTheory]

theorem Ready.erase (r : d.Ready) (hi : d.Usable i) (hq : q ≤ d.y.crewCut)
    (wide : Avg.Wide d.top U) (e : d.Erasure i v U q cs) :
    d.Bridges (d.sparse cs) i i v v U q :=
  r.edit (r.sparse e.sub) hi (hi.sparse e.sub) hq (e.edit wide)

theorem Ready.trim (r : d.Ready) (r' : d'.Ready)
    (hi : d.Usable i) (hi' : d'.Usable i') (y : d.y = d'.y)
    (hq : q ≤ d.y.crewCut) (wide : Avg.Wide d.top U)
    (e : d.Erasure i v U q cs) (e' : d'.Erasure i' v' U q cs')
    (c : (d.sparse cs).Bridges (d'.sparse cs') i i' v v' U q) :
    d.Bridges d' i i' v v' U q := by
  apply (c.symm.grow e.sub (r.erase hi hq wide e)).symm.grow e'.sub
  change d'.Coupled _ _ _ _ _ _ _ d.y.crewWin d.y.crewTax
  rw [y]
  exact r'.erase hi' (y ▸ hq) (by unfold Roster.top; rw [← y]; exact wide) e'

theorem Ready.here_edit (r : d.Ready) (hi : d.Usable i)
    (wide : Avg.Wide d.top U) (stable : d.Stable v U) :
    d.Bridges d i i v v U d.y.crewCut :=
  r.erase hi le_rfl wide ⟨le_refl d.cells, stable, fun _ _ ha h => (h ha).elim⟩

/-- Crop after erasures from each side. -/
theorem Ready.clip (r : d.Ready) (r' : d'.Ready)
    (hi : d.Usable i) (hi' : d'.Usable i')
    (peers : d.Peers d') (hq : q ≤ d.y.crewCut) (wide : Avg.Wide d.top U)
    (e : d.Erasure i v U q cs) (e' : d'.Erasure i' v' U q cs)
    (alike : ∀ s, ∀ a ∈ cs s, Alike (d.panel i v s a) (d'.panel i' v' s a) U) :
    d.Bridges d' i i' v v' U q :=
  r.trim r' hi hi' peers.year hq wide e e'
    (((r.sparse e.sub).crop (r'.sparse e'.sub) (hi.sparse e.sub) (hi'.sparse e'.sub)
      ⟨⟨peers.year, peers.ifBoth, peers.lam⟩, wide, rfl, e.stable, alike⟩).mono hq)

end Docket
end Marshal

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room
