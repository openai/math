module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Studio.Calls
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSiloInvoiceBasic
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.MenuPrice

/-!
# Halo certification for the cabinet

WKB station in ADS D. We state final optical and recovery guarantees
for a cabinet. In particular we want

* `halo`: both broad use of the Hamiltonian (pricing through full
  grades) and thin use with the angular grammar;
* `answer`: recovery and comparison credentials in the invoice language;
* `window`: recovery from simple criteria, with gain at the rank
  of the studio even when pursuing a much higher recovery threshold;
* `erase`: exact erasure away from activity (under matching criteria);
* `compare`: direct comparison at equal input, even across cabinets.

This complements `CrewTheory` for general WKB calls and vacuum.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Studio

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc
open Rotate
open Raw (PriceOn)

variable [Request] [Design] [Forecast]

namespace Cabinet

variable [Zoom] (b : Cabinet)

/-- World for recovery and comparison. -/
abbrev world : Score.World :=
  ⟨b.Λ, rim b.y, b.y.x * c 191, b.y.reserve, b.y.cap, b.y.spin⟩

theorem world_eq {b b' : Cabinet} (y : b.y = b'.y) (h : b.Λ = b'.Λ) :
    b.world = b'.world := by rw [world, world, y, h]

abbrev drum (l : Year.Cell) :=
  b.scene.leaflet.drum b.y.menu l

variable [Pen.Press] [Pen.Chief]

/-- Ordinary packet at this cell. -/
abbrev panel (a : Sky) (f : b.studio.Program) (l : Year.Cell) : Invoice.Panel :=
  ⟨b.y, l, b.scene.stage ((), a), b.ink f l⟩

/-- Ledger at this sky and program. -/
abbrev ledger (a : Sky) (f : b.studio.Program) : Invoice.Ledger :=
  .year b.y (b.scene.stage ((), a)) b.cells (b.ink f)

theorem mem_ledger {a f} {e : Invoice.Entry} :
    e ∈ b.ledger a f ↔ ∃ l ∈ b.cells, .pen (b.panel a f l) = e :=
  Invoice.Ledger.mem_year ..

/-- Exact erasure test: the domain is open, stable under hinge trails,
and the program vanishes on all samples for it. Crucially for transaction
slots this includes displaced samples, whereas solo uses just centers. -/
structure Live (a : Sky) (f : b.studio.Program) (U : Set K4) : Prop where
  near ⦃x⦄ : x ∈ U → NearZ x U
  trail : ∀ l ∈ b.cells, TrailSafe ((b.lobby a).stave l) U
  solo (i : b.Slot) : i.batch.1 = true →
    let s := (b.lobby a).stave i.cell
    Set.EqOn (f i) 0 (Centers (offsets s) U (s.wing i.wing))
  txn (i : b.Slot) : i.batch.1 = false →
    let s := (b.lobby a).stave i.cell
    Set.EqOn (f i) 0 (Samples (b.y.pen i.cell 20000) (offsets s) U (s.wing i.wing))

end Cabinet

variable [Pen.Press] [Pen.Chief]

/-- Qualification for pursuing recovery. -/
structure Take.Audible [Zoom] {s : Studio} (y : Year) {σ : Type} [Finite σ] (t : s.Take σ) :
    Prop where
  fine : t.Fine
  warm : t.Warm y
  symm : s.Symm t.g

class HaloTheory : Prop where
  /-- Optical certification. -/
  halo [Zoom] {b : Cabinet} (h : b.Open) : b.look.Halo b.y b.j b.drive
  /-- Pricing with expensive-layer programs. -/
  flashy [Zoom] {b : Cabinet} (h : b.Open) :
    b.look.Flashy b.y b.k b.drive (b.rich b.k)
  /-- Optical version of `CrewTheory.sync`. -/
  sync_look [Zoom] {b : Cabinet} (h : b.Open) {a a' i} (hf : b.Facing a a' i) :
    b.look.Sync b.y a a' i
  /-- Away from activity the surrogate gives exact answers. -/
  erase [Zoom] {b : Cabinet} (h : b.Open) {a g f} (ht : (b.studio.single a g f).Fine)
      {U : Set K4} (live : b.Live a f U) :
    let t := b.studio.single a g f
    Set.EqOn t.F t.F1 U ∧ Set.EqOn (b.look.H t) (b.look.H1 t) (rim b.y ∩ (Prod.fst ⁻¹' U))

  snap_ready [Zoom] {b : Cabinet} (h : b.Open) (a : Sky) {l} (hl : l ∈ b.cells) :
    (b.snap a l).Ready (b.y.key l)
  /-- Receipt credentials. -/
  answer [Zoom] {b : Cabinet} (h : b.Open) {σ : Type} [Finite σ] {t : b.studio.Take σ}
      (ht : t.Audible b.y) :
    Invoice.Answer (b.ledger t.sky t.f) b.world t.g0 t.F (b.look.H t)
  /-- General recovery criterion. -/
  window_pure [Zoom] {b : Cabinet} (h : b.Open) {a f U q} (wide : b.world.Wide U)
      (hq : q + b.world.w ≤ b.y.cap)
      (pure : (b.ledger a f).Pure b.world U (q + b.world.w)) :
    b.studio.Window b.y b.j a f U q
  /-- Recovery: on this region all cells are sufficiently pale or sufficiently expensive. -/
  window [Zoom] {b : Cabinet} (h : b.Open) {a f U q} (wide : Avg.Wide (b.y.x * c 75) U)
      (hq : q ≤ 0.99 * b.y.cap)
      (test : ∀ l ∈ b.cells,
        (∀ x ∈ U, (b.snap a l).Pale b.y.cap (b.ink f l) (b.drum l) x) ∨ q ≤ gain b.y l.rank) :
    b.studio.Window b.y b.j a f U q
  /-- Comparing takes across cabinets. At the same total input metric, with
  common year, geometric data and program on all common cells. Extra cells
  may occur on either side if expensive enough. -/
  compare [Zoom] {b b' : Cabinet} (h : b.Open) (h' : b'.Open)
      {σ σ' : Type} [Finite σ] [Finite σ'] {t : b.studio.Take σ} {t' : b'.studio.Take σ'}
      (ht : t.Audible b.y) (ht' : t'.Audible b'.y) {q} (hq : q ≤ b.y.cap)
      (same : t.g0 = t'.g0) (lambda : b.Λ = b'.Λ) (year : b.y = b'.y)
      (leaflet : b.scene.leaflet = b'.scene.leaflet) (lobby : b.lobby t.sky = b'.lobby t'.sky)
      (left : ∀ l ∈ b.cells, l ∉ b'.cells → q ≤ gain b.y l.rank)
      (right : ∀ l ∈ b'.cells, l ∉ b.cells → q ≤ gain b'.y l.rank)
      (ink : ∀ l ∈ b.cells, l ∈ b'.cells → b.ink t.f l = b'.ink t'.f l) :
    Price q (t.F - t'.F) ∧ PriceOn (rim b.y) q (b.look.H t - b'.look.H t')

namespace Cabinet

variable [Zoom] (b : Cabinet) {σ σ' : Type} [Finite σ] [Finite σ']

omit [Pen.Press] [Pen.Chief] in
/-- Definitional port identification. -/
theorem port_eq : b.port = rim b.y := rfl

/-- Definitional identification of the cut field. -/
theorem ham_eq (t : b.studio.Take σ) (d) :
    b.look.ham t d = freeze ((b.score t.sky).ham (b.color t) Set.univ d) 0 := rfl

/-- With zero program, disabling slots has no effect. -/
theorem still_ham (t : b.studio.Take σ) (hf : t.f = 0) :
    b.look.ham t = b.silent.look.ham (b.still t) := by
  unfold View.ham
  rw [b.still_h t hf]
  rfl

theorem still_H (t : b.studio.Take σ) (hf : t.f = 0) :
    b.look.H t = b.silent.look.H (b.still t) :=
  congrArg (fun x => Series.eval b.studio.cap x) (b.still_ham t hf)

theorem single_H_silent (a g) :
    b.look.H (b.studio.single a g 0) = b.silent.look.H (b.silent.studio.single a g 0) :=
  b.still_H _ rfl

namespace Open
export HaloTheory (halo flashy sync_look erase answer snap_ready window_pure window compare)

variable [HaloTheory] {b} {b' : Cabinet} {t : b.studio.Take σ}

theorem reheat (h : b.Open) {t' : b.studio.Take σ'}
    (ht : t.Audible b.y) (ht' : t'.Audible b.y)
    (same : t.g0 = t'.g0) (sky : t.sky = t'.sky) (prog : t.f = t'.f) :
    Price b.y.cap (t.F - t'.F) ∧ PriceOn (rim b.y) b.y.cap (b.look.H t - b.look.H t') :=
  h.compare h ht ht' le_rfl same rfl rfl rfl (congrArg _ sky)
    (fun _ h n => (n h).elim) (fun _ h n => (n h).elim)
    (fun _ _ _ => by rw [prog])

theorem compare_zero (h : b.Open) (h' : b'.Open) {t' : b'.studio.Take σ'}
    (ht : t.Audible b.y) (ht' : t'.Audible b'.y) {q} (hq : q ≤ b.y.cap)
    (same : t.g0 = t'.g0) (lambda : b.Λ = b'.Λ) (year : b.y = b'.y)
    (leaflet : b.scene.leaflet = b'.scene.leaflet) (lobby : b.lobby t.sky = b'.lobby t'.sky)
    (left : ∀ l ∈ b.cells, l ∉ b'.cells → q ≤ gain b.y l.rank)
    (right : ∀ l ∈ b'.cells, l ∉ b.cells → q ≤ gain b'.y l.rank)
    (hf : t.f = 0) (hf' : t'.f = 0) :
    Price q (t.F - t'.F) ∧ PriceOn (rim b.y) q (b.look.H t - b'.look.H t') :=
  h.compare h' ht ht' hq same lambda year leaflet lobby left right
    (fun l _ _ => by rw [hf, hf']; exact (b.ink_zero l).trans (b'.ink_zero l).symm)

theorem single_H1_silent (h : b.Open) {a g} (ht : (b.studio.single a g 0).Fine) :
    Set.EqOn (b.look.H1 (b.studio.single a g 0))
      (b.silent.look.H1 (b.silent.studio.single a g 0)) (rim b.y) := by
  intro z hz
  have ht' : (b.silent.studio.single a g 0).Fine := b.still_fine _ ht
  rw [h.halo.single_H1_zero ht hz, h.silent.halo.single_H1_zero ht' hz, b.single_H_silent]

end Open

section

omit [Pen.Chief] in
theorem pale_of_drive_zero {a f l q x}
    (zero : ∀ i : b.Slot, i.batch.1 = true → f i = 0)
    (clean : (b.snap a l).Clean x) :
    (b.snap a l).Pale q (b.ink f l) (b.drum l) x where
  clean := clean
  test e z p _ _ i hi t := by
    have hf : b.field f l i e t = 0 := by
      unfold Roster.field
      split
      · exact zero _ hi
      rfl
    have eq : (b.snap a l).drive (b.ink f l) i e t z p.1 = fun _ => 0 := by
      funext s
      rw [Pen.Snap.drive, b.ink_lane, hf]
      rfl
    rw [eq, difZ_const, mul_zero]
    exact ⟨⟨0, .const 0⟩, Price.zero⟩

variable [HaloTheory] {b}

/-- Cleaner criterion when drive slots are zero. -/
theorem Open.window_drive (h : b.Open) {a f U q} (wide : Avg.Wide (b.y.x * c 75) U)
    (hq : q ≤ 0.99 * b.y.cap)
    (zero : ∀ i : b.Slot, i.batch.1 = true → f i = 0)
    (test : ∀ l ∈ b.cells,
      (∀ x ∈ U, (b.snap a l).Clean x) ∨ q ≤ gain b.y l.rank) :
    b.studio.Window b.y b.j a f U q :=
  h.window wide hq (fun l hl =>
    (test l hl).imp_left fun c x hx => b.pale_of_drive_zero zero (c x hx))

/-- Cleaner criterion when there are no drive slots. -/
theorem Open.window_clean (h : b.Open) {a f U q} (wide : Avg.Wide (b.y.x * c 75) U)
    (hq : q ≤ 0.99 * b.y.cap)
    (empty : b.drive = ∅)
    (test : ∀ l ∈ b.cells,
      (∀ x ∈ U, (b.snap a l).Clean x) ∨ q ≤ gain b.y l.rank) :
    b.studio.Window b.y b.j a f U q := by
  refine h.window_drive wide hq ?_ test
  intro i hi
  have hm := i.stamp_drive_iff.mpr hi
  rw [empty] at hm
  exact hm.elim

end

theorem panel_visible (a f l) : (b.panel a f l).Visible b.world := by
  intro x hx y hy
  refine wide_rim b.y x hx (disc_anti ?_ hy)
  change b.y.x * _ ≤ b.y.pen l 0
  exact le_trans (by eprice [b.y.pos]) (b.y.width_bounds _ _).1

theorem ledger_visible (a f) : (b.ledger a f).Visible b.world := by
  intro e he
  obtain ⟨l, -, rfl⟩ := b.mem_ledger.mp he
  exact b.panel_visible a f l

end Cabinet

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Studio
