module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RRoomCrewSeat
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Crown.Terrain

/-!
# Synthetic WKB calls for the preparatory solves

Parameters for calling `Crown`, for use e.g. in ADS `rell` and `rattach`.

* `Roster`: staffing parameters and economy.
* `Docket`: sets up a family of calls parametrized by a spectator.
  Includes the geometry. Also arranges a patch: one can work on beds
  outside nominal tolerance by blending them with a fixed wall field.
  This is useful in transitional regions.
* `Reel`: parameters for a real call.
* `Docket.Trusted`, `Docket.Bedside`, `Docket.Charged`: admissibility
  tests for beds, patching, and wave programs.
* `Docket.Link`: rendering of the parameters.

These calls do not involve valuation payments on the transaction lanes:
that part of the physics has not yet been activated in these preparatory
domains. There are also no tone riders or hard guest waves. The main
flexibility needed instead is free change of active cells, re-billing,
and choosing the fields to which to apply sharp analytic-width estimates.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Marshal

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open Ultra ZoomCalc Radial Crown Counter

variable [Request] [Design] [Forecast]

/-- Active cells. -/
abbrev Cells := Stand → Finset Year.Cell

namespace Cells
omit [Forecast]

variable (cs : Cells)

abbrev plan : Plan := ⟨cs .ahead, none, cs .now, none⟩

@[simp]
theorem plan_cells : cs.plan.cells = cs := by funext s; cases s <;> rfl

theorem no_guest : ¬cs.plan.visits := Bool.false_ne_true

theorem no_tone : ¬cs.plan.rings := Bool.false_ne_true

variable {cs}

theorem active (i : cs.plan.Leaf) : i.cell ∈ cs i.stand :=
  (congrFun cs.plan_cells _) ▸ i.mem

abbrev leaf {s : Stand} {a : Year.Cell} (h : a ∈ cs s) : cs.plan.Leaf :=
  ⟨s, a, (congrFun cs.plan_cells _).symm ▸ h⟩

abbrev includeLeaf {cs' : Cells} (h : cs ≤ cs') (i : cs.plan.Leaf) :
    cs'.plan.Leaf :=
  leaf (h _ (active i))

end Cells

abbrev Program (A C : Type) := Stand → Year.Cell → Pen.Ink A C

structure Reel where
  lam : ℝ
  menu : Stand → Menu
  X : ℝ
  leaflet : Stand → Leaflet ℝ
  lobby : Stand → Lobby ℝ
  cells : Cells
  prog : Program ℝ ℂ
  wall : MetricSlice ℝ
  alpha : (Fin 4 → ℝ) → ℝ

namespace Reel
variable (r : Reel)

def patch (g : MetricSlice ℝ) : MetricSlice ℝ :=
  fun x => r.wall x + r.alpha x • (g x - r.wall x)

abbrev sparse (cs : Cells) : Reel := { r with cells := cs }

end Reel

variable [Zoom]

/-- Calling parameters independent of the geometry. -/
structure Roster where
  /-- Current year (also controls depth). -/
  y : Year
  /-- Future year, if needed. -/
  ahead : Option Year
  lam : K
  cells : Cells
  toll : Toll
  /-- Offset width. -/
  u : ℝ

structure Docket extends Roster where
  scene : Stand → Crown.Scene Unit Unit
  pivot : Sheet
  wall : Sheet
  alpha : Spot → K

abbrev Ink := K → Program K KC

/-! ## Staffing and terrain -/

namespace Roster
variable (r : Roster)

abbrev z := r.ahead.getD r.y
abbrev m : Mileage := ⟨r.y, r.z⟩
abbrev year (s : Stand) := s.year r.m
abbrev staff (s : Stand) := Pen.Print.staff (r.year s).menu

abbrev occupied (s : Stand) : Prop := (r.cells s).Nonempty
abbrev plan := r.cells.plan

theorem filled (i : r.plan.Leaf) : r.occupied i.stand := ⟨_, Cells.active i⟩

structure Valid : Prop where
  long : r.ahead.isSome → r.m.Long
  presence : r.occupied .ahead → r.ahead.isSome
  toll : r.toll.Valid r.y r.u
  lam : Price 0 r.lam

variable {ρ : Type}

def terrain (scene : Stand → Crown.Scene Unit ρ) : Terrain r.plan Unit ρ where
  scene := scene
  guest := Fin.elim0

/-- Width-only air. -/
def air (f : DSL.Ground Unit ρ) : Prop :=
  UniformZ (1000 * r.toll.charge) (f ())

/-- An alternative billing just has to respect any declared
future -- supplying a hypothetical one is never forced. -/
structure Bills (w : Year) : Prop where
  mileage : Mileage.OK ⟨r.y, w⟩
  future : r.ahead.isSome → w = r.z

abbrev meter (w : Year) : Counter.Meter :=
  ⟨⟨r.y, w⟩, r.toll, r.u, false⟩

variable {r} {w : Year}

theorem Valid.bills (h : r.Valid) : r.Bills r.z where
  mileage := by
    cases he : r.ahead
    · left; change r.ahead.getD r.y = _; rw [he]; rfl
    · right; exact h.long (by rw [he]; rfl)
  future _ := rfl

theorem Valid.exists_long (h : r.Valid) :
    ∃ w, r.Bills w ∧ Mileage.Long ⟨r.y, w⟩ := by
  by_cases n : r.ahead.isSome
  · exact ⟨_, h.bills, h.long n⟩
  let w : Year := ⟨r.y.menu, r.y.f, r.y.f_pos⟩
  have hw : Mileage.Long ⟨r.y, w⟩ := ⟨Menu.Next.refl _, rfl⟩
  exact ⟨_, ⟨Or.inr hw, fun g => (n g).elim⟩, hw⟩

theorem Bills.year (b : r.Bills w) (h : r.Valid) {s : Stand} (hs : r.occupied s) :
    s.year (r.meter w).m = r.year s := by
  cases s
  · exact b.future (h.presence hs)
  · rfl

theorem Bills.leaf (b : r.Bills w) (h : r.Valid) (i : r.plan.Leaf) :
    i.year (r.meter w).m = i.year r.m :=
  b.year h (r.filled i)

theorem Bills.menus (b : r.Bills w) (h : r.Valid) :
    r.plan.menus (r.meter w).m = r.plan.menus r.m :=
  funext fun i => congrArg Year.menu (b.leaf h i)

theorem Bills.plan (b : r.Bills w) (h : r.Valid) :
    r.plan.Good (r.meter w) where
  ok := ⟨b.mileage, h.toll⟩
  long ha _ := by
    have a := h.presence ha
    rw [b.future a]; exact h.long a
  cameo := Nat.zero_le _

variable {scene : Stand → Crown.Scene Unit ρ} {A : DSL.Ground Unit ρ → Prop}

theorem Bills.firm (b : r.Bills w) (h : r.Valid) (hf : (r.terrain scene).Firm r.m r.toll A) :
    (r.terrain scene).Firm (r.meter w).m r.toll A where
  leaflet i := by rw [b.leaf h i]; exact hf.leaflet i
  soil i := by rw [b.leaf h i]; exact hf.soil i
  guest := hf.guest
  against i c hc := by rw [b.leaf h i]; exact hf.against i c hc

abbrev sparse (r : Roster) (cs : Cells) : Roster := { r with cells := cs }

variable {cs : Cells}

theorem Valid.sparse (h : r.Valid) (hs : cs ≤ r.cells) : (r.sparse cs).Valid where
  long := h.long
  presence ha := h.presence (ha.mono (hs _))
  toll := h.toll
  lam := h.lam

theorem firm_sparse (hf : (r.terrain scene).Firm r.m r.toll A) (hs : cs ≤ r.cells) :
    ((r.sparse cs).terrain scene).Firm r.m r.toll A where
  leaflet i := hf.leaflet (Cells.includeLeaf hs i)
  soil i := hf.soil (Cells.includeLeaf hs i)
  guest j := Fin.elim0 j
  against i c := by
    cases c using cs.plan.colorCases with
    | guest j => exact Fin.elim0 j
    | pen j e =>
      intro hc
      have := hf.against (Cells.includeLeaf hs i) ((Cells.includeLeaf hs j).seat.wing e) hc
      rw [Terrain.palette_pen] at this ⊢
      exact this

theorem aura_sparse (ha : (r.terrain scene).Aura r.toll) (hs : cs ≤ r.cells) :
    ((r.sparse cs).terrain scene).Aura r.toll where
  soil i := ha.soil (Cells.includeLeaf hs i)
  guest j := Fin.elim0 j

/-! ## Widths -/

/-- Width cap on beds used in the WKB solver. -/
abbrev top (r : Roster) := r.y.B0

/-- Desired width for sharp estimates. -/
structure Band (r : Roster) (w : ℝ) : Prop where
  lo : 10000 * r.toll.charge ≤ w
  hi : w ≤ r.top

/-- Width loss. -/
abbrev fee (r : Roster) : ℝ := r.y.x / r.y.menu.v 244.75

end Roster

/-! ## Beds -/

namespace Docket
variable (d : Docket)

abbrev sparse (cs : Cells) : Docket := { d with cells := cs }

abbrev lobby (s : Stand) (v : K) := (d.scene s).lobby ((), fun _ => v)

def nom (s : Stand) : Sheet := fun x => (d.lobby s x.1).base x.2

abbrev stave (s : Stand) (a : Year.Cell) (v : K) := (d.lobby s v).stave a

def patchAt (v : K) (g : MetricSlice K) : MetricSlice K :=
  fun x => d.wall (v, x) + d.alpha (v, x) • (g x - d.wall (v, x))

def patch (g : Sheet) : Sheet :=
  fun x => d.patchAt x.1 (slice g x.1) x.2

theorem slice_patch (g : Sheet) (v : K) :
    slice (d.patch g) v = d.patchAt v (slice g v) := rfl

/-- Eligibility of a bed for a WKB solve. -/
structure Trusted (g : Sheet) : Prop extends Crew.Fit d.top g where
  close (s) : d.occupied s → Price (d.year s).tol (g - d.nom s)

/-- Patched fields eligible for a WKB solve. -/
structure Bedside : Prop where
  alpha : Price 0 d.alpha
  width : UniformZ d.top d.alpha
  wall : UniformZ d.top d.wall
  trusted {g} : Crew.Fit d.y.crewWidth g → Price d.y.crewRadius (g - d.pivot) →
    d.Trusted (d.patch g)

variable {d} {g : Sheet} {cs : Cells}

theorem patch_eq {x : Spot} (h : d.alpha x = 1) (g : Sheet) :
    d.patch g x = g x := by
  change _ + d.alpha x • (g x - d.wall x) = _
  rw [h, one_smul, add_sub_cancel]

theorem patch_sub (d : Docket) (g h : Sheet) (x : Spot) :
    d.patch g x - d.patch h x = d.alpha x • (g x - h x) := by
  unfold patch patchAt
  rw [add_sub_add_left_eq_sub, ← smul_sub, sub_sub_sub_cancel_right]
  rfl

theorem Trusted.sparse (h : d.Trusted g) (hs : cs ≤ d.cells) : (d.sparse cs).Trusted g where
  toFit := h.toFit
  close s ho := h.close s (ho.mono (hs _))

theorem Bedside.sparse (h : d.Bedside) (hs : cs ≤ d.cells) : (d.sparse cs).Bedside where
  alpha := h.alpha
  width := h.width
  wall := h.wall
  trusted hg hclose := (h.trusted hg hclose).sparse hs

end Docket

/-! ## Program conditions -/

/-- Full ink joint with spectator. -/
def Ink.joint (i : Ink) (s : Stand) (a : Year.Cell) (l : ℕ) (e n : Bool)
    (z : K × Spot) : KC :=
  i z.2.1 s a l e n (z.1, z.2.2)

/-- Ink field at fixed offset. -/
abbrev Ink.sheet (i : Ink) (s : Stand) (a : Year.Cell) (l : ℕ) (e n : Bool)
    (z : K) : Spot → KC :=
  fun x => i.joint s a l e n (z, x)

/-- Price floor across all slots. -/
abbrev Roster.fare (r : Roster) : ℝ := r.y.f * r.y.menu.v 230

/-- Charge for one lane, at fixed spectator. -/
structure Funded (fare : ℝ) (solo tiled : Bool)
    (i : Bool → Bool → K × (Fin 4 → K) → KC) : Prop where
  bound (e n z) : Price fare (i e n z)
  txn : solo = false → i = 0
  periodic (e n x) : PeriodicZ (fun z => i e n (z, x))
  plain (e n z x) : tiled = false → i e n (z, x) = i e n (0, x)

omit [Request] [Design] [Forecast] in
theorem Funded.zero (fare : ℝ) (solo tiled : Bool) : Funded fare solo tiled 0 where
  bound _ _ _ := Price.zero
  txn _ := rfl
  periodic _ _ _ _ _ _ := rfl
  plain _ _ _ _ _ := rfl

namespace Docket
variable (d : Docket) (i : Ink)

structure Usable : Prop where
  funded (s) : ∀ a ∈ d.cells s, ∀ v (l : (d.staff s).Lane),
    Funded d.fare ((d.staff s).solo l) (d.stave s a v).tiled (i v s a l)
  lifts (s) : ∀ a ∈ d.cells s, ∀ (l : (d.staff s).Lane) e n, Lifts (i.joint s a l e n)
  hol (s) : ∀ a ∈ d.cells s, ∀ (l : (d.staff s).Lane) e n z x,
    Hol (i.joint s a l e n) (disc d.u z ×ˢ disc d.top x)

structure Charged : Prop extends d.Usable i where
  real (s) : ∀ a ∈ d.cells s, ∀ v (l : (d.staff s).Lane) e n z,
    i v s a l e (!n) z = star (i v s a l e n z)

/-- Width request. -/
def Thin (w : ℝ) : Prop :=
  ∀ s, ∀ a ∈ d.cells s, ∀ (l : (d.staff s).Lane) e n z,
    UniformZ w (i.sheet s a l e n z)

/-- Probe request. -/
def Worn (P : Roger) : Prop :=
  ∀ s, ∀ a ∈ d.cells s, ∀ (l : (d.staff s).Lane) e n z,
    On P (i.sheet s a l e n z)

theorem Usable.zero : d.Usable 0 where
  funded _ _ _ _ _ := .zero ..
  lifts _ _ _ _ _ _ := LiftsOn.const 0
  hol _ _ _ _ _ _ _ _ := fun _ _ _ => Arc.const 0

theorem Charged.zero : d.Charged 0 where
  toUsable := .zero d
  real _ _ _ _ _ _ _ _ := (star_zero _).symm

theorem Thin.zero (w : ℝ) : d.Thin 0 w :=
  fun _ _ _ _ _ _ _ => ⟨.const 0, fun _ _ _ _ => Arc.const 0⟩

theorem Worn.zero (P : Roger) : d.Worn 0 P :=
  fun _ _ _ _ _ _ _ _ _ => Arc.const 0

variable {d i} {cs : Cells} {w : ℝ} {P : Roger}

theorem Usable.sparse (h : d.Usable i) (hs : cs ≤ d.cells) :
    (d.sparse cs).Usable i where
  funded s a ha := h.funded s a (hs s ha)
  lifts s a ha := h.lifts s a (hs s ha)
  hol s a ha := h.hol s a (hs s ha)

theorem Charged.sparse (h : d.Charged i) (hs : cs ≤ d.cells) :
    (d.sparse cs).Charged i where
  toUsable := h.toUsable.sparse hs
  real s a ha := h.real s a (hs s ha)

theorem Thin.sparse (h : d.Thin i w) (hs : cs ≤ d.cells) :
    (d.sparse cs).Thin i w :=
  fun s a ha => h s a (hs s ha)

theorem Worn.sparse (h : d.Worn i P) (hs : cs ≤ d.cells) :
    (d.sparse cs).Worn i P :=
  fun s a ha => h s a (hs s ha)

theorem Usable.thin (h : d.Usable i) : d.Thin i d.top := by
  intro s a ha l e n z
  exact {
    lifts := (h.lifts s a ha l e n).comp (.pair (.const z) .id) (Set.mapsTo_univ ..)
    hol := fun x _ ha' hD =>
      h.hol s a ha l e n z x ((Arc.const z).pair ha') (fun _ ht => ⟨by simp, hD ht⟩) }

/-! ## Rendering -/

structure Link (d : Docket) (i : Ink) (v : K) (r : Hy Reel) : Prop where
  lam : Reads d.lam r.lam
  menu : Ev (r.menu .now = d.y.menu)
  menus (s) : d.occupied s → Ev (r.menu s = (d.year s).menu)
  X : ∃ x : K, Reads x r.X ∧ 0 < x ∧ ExactPrice (-d.y.x) x
  leaflet (s) : d.occupied s → (d.scene s).leaflet.Link (r.leaflet s)
  lobby (s) : d.occupied s → (d.lobby s v).Link (d.cells s) (r.lobby s)
  cells : Ev (r.cells = d.cells)
  prog (s) : ∀ a ∈ d.cells s, (i v s a).Renders (r.prog s a)
  wall : Models (slice d.wall v) r.wall
  alpha : Models (slice d.alpha v) r.alpha

theorem Link.sparse {v : K} {r : Hy Reel} (h : d.Link i v r) (hs : cs ≤ d.cells) :
    (d.sparse cs).Link i v (r.sparse cs) where
  lam := h.lam
  menu := h.menu
  menus s ho := h.menus s (ho.mono (hs s))
  X := h.X
  leaflet s ho := h.leaflet s (ho.mono (hs s))
  lobby s ho :=
    let hl := h.lobby s (ho.mono (hs s))
    ⟨hl.base, fun a ha => hl.stave a (hs s ha), fun a ha => hl.glass a (hs s ha)⟩
  cells := Filter.Eventually.of_forall fun _ => rfl
  prog s a ha := h.prog s a (hs s ha)
  wall := h.wall
  alpha := h.alpha

end Docket

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Marshal
