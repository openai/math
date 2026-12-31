module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Studio.Era
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Studio.Roster
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Crown.CrownAgency

/-!
# A cabinet for making a studio

A cabinet is a particular layout (`Crown.Plan`) for running the
profile solver, together with auxiliary data. It will determine the
entire studio.

* One year. At one of the two stands we use pens, and we enable some
  of their batches for programming. No guest or tone.
* Each pen has its cell at a layer ≥ j, each enabled batch is at a
  layer ≥ k.
* The geometry of the pens is allowed to vary with sky; e.g., sky can
  control a common rotation.
* `cue` is for base fields we can always work with in our qualitative
  calculations. These must also support licensing the geometry under
  this variation.

`Stock`: checks we need (before checking optic probe rights).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Studio

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc
open scoped ComplexConjugate

variable [Request] [Design] [Forecast] [Zoom]

structure Cabinet extends Roster where
  stand : Crown.Stand
  j : Year.Rank
  k : Year.Rank
  Λ : KC
  toll : Toll
  scene : Crown.Scene Unit (Fin 3)
  cue : Set (Sky → K4 → KC)

namespace Cabinet
variable (b : Cabinet)

def plan : Crown.Plan where
  ahead := if b.stand = .ahead then b.cells else ∅
  now := if b.stand = .now then b.cells else ∅
  guest := none
  tail := none

abbrev m : Counter.Mileage := ⟨b.y, b.y⟩

abbrev u : ℝ := b.toll.fee * c 72
abbrev meter : Counter.Meter := ⟨b.m, b.toll, b.u, false⟩

abbrev lobby (a : Sky) := b.scene.lobby ((),a)

def terrain : Crown.Terrain b.plan Unit (Fin 3) where
  scene _ := b.scene
  guest i := Fin.elim0 i

def venue (a : Sky) : MF :=
  fun x i j => (b.lobby a).base x i j

def rule (l : Year.Cell) (e : Bool) (a : Sky) : DSL.Ruling :=
  ((b.scene.soil l).palette 0 e).rule () a

def air : Track Sky where
  cue := b.cue
  move := {E | ∃ l ∈ b.cells, ∃ e, ∃ (m : DSL.Move), m.Legal b.toll.wide ∧
    E = fun a => m.op (b.rule l e a)}

def A (f : DSL.Ground Unit (Fin 3)) : Prop :=
  UniformZ (1000 * b.toll.charge) (f ()) ∧ Function.curry (f ()) ∈ b.cue

structure Stock : Prop where
  layers : b.Layers b.j b.k
  price : Price 0 b.Λ
  real : conj b.Λ = b.Λ
  valid : b.toll.Valid b.y b.u
  charge : b.toll.charge = b.y.x * c 70
  firm : b.terrain.Firm b.m b.toll b.A
  aura : b.terrain.Aura b.toll
  clear : ∀ f ∈ b.cue, Lifts (Function.uncurry f)
  one : 1 ∈ b.cue
  venue : Crown.ClearBed (fun z : Unit × Sky => b.venue z.2) (1000 * b.toll.charge)
  entry (i j) : (fun a x => b.venue a x i j) ∈ b.cue
  det : (fun a x => (b.venue a x).det⁻¹) ∈ b.cue
  vol : (fun a => Raw.vol (b.venue a)) ∈ b.cue

/-- Disable programming. -/
def silent : Cabinet := { b with ask := fun _ _ => False }

theorem silent_no_slots : IsEmpty b.silent.Slot := ⟨fun s => s.yes⟩

theorem Stock.silent {b : Cabinet} (h : b.Stock) : b.silent.Stock where
  layers := ⟨h.layers.order, h.layers.first, fun hh => False.elim hh.2⟩
  price := h.price
  real := h.real
  valid := h.valid
  charge := h.charge
  firm := h.firm
  aura := h.aura
  clear := h.clear
  one := h.one
  venue := h.venue
  entry := h.entry
  det := h.det
  vol := h.vol

/-! ## Leaf addressing -/

theorem cells_eq (s) : b.plan.cells s = if b.stand = s then b.cells else ∅ := by
  cases s <;> rfl

theorem mem_plan {s a} : a ∈ b.plan.cells s ↔ s = b.stand ∧ a ∈ b.cells := by
  rw [cells_eq]
  split
  · exact (and_iff_right (Eq.symm ‹_›)).symm
  · exact ⟨fun h => (Finset.notMem_empty _ h).elim, fun h => absurd h.1.symm ‹_›⟩

theorem cells_stand : b.plan.cells b.stand = b.cells := by rw [cells_eq, ite_eq_left rfl]

theorem occupied_eq {s} (h : b.plan.occupied s) : s = b.stand :=
  let ⟨_,h⟩ := h
  (b.mem_plan.mp h).1

theorem stand_eq (i : b.plan.Leaf) : i.stand = b.stand := (b.mem_plan.mp i.mem).1

theorem cell_mem (i : b.plan.Leaf) : i.cell ∈ b.cells := (b.mem_plan.mp i.mem).2

def leaf (l) (hl : l ∈ b.cells) : b.plan.Leaf :=
  ⟨b.stand, l, b.mem_plan.mpr ⟨rfl,hl⟩⟩

theorem leaf_ext {i j : b.plan.Leaf} (h : i.cell = j.cell) : i = j :=
  Crown.Plan.Leaf.ext ((b.stand_eq i).trans (b.stand_eq j).symm) h

theorem lt_leaf {i j : b.plan.Leaf} : i < j ↔ i.cell < j.cell :=
  Crown.Plan.Leaf.lt_iff_cell ((b.stand_eq i).trans (b.stand_eq j).symm)

theorem no_visits : ¬ b.plan.visits := Bool.false_ne_true
theorem no_rings : ¬ b.plan.rings := Bool.false_ne_true

theorem year_eq (s : Crown.Stand) : s.year b.m = b.y := by cases s <;> rfl

theorem year_leaf (i : b.plan.Leaf) : i.year b.m = b.y := b.year_eq _

theorem Stock.plan_good {b : Cabinet} (h : b.Stock) : b.plan.Good b.meter where
  ok := ⟨.inl rfl,h.valid⟩
  long x y := by cases (b.occupied_eq x).trans (b.occupied_eq y).symm
  cameo := Nat.zero_le _

/-! ## Solver-side data

`tape` (unrelated to the tape for qualitative information) fixes the
solver. No guest or tone. Program arrays over roster slots translate
directly to a `Play`. We stamp with our coarser roster stamps (they
distinguish everything) in an extended alphabet.
-/

def returnCoin : (s : Crown.Stand) →
    Pen.Coin (Pen.Print.size (s.year b.m).menu) ≃ b.Coin
  | .ahead => Equiv.refl _
  | .now => Equiv.refl _

def stamps (σ : Type) : Crown.Stamps b.plan (b.plan.menus b.m) (σ ⊕ b.Stamp) where
  pen i v := .inr (i.cell, b.returnCoin i.stand v)
  guest j := Fin.elim0 j

theorem good_stamps (σ) : (b.stamps σ).Good where
  pen i _ _ h := (b.returnCoin i.stand).injective
    (congrArg Prod.snd (Sum.inr.inj h))
  sep h := b.leaf_ext (congrArg Prod.fst (Sum.inr.inj h))
  guest := fun i => Fin.elim0 i
  ne _ _ j := Fin.elim0 j

def tape (a : Sky) : Crown.Tape b.plan where
  Λ := b.Λ
  stage _ := b.scene.stage ((),a)
  guest h := (b.no_visits h).elim
  tone h := (b.no_rings h).elim

theorem tape_ext {t : Crown.Tape b.plan} (a : Sky) (h : t.Λ = b.Λ)
    (g : ∀ i, t.stage i = b.scene.stage ((),a)) : t = b.tape a := by
  cases t
  rw [tape]
  congr
  · exact funext g
  · exact funext fun h => (b.no_visits h).elim
  · exact funext fun h => (b.no_rings h).elim

def castPlay {τ : Type} (g : Series τ MF) (f : b.Slot → K4 → KC) : Crown.Play b.plan τ where
  bed := g
  pen i _ := b.ink f i.cell
  tone _ _ := 0

def card (a : Sky) (f : b.Slot → K4 → KC) : Crown.Card b.plan K KC where
  Λ := b.Λ
  stage _ := b.scene.stage ((),a)
  pen i := b.ink f i.cell

theorem card_tape (a f) (guest) : (b.card a f).tape b.no_rings guest = b.tape a :=
  b.tape_ext _ rfl (fun _ => rfl)

theorem card_play {τ : Type} (a f g) :
    (b.card a f).play g = b.castPlay (Series.single (0 : MI τ) g) f := rfl

end Cabinet

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Studio
