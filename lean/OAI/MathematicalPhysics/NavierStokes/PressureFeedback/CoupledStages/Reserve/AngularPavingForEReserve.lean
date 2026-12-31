module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.AggregatingAngularProfiles
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.PolarPhaseSchedule
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Yard


open OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace PressureFeedback.CoupledStages.Reserve

open PressureFeedback NonlinearStack PolarPhase Analysis.AsymptoticField Set
open scoped FastCol Matrix Matrix.Norms.Elementwise

/-- A latch: marker or strong slot. -/
def latch (i : ES) : Bool := decide (i = 0 ∨ ∃ k, i = E.strong k)

def tick (i : ES) : K := .inl (.main i)

variable [Scale]

/-- Side, tag, job. -/
abbrev Seat := Table.Entry Bool

def prior (k : ES) (c : Seat) : Seat :=
  if k = 0 then (false, 0, 0) else (c.1, c.2.1, 0)

structure Layout where
  tags : Bool → 𝓡
  lo : ES → 𝓡
  hi : ES → 𝓡
  mode : ES → Seat → K → 𝓡

namespace Layout
variable (l : Layout)

def card (i : ES) (s : Bool) : 𝓡 :=
  if i = 0 then (if s then 0 else 1) else l.tags s

def width (i : ES) := l.hi i + 1 - l.lo i

def table (i : ES) : Table Bool :=
  ⟨fun _ => 0, fun s => l.card i s - 1, fun _ => l.lo i, fun _ => l.hi i⟩

abbrev patch (i : ES) := (l.table i).patch

abbrev seats (i : ES) := (l.table i).seats

variable [p : Params]

structure Valid : Prop where
  tags (s) : l.tags s ∈ cInt ∧ 0 < l.tags s ∧ ‖l.tags s‖ ≤ pr 330
  jobs (i) : l.lo i ∈ cInt ∧ l.hi i ∈ cInt ∧ l.lo i ≤ l.hi i
  width (i) : ‖l.width i‖ ≤ pr 398.15
  latch {i} : latch i → l.lo i = 0 ∧ l.hi i = 0
  ni (i s) : NearlyInternalOn (fun c => l.mode i (s, c)) (l.patch i s)
  tick (i) : ∀ c ∈ l.seats i, l.mode i c (tick i) = 1
  integer (i) : ∀ c ∈ l.seats i, ∀ k, l.mode i c k ∈ cInt
  slot (i) : ∀ c ∈ l.seats i, ∀ k, EP.slot k ≠ embE i → l.mode i c k = 0
  price (i) : ∀ c ∈ l.seats i,
    ‖l.mode i c‖ < pr (E.row i).da ∧ (Reserve.latch i → ‖l.mode i c‖ ≤ pr 330)

end Layout

/-- Tile of a seat: masks from inner (voice) to outer, and voice shape. -/
structure Tile where
  mask : Fin 6 → Knurl K
  shape : Knurl K
  slope : Knurl K

structure Paver where
  tile : ES → Seat → Tile
  mass : ES → 𝓡

namespace Layout

variable [p : Params] [HarmonicTransfer.Material.Farm]
variable (l : Layout) (g : Paver) (b : Banner K 16) (i : ES)

/-- Earlier latch angles match. -/
def Agree (c : Seat) (θ θ' : K → 𝓡) : Prop :=
  ∀ k < i, latch k → l.mode k (prior k c) ⬝ᵥ θ = l.mode k (prior k c) ⬝ᵥ θ'

structure SeatOK (c : Seat) : Prop where
  mask (j) : b.Foil (embE i).castSucc ((g.tile i c).mask j) 1
  stable (j x θ θ') : l.Agree i c θ θ' → (g.tile i c).mask j (x, θ) = (g.tile i c).mask j (x, θ')
  nest (z) : ∀ j k : Fin 6, j < k → (g.tile i c).mask j z ≠ 0 →
    (g.tile i c).mask k z = 1
  shore (z) : (g.tile i c).mask 5 z ≠ 0 → z.1 ∈ yard 6.05
  disjoint (z) : (g.tile i c).mask 5 z ≠ 0 →
    ∀ c' ∈ l.seats i, (g.tile i c').mask 5 z ≠ 0 → c = c'
  laminar (z) : (g.tile i c).mask 5 z ≠ 0 → ∀ k < i, latch k →
    (g.tile k (prior k c)).mask 0 z = 1 ∧
      (k ≠ 0 → (g.tile k (prior k c)).slope z = 1)
  weak (z) : (g.tile i c).mask 5 z ≠ 0 → ∀ k < i, ¬ latch k →
    ∀ c' ∈ l.seats k, (g.tile k c').mask 5 z = 0
  shape : b.Foil (embE i).succ (g.tile i c).shape 1
  shape_stable (x θ θ') : l.Agree i c θ θ' → l.mode i c ⬝ᵥ θ = l.mode i c ⬝ᵥ θ' →
    (g.tile i c).shape (x, θ) = (g.tile i c).shape (x, θ')
  active (z) : (g.tile i c).shape z ≠ 0 → (g.tile i c).mask 0 z = 1
  slope (z) : |(g.tile i c).slope z| ≤ 1
  variation : latch i → ∀ z z' : Banner.Z K,
    ‖b.dx * (z'.1 - z.1)‖ < 1 → ‖b.da * (z'.2 - z.2)‖ < 1 →
      ‖(g.tile i c).slope z - (g.tile i c).slope z'‖ ≤ (pr 366)⁻¹
  sound (z) : Banner.Sound (fun t => (g.tile i c).shape (z + t • Banner.e (tick i)))
    ((g.tile i c).slope z)
  weight : ∀ x ∈ yard 6.01,
    Isle.Weight (fun θ => (g.tile i c).shape (x, θ) ^ 2) (g.mass i)

structure Paves : Prop where
  tile {b : Banner K 16} : EP.plan.Uses b →
    ∀ i, ∀ c ∈ l.seats i, l.SeatOK g b i c
  mass (i : ES) : 0 < g.mass i ∧ ‖g.mass i‖ ≤ 1 ∧
    (pr 331 * ‖l.width i‖)⁻¹ ≤ ‖g.mass i‖
  shape (T) (i : ES) : (l.table i).Joint T (fun c => (g.tile i c).shape)
  mask (T) (i : ES) (j) : (l.table i).Joint T (fun c => (g.tile i c).mask j)

end Layout

/-! ## Prior seats -/

omit [Scale] in
lemma latch_zero : latch 0 := by simp [latch]

namespace Layout
variable {l : Layout} {i k : ES} {c : Seat}

lemma mem_seats : c ∈ l.seats i ↔
    c.2.1 ∈ irange 0 (l.card i c.1 - 1) ∧ c.2.2 ∈ irange (l.lo i) (l.hi i) := .rfl

private lemma zero_range : irange 0 0 = {0} :=
  Set.ext fun _ => ⟨fun h => le_antisymm h.2.2 h.2.1,
    by rintro rfl; exact ⟨cInt.zero_mem, le_rfl, le_rfl⟩⟩

variable [p : Params] (h : l.Valid)
include h

lemma Valid.jobs_latch (hk : Reserve.latch k) : irange (l.lo k) (l.hi k) = {0} := by
  rw [(h.latch hk).1, (h.latch hk).2, zero_range]

lemma Valid.marker : l.seats 0 = {(false, 0, 0)} := by
  ext ⟨s, t, j⟩
  cases s <;> simp [mem_seats, h.jobs_latch latch_zero, card, zero_range]
  exact fun he _ => neg_one_lt_zero.not_ge (he.2.1.trans he.2.2)

lemma Valid.prior (hc : c ∈ l.seats i) (hki : k < i) (hk : Reserve.latch k) :
    prior k c ∈ l.seats k := by
  by_cases e : k = 0
  · simp [Reserve.prior, e, h.marker]
  have hi : i ≠ 0 := (lt_of_le_of_lt (Fin.zero_le _) hki).ne'
  rw [mem_seats] at hc
  simp [Reserve.prior, e, mem_seats, h.jobs_latch hk, card]
  simpa [card, hi] using hc.1

end Layout

end PressureFeedback.CoupledStages.Reserve

end

end OAI.MathematicalPhysics.NavierStokes
