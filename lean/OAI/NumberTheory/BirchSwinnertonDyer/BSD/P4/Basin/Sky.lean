module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Landing.Chime
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wisp
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Anchorage
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Basin.Gravel
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool.Jet
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Sheet.Flint

/-!
# Parameters for finite places
-/

@[expose] public section
noncomputable section

set_option maxHeartbeats 60000

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits Category

namespace BSD.P4.Basin
open Landing Soundings Rec Filling Filter Local

variable (B : Basin) (Y : Primary) {p : Nat.Primes}

/-- Sufficiently high cutoff for realizing the low correction. -/
structure Broad (r : Radius p) : Prop where
  reach : r₀.ell + 7*T₀ ≤ r.cut
  succ : 1 ≤ r.q
  margin : r₀.ell ≤ grid p (r.q-1)

lemma eventually_broad (p : Nat.Primes) :
    ∀ᶠ q in atTop, Broad (⟨q⟩ : Radius p) := by
  obtain ⟨x,l⟩ := grid_cofinal p (r₀.ell + 7*T₀)
  obtain ⟨y,m⟩ := grid_cofinal p r₀.ell
  filter_upwards [eventually_ge_atTop x, eventually_ge_atTop (y+1)] with q qx qy
  exact ⟨l.trans ((grid_strictMono p).monotone qx), show 1 ≤ q by omega,
    m.trans ((grid_strictMono p).monotone (by change y ≤ q-1; omega))⟩

def jump (p : Nat.Primes) := (grid_cofinal p (7*T₀)).choose

namespace Broad
variable {r : Radius p} (h : Broad r)
include h

lemma early : Shift (B.pair Y) r₀.ell r.cut := by
  refine B.shift_of Y ?_
  rw [max_eq_left (by radii₀)]
  exact h.reach

lemma shift (n : ℕ) : Shift (B.pair Y) (r.high n) (r.high (n + jump p)) := by
  have l := h.reach.trans (r.high_mono (Nat.zero_le n))
  have w : jetty ≤ r.high n := (by radii₀)
  refine B.shift_of Y ?_
  rw [max_eq_left w, r.high_add]
  exact add_le_add le_rfl ((grid_cofinal p (7*T₀)).choose_spec)

end Broad

def Fast (s : Soundings) : Prop :=
  (∀ i, s.Stream (B.spotOld Y (tier Y) i) (i-1) i) ∧ ∀ i, s.Stream (B.spotNew Y (tier Y) i) i i

structure Harbor (s : Soundings) (S Ω : Finset Nat.Primes) (r : Radius p) (d : ℤ → ℝ)
    : Prop where
  guard : Guarded S
  entry : Entry S Y
  brisk : s.Brisk (B.pair Y)
  high (q i) : 1 ≤ s.β q i
  fast : B.Fast Y s
  broad : Broad r
  tall : Y.height ≤ r.q
  hp : p ∈ Ω
  subset : S ⊆ Ω
  l (i : ℤ) : d i = s.depth S i p

variable {B Y} {s : Soundings} {S Ω T : Finset Nat.Primes} {r : Radius p} {d : ℤ → ℝ}

namespace Harbor
variable (h : B.Harbor Y s S Ω r d) (g : B.Gravel)

include h

lemma stable : Rec.Stable (B.pair Y).blocks (s.pin S) := B.pin_stable h.brisk h.guard h.entry

lemma sup_guard : Guarded Ω := h.guard.subset h.subset
lemma sup_entry : Entry Ω Y := h.entry.subset h.subset
abbrev domain := B.enter h.sup_guard h.sup_entry

lemma chart : s.Chart S (g.raft Y p d) :=
  ⟨B.seas_of h.guard h.entry, h.brisk, h.high, h.l⟩

lemma drift : s.Drift S h.domain (g.raft Y p d) :=
  ⟨h.chart g, h.hp, h.subset⟩

end Harbor

open Reflex Depth Log P3.Raw

section glam
variable (B Y)
abbrev spire := (B.refrain Y).stack.raiseStrong (B.song Y).motif.potent.stack
abbrev driftwood := (B.song Y).motif.reactor.raiseStrong (B.song Y).motif.potent
abbrev vista (p : Nat.Primes) := (B.spire Y).image (keel B.R p).rev
end glam

namespace Harbor

abbrev loft (h : B.Harbor Y s S Ω r d) :=
  (B.song Y).motif.loft h.stable

end Harbor

abbrev Inkling (B : Basin) {Y : Primary} (m : Marking Y) :=
  m.Contact (Sheet.base B.toContext) (B.rock_valid B.bow)

abbrev crumb {m : Marking Y} (t : B.Inkling m) :=
  B.swipe t ≫ ((banks (B.lane Y)).sum 1).inr

variable (B Y p) in
def blaze (b : Y.dR p) :=
  (Sheet.flame B.toContext).hom.finite p ≫ (B.pool.jetJ Y p).col (Y.tan p b)

variable (B Y p) in
def glow (b : Y.dR p) : Torch B.toContext p ⟶ (B.vista Y p).J :=
  B.win p ≫ bridgeF p (B.blaze Y p b)

end BSD.P4.Basin

end OAI.NumberTheory.BirchSwinnertonDyer
