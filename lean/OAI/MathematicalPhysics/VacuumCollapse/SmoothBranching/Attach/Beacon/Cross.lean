module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Attach.HostAdapter
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Attach.Beacon.Bay
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Attach.Beacon.Shines
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.AttachDeckTests
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.GlueTrims

/-!
# Reference middle with crease tests

Putting the two sides of beacon tracking together through a cut layer
(`Bay.Sound`), with quiet completion. Returns a middle deck with the
artificial side meeting the stop; paths from the expanding chamber and
in the middle satisfy the finite reference tests (`Safe`), and seam-to-gate
transport respects optimal cost (`Route`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Attach.Beacon

set_option autoImplicit false

public section

open World

section
open Set

/-- Transport rules across the seam, in a form not depending on the cap
coordinates. The early part of the deck has chamber coordinates `e`.
Through it one may split a route from (high) floor to gate at any point up
to and including the seam. At active labels this respects exact optimal
cost to gate (measured by `Middle.L` there, and by gap at seam). -/
structure Course (g : V 4 → Mat 4 4) (T : ℝ) (H : V 3 → ℝ) (a : ℝ)
    (B : Middle.Base) (S : Set (V 4)) (e : V 4 → V 4) : Prop where
  last : B.last = a / 4
  closed : IsClosed S
  cont : ContinuousOn e S
  sub : S ⊆ B.hold
  short {i} : i ∈ S → i 0 < 1
  /-- High part through floor. -/
  start {x} : tx 0 x ∈ room → 0.135 ≤ rad x →
    tx 0 (Panel.invert x) ∈ S ∧ e (tx 0 (Panel.invert x)) = tx 0 x
  /-- Interpolate via any chamber point. -/
  via {i j x} : i ∈ S → j ∈ S →
    (Lor.ofSlice g).Causal room (e i) x → (Lor.ofSlice g).Causal room x (e j) →
    ∃ k ∈ S, e k = x ∧ (Lor.ofSlice B.gm).Causal B.hold i k ∧
      (Lor.ofSlice B.gm).Causal B.hold k j
  /-- No other communication, before seam. -/
  before {i j} : i ∈ S → j ∈ S → e j 0 < T →
    (Lor.ofSlice B.gm).Causal B.hold i j → (Lor.ofSlice g).Causal room (e i) (e j)
  /-- Split at seam. -/
  split {i z} : i ∈ S → (Lor.ofSlice B.gm).Causal B.hold i (tx 1 z) →
    ∃ j ∈ S, e j 0 = T ∧ (Lor.ofSlice g).Causal room (e i) (e j) ∧
      (Lor.ofSlice B.gm).Causal B.hold j (tx 1 z) ∧
      (-(a / 8) ≤ gap H (e j) → gap H (e j) ≤ Middle.L (B.Z z))
  /-- Conversely continue, without cost increase, via the prescribed seam
  point. (Reaching `j` from `i` follows using `via`.) -/
  depart {i x} : i ∈ S → (Lor.ofSlice g).Causal room (e i) x → x 0 = T →
    gap H x ∈ Icc (-(a / 8)) (a / 8) →
    ∃ j ∈ S, e j = x ∧ ∃ z, (Lor.ofSlice B.gm).Causal B.hold j (tx 1 z) ∧
      Middle.L (B.Z z) ≤ gap H x

@[expose] def Route (g : V 4 → Mat 4 4) (T : ℝ) (H : V 3 → ℝ) (a : ℝ)
    (B : Middle.Base) : Prop := ∃ S e, Course g T H a B S e

lemma Route.trim {g T H a B} (h : Route g T H a B) (q) :
    Route g T H a { B with hi := q } := by
  obtain ⟨S, e, c⟩ := h
  exact ⟨S, e, { c with }⟩

end

class CrossAPI : Prop where
  cross {v : Host.Kite} {k : ℕ} {b : Bay} {P : ℝ} {y : V 3}
    (ok : v.Ok (k + 13000)) (pos : 0 < v.m)
    (sound : b.Sound (k + 13000) v.L v.x v.α v.a)
    (lights : Shines b.ge b.T b.H v.a P y) :
    ∃ B, DeckGood k B v.m (v.e.pullback v.x) ∧
      Panel.IsLevel (fun _ => stop) B.A B.last ∧ Safe b.ge P y B ∧
      Route b.ge b.T b.H v.a B

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Attach.Beacon
