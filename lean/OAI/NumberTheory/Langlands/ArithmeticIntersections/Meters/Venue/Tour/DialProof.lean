module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Venue.Tour.DialChannel
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Grant.Sailed.SailSky
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Reflection

/-!
# The tour's console is valid
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

variable {rawFog : UFrame ℕ} [RawFree rawFog]

open Arith Measurements Filter
open scoped Ac PF.PrimeCentral _root_.Topology

variable {B : Base} [SlopeTensor B.R] [∀ v : B.ground, v.val.Central]

open Node
variable [Full B.R] [HaveSun]
variable {E : Finset Nat.Primes} {d : Press B}

variable {b : Booth d E}

namespace Venue

namespace Tour
variable {v : Venue b} {p : E} {e : (v.hall p).Eval}
variable (t : v.Tour)

open Lantern

lemma unique {s : Stock d.U} {x : Gleam p s} {a a'}
    (h : t.dial.Recorded x a) (k : t.dial.Recorded x a') :
    a = a' := by
  refine eq_at_eval fun e => dist_eq_zero.mp ?_
  exact tendsto_nhds_unique
    ((t.read p e).dist (t.shows.mp (h.seen e)) (t.shows.mp (k.seen e))) (by
      simp only [dist_self]
      exact tendsto_const_nhds)

variable [VerticalSystem]

lemma records (hr : d.Ready)
    {s : Stock d.U} {x y : Gleam p s} (hx : Affordable d.U x)
    (eq : ∀ᶠ l in sky d.U p, y l = x l)
    {a} (w : (v.sol.loc p).has (b.take p y) a) :
    t.dial.Recorded x a := by
  have r (e) := (t.read p e).rel_take (d.draft p y) (hr.eligible hx eq) w
  refine ⟨(r (Classical.ofNonempty)).1, fun e => t.shows.mpr ?_⟩
  exact (t.read p e).congr (r e).2 ((t.read p e).eventually (hr.often eq))


/-- Ownership when spacious: the reading of the console agrees with
the corresponding Q point, including for general affordable arrays. -/
lemma ownership (hr : d.Ready) (sp : v.Spacious) (p : E)
    {s : Stock d.U} (x : Gleam p s) (hx : Affordable d.U x) (a) :
    t.dial.Recorded x a ↔ (v.sol.loc p).has (b.take p x) a := by
  refine ⟨fun h => ?_, t.records hr hx (.of_forall fun _ => rfl)⟩
  obtain ⟨y,w⟩ := sp.covers p _ (b.take p x)
  have e := t.unique (p := p) h (t.records hr hx (.of_forall fun _ => rfl) w)
  exact e.symm ▸ w

variable {S : Story.Schedule}

lemma can_read (hv : v.Valid S)
    {s : Stock d.U} {x : Gleam p s} (hx : Affordable d.U x) :
    ∃ a, t.dial.Recorded x a := by
  obtain ⟨c,w⟩ := hx.listed
  obtain ⟨_,h⟩ := hv.scripts p s c
  exact ⟨_, t.records hv.booth.press.ready hx (w.mono fun _ => Eq.symm) h⟩

lemma can_flag (hv : v.Valid S)
    {s : Stock d.U} {g : Grant s} {z c : ℝ}
    (hs : g.Sailed E d.U.f z) (hp : g.Paid E S d.U.f c) (hl : g.Listed) :
    ∃ x, t.dial.Projected E g x ∧ v.home.R.rowCost x ≤ (c : EReal) := by
  have cap := d.offered S g hs hp
  obtain ⟨x,w,rel⟩ := hv.ticket s g hl c (hv.booth.offers cap)
  refine ⟨x, ?_, w⟩
  intro p₀ h₀ u hu
  let p : E := ⟨p₀,h₀⟩
  have k := rel p u hu
  erw [hv.booth.spoke cap p u hu] at k
  exact t.records (p := p) hv.booth.press.ready (hs.affordable hl h₀ hu)
    (.of_forall fun _ => rfl) k

variable [B.Regular] [v.home.Regular] [B.R.Grouping] [B.R.GroupingEval]
variable [v.home.R.Grouping] [v.home.R.GroupingEval]

theorem valid (hv : v.Valid S) (T : PlaceTower) (hT : ∀ s, (d.c.X s).T = T) :
    t.dial.Valid E T S where
  channel hp := t.channel hv.booth.press.ready T hT ⟨_,hp⟩
  record hp _ _ hx := t.can_read (p := ⟨_,hp⟩) hv hx
  flag := t.can_flag hv

end Tour
end Venue
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
