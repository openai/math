module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart.Sail
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart.Pattern.Trim
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart.Follow

/-!
# Rig a horizontal motion

This layer gathers the ingredients for `Trip`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart
open LatticeModifications PIT _root_.CategoryTheory DG Supply Lab

variable {σ D ι : Type} [AddCommGroup D] {I J : Type} {M : Machine I} {N : Machine J}

/-- Permission for horizontal moves (e.g., lease or unrestricted). -/
def Clutch (P : Playbill M D ι) (d : Allow M D) :=
  ∀ {σ : Type} [Finite σ] {k : σ → ℕ} {G : Graph}
    (seed : G.Map P.seeds) (c : Abacus M D (Probe.Line ℚ k)) (s),
    c.Valid P s 1 seed → Leg.Safe (P := P) ⟨seed, c, d⟩

/-- Station input for moves, apart from the print. -/
structure Rigged [Finite σ] (p : Pattern σ D)
    (P : Playbill M D ι) (x : ∀ i, Ink σ (M.R i)) (d : Allow M D)
    (L : Lab ι) (s : Stencil σ ι) : Prop where
  polished : ∃ n, P.Polished L n
  funds : p.Funds P.edict x
  stencil : P.edict.stencil 0 (p.ray I) = s
  enters : s.route.Enters (orthant σ) P.test.cone
  clutch : Clutch P d

variable [Fintype σ] {P : Playbill M D ι} {Q : Playbill N D ι} {G H : Graph}

/-- Blueprint of an abacus in motion. -/
structure Rig (p : Pattern σ D) (P : Playbill M D ι) (G : Graph) where
  seed : G.Map P.seeds
  ink : ∀ i, Ink σ (M.R i)
  t : I → Print
  allow : Allow M D

namespace Rig

variable {p : Pattern σ D} (r : Rig p P G)

abbrev leg : Leg P G p.line :=
  ⟨r.seed, p.count r.t r.ink, r.allow⟩

abbrev marker := p.marker r.t

structure Ready (L : Lab ι) (s : Stencil σ ι) : Prop
    extends Rigged p P r.ink r.allow L s where
  slip : p.Slip P.edict r.t

/-- Trip criteria. -/
structure Coupled (B : Bridge M N)
    (v : G.Obj → H.Obj) (r : Rig p P G) (r' : Rig p Q H) (L : Lab ι) : Prop where
  ready : ∃ s, s.Covers L ∧ r.Ready L s ∧ r'.Ready L s
  head : P.edict.head = Q.edict.head
  seed (x) : B.Pair (r.leg.sheet x) (r'.leg.sheet (v x))
  ink : p.Matched B r.t r'.t r.ink r'.ink
  fit : Pass.Full P.edict.st r.marker
  fit' : Pass.Full Q.edict.st r'.marker ∨
    (Function.Surjective v ∧ B.Follows P.edict.st r.marker Q.edict.st r'.marker)

variable {L : Lab ι} {s : Stencil σ ι}
variable {B : Bridge M N} {v : G.Obj → H.Obj} {r : Rig p P G} {r' : Rig p Q H}

namespace Ready

variable (h : r.Ready L s)
include h

private lemma seed (x) : Reserves P.edict.st (r.leg.sheet x).box.use := by
  obtain ⟨_, y⟩ := h.polished
  have u := (y.parcel (r.seed.obj x)).usage
  exact ⟨u.toAllowed, u.spare⟩

variable [Forge.DialLaw]

private lemma calibrated : r.leg.count.ruler.Calibrated P.edict s := by
  obtain ⟨_, y⟩ := h.polished
  rw [← h.stencil]
  exact h.funds.calibrated h.slip.layout y.basic

private lemma packet (t) : Reserves P.edict.st (r.leg.count.ruler.reel.packet t).use :=
  let u := (h.calibrated.accepts t).usage
  ⟨u.toAllowed, u.spare⟩

theorem valid (f : Pass.Full P.edict.st r.marker) :
    r.leg.count.Valid P s 1 r.seed where
  calibrated := h.calibrated
  pos := one_pos
  scaled := h.slip.scaled h.funds
  packet t := f _ (h.packet t).1 (h.packet t).2
  seed x := f _ (h.seed x).1 (h.seed x).2

end Ready

namespace Coupled
variable [Forge.DialLaw] (c : Coupled B v r r' L)

include c

private lemma right (h : r.Ready L s) (h' : r'.Ready L s) :
    r'.leg.count.Valid Q s 1 r'.seed := by
  rcases c.fit' with f | ⟨surj, f⟩
  · exact h'.valid f
  have val := h.valid c.fit
  refine ⟨⟨one_pos, h'.slip.scaled h'.funds, ?_, ?_⟩, h'.calibrated⟩
  · exact fun t => f (c.ink.ruler t).wrapped (h.packet t) (val.packet t)
  · intro x
    obtain ⟨y, rfl⟩ := surj x
    exact f (c.seed y).wrapped (h.seed y) (val.seed y)

def trip (w : Post B r.leg.desk r'.leg.desk) : Trip B v r.leg r'.leg where
  safeL := by
    obtain ⟨_, _, h, _⟩ := c.ready
    exact h.clutch _ _ _ (h.valid c.fit)
  safeR := by
    obtain ⟨_, _, h, h'⟩ := c.ready
    exact h'.clutch _ _ _ (c.right h h')
  head := c.head
  seed := c.seed
  stamp := c.ink.stamp
  ruler := c.ink.ruler
  navigate := c.ink.navigate
  post := w

lemma fair {w} (l : Post.Level w) : (c.trip w).Fair L := by
  obtain ⟨_, cov, h, h'⟩ := c.ready
  exact ⟨h.polished, h'.polished, _, 1, 1, 1, 1, cov,
    ⟨h.valid c.fit, h.enters⟩, ⟨c.right h h', h'.enters⟩,
    one_pos, one_pos, l.1, l.2, rfl⟩

end Coupled

end Rig
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart
