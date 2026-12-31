module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Config.Holder
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.WTReady.Gate
public import OAI.NumberTheory.Langlands.LatticeModifications.Author.Album.Snap.YearInk
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.EmissionBare
public import OAI.NumberTheory.Langlands.LatticeModifications.Rush.Film.Tariff
public import OAI.NumberTheory.Langlands.LatticeModifications.Spots

/-!
# A salary at the endpoint against a bearer class

Even for a terrain with other slot shapes we can take the stage at
the chosen slot using a particular sash and the tags in that slot.
Theorems about that stage will check the shape there and the visible face.

This also fixes a salary as a literal film tariff. Given a holder class,
tape, fleet, mode and sash, in raw folded units (no amplitude factor).
Activation of actual prices will of course need
the relevant credential theorems.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open scoped Ac

open LatticeModifications FieldSetup Wall Supply Rush Lander Author Emission

variable {F : Type} [Field F] [NumberField F] {p : Nat.Primes}
  {g : Config F} {l : g.setup.Scope p} {floor : ℕ}
variable {I : Type} {U : UFrame I}
  {K : Ac.{0}} [Tensor K] {E : Costumer K} {s : Script} {P : Plate l E s}
  [GenericKit.{0}] {L : LabelKit} {R : RateAtlas L}
  {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  {D : Vox R p C} {x : Tape P D} {H : Fleet R p}

namespace Sash

variable (r : Sash g l floor) {y : ℕ → g.setup.QuakeShape}

/-- We may use the plain sash stage when the slot shape is right and
its tags fit the ribbon. Other slots may have arbitrary shapes. -/
structure Holds (_r : Sash g l floor) (t : Terrain l y) (j : ℕ) (c : Face) : Prop where
  shape : y j = g.slot l
  slots : c.slots = {j}
  fits : (g.ribbon (l.twilight floor)).Fits (fun _ => t.venue.tag j)

/-- To use the incomes for WT salaries on that stage, also ask for
a valid dial. -/
structure Prom (r : Sash g l floor) (t : Terrain l y) (j : ℕ) (c : Face) : Prop
    extends r.Holds t j c where
  valid : (g.arcDial l c (t.sched.paint c)).Valid

omit [GenericKit] in
lemma Holds.nonempty {r : Sash g l floor} {t : Terrain l y} {j : ℕ} {c : Face}
    (h : r.Holds t j c) : c.Nonempty :=
  (Finset.image_nonempty (f := Prod.fst)).mp (show c.slots.Nonempty from
    h.slots.symm ▸ Finset.singleton_nonempty _)

abbrev office (t : Terrain l y) (j : ℕ) :=
  r.k.table (fun _ => t.venue.tag j)

abbrev desk (t : Terrain l y) (j : ℕ) (c : Face) :=
  (r.office t j).plain c (t.sched.paint c)

/-- Hired in the given census. -/
structure Hired (r : Sash g l floor) (s : Census) : Prop where
  accepted : r.Accepted s
  worthy {z} :
    (g.ribbon (l.twilight floor)).Fits z →
      (r.k.table z).Worthy (s.emblem l)
  ready : r.A.WTReady

variable {b : Album x U}

abbrev photo (a : b.Snap) (j : ℕ) (c : Face) : a.Photo :=
  a.plain j c (r.office a.t j)

omit [GenericKit] in
lemma Hired.active {r : Sash g l floor} {s : Census} (h : r.Hired s)
    {t : Terrain l y} {j : ℕ} {c : Face} (holds : r.Holds t j c)
    (fit : t.Fits c) :
    (r.desk t j c).Active (s.emblem l) t j :=
  (h.worthy holds.fits).active_plain (g.slot_ordinary _) holds.slots fit.legal <| by
    rw [Venue.quake,holds.shape]

variable [Serre.Available.{0}]

open AG

variable [BM (Space (l.roster Unit).k)] [WTProgram (l.roster Unit)]
    (z : g.HolderClass l) (n : Seal.Mode) (o : x.Slot H)

/-- Earnings against a holder class. -/
abbrev earning (a : b.Snap) (j : ℕ) (c : Face) :=
  ((r.photo a j c).bounty n).income () (g.clock.totalDim / 2) 0 z

open Classical in
/-- Year-end tariff (no constraints on the other slots).
Theorems about it require unary visible face with the right shape,
and width at least one; defaults otherwise need not be meaningful. -/
def honor : P.film.Tariff (bareDepot K n) where
  fee c f t W :=
    if h : 1 ≤ W then
      r.earning z n (o.stop h t (P.film.pad f t))
        (epsilon (fun j => c.slots = {j})) c
    else 0

open Classical in
lemma honor_fee (t : Terrain l y) {c : Face} {j}
    (hs : c.slots = {j}) (f : Face) {W} (h : 1 ≤ W) :
    (r.honor z n o).fee c f t W =
      r.earning z n (o.stop h t (P.film.pad f t)) j c := by
  have e : c.slots = {epsilon (fun j => c.slots = {j})} :=
    epsilon_spec (p := fun j => c.slots = {j}) ⟨_,hs⟩
  unfold honor
  dsimp only
  rw [dite_eq_left h, Finset.singleton_inj.mp (e.symm.trans hs)]

end Sash
end OAI.NumberTheory.Langlands.ArithmeticShtukas
