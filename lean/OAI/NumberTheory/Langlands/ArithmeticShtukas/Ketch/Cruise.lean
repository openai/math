module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Ketch.Load
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Ketch.Row
public import OAI.NumberTheory.Langlands.LatticeModifications.VendorTicket
public import OAI.NumberTheory.Langlands.VendorAlign

/-!
# Cruises supply manifests

The actual moves are Costume tours except at the knot passage.
Here we connect their Lens sails to the load certificate via ticket pairs.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Ketch

open _root_.CategoryTheory DG LatticeModifications Emission PIT Filter
open scoped Ac

variable {K : Ac.{0}} [Tensor K] {I J : Type}

variable {E : Costumer K} {S : Theme I} {T : Theme J}
variable {U : UFrame I} {V : UFrame J}

variable {x : Deck E S U} {y : Deck E T V}
variable {b : U.Branch V}
variable {F : Supply.Face} {σ : Seal.Mode}

structure Cruise (x : Deck E S U) (_b : U.Branch V) (y : Deck E T V) where
  tour (i : I) : (x.actor i).Tour (x.view i) y.actor y.view

namespace Cruise

variable (c : Cruise x b y)

def helix : Helix x b y where
  twist i := (c.tour i).wind.junction

def Open : Prop := ∀ᶠ i in U.f, (c.tour i).Open (b.over i)

variable [Serre.Available.{0}]

def shift : Shift x.years b y.years where
  coil i := (c.tour i).coil (b.over i)

abbrev Fits := c.shift.calendar.Match x.recs y.recs

variable {c} (ho : c.Open) (hf : c.Fits)
include ho hf

theorem valid : c.helix.Valid where
  blow := ho.mono fun _ v => v.valid.junction
  trays := by
    filter_upwards [b.eventually_iff.mp hf.tray] with i h
    filter_upwards [h, b.back i] with j hj hj'
    subst i
    exact hj.symm

variable [TicketKit]

theorem manifests (F : Supply.Face) :
    Manifests (c.helix.manifest F) (c.shift.projector F x.recs y.recs) where
  single _ _ _ _ _ h := by
    filter_upwards [ho, hf.accepts, h] with i v hi hs
    exact ((v.printed.ticket _ _ hi).sail_iff ..).mp (hs hi)
  pairs _ _ _ _ _ _ _ k h := by
    filter_upwards [ho, hf.accepts, k, h] with i v hi hp hs
    exact (v.printed.ticket _ _ hi).pair (hp hi) (hs hi)

variable {G : (x.venue σ F).C ⟶ (y.venue σ F).C} {r : ℝ}

abbrev Emits (c : Cruise x b y) (r : ℝ) (G : (x.venue σ F).C ⟶ (y.venue σ F).C) :=
  (c.shift.projector F x.recs y.recs).Emits σ (x.years.screen U F x.recs)
    (y.years.screen V F y.recs) r G

theorem floats (h : c.Emits r G) : c.helix.Floats σ F G where
  valid := valid ho hf
  wears := h.carries.map (Wears.ofCarry (manifests ho hf F))

theorem pulls (h : c.Emits r G) (hs : (c.shift.projector F x.recs y.recs).Shares) :
    c.helix.Pulls σ F G where
  valid := valid ho hf
  tacks := h.carries.map fun a => Tacks.ofCarry (manifests ho hf F) a hs

end Cruise

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Ketch
