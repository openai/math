module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FastAdd
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.WavePacket

/-!
# Stockroom

Inventory for the wave solve.

* regular tape respecting the additional low-degree budgets;
* a broader stock with no such budget restrictions, kept through
  a high cap, allowing the final restoration operations;
* wardrobe for individual hard edits. Its level-one task is
  supported near the central station on a belt, and made of
  nonempty modes there.

All are joint over controller slots. They admit work-supported
packets and their contents all pass acoustic checks. In particular
the broader stock is *still* dormant in the physical E sector
in the quiet zone.

-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Wave

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc T.Glide Spool
open scoped Matrix FastAdd

variable [Request] [Design] [Forecast] [Zoom]

open Pict Fees

variable (b : House) (u : Fan.Ash b.active) (f : Gateway)

/-- The low slate. -/
abbrev Slipway := Slate (b.frame .emit) b.blank (Artist f) (Fin 2)

abbrev entry : TLine := fun k => u.wind.metric (Pict.sky k)
abbrev clean := b.clean .emit (entry b u)

abbrev high : ℕ := b.c.m.v 241.44
abbrev houseSize : ℕ := b.c.m.v 241.35
abbrev Shelf := Cloth Unit (Fin 2)

structure Equipped : Prop extends Dusk b u where
  blank_cue : b.blank.air.cue ⊆ b.active.air.cue

structure Store (P : Shelf) : Prop where
  bank : b.active.air.Bank lens (high b) P
  hook : Hook (b.frame .emit) P
  bed : Taped P (tick (houseSize b)) (clean b u)
  stock_air {d F} : d.size ≤ high b → P d F →
    Lifts (F ()) ∧ Sweep.Air f d.size (F ())
  patch {d F} : d.size ≤ high b → Patch f d.size (F ()) → P d F

def Taxed {σ : Type} [Finite σ] (d : Index f.c σ) (F : Sweep.Score) : Prop :=
  ∀ t, f.road.Extra (fun ℓ _ x => Chance.fog (x 2) f.c.emit.width →
    f.road.Pays (letters d) (load d) (traces d) ℓ (x 2)) (Sweep.slice F t)

structure Profile (q : Slipway b f) : Prop where
  stat : q.stat = .stat
  cost : q.cost = bill b.z.year b.blank.txn
  quiet (d : RowID b f) (t t' θ θ' a) :
    q.base d (pack t θ a) = q.base d (pack t' θ' a)
  basis_stat :
    q.base (token .stat) = b.set .emit (entry b u) - venue b.blank
  basis_other {d} :
    d ≠ 0 → d ≠ token .stat → (∀ n, d ≠ token (.income n)) → q.base d = 0
  admit {d F} : d.size ≤ b.blank.cap →
    Weft f (payload d) (F ()) →
    (∀ k, Function.support (fun X => F () (k, X)) ⊆ f.c.emit.work) →
    Taxed f d (F ()) → q.tape d F
  air {d F} : d.size ≤ b.blank.cap → q.tape d F →
    Lifts (F ()) ∧ Sweep.Air f (payload d) (F ()) ∧ Taxed f d (F ())

structure Stores (q : Slipway b f) (P : Shelf) : Prop
    extends Store b u f P, Profile b u f q where
  plan : b.Plan .emit (entry b u) q
  broad {d F} : d.size ≤ b.blank.cap → q.tape d F → P (tick (payload d)) F

structure Belt (U : Set K4) : Prop where
  work : U ⊆ f.c.emit.work
  box {v} : v ∈ f.c.b.pocketBand → f.c.b.pocketChart v ∈ U →
    v ∈ f.c.box ∧ f.c.d.Ap f.c.b 505 (v 3)
  stable {v v'} :
    v ∈ f.c.box → v' ∈ f.c.box → Price (0.9 * f.c.ω) (v' - v) →
    f.c.b.pocketChart v ∈ U → f.c.b.pocketChart v' ∈ U

structure Actor (n : ℕ) (U : Set K4) (F : Sweep.Score) : Prop extends Patch f n F where
  belt (k) : Function.support (fun X => F (k, X)) ⊆ U
  tight {v} : v ∈ f.c.box → ∀ t θ a,
    f.road.proj (Sweep.slice F t) 0 (f.road.point θ a v) = 0

structure Wardrobe : Prop where
  wide {U n F} : Belt f U → n ≤ f.c.wall → Actor f n U F → UniformZ b.c.F75 F
  own {U n} : Belt f U → n ≤ f.c.wall →
    ∃ P : Shelf, b.active.air.Sound lens Set.univ P ∧
      ∀ F, P (MI.basis ()) F ↔ Actor f n U (F ())

class Stockroom : Prop where
  stock {b : House} {u : Fan.Ash b.active} {f : Gateway} : Equipped b u → Compatible b u f → f.Usable →
    ∃ q P, Stores b u f q P
  wardrobe {b : House} {u : Fan.Ash b.active} {f : Gateway} : Equipped b u → Compatible b u f → f.Usable →
    Wardrobe b f

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Wave
