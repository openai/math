module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Ketch.Milk
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Icarus.Atlas.Cargo

/-!
# Milk as cargo

Build Icarus cargo from milk at the incoming station and a passive hatch.
In particular the marker test works for arbitrary passive reel lifts,
not just those given pointwise by the hatch.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Ketch

open LatticeModifications Filter Icarus Display WireSys RX
open scoped Ac

variable [Wires.ExtensionKit.{0, 0}] [Serre.Available.{0}] [Brew] [Blend]
variable [GenericKit.{0}]
variable {F : Type} [Field F] [NumberField F] {B : Backdrop} [QLinear B.N]
variable {I J : Type} {U : UFrame I} {V : UFrame J}
variable (x : Atlas F B U V) (G : WireSys B.N)

/-- Hatch for every stage Angle year. -/
abbrev Hold := (j : J) → Hatch x.t G (x.band j)

/-- Connection to passive cuts at an old Year. -/
structure Bill (i : I) where
  r : (B.script x.S G).Record
  sticker : G.op.Spec (x.old.sys i)

variable {x G} {i : I}

namespace Bill

variable (b : Bill x G i)

abbrev tin : Tin G (x.old.sys i) where
  seed := Carrier.safe (x.old.actor i) (x.old.view i)
  sticker z := b.sticker.sp (G.toOp _ z)

structure Valid : Prop where
  tray : b.r.tray = x.old.tray i
  imprint : Imprint (x := x.old.actor i) (x.old.view i) (x.old.recs i) b.r b.sticker

end Bill

namespace Hold

variable (h : Hold x G)

abbrev cups (j : J) : Cup x.t G :=
  ⟨x.band j, (x.z j).z, x.weight j, (x.z j).h₁, h j⟩

abbrev streams (k : x.Voyages) (i) : Streams h.cups (x.old.sys i) :=
  fun e => (k e).twist i

/-- Milk through the ensuing years. -/
def Loaded (k : x.Voyages) (b : Bill x G i) : Prop :=
  ∃ m : Milk h.cups (x.old.sys i), m.Supply x.valid (x.b.over i) b.tin (h.streams k i)

/-- Passive junctions through the ensuing years. -/
abbrev Belay (x : Atlas F B U V) (G : WireSys B.N) :=
  (C : Cabin) → G.Junction (x.passive C)

/-- State the passive play hypothesis directly as `Tender.reel.On`. -/
structure Secure (i : I) (r : (B.script x.S G).Record) (n : x.Fleet) (κ : Belay x G) :
    Prop where
  valid (C) : (κ C).Valid (x.b.over i)
  tracks (C) {X} (z : G.pred X) : (κ C).rel z (fun j => (h j C).sp z)
  plays (C) :
    (Tender.reel x.S (κ C)).On r.tray.sigils r.plan (n C).plan

/-- Secure passive data and milk lifts give an open store for Icarus.
In particular the marked sticker comparison required through arbitrary
junction lifts follows from the through-hatch milk marker comparison:
those lifts and hatch lifts are identified after reading, by the junction
property and continuity. -/
theorem opens {n : x.Fleet} {k : x.Voyages} {b : Bill x G i} {κ : Belay x G}
    (gb : b.Valid) (p : h.Secure i b.r n κ) (u : h.Loaded k b) :
    ∃ s : x.Store i, Atlas.Open k n s := by
  obtain ⟨m, s⟩ := u
  let a : x.Store i := {
    W := G
    r := b.r
    sticker := b.sticker
    κ := κ
    lift z C j := m.pour C z j
  }
  refine ⟨a, gb.tray, gb.imprint, p.valid, p.plays,
    fun z f C => s.seed C z f,
    fun z _ _ r => s.recore _ _ r z,
    fun e C t g => ?_⟩
  obtain ⟨θ, w⟩ := s.hears C e t g
  refine ⟨θ, w.valid, w.lift, ?_, fun ep => w.epic ep⟩
  intro X z v r
  let y : G.pred X.unop := z
  let v₀ (j) : (x.passive C j).op.pred X := (h j C).sp y
  have r₀ : (κ C).op.rel z v₀ := p.tracks C y
  let special j := (x.tailor C j).special (x.weight j)
  let push j := (x.wash e t j).comp (special j)
  have z₀ : θ.rel (b.sticker.sp z) (fun j => (push j).sp (v₀ j)) := w.mark y
  change θ.rel (b.sticker.sp z) (fun j => (push j).sp (v j))
  exact w.valid.close z₀ (tendsto_of_tendsto_of_tendsto_of_le_of_le
    tendsto_const_nhds ((p.valid C).op.same r₀ r)
    (fun _ => dist_nonneg) (fun j => (push j).dist_sp_le ..))

end Hold

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Ketch
