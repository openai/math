module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Telemetry.Ephemeris
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Regional.Landfall

/-!
# Booked skies

We use a very strict primary pass, with zero drift.
Will book uniformly at all growing stations in R, using exactly
the limit of near climates, including for angles along landfalls.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Telemetry
open ArithmeticIntersections Arith FundamentalCurve LatticeModifications GlobalLanglandsGroup Couture _root_.Filter _root_.Topology

variable {F : Type} [Field F] [NumberField F] {g : Config F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  [Serre.Available.{0}] [Brew] [Blend] [VelocityKit.{0}] [Reamp.{0}]
  {W : Hanger g}
variable {I J : Type} {U : UFrame I} {V : UFrame J}


open Supply Emission Anchor Regional

namespace Preamble
variable (α : Preamble W)

abbrev Sky := AlleyTerrain α.l

abbrev near (x : α.Glow I) := (x.visit.hover (x.pal α.b) α.l).base

abbrev Cloud (U : UFrame I) (x : α.Glow I) (t : α.Sky) :=
  Terrain.Fits α.b.union t ∧ Terrain.Climate U α.b.union (α.near x) t


variable {α} {x : α.Glow I}

omit [VelocityKit] [Reamp] in
lemma Cloud.synch {N} {t : α.Sky} (c : α.Cloud U x t)
    (late : x.Late U N) {n} (hn : n ∈ α.b.union.slots) :
    TagSynch (α.depth N) (t.venue.tag n) (g.lids α.q.p) :=
  synch_of_limit (c.2.venue _ hn) late.synch

end Preamble

variable {α : Preamble W} {L : Type}

namespace Hop
variable {b : Hop α U}

lemma OK.landfall (h : b.OK) :
    Landfall α.glade (α.b.both _) b.f b.x.k b.h b.x.land (b.x.pal α.b) where
  fresh := h.illumination.fresh
  near := h.illumination.near_drives
  ref := h.illumination.good.ref
  folds := (b.x.fold _).trans (by rfl)

lemma OK.probe (h : b.OK) :
    probeTerrain α.l (α.b.both _) b.f b.x.k = α.near b.x :=
  h.landfall.terrain _

end Hop

namespace Sweep
variable {s : Sweep α U V} {N : ℕ}

/-- All rows visit the same appointment exactly. -/
lemma OK.visit (h : s.OK N) (i : I) :
    (s.y i).visit = s.x.visit.map (fun j => ⟨i,j⟩) :=
  LongVisit.ext rfl (funext fun j => congrArg (· ∘ α.s.pack) ((h.reads i).k j))

lemma OK.palette (h : s.OK N) (i : I) :
    (s.y i).pal α.b = (s.x.pal α.b).reindex (fun j => ⟨i,j⟩) :=
  _root_.OAI.NumberTheory.Langlands.LatticeModifications.Ramp.ext rfl (funext ((h.reads i).palette s.x α.b))

lemma OK.near (h : s.OK N) (i : I) :
    α.near (s.y i) = (α.near s.x) ∘ (fun j => ⟨i,j⟩) := by
  unfold Preamble.near
  rw [h.visit, h.palette]
  rfl

end Sweep

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Telemetry
