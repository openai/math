module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley.Ink
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Camera.Issuance

/-!
# Plain snapshot and receipt
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate

open _root_.CategoryTheory DG
open LatticeModifications Supply Galley Camera Replay
open scoped Ac

variable {K : Ac.{0}} [Tensor K] {S : Store.{0}} {I : Type} {U : UFrame I}
  [Serre.Available.{0}] {x : Brine K S U} {z : Galley.Bow x}
  {F : Face} {L : Layout S}
variable [Db.Law] {σ : Type} [Fintype σ] {d : σ → ℕ} {G : Sweep.Grid}

set_option backward.isDefEq.respectTransparency.types false in
/-- Pixel samples. Ink is required to be isomorphism for *all* passive wires. -/
structure Snapshot (G : Sweep.Grid) (b : Dock z F L) (ap : Aperture z F d) where
  pixel : ℚ → Probe.Line ℚ d
  y : z.Y F L
  iso (u : Pixel G) (X) : IsIso (ap.ink b 1 y X (pixel u))

abbrev feeTint (x : Brine K S U) : Tint x.Ws x.C.Obj :=
  ⟨Brine.wearing,Brine.dye,Brine.dye_aid,Brine.dye_seq,Brine.dye_add⟩

namespace Snapshot

variable {b : Dock z F L} {ap : Aperture z F d} (s : Snapshot G b ap)

abbrev source (X : x.Spool) := b.cell s.y X
abbrev meter := s.source (tUnit x.Spool)
abbrev page (u) := ap.page s.y (s.pixel u)
abbrev fee (u) := ap.snapshot b 1 (s.pixel u)

@[instance_reducible]
def load (u : Pixel G) (X) : Brine.wearing (X ⊗ₒ s.page u) ≅ (s.fee u).obj (s.source X) :=
  @asIso _ _ _ _ _ (s.iso u X)

@[instance_reducible] def lettering (u : Pixel G) : Brine.wearing (s.page u) ≅ (s.fee u).obj s.meter :=
  let f := x.Ws.F.map (tLUnit (s.page u)).inv
  have : IsIso (Brine.dye f) := Brine.dye_isIso (x.Ws.F.map_isIso (tLUnit _).inv_isIso)
  asIso (Brine.dye f) ≪≫ s.load u _


abbrev stamp (X) (u : Pixel G) : Stamp x.Ws X b.D.Obj x.C.Obj s.meter (s.source X) where
  y := s.page u
  fee := s.fee u
  t := feeTint x
  iy := s.lettering u
  iload := s.load u X

abbrev receipt (X : x.Spool) (dst : b.D.Obj) {M : Type}
    (cash : M → (s.source X ⟶ dst)) : Receipt G x.Ws X M b.D.Obj x.C.Obj where
  meter := s.meter
  src := s.source X
  dst := dst
  cash := cash
  stamp := s.stamp X

end Snapshot

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate
