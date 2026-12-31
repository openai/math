module

public import OAI.NumberTheory.Langlands.BlochKato.World.Booth.Bill
public import OAI.NumberTheory.Langlands.BlochKato.Descent.Tinder.LoomFire
public import OAI.NumberTheory.Langlands.BlochKato.World.Withdraw
import OAI.NumberTheory.Langlands.BlochKato.Take
import OAI.NumberTheory.Langlands.BlochKato.Stitches.LiftTri

/-!
# A sail viewed from the square
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato

namespace World.Booth

open scoped Pointwise
open Descent Section Fam

open ArithmeticIntersections Packet Mark Section

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  {C : Reel K} {k : ℕ} {B E : Base} {r : Arith.Reversal B.R E.R}
  {s : Stock E.R} {W : World C k B E r s} [HaveMarker]
  {T : Surface (C.G k)}

local notation "G" => C.G k
local notation "A" => W.stage.slots
local notation "J" => Chart G Early

namespace Sail

variable {b : W.Booth T} {i : Bool} {S : b.Sail i}
  {P Q : Chart (C.G k) Early}

open Square

def model (S : b.Sail i) := b.exhibit S.l ⊓ S.H.model

private theorem exhibit_bill (p : P.wire ∉ S.u) (q : Q.wire ∉ S.u)
    (n : P.wire ≠ Q.wire) :
    b.Bill i P Q (b.exhibit S.l) (S.m.tri A P.dawn Q.dawn) where
  ne := n
  low := by rw [← val_free, ← Model.le_def]; exact S.l.le_free ..
  witness R e f := by
    subst P Q
    have d : Disjoint R.wires S.u := by
      rw [Set.disjoint_left]
      rintro _ ⟨j,rfl⟩
      cases i <;> cases j <;> assumption
    refine ⟨FilmPath.apart p q S.near (S.based.model _ _), ?_⟩
    rw [exhibit, S.valid.eval _ _ (stitchFacts _) S.near d S.based (!i), Bool.not_not]
    exact S.l.tri_map_lift W.fresh.emb W.map_slots b.stagePayload.toGenerated
      Subtype.val_injective n _
structure Above (S : b.Sail i) (P : Pack) (Q : J) : Prop where
  vert : Sky S.u 0 (P.chart : J)
  horiz : S.Ok Q
  ne : P.wire ≠ Q.wire

namespace Above

variable {P : Pack} (e : S.Above P Q)
include e

theorem bill : b.Bill i P.chart Q S.model (S.square P Q) := by
  have x := exhibit_bill e.vert.1 e.horiz.1 e.ne
  have y := (S.H.bill (backs e.horiz) (FilmPath.restrict S.sub le_rfl e.vert)
    e.ne.symm).turn
  rw [Bool.not_not] at y
  have h := x.inf y
  rw [Ivl.cyl_eq (S.H.has (backs e.horiz)), Cut.tensor_comm, Chart.dawn,
    Chart.reindex_chart] at h
  have l : ((A).obj P.chart).lo = ⊥ := by rw [b.stagePayload.mds.obj_chart]; rfl
  simpa [model, square, Motif.square, l] using h

theorem tinder : Tinder A 0 P (S.square P Q) (S.sail Q) := by
  apply Tinder.motif b.stagePayload.mobile b.stagePayload.mds S.m S.requests.fits
    S.requests.partition _ Q.dawn e.ne
  · exact apart_wire.mpr ⟨_, S.near.insert Q.wire, (encloses e.horiz).support,
      not_or.mpr ⟨e.ne,e.vert.1⟩⟩
  · exact fun a b => apart_wire.mpr ⟨_, S.near, S.requests.based a b,e.vert.1⟩

end Above
end Sail
end World.Booth
end OAI.NumberTheory.Langlands.BlochKato
