module

public import OAI.NumberTheory.Langlands.BlochKato.World.Booth.Keel
public import OAI.NumberTheory.Langlands.BlochKato.AtomLift
import OAI.NumberTheory.Langlands.BlochKato.World.HighFlat
import OAI.NumberTheory.Langlands.BlochKato.Convolution.Generated.SailGen

/-!
# Supported shape for D6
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

structure Sail (b : W.Booth T) (i : Bool) where
  H : b.Keel (!i)
  l : Stitches G W.Ext
  u : Set Wire
  sub : H.u ⊆ u
  valid : l.Valid
  near : Local u
  based : l.Based u

namespace Sail

open Analysis.Langlands

variable {b : W.Booth T} {i : Bool} (S : b.Sail i)

abbrev m := S.l.motif (Square.atomUp W.fresh.emb) (!i)

def d := S.H.d + S.m.cap.H

abbrev aim := S.m.mean.H + S.H.weight

abbrev drift := S.m.mean.V

def sail (Q : J) := S.m.slot A 0 Q.dawn ⊔ S.H.high Q

def square (P : Pack) (Q : J) := S.m.square A P.chart Q.dawn (S.H.high Q)

theorem requests : S.m.Requests W.stage 0 S.u where
  fits := S.valid.fits ..
  partition := S.l.motif_partition _ _
  local_ := S.near
  based := S.based.motif _ _
  clear j k := by
    change (W.stage.gauge 0).Flat (Cut.place _ (W.fresh.emb _))
    rw [← Cut.map_place]
    exact W.high_flat _

theorem hd : S.H.d ≤ S.d :=
  le_add_of_nonneg_right (Age.H_nonneg S.requests.fits.cap_nonneg)

theorem nonneg : 0 ≤ S.d := S.H.nonneg.trans S.hd

abbrev Ok (Q : J) := Sky S.u S.d Q

theorem sum_cap : S.H.cap.deg + S.m.cap.H ≤ S.d := by
  unfold d
  gcongr
  exact S.H.deg

variable {S} {Q : Chart (C.G k) Early}

theorem backs (q : S.Ok Q) : Sky S.H.u S.H.d Q := FilmPath.restrict S.sub S.hd q

theorem encloses (q : S.Ok Q) :
    S.m.Enclosure W.stage 0 S.u Q.dawn (S.H.high Q) S.H.cap where
  fresh := Q.fresh_dawn
  apart := q.1
  has := S.H.has (backs q)
  below := S.H.le (backs q)
  cap_clear := S.H.clear
  fits := by rw [Chart.dawn, Chart.width_reindex]; exact S.sum_cap.trans_lt q.2
  support := (S.H.supports (backs q)).mono (Set.insert_subset_insert S.sub)
  null := W.high_flat _

theorem gen {Q'} (q : S.Ok Q) (r : S.Ok Q') :
    Convolution.Generated A S.u Q.dawn Q'.dawn (S.sail Q) (S.sail Q') :=
  (Convolution.Generated.motif S.requests.partition S.requests.based _ _ _ _).sup
    ((S.H.gen (backs q) (backs r)).mono S.sub)

theorem has (q : S.Ok Q) : ((A).obj Q.dawn).Has (S.sail Q) :=
  ((gen q q).fst b.stagePayload.toSeams).has

theorem supports (q : S.Ok Q) : Supports (insert Q.wire S.u) (S.sail Q) :=
  ((gen q q).fst b.stagePayload.toSeams).supports

abbrev fee (S : b.Sail i) (Q : J) := S.m.fee W.stage 0 Q.dawn (S.H.high Q)

variable (law : Motif.Law W.stage 0)
include law

theorem finite (q : S.Ok Q) : (W.stage.gauge 0).cut (S.sail Q) < ⊤ :=
  (law.expansion S.requests (encloses q)).finite

variable [b.F.Sound] [AxisAPI]

theorem size (q : S.Ok Q) : ((A).obj Q.dawn).size (S.sail Q) = S.aim :=
  (law.expansion S.requests (encloses q)).rank_slot.trans (by rw [S.H.size (backs q)])

open _root_.Filter _root_.Topology

theorem expand (q : S.Ok Q) :
    Tendsto (fun P : Pack => ((A).box P.chart Q.dawn).size (S.square P Q) - P.size * S.aim)
      (Motif.wide S.u Q.dawn) (𝓝 (S.fee Q)) := by
  rw [aim, ← S.H.size (backs q)]
  exact (law.expansion S.requests (encloses q)).tendsto

end Sail
end World.Booth
end OAI.NumberTheory.Langlands.BlochKato
