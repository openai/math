module

public import OAI.NumberTheory.Langlands.BlochKato.World.Booth.SailTip
public import OAI.NumberTheory.Langlands.BlochKato.World.Booth.CupSalt
public import OAI.NumberTheory.Langlands.BlochKato.World.Booth.KeelPair
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.PrizeLaw

/-!
# Reading a fare from both sides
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

open PairProbe _root_.Filter _root_.Topology

variable [LMS.CompletionTheory.{0}]

structure Fare (b : W.Booth T) (i : Bool) (p : T.Bad) where
  u : Set Wire
  d : ℝ
  model : b.F.Model
  film : J → Cut W.fresh.space
  y : (W.locality p.val).Lat W.mega.hub
  path : b.Journey i p u d model film y
  z : W.Visit p.val
  pt : Arith.Place.Lat.pt («A» := W.mega.hubRow) y = z.pt

variable {b : W.Booth T} {i : Bool} {p : T.Bad}

namespace Fare

variable (f : b.Fare i p)

def keel : b.Keel i :=
  ⟨f.u,f.d,_,f.model,f.film,f.path.toFilmPath⟩

def cup : Cup b.F i p :=
  ⟨f.model,_,f.path.cube⟩

theorem nonneg : 0 ≤ f.d := f.keel.nonneg

theorem visit : b.Visits i p f.model f.z := ⟨_,_,_,_,f.path,f.pt⟩

variable {S : b.Sail i} {H : b.Keel i}
  [LMS.JTheory.{0}] [b.F.Sound] [AxisAPI]
  (sh : b.ShadowLaw)

variable [BasicAPI] (law : Motif.Law W.stage 0)
include sh law

theorem overlap {q} (a : S.Above q.2 q.1.chart)
    (g : b.Receipt i q (S.model ⊓ H.model) (S.plate H q))
    (v : Sky f.u f.d (q.2.chart : J)) :
    S.overlap H f.keel q - (W.tip _ f.z (S.sail q.1.chart) + f.keel.weight * S.aim) ∈
      Set.Icc 0 (S.overlap H (b.brine i p f.nonneg) q - f.d * S.aim) := by
  have n : f.d < q.2.size := (sky_pack_iff.mp v).2
  obtain ⟨label,r⟩ := f.path.label v le_rfl n
  have mark := (a.vault p.val f.d).mono le_sup_left g.flat
  have s := (Sail.has a.horiz).2
  have e := Sail.size law a.horiz
  rw [parent] at mark s e
  simp [Ivl.size] at e
  have cap := f.keel.le v
  rw [Chart.dawn, Chart.reindex_chart] at cap
  have o := label.overlap (parent_direct a.ne)
    (q.1.apart_axis (apart_wire_wire.mpr a.ne)).symm sh n r
    (f.path.toFilmPath.high_in v) cap s mark
  have w : rk f.y = f.keel.weight := f.path.rank
  rw [tip, ← f.pt, Mega.margin_pt, e, w, sub_add_cancel,
    Sail.overlap, Sail.overlap]
  have br : (b.brine i p f.nonneg).high q.2.chart =
      b.ambient.solid p.val f.d q.2.chart := by
    rw [brine, Keel.high_line, Chart.dawn, Chart.reindex_chart]; rfl
  rw [e,Cut.tensor_comm (Cut.axis _), ← br, inf_comm (S.plate _ _)] at o
  exact o
variable [W.slots.DetectionLaws] [W.stage.slots.DetectionLaws]
  [W.stage.slots.ArrowLaws]
variable [E.Regular] [Mega.HaveCross]

theorem overlap_limit
    (salt : Tendsto (S.overlap H (b.brine i p f.nonneg)) net (𝓝 (f.d * S.aim)))
    {Q} (q : S.Ok Q) (d : Apart f.z Q.wire) :
    Tendsto (S.overlap H f.keel) net
      (𝓝 (W.tip _ f.z (S.sail Q) + f.keel.weight * S.aim)) := by
  let c := W.tip _ f.z (S.sail Q) + f.keel.weight * S.aim
  obtain ⟨u,l,t,_⟩ := apart_wire.mp d
  have h : ∀ᶠ j in net, S.overlap H f.keel j ∈
      Set.Icc c (S.overlap H (b.brine i p f.nonneg) j - f.d * S.aim + c) := by
    have r : ∀ᶠ j in net, Apart f.z j.1.wire ∧ Sky f.u f.d (j.2.chart : J) := by
      apply test.mpr
      filter_upwards [Pack.fresh_outward l] with _ a
      exact (outward_sky f.path.near f.d).mono fun _ v => ⟨apart_wire.mpr ⟨_,l,t,a⟩,v⟩
    filter_upwards [r,S.net_above,S.plate_test H] with j k a g
    have o := f.overlap sh law a g k.2
    rw [Sail.run_tip law sh a.horiz q k.1 d] at o
    exact ⟨sub_nonneg.mp o.1, sub_le_iff_le_add.mp o.2⟩
  have v := (salt.sub_const (f.d * S.aim)).add_const c
  rw [sub_self, zero_add] at v
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds v
    (h.mono fun _ a => a.1) (h.mono fun _ a => a.2)

end Fare
end World.Booth
end OAI.NumberTheory.Langlands.BlochKato
