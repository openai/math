module

public import OAI.NumberTheory.Langlands.BlochKato.World.Booth.Sail
public import OAI.NumberTheory.Langlands.BlochKato.World.Booth.KeelLine
public import OAI.NumberTheory.Langlands.CellFrame.FrameSplit
public import OAI.NumberTheory.Langlands.BlochKato.Motif.SlotCap
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.MobilePP.MobileAction
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.CutRect

/-!
# Blank scalar cap sail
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

open Analysis.Langlands

variable {b : W.Booth T} {i : Bool} {S : b.Sail i}
  {P Q : Chart (C.G k) Early}

def plain (W : World C k B E r s) (i : Bool) (f : Age G) :
    Stitches G W.Ext where
  ι := Unit
  pin _ := {
    I := Unit
    frame := CellFrame.oneCell
    cap := Stitch.turn (!i) f
    f := fun _ => Stitch.turn (!i) f }

omit [HaveMarker] in
theorem plain_based {f} : (plain W i f).Based ∅ := by
  intro _ v g _
  classical
  change g • (if () ∈ v then (⊤ : W.Ext) else ⊥) = if () ∈ v then ⊤ else ⊥
  split
  · change g • (⊥ : W.fresh.space.pred Mat.one) = ⊥
    simp
  · change g • (⊤ : W.fresh.space.pred Mat.one) = ⊤
    simp

omit [HaveMarker] in
theorem plain_valid {f} (n : 0 ≤ f) (c : f.Compact) : (plain W i f).Valid where
  pins _ := {
    nonneg := Stitch.turn_nonneg _ n
    compact := Stitch.turn_compact _ c
    age_nonneg := fun _ => Stitch.turn_nonneg _ n
    age_le := fun _ => le_rfl }
  disjoint := by rintro ⟨⟩ ⟨⟩ k; exact False.elim (k rfl)

variable (S) [b.F.Sound] [BasicAPI] [AxisAPI]

def hood : b.Sail i where
  H := Keel.line b (!i) S.H.path.nonneg
  l := plain W i S.m.cap
  u := ∅
  sub := le_rfl
  valid := plain_valid S.requests.fits.cap_nonneg S.requests.fits.cap_compact
  near := Local.empty
  based := plain_based

set_option backward.isDefEq.respectTransparency.types false in
theorem hood_cap : S.hood.m.cap = S.m.cap := by
  rw [m, Stitches.motif_cap]
  cases i <;> simp [hood, plain, Stitches.cap]

theorem hood_d : S.hood.d ≤ S.d := by
  unfold d
  rw [hood_cap]
  exact add_le_add_left S.H.path.small _

variable {S}

theorem hood_ok (p : S.Ok P) : S.hood.Ok P :=
  FilmPath.restrict (Set.empty_subset _) S.hood_d p

theorem hood_le (p : S.Ok P) : S.sail P ≤ S.hood.sail P := by
  have q := Motif.slot_le_cap 0 P.dawn b.stagePayload.mds S.requests.fits S.requests.partition
  unfold sail
  apply sup_le_sup (q.trans _)
  · rw [hood, Keel.high_line]
    exact S.H.le (backs p)
  have t := ((S.hood.m.slot_le_iff A 0 P.dawn _).mp le_rfl).2 () ()
  have h : (S.hood.m.lane ()).mark () = Cut.unit := by
    have k := (S.hood.requests.partition ()).cover
    change Finset.univ.sup (fun j : Unit => _) = _ at k
    simpa using k
  have e : (S.hood.m.lane ()).f () = S.m.cap := by
    change Stitch.turn (!i) (Stitch.turn (!i) S.m.cap) = _
    cases i <;> simp
  rwa [h, Cut.tensor_unit, e] at t

end Sail
end World.Booth
end OAI.NumberTheory.Langlands.BlochKato
