module

public import OAI.NumberTheory.Langlands.BlochKato.World.Booth.SailInsert
public import OAI.NumberTheory.Langlands.BlochKato.World.Booth.SailFare

/-!
# Fare voucher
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

open PairProbe _root_.Filter _root_.Topology

variable {ι : Type} [Fintype ι]

namespace Manifest

variable [b.F.Sound] [BasicAPI] [AxisAPI] [RRAPI] [OrdinaryAPI] [Scope.RoomAPI]
  [Fintype T.Bad] (h : Heat W.Ext) (mtr : (b.cart h).Meter)

variable [W.slots.DetectionLaws] [W.stage.slots.DetectionLaws]
  [W.stage.slots.ArrowLaws]

variable {x : Cloth (C.G k) W.Ext ι} {Y : Trayful b.F (!i)}
  (sM : S.Manifest x Y)

open Classical

variable [LMS.CompletionTheory.{0}] [LMS.JTheory.{0}] [Mega.HaveCross] [E.Regular]
  (law : Motif.Law W.stage 0) (sh : b.ShadowLaw)

include sM mtr law sh

theorem more {Z : Trayful b.F i} {H : b.Keel i}
    (kH : H.Carries Z) {p : T.Bad} (e : Z p = b.emptyTray i p) (f : b.Fare i p)
    (q : S.Ok Q) (d : Apart f.z Q.wire) :
    x.bill (b.cart h) (post (Trayful.notes (Function.update Z p f.cup)) Y.notes) =
      x.bill (b.cart h) (post Z.notes Y.notes) + W.tip _ f.z (S.sail Q) := by
  have salt := sM.brine_overlap h mtr law kH e f.nonneg
  have g := tendsto_nhds_unique (sM.insert h mtr law kH e f.cup f.keel rfl)
    (f.overlap_limit sh law salt q d)
  linarith only [g]

variable [W.slots.DivisorAlgebra]

theorem rides (f : ∀ p, b.Fare i p) (q : S.Ok Q) (d : ∀ p, Apart (f p).z Q.wire) :
    x.bill (b.cart h) (post (fun p => (f p).cup.note) Y.notes) =
      x.bill (b.cart h) (post 0 Y.notes) +
        ∑ p, W.tip _ (f p).z (S.sail Q) := by
  let Z (s : Finset T.Bad) : Trayful b.F i :=
    fun p => if p ∈ s then (f p).cup else b.emptyTray i p
  have step (s : Finset T.Bad) :
      x.bill (b.cart h) (post (Z s).notes Y.notes) =
        x.bill (b.cart h) (post 0 Y.notes) + ∑ p ∈ s, W.tip _ (f p).z (S.sail Q) := by
    induction s using Finset.induction_on with
    | empty =>
      rw [show Z ∅ = b.emptyTray i by simp [Z]]
      simp
    | @insert p s n ih =>
      have g : ∀ j, ∃ H : b.Keel i, H.model = (Z s j).model := by
        intro j
        dsimp only [Z]
        split
        · exact ⟨(f j).keel,rfl⟩
        · exact ⟨Keel.blank ..,by simp⟩
      obtain ⟨H,a⟩ := Keel.bundle _ g
      have t : Z (Insert.insert p s) = Function.update (Z s) p (f p).cup := by
        funext j
        by_cases e : j = p
        · subst j; simp [Z]
        · simp [Z,e]
      rw [t,sM.more h mtr law sh a (by simp [Z,n]) _ q (d p),ih,Finset.sum_insert n]
      abel
  have t : (Z Finset.univ).notes = fun p => (f p).cup.note := by
    funext p
    simp [Z,Trayful.notes]
  simpa only [t] using step Finset.univ

end Manifest
end Sail
end World.Booth
end OAI.NumberTheory.Langlands.BlochKato
