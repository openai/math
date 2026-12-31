module

public import OAI.NumberTheory.Langlands.BlochKato.Descent.Ledger
public import OAI.NumberTheory.Langlands.BlochKato.Descent.PairProbe.LedgerFlow
public import OAI.NumberTheory.Langlands.BlochKato.World.Booth.KeelBundle
public import OAI.NumberTheory.Langlands.BlochKato.World.Booth.SailSquare
public import OAI.NumberTheory.Langlands.BlochKato.World.Booth.Cart

/-!
# Square asymptotic with remote cups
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

structure Manifest (S : b.Sail i) (x : Cloth G W.Ext ι)
    (Y : Trayful b.F (!i)) : Prop where
  cloth : x.Backed T
  stitch : S.l = x.stitches
  carries : S.H.Carries Y

namespace Manifest

open Analysis.Langlands

variable [b.F.Sound] [BasicAPI] [AxisAPI] [RRAPI] [OrdinaryAPI] [Scope.RoomAPI]
  [Fintype T.Bad] (h : Heat W.Ext) (mtr : (b.cart h).Meter)

variable {x : Cloth (C.G k) W.Ext ι} {Y : Trayful b.F (!i)}
  (sM : S.Manifest x Y)

include sM mtr

theorem course (Z : Trayful b.F i) {L}
    (glb : ∀ M, M ≤ L ↔ M ≤ S.model ∧ ∀ p, M ≤ (Z p).model) :
    let u := S.m.mean.H + Y.weight
    let v := S.drift + Z.weight
    Measures (see i L) v u
      (T.score.Q S.l.mean - x.bill (b.cart h) (post Z.notes Y.notes) - v * u) := by
  have top : b.exhibit S.l ≤ b.F.free := S.l.le_free ..
  have g : ∀ M, M ≤ L ↔ M ≤ b.exhibit x.stitches ∧
      ∀ j p, M ≤ (fill Z Y j p).model := by
    intro M
    rw [glb, model, le_inf_iff, sM.carries, ← sM.stitch]
    constructor
    · rintro ⟨⟨a,_,y⟩,z⟩
      refine ⟨a,fun j => ?_⟩
      have d : j = i ∨ j = (!i) := by cases i <;> cases j <;> simp
      rcases d with rfl|rfl
      · rwa [fill_self]
      · rwa [fill_other]
    · rintro ⟨a,o⟩
      exact ⟨⟨a,a.trans top, by simpa using o (!i)⟩, by simpa using o i⟩
  obtain ⟨adm,d,q⟩ := Cloth.ledger mtr sM.cloth _ g i
  let a := (fill Z Y).account x.stitches.mean
  intro u v
  have vert : a i = v := by
    dsimp [a,v,Goblets.account,drift,m]
    rw [sM.stitch, fill_self, Stitches.motif_mean]
    cases i <;> simp [Stitch.turn, Age.checkLinear]
  have hor : a (!i) = u := by
    dsimp [a,u,Goblets.account,m]
    rw [sM.stitch, fill_other, Stitches.motif_mean]
    cases i <;> simp [Stitch.turn, Age.checkLinear]
  have f := from_chi i adm.finite d
  dsimp only [a] at vert hor
  rw [q,vert,hor,fill_self,fill_other] at f
  rw [sM.stitch]
  convert f using 1
  ring

end Manifest
end Sail
end World.Booth
end OAI.NumberTheory.Langlands.BlochKato
