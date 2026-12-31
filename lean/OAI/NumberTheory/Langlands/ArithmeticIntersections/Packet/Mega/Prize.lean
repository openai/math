module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Mega.Window
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.LocalSystem

/-! # Pairing with a completed local point -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Mega

open Arith Place

variable [LMS.CompletionTheory.{0}]

theorem dense_pt {S : Arith} (v : S.Place) (A : Row S.B) :
    IsDenseInducing (Lat.pt (v := v) (A := A)) :=
  ⟨Lat.isUniformEmbedding_pt.isEmbedding.isInducing, v.denseRange_pt A⟩

variable {R : Arith} {W : Wires R} (M : Mega W) [M.Quality]
    {v : M.S.Place} (s : Specialization v) [s.Good]

/-- Uncentered local pairing on untyped cuts: extension of `J`. -/
@[expose] noncomputable def prize (z : v.system (M.hub.row M.quality.pos))
    (X : Cut M.space) : ℝ :=
  (dense_pt v _).extend (fun x => M.J s x X) z

/-- The centered pairing (subtracting just the scalar rank term). -/
@[expose] noncomputable def margin (z : v.system (M.hub.row M.quality.pos))
    (X : Cut M.space) : ℝ :=
  M.prize s z X - Ranked.rk z * X.rk

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Mega
