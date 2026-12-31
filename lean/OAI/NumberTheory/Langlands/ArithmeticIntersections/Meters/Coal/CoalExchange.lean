module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.SaveAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Coal.CoalMark

/-!
# Sensor involution independent of pricing choices
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

namespace Coal

open Measurements Epoch Filter Cuts Lineup Real
open scoped SG
variable {rawFog : UFrame ℕ} [RawFree rawFog]

variable {S T : Floor}

structure Exchanges (g : GA (S ⋄₉ T) (S ⋄₉ T)) : Prop where
  twice : g ≫₉ g = GA.id _
  send {p : ℕ} [Fact p.Prime] {N : Type} [Nontrivial N] [VerticalSystem] [TestAPI]
      [LocalScene.RecordIncrement]
      {e : Epoch p N} {C : Ac.{0}} [Tensor C] [Rows C] {L : LabelCat C Floor} [L.Law]
      {w : Stand L e} {k : w.film.price.Recovery} (sc : w.Scans k)
      {x} (hx : 0 ≤ x) :
    k.S.act (L.sensor.iso g) (stove w k S T 0 x) = stove w k S T x 0


section
variable {p : ℕ} [Fact p.Prime] {N : Type} {e : Epoch p N}

open ProbabilityTheory
variable {C : Ac.{0}} [Tensor C] [Rows C]
variable {L : LabelCat C Floor} [L.Law]
variable {w : Stand L e} {k : w.film.price.Recovery}

variable [Nontrivial N] [VerticalSystem] [TestAPI]
open Patchwork Specs

variable (sc : w.Scans k)
include sc

lemma Exchanges.back [LocalScene.RecordIncrement]
    {g : GA (S ⋄₉ T) (S ⋄₉ T)} (h : Exchanges g)
    {x} (hx : 0 ≤ x) :
    k.S.act (L.sensor.iso g) (stove w k S T x 0) = stove w k S T 0 x := by
  rw [← h.send sc hx, ← LMS.act_trans, ← SGFun.iso_seq,h.twice,
    SGFun.iso_id,LMS.act_refl]

lemma braid (S T : Floor) {x y} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    k.S.act (L.sensor.iso (GA.braid S T)) (stove w k S T x y) =
      stove w k T S y x := by
  rw [stove_clip sc S T hx hy, stove_clip sc T S hy hx]
  have X := (pay e S hx).tame
  have Y := (pay e T hy).tame
  refine sc.gate (GA.braid S T) (X.pair Y) (Y.pair X) ?_
  filter_upwards [(mark_braid S T).ae] with s h
  rw [funext h,bothClip,twin,State.pull_sup, ← State.pull_comp,← State.pull_comp,sup_comm]
  rfl

end

lemma Exchanges.conj {g : GA (S ⋄₉ T) (S ⋄₉ T)} (h : Exchanges g) :
    Exchanges (GA.braid T S ≫₉ g ≫₉ GA.braid S T) where
  twice := by
    rw [GA.seq_assoc, GA.seq_assoc,
      ← GA.seq_assoc (GA.braid S T), GA.symmetry,GA.id_seq,
      ← GA.seq_assoc g,h.twice,GA.id_seq,GA.symmetry]
  send sc _ hx := by
    rw [SGFun.iso_seq,SGFun.iso_seq,LMS.act_trans,LMS.act_trans,
      braid sc _ _ le_rfl hx, h.back sc hx, braid sc _ _ le_rfl hx]

end Coal
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
