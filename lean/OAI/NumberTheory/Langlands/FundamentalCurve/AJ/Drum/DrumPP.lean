module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Drum
public import OAI.NumberTheory.Langlands.ArithmeticIntersectionsResolutionLift

import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.StageDiag
import OAI.NumberTheory.Langlands.FundamentalCurve.Arc.ArcBasic

/-! # Generic jet into a bundle quotient -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.AJ

open Filter ArithmeticIntersections Arith Tower Vertical
open scoped Ac Topology
variable {B : Base} [B.R.NeutralTensor] {T : Tower B}
    {ι : Type} [Finite ι] {y : ι} {L : T.Level}
    {X Y : B.R.N}

-- Allow using both w.val (e.g. via w.property) and NNReal.toReal w
attribute [local implicit_reducible] NNReal.toReal


namespace Drum
variable {A : T.Atlas} [A.Valid]
    {S : Scene y L .bare} {w : NNReal} {d : Date A L w}
    (r : Drum S d)

/-- Looking out from the slot back to the product. -/
def lens (z : (r.batchObj X).Cut) :
    (T.prod ι).pred (X ⊗ₒ A.tapeWire w) :=
  S.see ((r.gen X).pull z)

theorem lens_le {s t : (r.batchObj X).Cut} : r.lens s ≤ r.lens t ↔ s ≤ t := by
  unfold lens
  rw [S.le_seen]
  simp only [← Mor.push_le_iff, (r.gen_epi X).push_pull]

theorem detect {s t : (r.batchObj X).Cut} (h : r.lens s = r.lens t) :
    s = t := le_antisymm (r.lens_le.mp h.le) (r.lens_le.mp h.ge)

theorem lens_inf (s t : (r.batchObj X).Cut) :
    r.lens (s ⊓ t) = r.lens s ⊓ r.lens t := by
  unfold lens
  rw [Mor.pull_inf, S.inf_seen]

theorem lens_sup (s t : (r.batchObj X).Cut) :
    r.lens (s ⊔ t) = r.lens s ⊔ r.lens t := by
  unfold lens
  rw [(r.gen_epi X).pull_sup, S.sup_seen]

variable (H : SeriesInput A S)
include H

theorem lens_push {u} {b : Date A L u} (s : Drum S b)
    {f : Mor (X ⊗ₒ A.tapeWire w) (Y ⊗ₒ A.tapeWire u)}
    {g : Mor (r.batchObj X).gen (s.batchObj Y).gen}
    (eq : r.gen X ≫ₐ g = S.gf f ≫ₐ s.gen Y)
    (x : (r.batchObj X).Cut) :
    s.lens (g.push x) = (T.prod ι).map f (r.lens x) ⊔ (A.vertical y).den u b.lift Y := by
  have e : g.push x = (s.gen Y).push ((S.gf f).push ((r.gen X).pull x)) := by
    rw [← Mor.seq_push, ← eq, Mor.seq_push,(r.gen_epi X).push_pull]
  rw [lens,e,Mor.pull_push,S.sup_seen,S.push_seen,s.den H]; rfl

theorem has (x : (S.bundle X).Cut) :
    ∃ z, r.lens z = A.jet y w d.lift (S.see x) := by
  obtain ⟨t,ht⟩ := (H.good.shows _).mpr
    (H.laws.jet_stages d.broad.le (H.good.stage_seen x))
  refine ⟨(r.gen X).push t, ?_⟩
  rw [lens,Mor.pull_push,S.sup_seen,ht,r.den H,
    sup_eq_left.mpr ((H.laws.ready d.room.le).den_le_wCut _)]

def stamp (x : (S.bundle X).Cut) : (r.batchObj X).Cut :=
  (r.has H x).choose
theorem stamp_spec (x : (S.bundle X).Cut) :
    r.lens (r.stamp H x) = A.jet y w d.lift (S.see x) :=
  (r.has H x).choose_spec

theorem fresh (x : (S.bundle X).Cut) :
    r.lens (r.stamp H x) = (A.vertical y).gCut w (0 : Profile T.K) d.lift (S.see x) := by
  exact (r.stamp_spec H x).trans ((H.laws.ready d.room.le).gCut_zero _).symm

theorem stamp_map (f : Mor X Y) (x : (S.bundle X).Cut) :
    r.stamp H ((S.gf f).push x) = (((batch S r.V).seq S.R.gen).map f).push (r.stamp H x) := by
  have hz : 0 ≤ d.lift := bot_le
  apply r.detect
  rw [r.lens_push H r (r.gen_nat f),fresh,fresh,S.push_seen]
  exact (H.laws.exact hz d.room.le).map _ _

theorem stamp_pre (f : Mor X Y) (x : (S.bundle Y).Cut) :
    r.stamp H ((S.gf f).pull x) = (((batch S r.V).seq S.R.gen).map f).pull (r.stamp H x) := by
  have hz : 0 ≤ d.lift := bot_le
  apply r.detect
  have e : (A.vertical y).den w (0 : Profile T.K) X = ⊤ :=
    (H.laws.ready d.room.le).den_zero X
  rw [fresh,S.pull_seen,(H.laws.exact hz d.room.le).pre,e,inf_top_eq, ← r.fresh H]
  unfold lens
  rw [← Mor.seq_pull, r.gen_nat, Mor.seq_pull, S.pull_seen]

def imagePP : S.F.toAF.cutPP.Hom (batch S r.V).cutPP where
  app := r.stamp H
  app_map := r.stamp_map H
  app_pre := r.stamp_pre H
  app_top := by
    intro X
    apply r.detect
    rw [stamp_spec,S.top_seen,lens,Mor.pull_top,S.top_seen]
    exact (H.laws.ready d.room.le).wCut_top
  app_bot := by
    intro X
    apply r.detect
    rw [stamp_spec,S.bot_seen,lens,Mor.pull_bot,r.den H]
    exact (H.laws.ready d.room.le).wCut_bot
  app_sup x z := by
    apply r.detect
    rw [lens_sup,fresh,fresh,fresh,S.sup_seen]
    exact (H.laws.exact bot_le d.room.le).sup _ _
  app_inf x z := by
    apply r.detect
    rw [lens_inf,fresh,fresh,fresh,S.inf_seen]
    exact (H.laws.exact bot_le d.room.le).inf _ _

end Drum
end OAI.NumberTheory.Langlands.FundamentalCurve.AJ
