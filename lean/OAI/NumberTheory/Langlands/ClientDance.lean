module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Folio.Client.ClientScript
public import OAI.NumberTheory.Langlands.LatticeModifications.Look
import OAI.NumberTheory.Langlands.LatticeModifications.Studio.Valid.StudioFactor
import OAI.NumberTheory.Langlands.LatticeModifications.Scene.Pas.Tango
import OAI.NumberTheory.Langlands.DG.DMap.DMapDisplay
import OAI.NumberTheory.Langlands.MassBasic

/-! # The client's dance -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands

open DG _root_.CategoryTheory Orch
open scoped Ac

set_option backward.isDefEq.lazyProjDelta false

theorem Price.Factor.desc {C D : DGCat.{0}} [Stable C] [Stable D]
    {P : Price C.triCat} {Q : Price D.triCat} {i : C ⟶ D}
    {f : D.Obj → D.Obj} {g : C.Obj → C.Obj} {r : ℝ}
    (h : Q.Factor Q f r) (e : i.Shows P Q 1)
    (k : ∀ x, i.obj (g x) ≅ f (i.obj x)) : P.Factor P g r where
  nonneg := h.nonneg
  charge x := by
    have z y : Q.Z (i.obj y) = P.Z y := by simpa using e.charge y
    rw [← z,Q.Z_iso (k x),h.charge,z]
  mass x := by
    have z y : Q.mass (i.obj y) = P.mass y := by simpa using e.mass y
    rw [← z,Q.mass_iso (k x),h.mass,z]
  high s := e.high_iff.mp (Q.high_iso (h.high (e.high s)) (k _).symm)
  low s := e.low_iff.mp (Q.low_iso (h.low (e.low s)) (k _).symm)

namespace LatticeModifications.PIT.Folio.Client

variable {I D ι : Type} [AddCommGroup D] {M : Machine I}
  {F : Folio M D ι} {L : Lab ι} {m : Seal.Mode}
  [Serre.Available.{0}] {A : Ac.{0}} [Tensor A]
  (c : F.Client L m A)

abbrev Dance := c.pas.Dance (z := c.z) c.vault F.base c.rank

theorem spans (a) : ∃ x, c.rank a = c.rank (c.render.via x) :=
  c.v.good.clear.spans _ a

variable {c}

namespace Dance

def cue (d : c.Dance) : c.q.Cue d.play.action where
  sit := d.sit
  mod p := (d.pair.seq (c.cam.bridge p)).modData d.play.sound c.sound

theorem displays (d : c.Dance) : c.q.Displays d.play c.p :=
  fun p => ⟨(d.pair.seq (c.post.bridge (F.studio.test.gen.obj p))).modData d.play.sound c.p.sound⟩

end Dance

variable [CanvasLaw] (c) {b : ℕ} (v : F.studio.Valid L b)

omit [CanvasLaw] in
lemma good : c.q.gauge.ink.Good 1 :=
  c.ready.tails.toGood.withView c.v.liner.scale

abbrev bill :=
  (F.studio.test.venue c.Y.metal.price (v.priced c.good).feasible).P.price

theorem bills_clear : L.Clear m (c.bill v) := by
  intro z hz
  have h := (v.priced c.good).complete (v.inside hz)
  exact ⟨fun _ => h.direct,fun _ => h.inverse⟩

theorem runs : (F.scene L).Runs m (c.bill v) 1 c.q.gauge.look :=
  (v.look m c.good).shows

theorem factor {z} (hz : z ∈ L.tube) (a) :
    (c.bill v z).Factor (c.bill v z) (c.t.actor a).ob (c.rank a) := by
  rw [c.post.actor]
  exact v.post_factor c.ready.tails.metal hz (c.amp.factor a)

theorem access (a) : L.Access (c.bill v) (c.bill v) (c.t.actor a) := by
  obtain ⟨_,hz⟩ := Scene.tube_nonempty L
  have h := c.factor v hz a
  rcases h.nonneg.eq_or_lt with e|l
  · rw [← e] at h
    exact .inr (Price.Factor.zero.mp h)
  · exact .inl ⟨_,fun _ k => (c.factor v k a).mk_shows l⟩

variable [F.U.CI] (a : (F.scene L).Acoustic m)

include v a in
theorem dance [Rollout.Tools] (s : F.bill.Setup) : Nonempty c.Dance :=
  Scene.Pas.dance c.v.good.clear.deep c.spans a (c.bills_clear v) (c.runs v)
    (c.access v) (c.choreography s) (c.tracks v.toCorrect)

variable {c}
include v

theorem Dance.revel (d : c.Dance) : (F.venue L m).Revel c.rank d.play where
  factor a _ hz := (c.factor v hz a).desc (c.runs v hz) fun x =>
    let g := d.pair.go a x
    ⟨g.hom,g.inv,g.hom_inv,g.inv_hom⟩
  wave := ⟨F.room.stageMist,fun h => d.uniform h⟩

include a

theorem Dance.plays (d : c.Dance) : d.cue.Plays where
  toValid := c.v
  maps x _ _ f g e := by
    unfold Performance.action
    rw [action_aid_left,action_aid_left,d.maps f g e]
  static := d.shift
  seat x a p h := d.realize x a p h h
  detect := fun _ _ => (c.tracks v.toCorrect).detect a (c.runs v)
    (d.seeds c.spans _ _) (d.seeds c.spans _ _)

end LatticeModifications.PIT.Folio.Client
end OAI.NumberTheory.Langlands
