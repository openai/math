module

public import OAI.NumberTheory.Langlands.BlochKato.Kit.Placard
public import OAI.NumberTheory.Langlands.BlochKato.Cart.Stamp
import OAI.NumberTheory.Langlands.BlochKato.Section.Fam.Molten

/-!
# Stamping the objective

The recentered corner objective on the raw space is concave, by
the Wobble approximation from slate potentials. As a placed
correction it pulls back exactly in the sense of Moreau. This
gives both lifting and recovery.
-/

public section

namespace OAI.NumberTheory.Langlands.BlochKato

open EN Lab Section Mark _root_.MeasureTheory _root_.Filter _root_.Topology TimeGroup

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {B : Surface G} {F : Fam B.D} [Scene F] [Gates F]
  {A : Lab finiteKit} {K : Kit F}

namespace Kit.Job.Valid

variable
  [Fam.BasicAPI] [Fam.OrdinaryAPI] [Fam.PaintAPI]
  [Scope.SunAPI] [SiteAPI] [Fam.SweepAPI] [StabilizeAPI]
  [Cart.WindowAPI] [Cart.FreeAPI] [Slate.API]
  {P : Plan K.remote A} {w : Place A} {L : P.Log} {J : K.Job A}
  (h : J.Valid w) (k : K.Valid) (core : K.engine.CoreLaw)
include h k core

theorem stamp (hl : L.Good) (i) :
    K.Stamp w ((K.engine.obj P).side i) (fun n => (((J n).slate L).axis i).potential) := by
  have := k.cart.sound
  have p := k.placed core hl w i
  have d n := ((J n).slate L).projection.pot_dom i
  have u := h.wobble k hl i
  have c := Fam.Molten.concave_of_limit d fun _ hx => u.tendsto hx
  have e := k.cart.free.perturb i p.shift c
  have a : K.placard w L i ∘ K.draw w = K.engine.extra P i := funext p.eq
  have b : (K.free.side i A).perturb (K.engine.extra P i) = (K.engine.obj P).side i :=
    by cases i <;> rfl
  rw [a,b] at e
  exact ⟨_,e,d,u.congr (fun x _ => ((F.free.pot i).perturb_apply p.shift.continuous c x).symm)
    (fun _ _ _ => rfl)⟩

theorem recovers (hl : L.Good) (iso) :
    (K.run w iso).RecoversPair (K.engine.obj P) (fun n => ((J n).slate L).pair) 0 0 :=
  Cart.stamp_recovers (h.stamp k core hl false) (h.stamp k core hl true) iso

theorem lifts (hl : L.Good) {x} (hx : x ∈ (K.free A).dom) (iso) :
    (K.run w iso).LiftsPair (K.engine.obj P) (fun n => ((J n).slate L).pair) 0 0
      (fun _ => K.draw w x) x :=
  ⟨(h.stamp k core hl false).lifts iso hx.1,
   (h.stamp k core hl true).lifts iso hx.2⟩

end Kit.Job.Valid
end OAI.NumberTheory.Langlands.BlochKato
