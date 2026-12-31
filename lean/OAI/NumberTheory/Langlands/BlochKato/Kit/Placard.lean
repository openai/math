module

public import OAI.NumberTheory.Langlands.BlochKato.Kit.WetInk
import OAI.NumberTheory.Langlands.BlochKato.Value

/-!
# Raw placement of the objective
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato

open EN Lab Section Mark _root_.MeasureTheory _root_.Filter _root_.Topology TimeGroup

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {B : Surface G} {F : Fam B.D} [Scene F] [Gates F]
  {A : Lab finiteKit} {K : Kit F}

namespace Kit

variable {P : Plan K.remote A} {w : Place A} {L : P.Log} {J : K.Job A}

/-- Exterior adjustment. -/
@[expose]
def placard (K : Kit F) (w : Place A) {P : Plan K.remote A} (L : P.Log) (i)
    (x : Score2 F.Generic) :=
  K.pit w i (P.rig i) x +
    (K.sheet w i L.rel x + (P.L i).avg fun j => K.sheet w i (L.axis i j) x)

/-- Incarnation in a job. -/
@[expose]
def Snap.red (S : K.Snap A) (L : P.Log) (i : Bool) (x : Score2 F.Generic) :=
  (S.deep P.rig).drift i x +
    (S.ink i L.rel x + (P.L i).avg fun j => S.ink i (L.axis i j) x)

variable (k : K.Valid) [Scope.SunAPI] [SiteAPI] [Fam.SweepAPI] [StabilizeAPI]

section

variable (core : K.engine.CoreLaw) [Cart.WindowAPI]
include k core

private lemma sheet_placed {C : Script.Chart B A} {s} (hc : C.Presents s) (i) (w) :
    K.Placed w (K.sheet w i C) (K.engine.value i s) := by
  rw [funext (core.presents hc i)]
  exact k.stack w i (fun j => (hc.1.slot j).nonneg) _

lemma Valid.placed (hl : L.Good) (w) (i) :
    K.Placed w (K.placard w L i) (K.engine.extra P i) :=
  (k.pit w i (P.rig i)).add ((sheet_placed k core hl.rel i w).add
    (Placed.sum (s := Finset.univ) (fun j _ =>
      (sheet_placed k core (hl.axis i j) i w).mul ((P.L i).w j))))

end

section

variable [F.Sound] [Fam.BasicAPI] [Fam.OrdinaryAPI] [Slate.API]

omit [Scope.SunAPI] [SiteAPI] [Fam.SweepAPI] [StabilizeAPI] in
lemma Snap.Valid.pot {S : K.Snap A} (h : S.Valid) (hl : L.Good) {i} {x}
    (hx : x ∈ (F.free.pot i).dom) :
    ((S.slate L).axis i).potential x = F.free.pot i x + S.red L i x := by
  let f (j : P.L i) := S.ink i (L.axis i j) x
  rw [(S.slate L).projection.pot_eq i hx]
  have v (u : P.both) : (((S.slate L).model u).axis i).potential x =
      F.free.pot i x + ((S.deep P.rig).drift i x + (S.ink i L.rel x + f (P.key i u))) := by
    dsimp only [f]
    rw [← h.drift_cell hx hl, Fam.Model.drift, add_sub_cancel]
  simp_rw [v, Lottery.avg_add, Lottery.avg_const]
  unfold red
  rw [← P.both_key]; rfl

end

variable [Fam.BasicAPI] [Fam.OrdinaryAPI] [Fam.PaintAPI] [Slate.API]
include k

lemma Job.Valid.wobble (h : J.Valid w) (hl : L.Good) (i) :
    Wobble (F.free.pot i).dom
      (fun x => F.free.pot i x + K.placard w L i x)
      (fun n => (((J n).slate L).axis i).potential) := by
  have := k.cart.sound
  refine ((Wobble.refl _ (F.free.pot i)).add
    ((h.pit k P.rig i).add ((h.ink k hl.rel.1 i _).add
      (Wobble.sum (u := Finset.univ) fun j _ =>
        (h.ink k (hl.axis i j).1 i _).mul ((P.L i).nonneg j))))).congr
    (fun _ _ => rfl) (fun n _ hx => ((h.valid n).pot hl hx).symm)

end Kit
end OAI.NumberTheory.Langlands.BlochKato
