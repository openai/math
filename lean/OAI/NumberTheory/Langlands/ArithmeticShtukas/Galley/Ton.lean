module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley.LowSaleAPI
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley.Cruise
import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Flag

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley.Dime
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley.Pennant
import OAI.NumberTheory.Langlands.LatticeModifications.Lens.Grade.LensMat

/-!
# Trading a freight cube
-/

@[expose] public noncomputable section
set_option backward.isDefEq.lazyProjDelta false

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley

open LatticeModifications PIT Emission Filter
open scoped Ac

variable {K : Ac} [Tensor K] {I J : Type} [Serre.Available.{0}]
    {x : Cruise K I} {y : Cruise K J} {b : x.U.Branch y.U} {H : Helm x y b}

open Cache.Freight
variable {a : Grain x.M.N} {a' : Grain y.M.N}
    {X : x.Cables} {X' : y.Cables}

abbrev Palm.paper (p : Palm H X X') : Folio H (.pure X) (.pure X') :=
  (repeated (.byWire X) (.byWire X') p rfl).box

namespace Day
variable (d : Day)
private abbrev pairT := Atom d.N Grade × d.N
private abbrev pairIn (u : d.pairT) : Pkt d.N Grade :=
  .atom u.1.g (u.1.aux ⊗ₒ u.2)
private abbrev pairOut (u : d.pairT) : Pkt d.N Grade :=
  (Pkt.single u.1).mul (.atom 0 u.2)
private abbrev pairTurn (u : d.pairT) : PktPerm (d.pairIn u) (d.pairOut u) where
  reindex := (Equiv.prodPUnit _).symm
  degree := fun _ => (add_zero _).symm
  iso := fun _ => .refl _
end Day

theorem Bud.uncuff (v : Bud H a a') (p : Palm H X X') :
    (v.wr p).box.Trades (v.box.mul p.paper)
      (uncuff a X).band (uncuff a' X').band := by
  let D := v.console.zip p.console
  exact Stereo.dry
    (D.patch (fun d u => (d.pairIn u, d.pairOut u))
      ((v.wr p).box.channel (v.box.mul p.paper)))
    (fun d u => (d.pairTurn u).hom d.R d.bench.A)
    (fun i h => let C := H.foot i h
      C.grade.mat_rows _ _ _ (fun _ => C.grade.ent_ofEq _ _ _ (C.lens.pas_aid _)))

namespace Folio
variable {p v s t : Batch x.M.N} {p' v' s' t' : Batch y.M.N}
    (P : Folio H p p')

private abbrev offset (d : Day) (u : Pkt d.N Grade) (k) :
    Car d.R d.bench.A (u.term k).g (d.wire u) (u.term k).aux :=
  Car.mk (d.bench.F.map (d.M.off d.i u k))

theorem release :
    P.wire.paper.Trades P (Tape.release _ _) (Tape.release _ _) := by
  refine Stereo.dry
    (P.console.patch (fun d u => (Pkt.atom (0 : Grade) (d.wire u), u))
      (P.wire.paper.channel P))
    (fun d u => d.M.release d.i u) ?_
  intro i h _ k
  let C := (H.foot i h).grade
  let r := P.row i h
  have a : C.CarRel (C.via h.closed r) (r.term k).cross
      (offset (x.day i) r.left k)
      (fun j => offset (y.day j) (r.right j) k) :=
    (C.via_off h.closed r k).rel
  exact a.regrade (sub_zero _).symm

@[instance_reducible] def meet (V : Folio H v v') (d : Bool) :
    Folio H (joint d p v) (joint d p' v') :=
  match d with
  | false => P.mul V
  | true => V.mul P

variable (V : Folio H v v') (S : Folio H s s') (T : Folio H t t') (d : Bool)

theorem face : (V.mul P).Flies (P.meet V d) (orient d p v) (orient d p' v') := by
  cases d
  · exact V.braid P
  · exact Flies.refl _

theorem shift : (S.pile (V.mul P) T).Flies ((S.pile V T).mul P)
    (shiftR _ _ _ _) (shiftR _ _ _ _) :=
  ((S.assoc V P).symm.wr T).trans <|
    ((S.mul V).assoc P T).trans <|
      ((P.braid T).wl (S.mul V)).trans ((S.mul V).assoc T P).symm

theorem shuffled : (S.pile (P.meet V d) T).Flies (P.meet (S.pile V T) d)
    (shuffle d _ _ _ _) (shuffle d _ _ _ _) :=
  (((P.face V d).symm.wl S).wr T).trans <|
    (P.shift V S T).trans (P.face _ d)

theorem ships : (V.mul P.wire.paper).Trades (P.meet V d)
    (ship d _ _) (ship d _ _) :=
  (P.release.wl V).seq (P.face V d).hom

variable (k : Bud H a a')

theorem docks : (k.wr P.wire).box.Trades (P.meet k.box d)
    (dock d _ _) (dock d _ _) :=
  (k.uncuff P.wire).seq (P.ships k.box d)

theorem cubes : (S.pile (k.wr P.wire).box T).Trades (P.meet (S.pile k.box T) d)
    (cube d _ _ _ _) (cube d _ _ _ _) :=
  (((P.docks d k).wl S).wr T).seq (P.shuffled k.box S T d).hom

end Folio
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley

open LatticeModifications PIT Emission Projector Cache.Freight Filter

variable {K : Ac} [Tensor K] {I J : Type} [Serre.Available.{0}]
    {x : Lot K I} {y : Lot K J} {b : x.U.Branch y.U}
    (H : Helm x.cruise y.cruise b)
    {u : (galleyProjector H).Band}
    {p v s t : Batch x.M.N} {p' v' s' t' : Batch y.M.N}

private lemma joint_flag
    {P : Strip u p p'} {V : Strip u v v'}
    {Q : Folio H p p'} {W : Folio H v v'}
    (a : P.Flag H Q) (b : V.Flag H W) (d) :
    (jointStrip d P V).Flag H (Q.meet W d) := by
  cases d
  · exact a.mul b
  · exact b.mul a

private lemma stack_flag
    (S : Strip u s s') (T : Strip u t t') (a) :
    (stackStrip S a T).Flag H
      ((S.folio H).pile (H.seed a).box (T.folio H)) :=
  ((S.flag_folio H).mul (Strip.flag_seed H a)).mul (T.flag_folio H)

private lemma through
    {P : Strip u p p'} {V : Strip u v v'}
    {Q : Folio H p p'} {W : Folio H v v'}
    (a : P.Flag H Q) (b : V.Flag H W)
    (h : (galleyProjector H).Plugged)
    {f k g} (s : Q.Sail W f k g) :
    (P.place h).Sail (V.place h) (x.v.map f.mx) (y.v.map k.mx) (y.v.map g.mx) :=
  a.sail h b (f := f.fire) (k := k.fire) (g := g.fire) s

private lemma sale (P : Strip u p p')
    {r r'} (h : H.Issues r r') :
    LowSale P r r' := by
  intro a v f hf a' v'
  let Q := P.folio H
  obtain ⟨k, g, z, uk, ug⟩ :=
    (H.seed a).issues ((H.seed v).wr Q.wire) h f hf
  refine ⟨Shoot.fromWire _ _ _ rfl k, g, ?_, ug, ?_⟩
  · filter_upwards [uk] with j hj
    intro _ _
    exact (Bench.Zone.placed _ (r' j)).ofEq
      (R := y.M.R j) (a := a'.atom j) (b := a'.atom j)
      rfl (f := k j) (t := k j) hj
  intro _ _ _ _ S T d plug
  refine through H (stack_flag H S T a)
    (joint_flag H (P.flag_folio H) (stack_flag H S T v) d) plug ?_
  exact (z.flip (S.folio H) (T.folio H)).seq (Q.cubes _ _ d _)

omit [Serre.Available] in
theorem ton : LowSaleAPI where
  lowSale := by
    intro _ _ _ _ _ x y b P u _ _ s _ _ closed issues
    let H : Helm x.cruise y.cruise b :=
      ⟨P.scope, u.large.mono u.good, closed⟩
    exact sale H s (issues.mono fun _ h t => h t.good)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley
