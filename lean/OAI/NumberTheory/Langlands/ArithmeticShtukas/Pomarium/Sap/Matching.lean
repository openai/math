module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pomarium.ResinGoal
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Pane.Frame
import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Pane.Pull
import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Whisk

/-! # Matching the seed invoice -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Pomarium.Sap
open _root_.CategoryTheory LatticeModifications Supply PIT Shuttle Emission DG Cache Pane Stand

section
variable {M : Type} {C D E : DGCat.{0}}
    {F : Enh C D} {A : Nick M D E} {B : Nick M C E}

private def seat (i : A.pre F ≅ B) (v : C.Obj) :
    A.eval (F.h.obj v) ≅ B.eval v :=
  let e := Nick.evalIso i v
  let s := Row.srcIso e
  let t := Row.tgtIso e
  Row.isoMk s t fun n => by
    have h : (A.eval (F.h.obj v)).cash n = ((A.pre F).eval v).cash n :=
      (atV_preMap F (A.cash n) v).symm
    rw [h]
    exact e.hom.comm n

private lemma seat_natural (i : A.pre F ≅ B) {v w : C.Obj} (f : v ⟶ w) :
    A.src.h.map (F.h.map f) ≫ (seat i w).hom.src = (seat i v).hom.src ≫ B.src.h.map f := by
  rw [← A.src.comp_h_map F f]
  exact (natH i.hom.src).naturality f
end

variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}]
    {I : Type} {L : Theme I} {x : Years K L} {U : UFrame I}
    {F G : Face} {m : L.Records} {h : Perch x U F G m}
    {M : Type}

variable (h) in
abbrev J := h.run ⋙ h.j.h

variable (h) in
abbrev print (v : h.seed) := (gen h.ex U F m).obj (Resin.tag h v)

variable (h) in
abbrev stamp {v w : h.seed} (f : h.Edge v w) : print h v ⟶ print h w :=
  mapGrain h.ex U F m v.grown w.grown f

section
variable {Z : Machine I} {H : Hedge Z} {V : Viewer Z} {D : DGCat.{0}}

/-- How the active seed images identify with generators. -/
structure Echo (J : Raw H V ⥤ D.Obj) (g : H.grove.graph.Rep D.Obj) where
  snap (v : Raw H V) : J.obj v ≅ g.obj (index v)
  arrow {v w : Raw H V} (f : H.Arrow v.grain w.grain) :
    J.map (catchEdge v w f) ≫ (snap w).hom = (snap v).hom ≫ @g.map (index v) (index w) f

omit [Serre.Available] in
theorem read {J : Raw H V ⥤ D.Obj} {g : H.grove.graph.Rep D.Obj}
    (k : Nonempty ((caught H V).post J ≅ g)) : Nonempty (Echo J g) := by
  obtain ⟨e⟩ := k
  exact ⟨⟨fun v => Graph.Rep.isoAt e (index v),
    fun {v w} => @e.hom.naturality (index v) (index w)⟩⟩

end

variable (h) in
abbrev Read := Echo (J h) (posGen h.ex U F m)

variable [GeneralizedBooleanAlgebra M]
    {c : Trolley h M} {op : Nick M h.X h.X}

structure Match (q : Tint c) (op : Nick M h.X h.X) where
  lease (v) : LX q v (op.eval ((J h).obj v))
  move {v w : h.seed} (f : h.Edge v w) :
    MovedX (lease v) (lease w) f (op.src.h.map ((J h).map (catchEdge v w f)))

theorem matching (q : Tint c) {a : h.Hull M} (voucher : c.Voucher a)
    (i : op.pre h.j ≅ a.T q.val) : Nonempty (Match q op) :=
  let g v : LX q v ((a.T q.val).eval _) := voucher.X v q.val q.property
  let e v := seat i (h.run.obj v)
  ⟨⟨fun v => backX (g v) (e v),
    fun {v w} f => MovedX.back (i := g v) (j := g w) (k := e v) (l := e w)
      (voucher.moveX q.property f) (seat_natural i (h.runEdge f))⟩⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pomarium.Sap
