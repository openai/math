module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Snake.SpanMap


@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits BSD.SharedCat
open scoped Cut ZeroObject

namespace BSD.P4.Snake

variable {ι T : Type*} [LinearOrder ι] [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]

/-- Triple data. Rows (`row` and `ev`): evaluation input for each i∈B.
`t`: disjoint transport in B on those rows.
`co`: coevaluation transport on each edge (a,i), with spectator in L. -/
structure Triple (S : Scene ι T) (C : Type*) [Category* C] [Abelian C]
    (L A B : Finset ι) where
  la : Disjoint L A
  ab : Disjoint A B
  lb {x i} : x ∈ L → i ∈ B → x < i
  ga : S.Tri A
  aab {a b i} : a ∈ A → b ∈ A → a < b → i ∈ B → S.guard (a,i) (b,i) (a,b)
  abb {a i j} : i ∈ B → j ∈ B → i < j → a ∈ A → S.guard (a,i) (i,j) (a,j)
  lab {x a i} : x ∈ L → a ∈ A → i ∈ B → S.guard (x,a) (a,i) (x,i)
  joint : PosSys S C (L ∪ B)
  row {i} (hi : i ∈ B) : PGrid S C L A
  ev {i} (hi : i ∈ B) :
    Eval (row hi) (NegSys.const (joint.v (Finset.mem_union_right _ hi)) ga)
  t {i j a} (hi : i ∈ B) (hj : j ∈ B) (ij : i < j) (ha : a ∈ A) :
    PosSys.Hom [(i,j)] ((row hi).row ha) ((row hj).row ha)
  co {i a} (hi : i ∈ B) (ha : a ∈ A) :
    PosSys.Hom [(a,i)] (joint.sub Finset.subset_union_left) ((row hi).row ha)
  t_tri {i j k a x} (hi : i ∈ B) (hj : j ∈ B) (hk : k ∈ B) (ij : i < j) (jk : j < k)
    (ha : a ∈ A) (hx : x ∈ L) (F)
    (e : S.Covers F [(i,j)]) (f : S.Covers F [(j,k)]) (g : S.Covers F [(i,k)]) :
    ((t hi hj ij ha).v hx).ar F e ≫ ((t hj hk jk ha).v hx).ar F f =
      ((t hi hk (ij.trans jk) ha).v hx).ar F g
  t_sq {i j a b x} (hi : i ∈ B) (hj : j ∈ B) (ij : i < j)
    (ha : a ∈ A) (hb : b ∈ A) (lt : a < b) (hx : x ∈ L) (F)
    (e : S.Covers F [(i,j)]) (f : S.Covers F [(a,b)]) :
    ((t hi hj ij hb).v hx).ar F e ≫ (((row hj).t ha hb lt).v hx).ar F f =
      (((row hi).t ha hb lt).v hx).ar F f ≫ ((t hi hj ij ha).v hx).ar F e
  t_ev {i j a x} (hi : i ∈ B) (hj : j ∈ B) (ij : i < j)
    (ha : a ∈ A) (hx : x ∈ L) (F) (e : S.Covers F [(i,j)]) (f : S.Covers F [(x,a)]) :
    ((t hi hj ij ha).v hx).ar F e ≫ (((ev hj).cap ha).t hx).ar F f =
      (((ev hi).cap ha).t hx).ar F f ≫
        (joint.t (Finset.mem_union_right _ hi) (Finset.mem_union_right _ hj) ij).ar F e
  co_a {i a b x} (hi : i ∈ B) (ha : a ∈ A) (hb : b ∈ A) (lt : a < b)
    (hx : x ∈ L) (F)
    (e : S.Covers F [(a,b)]) (f : S.Covers F [(b,i)]) (g : S.Covers F [(a,i)]) :
    ((co hi hb).v hx).ar F f ≫ (((row hi).t ha hb lt).v hx).ar F e =
      ((co hi ha).v hx).ar F g
  co_b {i j a x} (hi : i ∈ B) (hj : j ∈ B) (ij : i < j)
    (ha : a ∈ A) (hx : x ∈ L) (F)
    (e : S.Covers F [(i,j)]) (f : S.Covers F [(a,i)]) (g : S.Covers F [(a,j)]) :
    ((co hi ha).v hx).ar F f ≫ ((t hi hj ij ha).v hx).ar F e =
      ((co hj ha).v hx).ar F g
  snake {x a i} (hi : i ∈ B) (ha : a ∈ A) (hx : x ∈ L) (F)
    (e : S.Covers F [(x,a)]) (f : S.Covers F [(a,i)]) (g : S.Covers F [(x,i)]) :
    ((co hi ha).v hx).ar F f ≫ (((ev hi).cap ha).t hx).ar F e =
      (joint.t (Finset.mem_union_left _ hx) (Finset.mem_union_right _ hi) (lb hx hi)).ar F g

variable {S : Scene ι T} {C : Type*} [Category* C] [Abelian C] {L A B : Finset ι}

namespace Triple

variable (X : Triple S C L A B)
variable {x a b i j k : ι} {F : List (Edge ι)}

abbrev left : PosSys S C L := X.joint.sub Finset.subset_union_left
abbrev right : PosSys S C B := X.joint.sub Finset.subset_union_right

include X in
lemma dl : Disjoint L B :=
  Finset.disjoint_left.mpr fun _ hx hb => (lt_irrefl _) (X.lb hx hb)

include X in
/-- Mixed two-edge test external to L. -/
lemma outside (hi : i ∈ B) (ha : a ∈ A) (j b : ι) :
    Outside L [(i,j), (a,b)] :=
  Outside.extend X.dl (.one X.la ha b) (.one X.ab.symm ha b) hi j

abbrev tBase (hi : i ∈ B) (hj : j ∈ B) (ij : i < j) :
    NegSys.Hom [(i,j)] (X.row hi).base (X.row hj).base where
  v ha := (X.t hi hj ij ha).map (.one X.dl hi j)
  sq ha hb lt _ e f := by
    apply On.square (e.cons f) .head .tail .tail .head
    apply ((X.row hj).row ha).ext (X.outside hi ha _ _)
    intro x hx
    rw [Category.assoc, Category.assoc, PGrid.t_leg, PosSys.Hom.map_leg_assoc,
      PosSys.Hom.map_leg, PGrid.t_leg_assoc, X.t_sq]

abbrev middle : NGrid S C A B where
  disj := X.ab
  guardIn := X.ga
  guardOut := X.right.guard
  row hi := (X.row hi).base
  t := X.tBase
  tri hi hj hk ij jk _ ha _ e f g := by
    have ei := Scene.Covers.guard (X.right.guard hi hj hk ij jk) .head .tail
    apply On.tri (g.cons f) ei .tail .head
    apply ((X.row hk).row ha).ext (.two X.dl hi hj ij.ne _ _)
    intro x hx
    rw [Category.assoc, PosSys.Hom.map_leg, PosSys.Hom.map_leg_assoc,
      PosSys.Hom.map_leg, X.t_tri hi hj hk ij jk ha hx _ ei .tail .head]

/-- Coevaluation on the L-tuples. -/
abbrev coeval : Coeval X.middle (PosSys.const X.left.tuple X.right.guard) where
  cap hi :=
    { t := fun ha => (X.co hi ha).map (.one X.la ha _)
      guard := fun ha hb lt => X.aab ha hb lt hi
      tri := fun ha hb lt _ e f g => by
        have ee := Scene.Covers.guard (X.aab ha hb lt hi) .head .tail
        apply On.tri (g.cons f) .tail ee .head
        apply ((X.row hi).row ha).ext (.two X.la ha hb lt.ne _ _)
        intro x hx
        rw [Category.assoc, (X.row hi).t_leg, PosSys.Hom.map_leg_assoc, PosSys.Hom.map_leg,
          X.co_a hi ha hb lt hx _ ee .tail .head] }
  guard := X.abb
  mix hi hj ij ha _ e f g := by
    have ee := Scene.Covers.guard (X.abb hi hj ij ha) .tail .head
    apply On.square (e.cons f) .tail .head .head ee
    apply ((X.row hj).row ha).ext (X.outside hi ha _ _)
    intro x hx
    rw [Category.assoc, PosSys.Hom.map_leg, PosSys.Hom.map_leg_assoc,
      X.co_b hi hj ij ha hx _ .head .tail ee]
    change _ = (𝟙 _ ≫ _) ≫ _
    rw [Category.id_comp, PosSys.Hom.map_leg]

/-- Transporting the row evaluation span along B. -/
abbrev transition (hi : i ∈ B) (hj : j ∈ B) (ij : i < j) :
    Eval.Link [(i,j)] (X.ev hi) (X.ev hj) where
  sub := Finset.Subset.refl _
  outIn := .one X.dl hi _
  out := .one X.ab hi _
  base := X.tBase hi hj ij
  roof :=
    { v := fun _ => X.right.t hi hj ij
      sq := fun _ _ _ _ _ _ => (Category.comp_id _).trans (Category.id_comp _).symm }
  arm ha hx _ e f := by
    rw [PosSys.Cap.arm, PosSys.Cap.arm, On.pre_ar, On.pre_ar,
      PosSys.Hom.map_leg_assoc, X.t_ev, Category.assoc]

/-- Evaluation tip, as a negative-inner grid with eval pairs. -/
abbrev tip : NGrid S C A B where
  disj := X.ab
  guardIn := X.ga
  guardOut := X.right.guard
  row hi := (X.ev hi).pair
  t hi hj ij := (X.transition hi hj ij).pair
  tri hi hj hk ij jk _ ha _ e f g := by
    have ei := Scene.Covers.guard (X.right.guard hi hj hk ij jk) .head .tail
    apply On.tri (g.cons f) ei .tail .head
    apply ((X.ev hk).atRow ha).ext (.two X.dl hi hj ij.ne _ _)
    · rw [Category.assoc, (X.transition hj hk jk).v_short,
        (X.transition hi hj ij).v_short_assoc, (X.transition _ _ _).v_short,
        X.middle.tri hi hj hk ij jk ha _ ei .tail .head]
    · rw [Category.assoc, (X.transition hj hk jk).v_top,
        (X.transition hi hj ij).v_top_assoc, (X.transition _ _ _).v_top,
        X.right.tri hi hj hk ij jk _ ei .tail .head]

/-- Row-wise evaluation backward arrows assemble. -/
abbrev project : PosSys.Hom [] X.tip.base X.middle.base where
  v hi := (X.ev hi).back
  sq hi hj ij _ _ e := ((X.transition hi hj ij).back e).symm

/-- Row-wise evaluations assemble. -/
abbrev contract : PosSys.Hom [] X.tip.base X.right where
  v hi := (X.ev hi).fwd
  sq hi hj ij _ _ e := by
    symm
    exact Eval.Link.emit (X.transition hi hj ij) (X.right.t hi hj ij)
      (fun _ _ => (Category.comp_id _).trans (Category.id_comp _).symm) e

abbrev jointLeft : On [] X.joint.tuple X.left.tuple :=
  X.joint.res Finset.subset_union_left
abbrev jointRight : On [] X.joint.tuple X.right.tuple :=
  X.joint.res Finset.subset_union_right

abbrev d : On [] X.left.tuple X.coeval.pair.tuple :=
  X.coeval.fwd
abbrev beta : On [] X.middle.base.tuple X.coeval.pair.tuple :=
  X.coeval.back
abbrev alpha : On [] X.tip.base.tuple X.middle.base.tuple :=
  X.project.map .nil
abbrev e : On [] X.tip.base.tuple X.right.tuple :=
  X.contract.map .nil

end Triple

end BSD.P4.Snake

end OAI.NumberTheory.BirchSwinnertonDyer
