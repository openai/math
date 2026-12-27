module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Snake.TupleMap

/-!
# Nested tuples

`PGrid` with positive rows in the inner list, negative columns
in the outer list. Dual `NGrid`. The base system on the outer list
takes tuples of each row.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits BSD.SharedCat
open scoped Cut ZeroObject

namespace BSD.P4.Snake

variable {ι T C : Type*} [LinearOrder ι] [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
  [Category* C] [Abelian C] {S : Scene ι T}

variable {I I' J J' : Finset ι} {i j k : ι} {F : List (Edge ι)}

/-- Grid with positive rows. -/
structure PGrid (S : Scene ι T) (C : Type*) [Category* C] [Abelian C]
    (I J : Finset ι) where
  disj : Disjoint I J
  guardIn : S.Tri I
  guardOut : S.Tri J
  row {i : ι} (hi : i ∈ J) : PosSys S C I
  t {i j : ι} (hi : i ∈ J) (hj : j ∈ J) (lt : i < j) :
    PosSys.Hom [(i,j)] (row hj) (row hi)
  tri {i j k : ι} (hi : i ∈ J) (hj : j ∈ J) (hk : k ∈ J) (ij : i < j) (jk : j < k)
    {x} (hx : x ∈ I)
    (F : List (Edge ι)) (a : S.Covers F [(i,j)]) (b : S.Covers F [(j,k)])
    (c : S.Covers F [(i,k)]) :
    ((t hj hk jk).v hx).ar F b ≫ ((t hi hj ij).v hx).ar F a =
      ((t hi hk (ij.trans jk)).v hx).ar F c

attribute [reassoc] PGrid.tri

/-- Grid with negative rows. -/
structure NGrid (S : Scene ι T) (C : Type*) [Category* C] [Abelian C]
    (I J : Finset ι) where
  disj : Disjoint I J
  guardIn : S.Tri I
  guardOut : S.Tri J
  row {i : ι} (hi : i ∈ J) : NegSys S C I
  t {i j : ι} (hi : i ∈ J) (hj : j ∈ J) (lt : i < j) :
    NegSys.Hom [(i,j)] (row hi) (row hj)
  tri {i j k : ι} (hi : i ∈ J) (hj : j ∈ J) (hk : k ∈ J) (ij : i < j) (jk : j < k)
    {x} (hx : x ∈ I)
    (F : List (Edge ι)) (a : S.Covers F [(i,j)]) (b : S.Covers F [(j,k)])
    (c : S.Covers F [(i,k)]) :
    ((t hi hj ij).v hx).ar F a ≫ ((t hj hk jk).v hx).ar F b =
      ((t hi hk (ij.trans jk)).v hx).ar F c

attribute [reassoc] NGrid.tri

namespace PGrid

variable (G : PGrid S C I J)

/-- Transpose. -/
abbrev swap : NGrid S C J I where
  disj := G.disj.symm
  guardIn := G.guardOut
  guardOut := G.guardIn
  row hx :=
    { v := fun hi => (G.row hi).v hx
      t := fun hi hj lt => (G.t hi hj lt).v hx
      guard := G.guardOut
      tri := fun hi hj hk ij jk => G.tri hi hj hk ij jk hx }
  t hx hy lt :=
    { v := fun hi => (G.row hi).t hx hy lt
      sq := fun hi hj ij F g e => ((G.t hi hj ij).sq hx hy lt F e g).symm }
  tri hx hy hz a b _ hi := (G.row hi).tri hx hy hz a b

/-- Subset of inner list. -/
abbrev sub (s : I' ⊆ I) : PGrid S C I' J where
  disj := G.disj.mono_left s
  guardIn := G.guardIn.sub s
  guardOut := G.guardOut
  row hi := (G.row hi).sub s
  t hi hj lt := { (G.t hi hj lt).sub s with v := fun hx => (G.t hi hj lt).v (s hx) }
  tri hi hj hk ij jk _ hx := G.tri hi hj hk ij jk (s hx)

/-- Take tuples along inner list. -/
abbrev base : NegSys S C J where
  v hi := (G.row hi).tuple
  t hi hj lt := (G.t hi hj lt).map (.one G.disj hi _)
  guard := G.guardOut
  tri hi hj hk ij jk F a b c := by
    have ei := Scene.Covers.guard (G.guardOut hi hj hk ij jk) .head .tail
    apply On.tri (c.cons b) .tail ei .head
    apply (G.row hi).ext (.two G.disj hi hj ij.ne _ _)
    intro x hx
    simp only [Category.assoc, PosSys.Hom.map_leg_assoc, PosSys.Hom.map_leg]
    rw [G.tri _ _ _ _ _ hx _ ei .tail .head]

@[reassoc]
lemma t_leg (hi : i ∈ J) (hj : j ∈ J) (lt : i < j)
    {x} (hx : x ∈ I) (F : List (Edge ι)) (e : S.Covers F [(i,j)]) :
    (G.base.t hi hj lt).ar F e ≫ ((G.row hi).leg hx).ar F .nil =
    ((G.row hj).leg hx).ar F .nil ≫ ((G.t hi hj lt).v hx).ar F e :=
  (G.t hi hj lt).map_leg (.one G.disj hi _) e hx

/-- Base system restriction in inner list. -/
abbrev res (s : I' ⊆ I) :
    NegSys.Hom [] G.base (G.sub s).base where
  v hi := (G.row hi).res s
  sq hi hj lt F _ e :=
    congrArg (fun f => f.ar F e)
      ((G.t hi hj lt).map_res (.one G.disj hi _) s).symm

end PGrid

namespace NGrid

variable (G : NGrid S C I J)

/-- Transpose. -/
abbrev swap : PGrid S C J I where
  disj := G.disj.symm
  guardIn := G.guardOut
  guardOut := G.guardIn
  row hx :=
    { v := fun hi => (G.row hi).v hx
      t := fun hi hj lt => (G.t hi hj lt).v hx
      guard := G.guardOut
      tri := fun hi hj hk ij jk => G.tri hi hj hk ij jk hx }
  t hx hy lt :=
    { v := fun hi => (G.row hi).t hx hy lt
      sq := fun hi hj ij F g e => ((G.t hi hj ij).sq hx hy lt F e g).symm }
  tri hx hy hz a b _ hi := (G.row hi).tri hx hy hz a b

/-- Subset of inner list. -/
abbrev sub (s : I' ⊆ I) : NGrid S C I' J where
  disj := G.disj.mono_left s
  guardIn := G.guardIn.sub s
  guardOut := G.guardOut
  row hi := (G.row hi).sub s
  t hi hj lt := { (G.t hi hj lt).sub s with v := fun hx => (G.t hi hj lt).v (s hx) }
  tri hi hj hk ij jk _ hx := G.tri hi hj hk ij jk (s hx)

/-- Take tuples along inner list. -/
abbrev base : PosSys S C J where
  v hi := (G.row hi).tuple
  t hi hj lt := (G.t hi hj lt).map (.one G.disj hi _)
  guard := G.guardOut
  tri hi hj hk ij jk F a b c := by
    have ei := Scene.Covers.guard (G.guardOut hi hj hk ij jk) .head .tail
    apply On.tri (c.cons b) ei .tail .head
    apply (G.row hi).ext (.two G.disj hi hj ij.ne _ _)
    intro x hx
    simp only [NegSys.Hom.map_leg_assoc, NegSys.Hom.map_leg]
    rw [G.tri_assoc _ _ _ _ _ hx _ ei .tail .head]

@[reassoc]
lemma t_leg (hi : i ∈ J) (hj : j ∈ J) (lt : i < j)
    {x} (hx : x ∈ I) (F : List (Edge ι)) (e : S.Covers F [(i,j)]) :
    ((G.row hi).leg hx).ar F .nil ≫ (G.base.t hi hj lt).ar F e =
    ((G.t hi hj lt).v hx).ar F e ≫ ((G.row hj).leg hx).ar F .nil :=
  (G.t hi hj lt).map_leg (.one G.disj hi _) e hx

/-- Base system restriction in inner list. -/
abbrev res (s : I' ⊆ I) :
    PosSys.Hom [] (G.sub s).base G.base where
  v hi := (G.row hi).res s
  sq hi hj lt F _ e :=
    congrArg (fun f => f.ar F e)
      ((G.t hi hj lt).map_res (.one G.disj hi _) s)

end NGrid

namespace PGrid

variable (G : PGrid S C I J)

/-- Projection to a column. -/
abbrev column {x} (hx : x ∈ I) : NegSys.Hom [] G.base (G.swap.row hx) where
  v hi := (G.row hi).leg hx
  sq hi hj lt F _ e := (G.t_leg hi hj lt hx F e).symm

/-- Exchange arrow L(P) → P(L). -/
def exchange : On [] G.base.tuple G.swap.base.tuple :=
  G.swap.base.lift .nil (fun _ hx => (G.column hx).map .nil)
    fun _ _ hx hy lt _ _ e => by
      apply On.tri e .nil .refl .nil
      apply G.base.ext (.one G.disj.symm hx _)
      intro i hi
      rw [NegSys.Hom.map_leg_assoc, (G.column hy).map_leg,
        G.swap.t_leg hx hy lt hi, ← Category.assoc]
      exact congrArg (· ≫ _) ((G.row hi).law hx hy lt _ .refl)

@[reassoc]
lemma exchange_leg {x} (hx : x ∈ I) (F : List (Edge ι)) :
    G.exchange.ar F .nil ≫ (G.swap.base.leg hx).ar F .nil =
      ((G.column hx).map .nil).ar F .nil :=
  G.swap.base.lift_leg _ _ _ .nil _

@[reassoc]
lemma exchange_leg_hom {x} (hx : x ∈ I) :
    G.exchange.hom ≫ (G.swap.base.leg hx).hom = ((G.column hx).map .nil).hom :=
  G.exchange_leg hx []

@[reassoc]
lemma leg_exchange_leg (hi : i ∈ J) {x} (hx : x ∈ I) :
    (G.base.leg hi).hom ≫ G.exchange.hom ≫ (G.swap.base.leg hx).hom =
      ((G.row hi).leg hx).hom ≫ ((G.swap.row hx).leg hi).hom := by
  rw [G.exchange_leg_hom]
  exact (G.column hx).map_leg_hom hi

@[reassoc]
lemma exchange_sub (s : I' ⊆ I) :
    ((G.res s).map .nil).hom ≫ (G.sub s).exchange.hom =
      G.exchange.hom ≫ (G.swap.base.res s).hom := by
  apply (G.sub s).swap.base.hom_ext
  intro x hx
  apply G.base.hom_ext
  intro i hi
  rw [Category.assoc, NegSys.Hom.map_leg_hom_assoc, leg_exchange_leg,
    Category.assoc, G.swap.base.res_leg_hom, leg_exchange_leg]
  exact (G.row hi).res_leg_hom_assoc s hx _

@[reassoc]
lemma exchange_outer (s : J' ⊆ J) :
    (G.swap.sub s).swap.exchange.hom ≫ ((G.swap.res s).map .nil).hom =
      (G.base.res s).hom ≫ G.exchange.hom := by
  apply G.swap.base.hom_ext
  intro x hx
  apply (G.swap.sub s).swap.base.hom_ext
  intro i hi
  rw [Category.assoc, PosSys.Hom.map_leg_hom, leg_exchange_leg_assoc,
    Category.assoc, G.base.res_leg_hom_assoc, leg_exchange_leg]
  rw [(G.swap.row hx).res_leg_hom]

end PGrid

end BSD.P4.Snake

end OAI.NumberTheory.BirchSwinnertonDyer
