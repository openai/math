module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Snake.Grid


@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits BSD.SharedCat
open scoped Cut ZeroObject

namespace BSD.P4.Snake

variable {ι T C : Type*} [LinearOrder ι] [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
  [Category* C] [Abelian C] {S : Scene ι T}

variable {I I' J J' : Finset ι} {i j k : ι} {F : List (Edge ι)}

/-- Eval data: cap each row of `G` by an extra vertex, namely
the outer index itself. `W` is the system of cap fibers ("roof"). -/
structure Eval (G : PGrid S C I J) (W : NegSys S C J) where
  cap {i : ι} (hi : i ∈ J) : (G.row hi).Cap i (W.v hi)
  guard {i j x : ι} (hi : i ∈ J) (hj : j ∈ J) (lt : i < j) (hx : x ∈ I) :
    S.guard (x,i) (i,j) (x,j)
  mix {i j x : ι} (hi : i ∈ J) (hj : j ∈ J) (lt : i < j) (hx : x ∈ I)
    (F : List (Edge ι)) (e : S.Covers F [(i,j)]) (ei : S.Covers F [(x,i)])
    (ej : S.Covers F [(x,j)]) :
    ((G.t hi hj lt).v hx).ar F e ≫ ((cap hi).t hx).ar F ei =
    ((cap hj).t hx).ar F ej ≫ (W.t hi hj lt).ar F e

namespace Eval

attribute [reassoc] mix

variable {G : PGrid S C I J} {W : NegSys S C J} (E : Eval G W)

abbrev atRow (hi : i ∈ J) : PPair (E.cap hi).req :=
  (E.cap hi).pair

@[reassoc]
lemma mix_arm (hi : i ∈ J) (hj : j ∈ J) (lt : i < j) {x} (hx : x ∈ I)
    (e : S.Covers F [(i,j)]) (ei : S.Covers F [(x,i)]) (ej : S.Covers F [(x,j)]) :
    (G.base.t hi hj lt).ar F e ≫ ((E.cap hi).req.arm hx).ar F ei =
    ((E.cap hj).req.arm hx).ar F ej ≫ (W.t hi hj lt).ar F e := by
  rw [PosSys.Cap.arm, PosSys.Cap.arm, On.pre_ar, On.pre_ar]
  rw [G.t_leg_assoc, E.mix hi hj lt hx F e ei ej, Category.assoc]

def transport (hi : i ∈ J) (hj : j ∈ J) (lt : i < j) :
    On [(i,j)] (E.atRow hj).bundle (E.atRow hi).bundle :=
  (E.atRow hi).lift (.one G.disj hi _)
    ((G.base.t hi hj lt).pre (E.atRow hj).short)
    ((W.t hi hj lt).pre (E.atRow hj).top) (by
      intro x hx F e ei
      have ej := Scene.Covers.guard (E.guard hi hj lt hx) ei e
      rw [On.pre_ar, On.pre_ar]
      rw [Category.assoc, E.mix_arm hi hj lt hx e ei ej, PPair.leg_assoc])

@[reassoc]
lemma transport_short (hi : i ∈ J) (hj : j ∈ J) (lt : i < j) (e : S.Covers F [(i,j)]) :
    (E.transport hi hj lt).ar F e ≫ (E.atRow hi).short.ar F .nil =
    (E.atRow hj).short.ar F .nil ≫ (G.base.t hi hj lt).ar F e :=
  (E.atRow hi).lift_short _ _ _ _ e

@[reassoc]
lemma transport_top (hi : i ∈ J) (hj : j ∈ J) (lt : i < j) (e : S.Covers F [(i,j)]) :
    (E.transport hi hj lt).ar F e ≫ (E.atRow hi).top.ar F .nil =
    (E.atRow hj).top.ar F .nil ≫ (W.t hi hj lt).ar F e :=
  (E.atRow hi).lift_top _ _ _ _ e

/-- Pair system: tip before taking the outer tuple. -/
abbrev pair : NegSys S C J where
  v hi := (E.atRow hi).bundle
  t := E.transport
  guard := G.guardOut
  tri hi hj hk ij jk F a b c := by
    have ei := Scene.Covers.guard (G.guardOut hi hj hk ij jk) .head .tail
    apply On.tri (c.cons b) .tail ei .head
    apply (E.atRow hi).ext (.two G.disj hi hj ij.ne _ _)
    · rw [Category.assoc, transport_short, transport_short_assoc, transport_short,
        G.base.tri _ _ _ _ _ _ ei .tail .head]
    · rw [Category.assoc, transport_top, transport_top_assoc, transport_top,
        W.tri _ _ _ _ _ _ ei .tail .head]

abbrev short : NegSys.Hom [] E.pair G.base where
  v hi := (E.atRow hi).short
  sq hi hj lt _ _ e := (E.transport_short hi hj lt e).symm

abbrev top : NegSys.Hom [] E.pair W where
  v hi := (E.atRow hi).top
  sq hi hj lt _ _ e := (E.transport_top hi hj lt e).symm

/-- Backward arrow for the span. -/
abbrev back : On [] E.pair.tuple G.base.tuple :=
  E.short.map .nil

variable {Y : Bundle S C}

/-- Forward arrow for the span. -/
def emit (a : ∀ ⦃i⦄ (hi : i ∈ J), On [] (W.v hi) Y) (h : W.Fits a) :
    On [] E.pair.tuple Y :=
  On.comp (E.top.map .nil) (W.desc .nil a h)

@[reassoc]
lemma emit_leg (a : ∀ ⦃i⦄ (hi : i ∈ J), On [] (W.v hi) Y) (h : W.Fits a)
    (hi : i ∈ J) (F : List (Edge ι)) :
    (E.pair.leg hi).ar F .nil ≫ (E.emit a h).ar F .nil =
      (E.atRow hi).top.ar F .nil ≫ (a hi).ar F .nil := by
  rw [emit, On.comp_ar, NegSys.Hom.map_leg_assoc,
    W.desc_leg]

@[reassoc]
lemma emit_leg_hom (a : ∀ ⦃i⦄ (hi : i ∈ J), On [] (W.v hi) Y) (h : W.Fits a)
    (hi : i ∈ J) :
    (E.pair.leg hi).hom ≫ (E.emit a h).hom =
      (E.atRow hi).top.hom ≫ (a hi).hom :=
  E.emit_leg a h hi []

end Eval

abbrev NegSys.const (Y : Bundle S C) (g : S.Tri J) : NegSys S C J where
  v _ := Y
  t _ _ _ := .id
  guard := g
  tri _ _ _ _ _ _ _ _ _ := by simp

namespace Eval

variable {G : PGrid S C I J} {Y : Bundle S C} {g : S.Tri J}
    (E : Eval G (NegSys.const Y g))

/-- Forward arrow for a constant roof system. -/
def fwd : On [] E.pair.tuple Y :=
  E.emit (fun _ _ => .id) fun _ _ _ _ _ _ _ _ => Category.id_comp _

@[reassoc]
lemma fwd_leg (hi : i ∈ J) (F : List (Edge ι)) :
    (E.pair.leg hi).ar F .nil ≫ E.fwd.ar F .nil = (E.atRow hi).top.ar F .nil := by
  rw [fwd, E.emit_leg, On.id_ar, Category.comp_id]

@[reassoc]
lemma fwd_leg_hom (hi : i ∈ J) :
    (E.pair.leg hi).hom ≫ E.fwd.hom = (E.atRow hi).top.hom :=
  E.fwd_leg hi []

end Eval

/-- Coeval data: cap each row of `G` by an extra vertex, namely
the outer index itself. `W` is the system of cap fibers ("roof"). -/
structure Coeval (G : NGrid S C I J) (W : PosSys S C J) where
  cap {i : ι} (hi : i ∈ J) : (G.row hi).Cap i (W.v hi)
  guard {i j x : ι} (hi : i ∈ J) (hj : j ∈ J) (lt : i < j) (hx : x ∈ I) :
    S.guard (x,i) (i,j) (x,j)
  mix {i j x : ι} (hi : i ∈ J) (hj : j ∈ J) (lt : i < j) (hx : x ∈ I)
    (F : List (Edge ι)) (e : S.Covers F [(i,j)]) (ei : S.Covers F [(x,i)])
    (ej : S.Covers F [(x,j)]) :
    ((cap hi).t hx).ar F ei ≫ ((G.t hi hj lt).v hx).ar F e =
    (W.t hi hj lt).ar F e ≫ ((cap hj).t hx).ar F ej

namespace Coeval

attribute [reassoc] mix

variable {G : NGrid S C I J} {W : PosSys S C J} (E : Coeval G W)

abbrev atRow (hi : i ∈ J) : NPair (E.cap hi).req :=
  (E.cap hi).pair

@[reassoc]
lemma mix_arm (hi : i ∈ J) (hj : j ∈ J) (lt : i < j) {x} (hx : x ∈ I)
    (e : S.Covers F [(i,j)]) (ei : S.Covers F [(x,i)]) (ej : S.Covers F [(x,j)]) :
    ((E.cap hi).req.arm hx).ar F ei ≫ (G.base.t hi hj lt).ar F e =
    (W.t hi hj lt).ar F e ≫ ((E.cap hj).req.arm hx).ar F ej := by
  rw [NegSys.Cap.arm, NegSys.Cap.arm, On.post_ar, On.post_ar]
  rw [Category.assoc, G.t_leg, E.mix_assoc hi hj lt hx F e ei ej]

def transport (hi : i ∈ J) (hj : j ∈ J) (lt : i < j) :
    On [(i,j)] (E.atRow hi).bundle (E.atRow hj).bundle :=
  (E.atRow hi).desc (.one G.disj hi _)
    ((G.base.t hi hj lt).post (E.atRow hj).short)
    ((W.t hi hj lt).post (E.atRow hj).top) (by
      intro x hx F e ei
      have ej := Scene.Covers.guard (E.guard hi hj lt hx) ei e
      rw [On.post_ar, On.post_ar]
      rw [E.mix_arm_assoc hi hj lt hx e ei ej, NPair.leg])

@[reassoc]
lemma transport_short (hi : i ∈ J) (hj : j ∈ J) (lt : i < j) (e : S.Covers F [(i,j)]) :
    (E.atRow hi).short.ar F .nil ≫ (E.transport hi hj lt).ar F e =
    (G.base.t hi hj lt).ar F e ≫ (E.atRow hj).short.ar F .nil :=
  (E.atRow hi).desc_short _ _ _ _ e

@[reassoc]
lemma transport_top (hi : i ∈ J) (hj : j ∈ J) (lt : i < j) (e : S.Covers F [(i,j)]) :
    (E.atRow hi).top.ar F .nil ≫ (E.transport hi hj lt).ar F e =
    (W.t hi hj lt).ar F e ≫ (E.atRow hj).top.ar F .nil :=
  (E.atRow hi).desc_top _ _ _ _ e

/-- Pair system: tip before taking the outer tuple. -/
abbrev pair : PosSys S C J where
  v hi := (E.atRow hi).bundle
  t := E.transport
  guard := G.guardOut
  tri hi hj hk ij jk F a b c := by
    have ei := Scene.Covers.guard (G.guardOut hi hj hk ij jk) .head .tail
    apply On.tri (c.cons b) ei .tail .head
    apply (E.atRow hi).ext (.two G.disj hi hj ij.ne _ _)
    · rw [transport_short_assoc, transport_short, transport_short,
        G.base.tri_assoc _ _ _ _ _ _ ei .tail .head]
    · rw [transport_top_assoc, transport_top, transport_top,
        W.tri_assoc _ _ _ _ _ _ ei .tail .head]

abbrev short : PosSys.Hom [] G.base E.pair where
  v hi := (E.atRow hi).short
  sq hi hj lt _ _ e := E.transport_short hi hj lt e

abbrev top : PosSys.Hom [] W E.pair where
  v hi := (E.atRow hi).top
  sq hi hj lt _ _ e := E.transport_top hi hj lt e

/-- Backward arrow for the span. -/
abbrev back : On [] G.base.tuple E.pair.tuple :=
  E.short.map .nil

variable {Y : Bundle S C}

/-- Forward arrow for the span. -/
def emit (a : ∀ ⦃i⦄ (hi : i ∈ J), On [] Y (W.v hi)) (h : W.Fits a) :
    On [] Y E.pair.tuple :=
  On.comp (W.lift .nil a h) (E.top.map .nil)

@[reassoc]
lemma emit_leg (a : ∀ ⦃i⦄ (hi : i ∈ J), On [] Y (W.v hi)) (h : W.Fits a)
    (hi : i ∈ J) (F : List (Edge ι)) :
    (E.emit a h).ar F .nil ≫ (E.pair.leg hi).ar F .nil =
      (a hi).ar F .nil ≫ (E.atRow hi).top.ar F .nil := by
  rw [emit, On.comp_ar, Category.assoc, PosSys.Hom.map_leg,
    W.lift_leg_assoc]

@[reassoc]
lemma emit_leg_hom (a : ∀ ⦃i⦄ (hi : i ∈ J), On [] Y (W.v hi)) (h : W.Fits a)
    (hi : i ∈ J) :
    (E.emit a h).hom ≫ (E.pair.leg hi).hom =
      (a hi).hom ≫ (E.atRow hi).top.hom :=
  E.emit_leg a h hi []

end Coeval

abbrev PosSys.const (Y : Bundle S C) (g : S.Tri J) : PosSys S C J where
  v _ := Y
  t _ _ _ := .id
  guard := g
  tri _ _ _ _ _ _ _ _ _ := by simp

namespace Coeval

variable {G : NGrid S C I J} {Y : Bundle S C} {g : S.Tri J}
    (E : Coeval G (PosSys.const Y g))

/-- Forward arrow for a constant roof system. -/
def fwd : On [] Y E.pair.tuple :=
  E.emit (fun _ _ => .id) fun _ _ _ _ _ _ _ _ => Category.id_comp _

@[reassoc]
lemma fwd_leg (hi : i ∈ J) (F : List (Edge ι)) :
    E.fwd.ar F .nil ≫ (E.pair.leg hi).ar F .nil = (E.atRow hi).top.ar F .nil := by
  rw [fwd, E.emit_leg, On.id_ar, Category.id_comp]

@[reassoc]
lemma fwd_leg_hom (hi : i ∈ J) :
    E.fwd.hom ≫ (E.pair.leg hi).hom = (E.atRow hi).top.hom :=
  E.fwd_leg hi []

end Coeval

end BSD.P4.Snake

end OAI.NumberTheory.BirchSwinnertonDyer
