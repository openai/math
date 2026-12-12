import OAI.CategoryTheory.DG.SeamSubstitution

/-!
An adjunction of marked arrows induces adjunctions on actions, including left and right whiskering
on a seam.
-/

namespace OAI.CategoryTheory.DG

noncomputable section

open _root_.CategoryTheory Category Functor

universe v v' v'' u u' u''

open OAI.Algebra.BigradedComplex BigradedDG
set_option backward.isDefEq.respectTransparency false

namespace BarGluing

section
variable {A B : DG.DGCat}

/-- An adjunction with pure q-shift. -/
structure GradedAdjunction (L : A ⟶ B) (R : B ⟶ A) where
  degree : ℤ
  unit : A.Obj → BundledGrassmannHom A
  counit : B.Obj → BundledGrassmannHom B
  src_unit (x) : (unit x).src = x
  dst_unit (x) : (unit x).dst = R.obj (L.obj x)
  src_counit (y) : (counit y).src = L.obj (R.obj y)
  dst_counit (y) : (counit y).dst = y
  gr_unit (x) : (unit x).Homogeneous (0,degree)
  gr_counit (y) : (counit y).Homogeneous (0,-degree)
  nat_unit (u : BundledGrassmannHom A) :
    u.compTotal (unit u.dst) = (unit u.src).compTotal ((u.map L).map R)
  nat_counit (v : BundledGrassmannHom B) :
    ((v.map R).map L).compTotal (counit v.dst) = (counit v.src).compTotal v
  left (x) :
    ((unit x).map L).compTotal (counit (L.obj x)) = .one (L.obj x)
  right (y) :
    (unit (R.obj y)).compTotal ((counit y).map R) = .one (R.obj y)

namespace GradedAdjunction

variable {L : A ⟶ B} {R : B ⟶ A} (c : GradedAdjunction L R)
open scoped GrassmannH

def η (x : A.Obj) : GrassmannHomH A x (R.obj (L.obj x)) :=
  (c.unit x).asHom (c.src_unit x) (c.dst_unit x)

def ε (y : B.Obj) : GrassmannHomH B (L.obj (R.obj y)) y :=
  (c.counit y).asHom (c.src_counit y) (c.dst_counit y)

theorem put_η (x : A.Obj) : BundledGrassmannHom.put (c.η x) = c.unit x := by rw [GradedAdjunction.η,BundledGrassmannHom.put_asHom]

theorem put_ε (y : B.Obj) : BundledGrassmannHom.put (c.ε y) = c.counit y := by rw [ε,BundledGrassmannHom.put_asHom]

theorem nat_η {x x'} (u : GrassmannHomH A x x') :
    c.η x' ⋄ₕ u = GrassmannH.via R (GrassmannH.via L u) ⋄ₕ c.η x := by
  apply BundledGrassmannHom.put_injective
  rw [← BundledGrassmannHom.put_compTotal, ← BundledGrassmannHom.put_compTotal, c.put_η, c.put_η]
  exact c.nat_unit (.put u)

theorem nat_ε {y y'} (v : GrassmannHomH B y y') :
    c.ε y' ⋄ₕ GrassmannH.via L (GrassmannH.via R v) = v ⋄ₕ c.ε y := by
  apply BundledGrassmannHom.put_injective
  rw [← BundledGrassmannHom.put_compTotal, ← BundledGrassmannHom.put_compTotal, c.put_ε, c.put_ε]
  exact c.nat_counit (.put v)

theorem zig (x) :
    c.ε (L.obj x) ⋄ₕ GrassmannH.via L (c.η x) = GrassmannH.ident B (L.obj x) := by
  apply BundledGrassmannHom.put_injective
  rw [← BundledGrassmannHom.put_compTotal, ← BundledGrassmannHom.map_put, c.put_ε, c.put_η]
  exact c.left x

theorem zag (y) :
    GrassmannH.via R (c.ε y) ⋄ₕ c.η (R.obj y) = GrassmannH.ident A (R.obj y) := by
  apply BundledGrassmannHom.put_injective
  rw [← BundledGrassmannHom.put_compTotal, ← BundledGrassmannHom.map_put, c.put_ε, c.put_η]
  exact c.right y

def homEquiv (x y) : GrassmannHomH B (L.obj x) y ≃ GrassmannHomH A x (R.obj y) where
  toFun v := GrassmannH.via R v ⋄ₕ c.η x
  invFun u := c.ε y ⋄ₕ GrassmannH.via L u
  left_inv v := by
    dsimp only
    rw [GrassmannH.via_mul, ← GrassmannH.mul_assoc, c.nat_ε, GrassmannH.mul_assoc, c.zig]
    exact GrassmannH.mul_one _
  right_inv u := by
    dsimp only
    rw [GrassmannH.via_mul, GrassmannH.mul_assoc, ← c.nat_η, ← GrassmannH.mul_assoc, c.zag]
    exact GrassmannH.one_mul _

end GradedAdjunction
end

open Seam
variable {C : Type u} [SubstitutionSystem.{v} C] {s : Seam.{u'}} {I : CompositionIndex s C}

/-- An action, in left-handed form. -/
structure ActionIndex (I : CompositionIndex s C) where
  space (p : s.Node) : TermContext C
  act (p q : s.Node) : ActiveMap ((space q).cons (I.homColor p q)) (space p)
  unit (p : s.Node) : atGenerator (act p p) (I.generator (.unit p)) = 𝟙 _
  composite {p q r} (a : NullaryArrow p q) (b : NullaryArrow q r) :
    atGenerator (act p r) (I.composite a b) = atGenerator (act q r) (I.generator b) ≫ atGenerator (act p q) (I.generator a)
  post {p q} (a : NullaryArrow p q) (r) :
    act q r ≫ atGenerator (act p q) (I.generator a) =
      consMap (I.left a r) (𝟙 _) ≫ act p r
  pre {p q} (a : NullaryArrow p q) (r) :
    consMap (𝟙 _) (atGenerator (act p q) (I.generator a)) ≫ act r p =
      consMap (I.right a r) (𝟙 _) ≫ act r q

namespace ActionIndex

variable {F G : SplitDiagram (TermContext C) DG.DGCat} (d : F.Segal)
    {p q : s.Node}
    (X : ActionIndex I)

abbrev action (X : ActionIndex I) (F : SplitDiagram (TermContext C) DG.DGCat) (a : NullaryArrow p q) :=
  F.act (atGenerator (X.act p q) (I.generator a))

abbrev whisk (X : ActionIndex I) (d : F.Segal) (m : NullaryHom F ctx⟦I.homColor p q⟧)
    (i : (F.obj (X.space q)).Obj) :=
  whiskerOp d (X.act p q) m (BundledGrassmannHom.one i)

variable {r : s.Node}

theorem whisk_post (a : NullaryArrow p q) (m : NullaryHom F ctx⟦I.homColor q r⟧)
    (i : (F.obj (X.space r)).Obj) :
    (X.whisk d m i).map (X.action F a) = X.whisk d (m.map (I.left a r)) i := by
  rw [whisk, action, whiskerOp_map, X.post, whiskerOp_consMap, SplitDiagram.act_id, BundledGrassmannHom.map_id]

theorem whisk_pre (a : NullaryArrow p q) (m : NullaryHom F ctx⟦I.homColor r p⟧)
    (i : (F.obj (X.space q)).Obj) :
    X.whisk d m ((X.action F a).obj i) = X.whisk d (m.map (I.right a r)) i := by
  have k := congrArg (fun f => whiskerOp d f m (BundledGrassmannHom.one i)) (X.pre a r)
  rw [whiskerOp_consMap,whiskerOp_consMap,SplitDiagram.act_id,BundledGrassmannHom.map_id,NullaryHom.map_id,BundledGrassmannHom.map_one] at k
  exact k

variable {a : NullaryArrow p q} {b : NullaryArrow q p}

private theorem triangle (a : NullaryArrow p q)
    (u v : NullaryHom F ctx⟦I.homColor p q⟧) (h : u.dst = v.src)
    (k : u.compTotal v = NullaryHom.one F (I.generator a)) (i : (F.obj (X.space q)).Obj) :
    (X.whisk d u i).compTotal (X.whisk d v i) = BundledGrassmannHom.one ((X.action F a).obj i) := by
  have e : (BundledGrassmannHom.one i).compTotal (BundledGrassmannHom.one i) = BundledGrassmannHom.one i := BundledGrassmannHom.one_compTotal (BundledGrassmannHom.one i)
  rw [whisk, whisk, whiskerOp_compTotal d _ _ (BundledGrassmannHom.one i) _ (BundledGrassmannHom.one i) h rfl,k,e,whiskerOp_one,BundledGrassmannHom.map_one]

def gradedAdjunction (X : ActionIndex I) (d : F.Segal) (w : GeneratorAdjunction I F a b) :
    GradedAdjunction (X.action F b) (X.action F a) where
  degree := w.degree
  unit := X.whisk d w.η
  counit := X.whisk d w.ε
  src_unit i := by
    rw [whisk, whiskerOp_src, w.srcη, X.unit, SplitDiagram.act_id]
    rfl
  dst_unit i := by
    rw [whisk, whiskerOp_dst, w.dstη, X.composite, SplitDiagram.act_comp]
    rfl
  src_counit i := by
    rw [whisk, whiskerOp_src, w.srcε, X.composite, SplitDiagram.act_comp]
    rfl
  dst_counit i := by
    rw [whisk, whiskerOp_dst, w.dstε, X.unit, SplitDiagram.act_id]
    rfl
  gr_unit i := by
    simpa only [add_zero] using
      whiskerOp_homogeneous d (X.act p p) _ _ w.grη (BundledGrassmannHom.homogeneous_one i)
  gr_counit i := by
    simpa only [add_zero] using
      whiskerOp_homogeneous d (X.act q q) _ _ w.grε (BundledGrassmannHom.homogeneous_one i)
  nat_unit u := by
    have k := whiskerOp_slide d (X.act p p) w.η u
    rw [w.srcη,w.dstη,X.unit,X.composite,SplitDiagram.act_id,BundledGrassmannHom.map_id,SplitDiagram.act_comp,BundledGrassmannHom.map_comp] at k
    exact k
  nat_counit v := by
    have k := whiskerOp_slide d (X.act q q) w.ε v
    rw [w.srcε,w.dstε,X.unit,X.composite,SplitDiagram.act_id,BundledGrassmannHom.map_id,SplitDiagram.act_comp,BundledGrassmannHom.map_comp] at k
    exact k
  left i := by
    rw [whisk_post,whisk_pre]
    exact X.triangle d b _ _ w.rightEndpoints w.rightTriangle i
  right i := by
    rw [whisk_pre,whisk_post]
    exact X.triangle d a _ _ w.leftEndpoints w.leftTriangle i

abbrev compositeSpace (p q : s.Node) := (X.space q).cons (I.homColor p q)

structure Change (X Y : ActionIndex I) where
  step (p : s.Node) : ActiveMap (X.space p) (Y.space p)
  compatible (p q : s.Node) : X.act p q ≫ step p =
    consMap (𝟙 _) (step q) ≫ Y.act p q

namespace Change

def same (X : ActionIndex I) : X.Change X where
  step p := 𝟙 _
  compatible p q := by rw [consMap_id,comp_id,id_comp]

variable {X Y : ActionIndex I} (k : X.Change Y) (τ : F ⟶ G)

def vertical (p : s.Node) : F.obj (X.space p) ⟶ G.obj (Y.space p) :=
  τ.app _ ≫ G.act (k.step p)

def paired (p q : s.Node) : F.obj (X.compositeSpace p q) ⟶ G.obj (Y.compositeSpace p q) :=
  τ.app _ ≫ G.act (consMap (𝟙 _) (k.step q))

theorem square (p q : s.Node) :
    CommSq (F.act (X.act p q)) (k.paired τ p q)
      (k.vertical τ p) (G.act (Y.act p q)) := by
  constructor
  rw [paired,vertical]
  erw [τ.natural_assoc,assoc]
  erw [← G.act_comp, k.compatible, G.act_comp]

theorem insertOp_square (p q : s.Node) (z : NullaryOp ctx⟦I.homColor p q⟧) :
    CommSq (F.act (insertOp z (X.space q))) (k.vertical τ q)
      (k.paired τ p q) (G.act (insertOp z (Y.space q))) := by
  constructor
  rw [paired,vertical]
  erw [τ.natural_assoc,assoc]
  erw [← G.act_comp, insertOp_consMap, comp_id, G.act_comp]

theorem action_square (a : NullaryArrow p q) :
    CommSq (X.action F a) (k.vertical τ q) (k.vertical τ p) (Y.action G a) := by
  rw [action,action,atGenerator,atGenerator,F.act_comp,G.act_comp]
  exact (k.insertOp_square τ p q _).horiz_comp (k.square τ p q)

open MonoidalCategory

theorem paired_split (p q : s.Node) :
    k.paired τ p q ≫ G.splitPartition (ContextPartition.first _ _) =
      F.splitPartition (ContextPartition.first _ _) ≫ (τ.app _ ⊗ₘ k.vertical τ q) := by
  rw [paired, assoc, consMap_split]
  erw [τ.split_assoc,tensorHom_comp_tensorHom]
  rw [SplitDiagram.act_id,comp_id]
  rfl

variable (e : G.Segal)

/-- Vertical map commutes with whiskering. -/
theorem whisk (m : NullaryHom F ctx⟦I.homColor p q⟧) (i : (F.obj (X.space q)).Obj) :
    (X.whisk d m i).map (k.vertical τ p) =
      Y.whisk e (m.mapDiagram τ) ((k.vertical τ q).obj i) := by
  rw [ActionIndex.whisk, vertical, BundledGrassmannHom.map_comp, whiskerOp_mapDiagram d e, whiskerOp_map,
      k.compatible, whiskerOp_consMap, NullaryHom.map_id, ← BundledGrassmannHom.map_comp, BundledGrassmannHom.map_one]
  rfl

theorem unit (w : GeneratorAdjunction I F a b) (i : (F.obj (X.space p)).Obj) :
    ((X.gradedAdjunction d w).unit i).map (k.vertical τ p) =
      (Y.gradedAdjunction e (w.mapDiagram τ)).unit ((k.vertical τ p).obj i) :=
  Change.whisk d k τ e w.η i

theorem counit (w : GeneratorAdjunction I F a b) (i : (F.obj (X.space q)).Obj) :
    ((X.gradedAdjunction d w).counit i).map (k.vertical τ q) =
      (Y.gradedAdjunction e (w.mapDiagram τ)).counit ((k.vertical τ q).obj i) :=
  Change.whisk d k τ e w.ε i

end Change
end ActionIndex
end BarGluing

end

end OAI.CategoryTheory.DG

namespace OAI.CategoryTheory.DG

noncomputable section

open _root_.CategoryTheory Category Functor

universe v v' v'' u u' u''

open OAI.Algebra.BigradedComplex BigradedDG
set_option backward.isDefEq.respectTransparency false

namespace Seam

variable (s : Seam.{u})

def backwards : Seam where
  Node := s.Node
  Mark p q := s.Mark q p
  Closed := s.Closed

namespace NullaryArrow
variable {s} {p q : s.Node}

def swap : NullaryArrow p q → NullaryArrow (s := s.backwards) q p := by
  intro x
  cases x with
  | unit => exact .unit _
  | mark m => exact .mark m

def unswap : NullaryArrow (s := s.backwards) q p → NullaryArrow p q :=
  swap (s := s.backwards)

theorem swapped (a : NullaryArrow p q) : a.swap.unswap = a := by cases a <;> rfl
private theorem unswap_unit (p : s.Node) :
    (NullaryArrow.unit (s := s.backwards) p).unswap = .unit p := rfl

end NullaryArrow
end Seam

namespace BarGluing

open Seam

variable {s : Seam.{u}} {C : Type u'} [SubstitutionSystem.{v} C]

def CompositionIndex.turn (I : CompositionIndex s C) :
    CompositionIndex s.backwards C where
  homColor p q := I.homColor q p
  generator a := I.generator (NullaryArrow.unswap (s := s) a)
  composite a b := I.composite (NullaryArrow.unswap (s := s) b) (NullaryArrow.unswap (s := s) a)
  left a r := I.right (NullaryArrow.unswap (s := s) a) r
  right a r := I.left (NullaryArrow.unswap (s := s) a) r
  right_unit a := I.left_unit (NullaryArrow.unswap (s := s) a)
  left_unit a := I.right_unit (NullaryArrow.unswap (s := s) a)
  middle a b := (I.middle (NullaryArrow.unswap (s := s) a) (NullaryArrow.unswap (s := s) b)).symm

def MarkedComposition.turn (L : MarkedComposition s) : MarkedComposition s.backwards where
  arrowCat p q := L.arrowCat q p
  generator a := L.generator a.unswap
  composite a b := L.composite b.unswap a.unswap
  left a r := L.right a.unswap r
  right a r := L.left a.unswap r

namespace MarkedComposition

variable {L : MarkedComposition s} {p q : s.Node} {a : NullaryArrow p q} {b : NullaryArrow q p}

private def flip {m : NullaryArrow (s := s.backwards) q p} {n : NullaryArrow (s := s.backwards) p q}
    (d : L.Adj m.unswap n.unswap) : L.turn.Adj n m :=
  ⟨d.η,d.ε,d.degree,d.grη,d.grε,d.rightTriangle,d.leftTriangle⟩

def Adj.turn (d : L.Adj a b) : L.turn.Adj b.swap a.swap := by
  apply flip
  rw [NullaryArrow.swapped,NullaryArrow.swapped]
  exact d

theorem turn_swap_generator (a : NullaryArrow p q) : L.turn.generator a.swap = L.generator a :=
  congrArg L.generator a.swapped

theorem Rigid.turn (r : L.Rigid) : L.turn.Rigid := by
  constructor
  · intro q p M h
    apply r.left p q M
    rintro ⟨a,b,⟨d⟩⟩
    have g := h ⟨a.swap,b.swap,⟨d.turn⟩⟩
    dsimp only at g
    erw [turn_swap_generator] at g
    exact g
  · intro q p M h
    apply r.right p q M
    rintro ⟨a,b,⟨d⟩⟩
    have g := h ⟨a.swap,b.swap,⟨d.turn⟩⟩
    dsimp only at g
    erw [turn_swap_generator] at g
    exact g

end MarkedComposition
end BarGluing

namespace Seam

open Color BarGluing

local macro "substExt" : tactic => `(tactic|
  (apply BarGluing.subst_ext
   repeat' (refine BarGluing.tuple_cons ?_; intro)
   refine BarGluing.tuple_nil ?_))

section

open WordTerm
variable {s : Seam.{u}} {w : TermContext s.Color} {p q r t i j : s.Node}

theorem subst_merge (a : WordTerm w (arrow p q)) (b : WordTerm w (arrow q r)) (m : WordTerm w (bimodule i j)) :
    subst (mergeTwo p q r i j) vt⟦a,b,m⟧ = vt⟦a.stack b,m⟧ := by
  rw [mergeTwo,subst_act,substTerms_cons,substTerms_cons,substTerms_nil,stack_sub,
    var_sub,var_sub,var_sub]
  rfl

theorem subst_LL (a : WordTerm w (arrow p q)) (b : WordTerm w (arrow q r)) (m : WordTerm w (bimodule r t)) :
    subst (LL p q r t) vt⟦a,b,m⟧ = vt⟦a,b.left m⟧ := by
  rw [LL,subst_act,substTerms_cons,substTerms_cons,substTerms_nil,left_sub,
    var_sub,var_sub,var_sub]
  rfl

theorem subst_RR (a : WordTerm w (arrow p q)) (b : WordTerm w (arrow q r)) (m : WordTerm w (bimodule t p)) :
    subst (RR p q r t) vt⟦a,b,m⟧ = vt⟦b,m.right a⟧ := by
  rw [RR,subst_act,substTerms_cons,substTerms_cons,substTerms_nil,right_sub,
    var_sub,var_sub,var_sub]
  rfl

theorem subst_LR (a : WordTerm w (arrow p q)) (b : WordTerm w (arrow r t)) (m : WordTerm w (bimodule q r)) :
    subst (LR p q r t) vt⟦a,b,m⟧ = vt⟦b,a.left m⟧ := by
  rw [LR,subst_act,substTerms_cons,substTerms_cons,substTerms_nil,left_sub,
    var_sub,var_sub,var_sub]
  rfl

theorem subst_RL (a : WordTerm w (arrow p q)) (b : WordTerm w (arrow r t)) (m : WordTerm w (bimodule q r)) :
    subst (RL p q r t) vt⟦a,b,m⟧ = vt⟦a,m.right b⟧ := by
  rw [RL,subst_act,substTerms_cons,substTerms_cons,substTerms_nil,right_sub,
    var_sub,var_sub,var_sub]
  rfl

def swapFirstTwo (a b c : s.Color) :
    BarGluing.ActiveMap ctx⟦a,b,c⟧ ctx⟦b,a,c⟧ :=
  contextHom⟦_, _ | .var _ 1,.var _ 0,.var _ 2⟧

theorem subst_swapFirstTwo {a b c : s.Color} (v : WordTerm w a) (u : WordTerm w b) (t : WordTerm w c) :
    subst (swapFirstTwo a b c) vt⟦v,u,t⟧ = vt⟦u,v,t⟧ := by
  rw [swapFirstTwo,subst_act,substTerms_cons,substTerms_cons,substTerms_cons,substTerms_nil,
      var_sub,var_sub,var_sub]
  rfl

end

local macro "proveAction" : tactic => `(tactic|
  (substExt
   simp only [BarGluing.CompositionIndex.turn, Seam.colorComposition, Seam.NullaryArrow.unswap_unit, Seam.NullaryArrow.swapped,
     BarGluing.subst_atGenerator, BarGluing.subst_consMap, BarGluing.subst_id, BarGluing.subst_comp, BarGluing.head_cons,
     BarGluing.subst_generator, BarGluing.subst_composite, BarGluing.subst_generator_left, BarGluing.subst_generator_right,
     Seam.subst_merge, Seam.subst_LL, Seam.subst_RR, Seam.subst_LR, Seam.subst_RL, Seam.subst_swapFirstTwo,
     BarGluing.subst_stack, BarGluing.subst_left, BarGluing.subst_right,
     BarGluing.generatorTerm_unit, WordTerm.left_left, WordTerm.unit_left, WordTerm.right_right, WordTerm.right_unit,
     WordTerm.stack_assoc, WordTerm.unit_stack, WordTerm.stack_unit, WordTerm.right_left]))

variable (s : Seam.{u})

def withLeft (t : s.Node) : ActionIndex s.colorComposition where
  space p := ctx⟦bimodule p t⟧
  act p q := left p q t
  unit p := by proveAction
  composite a b := by proveAction
  post a r := by proveAction
  pre a r := by proveAction

def withRight (t : s.Node) : ActionIndex s.colorComposition.turn where
  space p := ctx⟦bimodule t p⟧
  act p q := right t q p
  unit p := by proveAction
  composite a b := by proveAction
  post a r := by proveAction
  pre a r := by proveAction

def beforeLeft (r t : s.Node) : ActionIndex s.colorComposition where
  space p := ctx⟦arrow p r,bimodule r t⟧
  act p q := mergeTwo p q r r t
  unit p := by proveAction
  composite a b := by proveAction
  post a r := by proveAction
  pre a r := by proveAction

def beforeRight (t r : s.Node) : ActionIndex s.colorComposition.turn where
  space p := ctx⟦arrow r p,bimodule t r⟧
  act p q := swapFirstTwo _ _ _ ≫ mergeTwo r q p t r
  unit p := by proveAction
  composite a b := by proveAction
  post a r := by proveAction
  pre a r := by proveAction

def acrossRight (r t : s.Node) : ActionIndex s.colorComposition where
  space p := ctx⟦arrow r t,bimodule p r⟧
  act p q := LR p q r t
  unit p := by proveAction
  composite a b := by proveAction
  post a r := by proveAction
  pre a r := by proveAction

def lowersLeft (r t : s.Node) :
    (s.beforeLeft r t).Change (s.withLeft t) where
  step p := left p r t
  compatible p q := by dsimp only [beforeLeft,withLeft]; proveAction

def lowersRight (t r : s.Node) :
    (s.beforeRight t r).Change (s.withRight t) where
  step p := right t r p
  compatible p q := by dsimp only [beforeRight,withRight]; proveAction

def lowersAcross (r t : s.Node) :
    (s.acrossRight r t).Change (s.withLeft t) where
  step p := right p r t
  compatible p q := by dsimp only [acrossRight,withLeft]; proveAction

variable {s}

theorem swapFirstTwo_swapFirstTwo (a b c : s.Color) :
    swapFirstTwo a b c ≫ swapFirstTwo b a c = 𝟙 _ := by proveAction

instance (a b c : s.Color) : IsIso (swapFirstTwo a b c) :=
  ⟨_,swapFirstTwo_swapFirstTwo ..,swapFirstTwo_swapFirstTwo ..⟩

theorem LL_eq (p q r t : s.Node) :
    LL p q r t = consMap (𝟙 _) (left q r t) := by proveAction

theorem RR_eq (p q r t : s.Node) :
    RR p q r t = swapFirstTwo _ _ _ ≫ consMap (𝟙 _) (right t p q) := by proveAction

theorem RL_eq (p q r t : s.Node) :
    RL p q r t = consMap (𝟙 _) (right q r t) := by proveAction

end Seam

end

end OAI.CategoryTheory.DG
