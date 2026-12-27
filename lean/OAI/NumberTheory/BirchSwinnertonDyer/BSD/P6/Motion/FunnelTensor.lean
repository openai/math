module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Motion.Funnel
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.PMBase.StaticKron

/-!
# External products in jet tests

The tensor product of two jet-equivariant arrows is jet-equivariant
on tensor-product static actions. To see this we study a tensor
product in which only one factor has a series variable, using
a permutation moving the jet indices to the correct factor.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

namespace BSD.P6.Motion

open P3.Vol Log
open Log.Proj (Rep Relabel)

variable {C : Type*} [Category C] [Preadditive C] [Linear ℝ C] [CostCat C]
variable {W : C} {I J D : Type}

section Scalar
variable {B E : Base W J}

omit [CostCat C] in
theorem Base.Change.scalar {E : Base W I} {g : I → J} (r : B.Change g E) :
    B.scalar.Change g E.scalar := ⟨r.poly,le_rfl,r.precision⟩

omit [CostCat C] in
theorem Base.Change.extScalar (r : B.Change (fun i => i) E) :
    E.External B.scalar E :=
  ⟨.refl _, B.scalarRight.right.trans r, E.scalarRight.commute⟩

theorem EdgeKit.std_scalar (G : EdgeKit W D) (r : B.Change (fun i => i) E)
    {s : J → Log.Shape} (hs : B.Static s)
    {X Y} (a : (G.edge E).Hom X Y) :
    (G.tensor r.extScalar).edge a (G.std B.scalar hs) =
      (G.tensor E.scalarRight).edge a (G.std E.scalar (r.static hs)) := by
  have h := G.pull_tensor r.extScalar E.scalarRight (.refl E) r.scalar (.refl E)
    a (G.std B.scalar hs)
  rw [pull_refl, pull_refl, pull_std] at h
  exact h

end Scalar

namespace Funnel

variable [CostLinear ℝ C]
variable {M N P : PMBase W I} {A B E : Base W J}
variable {f : J × D → I} {O : Stylus J}
variable (F : Funnel M f O A) (H : Funnel N f O B) (K : Funnel P f O E)
variable (G : EdgeKit W D) (t : A.External B E)
variable (s : Kronecker M.arch.ctrl N.arch.ctrl P.arch.ctrl)
variable (k : Kronecker M.ctrl N.ctrl P.ctrl)

/-- Plain external product of edges. -/
@[instance_reducible] def tensorPlain (t : A.External B E) :
    Bimod.Map₂ (F.plain G) (H.plain G) (K.plain G) s.obj s.map where
  edge := (G.tensor t).edge
  add_left := (G.tensor t).add_left
  add_right := (G.tensor t).add_right
  pre x a y b := ((G.tensor t).pre ..).trans (by
    rw [← s.reindex_map (t.kron D) F.reindex H.reindex K.reindex x y]
    rfl)
  post a x b y := ((G.tensor t).post ..).trans (by
    rw [← s.reindex_map (t.kron D) F.reindex H.reindex K.reindex x y]
    rfl)

variable {X X' : M.arch.Cat} {Y Y' : N.arch.Cat}

omit [CostLinear ℝ C] in
private theorem comp_rel {X Y Z X' Y' Z'}
    {a : (G.edge E).Hom X X'} {b : (G.edge E).Hom Y Y'} {c : (G.edge E).Hom Z Z'}
    {r : Relabel X Y} {r' : Relabel X' Y'} {q : Relabel Y Z} {q' : Relabel Y' Z'}
    (h : (G.edge E).Square a b r.hom r'.hom)
    (j : (G.edge E).Square b c q.hom q'.hom) :
    (G.edge E).Square a c (r.trans q).hom (r'.trans q').hom := by
  rw [← Relabel.hom_comp, ← Relabel.hom_comp]
  exact h.comp j

omit [CostLinear ℝ C] in
private theorem inv_rel {X Y X' Y'} {a : (G.edge E).Hom X X'} {b : (G.edge E).Hom Y Y'}
    {r : Relabel X Y} {q : Relabel X' Y'}
    (h : (G.edge E).Square a b r.hom q.hom) :
    (G.edge E).Square b a r.symm.hom q.symm.hom :=
  Bimod.Square.inv' (f := r.iso) (g := q.iso) h

omit [CostLinear ℝ C] in
private theorem kron_rel {X Y X' Y' U V U' V'}
    {a : (G.edge A).Hom X X'} {b : (G.edge A).Hom Y Y'}
    {a' : (G.edge B).Hom U U'} {b' : (G.edge B).Hom V V'}
    {r : Relabel X Y} {r' : Relabel X' Y'} {q : Relabel U V} {q' : Relabel U' V'}
    (h : (G.edge A).Square a b r.hom r'.hom)
    (j : (G.edge B).Square a' b' q.hom q'.hom) :
    (G.edge E).Square ((G.tensor t).edge a a') ((G.tensor t).edge b b')
      (r.kron (t.kron D) q).hom (r'.kron (t.kron D) q').hom := by
  rw [← Relabel.kron_hom, ← Relabel.kron_hom]
  exact (G.tensor t).square h j

omit [CostLinear ℝ C] in
private theorem refl_rel {X X'} (a : (G.edge A).Hom X X') :
    (G.edge A).Square a a (Relabel.refl X).hom (Relabel.refl X').hom :=
  Bimod.Square.id ..

/-- Slide the jet index to the right. -/
def slide (U : A.Cat D) (Y : N.arch.Cat) :
    Relabel ((t.kron D).obj U (H.window.obj (N.static.functor.obj Y)))
      ((t.right.extScalar.kron D).obj ((t.kron D).obj U (H.reindex.functor.obj Y)) H.shutter) :=
  ((Relabel.refl U).kron (t.kron D) (H.focus Y).symm).trans
    ((t.kron D).assoc (t.right.extScalar.kron D) (B.scalarRight.kron D) (t.kron D)
      U (H.reindex.functor.obj Y) H.shutter).symm

theorem slide_square {U U'}
    (a : (G.edge A).Hom U U') (b : (H.plain G).Hom Y Y') :
    (G.edge E).Square
      ((G.tensor t).edge a ((H.embed G).edge b))
      ((G.tensor t.right.extScalar).edge ((G.tensor t).edge a b) (G.std B.scalar H.size))
      (H.slide t U Y).hom (H.slide t U' Y').hom :=
  comp_rel G (kron_rel G t (refl_rel G a) (inv_rel G (H.focus_square G b)))
    (inv_rel G (G.assoc t t.right.extScalar B.scalarRight t a b (G.std B.scalar H.size)))

def east (X : M.arch.Cat) (Y : N.arch.Cat) :
    Relabel ((t.kron D).obj (F.reindex.functor.obj X)
        (H.window.obj (N.static.functor.obj Y)))
      (K.window.obj (P.static.functor.obj (s.obj X Y))) :=
  (H.slide t (F.reindex.functor.obj X) Y).trans (K.focus (s.obj X Y))

theorem east_square
    (a : (F.plain G).Hom X X') (b : (H.plain G).Hom Y Y') :
    (G.edge E).Square
      ((G.tensor t).edge a ((H.embed G).edge b))
      ((K.embed G).edge ((F.tensorPlain H K G s t).edge a b))
      (F.east H K t s X Y).hom (F.east H K t s X' Y').hom := by
  have h := H.slide_square G t a b
  rw [G.std_scalar t.right] at h
  exact comp_rel G h (K.focus_square G ((F.tensorPlain H K G s t).edge a b))

def west (X : M.arch.Cat) (Y : N.arch.Cat) :
    Relabel ((t.swap.kron D).obj (H.reindex.functor.obj Y)
        (F.window.obj (M.static.functor.obj X)))
      (K.window.obj (P.static.functor.obj (s.obj X Y))) :=
  ((F.slide t.swap (H.reindex.functor.obj Y) X).trans
    (((t.swap.kron D).braid (t.kron D) _ _).kron (t.left.extScalar.kron D)
      (Relabel.refl F.shutter))).trans (K.focus (s.obj X Y))

theorem west_square
    (a : (F.plain G).Hom X X') (b : (H.plain G).Hom Y Y') :
    (G.edge E).Square
      ((G.tensor t.swap).edge b ((F.embed G).edge a))
      ((K.embed G).edge ((F.tensorPlain H K G s t).edge a b))
      (F.west H K t s X Y).hom (F.west H K t s X' Y').hom := by
  have h := comp_rel G (F.slide_square G t.swap b a)
    (kron_rel G t.left.extScalar (G.braid t.swap b a) (refl_rel G (G.std A.scalar F.size)))
  rw [G.std_scalar t.left] at h
  exact comp_rel G h (K.focus_square G ((F.tensorPlain H K G s t).edge a b))

theorem east_natural (x : X ⟶ X') (y : N.static.functor.obj Y ⟶ N.static.functor.obj Y') :
    (t.kron D).map (F.reindex.functor.map x) (H.window.map y) ≫ (F.east H K t s X' Y').hom =
      (F.east H K t s X Y).hom ≫ K.window.map
        (PMBase.staticMap k s (M.static.functor.map x) y) := by
  induction x using Log.Proj.Hom.induction
  induction y using Log.Proj.Hom.induction
  rename_i x y
  rw [Reindex.map_arrow, Transform.map_arrow, Kronecker.map_arrow, Transform.map_arrow,
    PMBase.staticMap_arrow, Transform.map_arrow]
  apply Relabel.square
  intro p i j
  exact Stylus.twine_const_mul_apply _ _ _
    (entire N y.good (f p) i.2.1 j.2.1)
    (x.mat (f p) i.1 j.1)
    (entire M (M.good_static x.good) (f p) i.1 j.1)
    i.2.2 j.2.2

theorem west_natural (x : M.static.functor.obj X ⟶ M.static.functor.obj X') (y : Y ⟶ Y') :
    (t.swap.kron D).map (H.reindex.functor.map y) (F.window.map x) ≫
        (F.west H K t s X' Y').hom =
      (F.west H K t s X Y).hom ≫ K.window.map
        (PMBase.staticMap k s x (N.static.functor.map y)) := by
  induction x using Log.Proj.Hom.induction
  induction y using Log.Proj.Hom.induction
  rename_i x y
  rw [Reindex.map_arrow, Transform.map_arrow, Kronecker.map_arrow, Transform.map_arrow,
    PMBase.staticMap_arrow, Transform.map_arrow]
  apply Relabel.square
  intro p i j
  exact (Stylus.twine_mul_const_apply _ _ _
    (entire M x.good (f p) i.2.1 j.2.1)
    (y.mat (f p) i.1 j.1)
    (entire N (N.good_static y.good) (f p) i.1 j.1)
    i.2.2 j.2.2).trans
    ((t.kron D).commute (F.good x.good) (H.reindex.good y.good) p i.2 j.2 i.1 j.1).eq

/-- Intertwining after jets, for a static pair of edges as vertical maps. -/
abbrev Square (a : (F.plain G).Hom X X') {Z Z' : M.arch.Cat}
    (c : (F.plain G).Hom Z Z')
    (x : M.static.functor.obj X ⟶ M.static.functor.obj Z)
    (x' : M.static.functor.obj X' ⟶ M.static.functor.obj Z') : Prop :=
  (F.jet G).Square ((F.embed G).edge a) ((F.embed G).edge c) x x'

private theorem east_whisker {U U' : N.arch.Cat}
    (a : (F.plain G).Hom X X') {b : (H.plain G).Hom Y Y'} {d : (H.plain G).Hom U U'}
    {y y'} (hy : H.Square G b d y y') :
    K.Square G ((F.tensorPlain H K G s t).edge a b) ((F.tensorPlain H K G s t).edge a d)
      (PMBase.staticMap k s (M.static.functor.map (𝟙 X)) y)
      (PMBase.staticMap k s (M.static.functor.map (𝟙 X')) y') := by
  have h : (G.edge A).Square a a (F.reindex.functor.map (𝟙 X)) (F.reindex.functor.map (𝟙 X')) := by
    rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]
    exact Bimod.Square.id ..
  apply (F.east_square H K G t s a b).cancel_left.mp
  rw [← F.east_natural H K, ← F.east_natural H K]
  exact ((G.tensor t).square h hy).comp (F.east_square H K G t s a d)

private theorem west_whisker {Z Z' : M.arch.Cat}
    {a : (F.plain G).Hom X X'} {c : (F.plain G).Hom Z Z'}
    (b : (H.plain G).Hom Y Y')
    {x x'} (hx : F.Square G a c x x') :
    K.Square G ((F.tensorPlain H K G s t).edge a b) ((F.tensorPlain H K G s t).edge c b)
      (PMBase.staticMap k s x (N.static.functor.map (𝟙 Y)))
      (PMBase.staticMap k s x' (N.static.functor.map (𝟙 Y'))) := by
  have h : (G.edge B).Square b b (H.reindex.functor.map (𝟙 Y)) (H.reindex.functor.map (𝟙 Y')) := by
    rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]
    exact Bimod.Square.id ..
  apply (F.west_square H K G t s a b).cancel_left.mp
  rw [← F.west_natural H K, ← F.west_natural H K]
  exact ((G.tensor t.swap).square h hx).comp (F.west_square H K G t s c b)

/-- External product respects jet equivariance. -/
theorem tensor_square {Z Z' : M.arch.Cat} {U U' : N.arch.Cat}
    {a : (F.plain G).Hom X X'} {b : (H.plain G).Hom Y Y'}
    {c : (F.plain G).Hom Z Z'} {d : (H.plain G).Hom U U'}
    {x x' y y'} (hx : F.Square G a c x x') (hy : H.Square G b d y y') :
    K.Square G ((F.tensorPlain H K G s t).edge a b) ((F.tensorPlain H K G s t).edge c d)
      (PMBase.staticMap k s x y) (PMBase.staticMap k s x' y') := by
  have h := (F.west_whisker H K G t s k b hx).comp (F.east_whisker H K G t s k c hy)
  simp only [← PMBase.staticMap_comp, CategoryTheory.Functor.map_id,
    Category.id_comp, Category.comp_id] at h
  exact h

end Funnel

/-- Repeat a raw edge to a row-static family. -/
abbrev EdgeKit.copies {A : Base W J} (G : EdgeKit W D)
    {s : J → Log.Shape} (hs : A.Static s)
    {X Y : A.FCat D} (c : (G.raw A).Hom X Y) :=
  (G.tensorRaw A.scalarRight).edge c (G.mask A.scalar hs)

namespace Funnel

variable {M : PMBase W I} {A : Base W J} {f : J × D → I} {O : Stylus J}
variable (F : Funnel M f O A) (G : EdgeKit W D)

/-- Format at jets. -/
abbrev screen {m} (hm : M.Size m) : A.FCat D :=
  ⟨_, F.size_format hm⟩

/-- Looking at the jets, on free shapes. -/
abbrev send [CostLinear ℝ C] {m n} {a : PMMF W m n} (ha : M.Good a) :
    F.screen ha.col ⟶ F.screen ha.row :=
  ⟨_, F.good ha⟩

/-- Repeat a raw edge arrow to jets. -/
abbrev repeatEdge {X Y : A.FCat D} (c : (G.raw A).Hom X Y) :=
  G.copies F.size c

variable [CostLinear ℝ C] {X Y : M.arch.Cat}

/-- Jet test through free representatives. For the application to sliding global arrows, see
`OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Route.test_arrow_iff`. -/
lemma arrow_iff (a : (F.plain G).Hom X X) (b : (F.plain G).Hom Y Y)
    (q : Rep (M.static.functor.obj X) (M.static.functor.obj Y)) :
    F.Square G a b q.arrow q.arrow ↔
    (G.raw A).Equivar (F.send q.good) (F.repeatEdge G a.val) (F.repeatEdge G b.val) := by
  change (G.edge A).Equivar (F.transform.functor.map q.arrow)
    ((F.embed G).edge a) ((F.embed G).edge b) ↔ _
  rw [Transform.map_arrow]
  refine ((G.raw A).square_arrow_iff (G.precise A)
    ((F.embed G).edge a) ((F.embed G).edge b)
    (F.transform.mapRep q) (F.transform.mapRep q)).trans ?_
  rw [F.embed_val G a, F.embed_val G b]
  rfl

end Funnel

end BSD.P6.Motion

end OAI.NumberTheory.BirchSwinnertonDyer
