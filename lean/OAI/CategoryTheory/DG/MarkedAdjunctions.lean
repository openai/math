import OAI.CategoryTheory.DG.GrassmannH.HomogeneousMaps
import OAI.CategoryTheory.DG.MarkedComposition

/-!
Adjunctions between marked generators in the cohomology category characterize rigidity of a seam.
-/

namespace OAI.CategoryTheory.DG

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

open _root_.CategoryTheory Category Functor

universe v v' v'' u u' u''

open OAI.Algebra.BigradedComplex BigradedDG
set_option backward.isDefEq.respectTransparency false

namespace BarGluing

open scoped GrassmannH
open MonoidalCategory

@[ext]
structure BundledGrassmannHom (A : DG.DGCat) where
  src : A.Obj
  dst : A.Obj
  val : GrassmannHomH A src dst

namespace BundledGrassmannHom

variable {A B C : DG.DGCat} {a b c : BundledGrassmannHom A} {x y z : A.Obj} {g g' : Degree}

def Homogeneous (a : BundledGrassmannHom A) (g : Degree) : Prop :=
  GrassmannH.IsPure g a.val

@[simps (rhsMd := .default) src dst]
def put (v : GrassmannHomH A x y) : BundledGrassmannHom A :=
  ⟨x, y, v⟩

theorem put_injective : Function.Injective (put (A := A) (x := x) (y := y)) := by
  intro v w h
  exact eq_of_heq (mk.inj h).2.2

def asHom (a : BundledGrassmannHom A) (hx : a.src = x) (hy : a.dst = y) :
    GrassmannHomH A x y := hx ▸ hy ▸ a.val

theorem put_asHom (a : BundledGrassmannHom A) (hx : a.src = x) (hy : a.dst = y) :
    put (a.asHom hx hy) = a := by cases hx; cases hy; rfl

@[simps (rhsMd := .default) src dst]
def one (x : A.Obj) : BundledGrassmannHom A := put (GrassmannH.ident A x)

theorem homogeneous_one (x : A.Obj) : (BundledGrassmannHom.one x).Homogeneous 0 :=
  GrassmannH.one_pure ..

open Classical in
@[simps (rhsMd := .default) src dst]
def compTotal (a b : BundledGrassmannHom A) : BundledGrassmannHom A :=
  put (if e : a.dst = b.src then
    (b.val ⋄ₕ a.asHom rfl e) else 0)

theorem put_compTotal (v : GrassmannHomH A x y) (w : GrassmannHomH A y z) :
    (put v).compTotal (put w) = put (w ⋄ₕ v) := by
  rw [compTotal, dite_eq_left (show (put v).dst = (put w).src from rfl)]
  rfl

@[elab_as_elim]
theorem pair_cases {P : BundledGrassmannHom A → BundledGrassmannHom A → Prop}
    (a b : BundledGrassmannHom A) (e : a.dst = b.src)
    (k : ∀ {x y z} (v : GrassmannHomH A x y) (w : GrassmannHomH A y z), P (put v) (put w)) :
    P a b := by
  rcases a with ⟨_, _, _⟩
  rcases b with ⟨_, _, _⟩
  cases e
  exact k _ _

theorem Homogeneous.compTotal (m : a.Homogeneous g) (n : b.Homogeneous g') (e : a.dst = b.src) :
    (a.compTotal b).Homogeneous (g'+g) := by
  revert m n
  refine pair_cases a b e ?_
  intro _ _ _ _ _ m n
  rw [put_compTotal]
  exact GrassmannH.IsPure.mul n m

theorem one_compTotal (a : BundledGrassmannHom A) :
    (BundledGrassmannHom.one a.src).compTotal a = a :=
  (put_compTotal _ a.val).trans (congrArg put (GrassmannH.mul_one _))

theorem compTotal_one (a : BundledGrassmannHom A) :
    a.compTotal (BundledGrassmannHom.one a.dst) = a :=
  (put_compTotal a.val _).trans (congrArg put (GrassmannH.one_mul _))

theorem assoc (e : a.dst = b.src) (h : b.dst = c.src) :
    (a.compTotal b).compTotal c = a.compTotal (b.compTotal c) := by
  revert h
  refine pair_cases a b e ?_
  intro _ _ _ _ _ h
  rw [← c.put_asHom h.symm rfl, put_compTotal, put_compTotal, put_compTotal, put_compTotal,
    GrassmannH.mul_assoc]

@[simps (rhsMd := .default) src dst]
def map (a : BundledGrassmannHom A) (f : A ⟶ B) : BundledGrassmannHom B :=
  put (GrassmannH.via f a.val)

theorem map_put (f : A ⟶ B) (v : GrassmannHomH A x y) :
    (put v).map f = put (GrassmannH.via f v) := rfl

theorem Homogeneous.map (m : a.Homogeneous g) (f : A ⟶ B) :
    (a.map f).Homogeneous g := GrassmannH.IsPure.via m f

theorem map_one (f : A ⟶ B) (x : A.Obj) :
    (BundledGrassmannHom.one x).map f = BundledGrassmannHom.one (f.obj x) :=
      congrArg put (GrassmannH.via_ident ..)

theorem map_compTotal (f : A ⟶ B) (e : a.dst = b.src) :
    (a.compTotal b).map f = (a.map f).compTotal (b.map f) := by
  refine pair_cases a b e ?_
  intros
  rw [put_compTotal, map_put, map_put, map_put, put_compTotal, GrassmannH.via_mul]

theorem map_id (a : BundledGrassmannHom A) : a.map (𝟙 A) = a :=
  congrArg put (GrassmannH.via_id _)

theorem map_comp (a : BundledGrassmannHom A) (f : A ⟶ B) (k : B ⟶ C) :
    a.map (f ≫ k) = (a.map f).map k :=
  congrArg put (GrassmannH.via_comp ..)

section
variable {f : A ⟶ B} (h : DGCat.QuasiFullyFaithful f)

theorem via_bij (h : DGCat.QuasiFullyFaithful f) (x y : A.Obj) :
    Function.Bijective (fun v : GrassmannHomH A x y => GrassmannH.via f v) :=
  (GrassmannH.arrow_bij _).mpr (h x y)

include h

theorem same (l : a.src = b.src) (r : a.dst = b.dst)
    (p : a.map f = b.map f) : a = b := by
  rw [← a.put_asHom l r] at p ⊢
  exact congrArg put ((via_bij h _ _).injective (put_injective p))

def lift (x y : A.Obj) (b : BundledGrassmannHom B) (l : f.obj x = b.src) (r : f.obj y = b.dst) :
    BundledGrassmannHom A :=
  put ((via_bij h x y).surjective (b.asHom l.symm r.symm)).choose

theorem lift_map (x y : A.Obj) (b : BundledGrassmannHom B) (l : f.obj x = b.src)
    (r : f.obj y = b.dst) :
    (lift h x y b l r).map f = b :=
  (congrArg put (((via_bij h x y).surjective (b.asHom l.symm r.symm)).choose_spec)).trans
    (put_asHom ..)

theorem of_map_homogeneous (m : (a.map f).Homogeneous g) : a.Homogeneous g := by
  let u := Morita.CohomologyMap.ofMap (Grassmann.viaHom f a.src a.dst)
  have e : Function.Bijective u := (GrassmannH.map_bij _).mp (via_bij h ..)
  suffices GrassmannH.IsPure g a.val from this
  have p : (GrassmannH.map (u.inv e)) (GrassmannH.map u a.val) = a.val :=
    Grassmann.ext fun _ => u.inv_apply e _
  rw [← p]
  exact GrassmannH.IsPure.map m _

end

section

variable {i j k : B.Obj} {r s : BundledGrassmannHom B}

@[simps (rhsMd := .default) src dst]
def pair (a : BundledGrassmannHom A) (r : BundledGrassmannHom B) : BundledGrassmannHom (A ⊗ B) where
  src := (a.src, r.src)
  dst := (a.dst, r.dst)
  val := GrassmannH.pair a.val r.val

theorem Homogeneous.pair (m : a.Homogeneous g) (n : r.Homogeneous g') :
    (a.pair r).Homogeneous (g+g') := GrassmannH.IsPure.pair m n

theorem map_pair {D : DG.DGCat} (f : A ⟶ C) (k : B ⟶ D) (a : BundledGrassmannHom A)
    (r : BundledGrassmannHom B) :
    (a.pair r).map (f ⊗ₘ k) = (a.map f).pair (r.map k) :=
  congrArg put (GrassmannH.arrow_tensorHom (Grassmann.viaHom f ..) (Grassmann.viaHom k ..) ..)

theorem pair_one (x : A.Obj) (i : B.Obj) :
    (BundledGrassmannHom.one x).pair (BundledGrassmannHom.one i) = BundledGrassmannHom.one (x, i) :=
  congrArg put (GrassmannH.pair_one (A := Morita.IndexedCategory.ofCategory A)
      (B := Morita.IndexedCategory.ofCategory B) x i)

theorem compTotal_pair (e : a.dst = b.src) (h : r.dst = s.src) :
    (a.pair r).compTotal (b.pair s) = (a.compTotal b).pair (r.compTotal s) := by
  refine pair_cases a b e ?_
  intro _ _ _ v w
  refine pair_cases r s h ?_
  intro _ _ _ p q
  rw [put_compTotal, put_compTotal]
  exact (put_compTotal ..).trans (congrArg put (GrassmannH.mul_pair w q v p))

end

@[simps (rhsMd := .default) src dst]
def plain (u : DGHom A x y) : BundledGrassmannHom A :=
  put (GrassmannH.pure u)

theorem plain_homogeneous {u : DGHom A x y} (m : Morita.Homogeneous g u) :
    (plain u).Homogeneous g := GrassmannH.pure_spec m

theorem map_plain (u : DGHom A x y) (f : A ⟶ B)
    {i j : B.Obj} (l : f.obj x = i) (r : f.obj y = j) :
    (plain u).map f = plain (mapAt f l r u) := by
  cases l; cases r
  exact congrArg put (GrassmannH.map_pure ..)

def coeff (a : BundledGrassmannHom A) (l : a.src = x) (r : a.dst = y) : DGHom A x y :=
  Grassmann.coeff ∅ (a.asHom l r)

theorem Homogeneous.coeff (m : a.Homogeneous g) (l : a.src = x) (r : a.dst = y) :
    Morita.Homogeneous g (a.coeff l r) := by
  cases l; cases r
  exact m.1

theorem Homogeneous.plain (m : a.Homogeneous g) (l : a.src = x) (r : a.dst = y) :
    plain (a.coeff l r) = a := by
  cases l; cases r
  exact congrArg put (GrassmannH.IsPure.rest m)

private theorem shiftQ {u : DGHom A x y} (m : Morita.Homogeneous g u) (q : g.1 = 0) :
    ((Morita.IndexedCategory.ofCategory A).homComplex x y).coh.parity u =
      Grassmann.paritySign ∅ • u := by
  apply Grassmann.matchesParity m
  simp [sign, q]

theorem plain_inj {u v : DGHom A x y} (m : Morita.Homogeneous g u) (n : Morita.Homogeneous g' v)
    (q : g.1 = 0) (s : g'.1 = 0) :
    plain u = plain v ↔ u = v := by
  refine ⟨fun e => ?_, fun h => h ▸ rfl⟩
  have : Grassmann.monomial ∅ u = Grassmann.monomial ∅ v := put_injective e
  exact (Grassmann.coeff_same (shiftQ m q)).symm.trans
    ((congrArg (Grassmann.coeff ∅) this).trans (Grassmann.coeff_same (shiftQ n s)))

theorem plain_compTotal {u : DGHom A x y} {v : DGHom A y z}
    (m : Morita.Homogeneous g u) (n : Morita.Homogeneous g' v) (q : g.1 = 0) (s : g'.1 = 0) :
    (plain u).compTotal (plain v) = plain (v ⋄ u) :=
  (put_compTotal ..).trans (congrArg put
    (GrassmannH.post_monomial_empty _ (shiftQ n s) (shiftQ m q)))

theorem compMapsToId_iff {i j : B.Obj} {u : DGHom A x y} {v : DGHom B i j}
    (m : Morita.Homogeneous g u) (n : Morita.Homogeneous g' v) (q : g.1 = 0) (s : g'.1 = 0)
    {f : A ⟶ C} {k : B ⟶ C} {c : C.Obj}
    (l : f.obj x = c) (mid : f.obj y = k.obj i) (r : k.obj j = c) :
    CompMapsToId f u k v c ↔
    ((plain u).map f).compTotal ((plain v).map k) = BundledGrassmannHom.one c := by
  have hm : Morita.Homogeneous g (mapAt f l mid u) := Morita.CohomologyMap.map_degree _ m
  have hn : Morita.Homogeneous g' (mapAt k rfl r v) := Morita.CohomologyMap.map_degree _ n
  rw [map_plain u f l mid, map_plain v k rfl r, plain_compTotal hm hn q s]
  erw [plain_inj (hn.mul hm) ((Morita.IndexedCategory.ofCategory C).one_degree c)
      (by simp [s, q]) rfl]
  exact ⟨by rintro ⟨_, _, _, d, _, h⟩; cases d; exact h, fun h => ⟨_, l, mid, rfl, r, h⟩⟩

end BundledGrassmannHom
end BarGluing

end

end OAI.CategoryTheory.DG

namespace OAI.CategoryTheory.DG

noncomputable section

open _root_.CategoryTheory Category Functor

universe v v' v'' u u' u''

open OAI.Algebra.BigradedComplex BigradedDG
set_option backward.isDefEq.respectTransparency false

variable {C : Type u} [SubstitutionSystem.{v} C]
    {F G : SplitDiagram (TermContext C) DG.DGCat}
    {x y : TermContext C}

abbrev BarGluing.NullaryOp (x : TermContext C) := ActiveCat.mk ctx⟦⟧ ⟶ ActiveCat.mk x

theorem SplitDiagram.Hom.nullaryValue_map (τ : F ⟶ G) (a : BarGluing.NullaryOp x) :
    (τ.app x).obj (F.nullaryValue a) = G.nullaryValue a := by
  let e : IsEmpty (Slot (ctx⟦⟧ : TermContext C)) := ⟨fun i => Fin.elim0 i⟩
  have h : (F.unit e).inv ≫ τ.app _ = (G.unit e).inv :=
    (cancel_mono (G.unit e).hom).mp (by rw [assoc, τ.unit, Iso.inv_hom_id, Iso.inv_hom_id])
  have k : (F.unit e).inv ≫ F.act a ≫ τ.app x =
      (G.unit e).inv ≫ G.act a := by
    rw [← h, assoc]
    erw [show F.act a ≫ τ.app x = τ.app _ ≫ G.act a from τ.natural _]
  exact DGCat.obj_congr k ()

namespace BarGluing

@[ext]
structure NullaryHom (F : SplitDiagram (TermContext C) DG.DGCat) (x : TermContext C) where
  src : NullaryOp x
  dst : NullaryOp x
  hom : BundledGrassmannHom (F.obj x)
  first : hom.src = F.nullaryValue src
  last : hom.dst = F.nullaryValue dst

namespace NullaryHom

variable {a b : NullaryHom F x}

abbrev Homogeneous (a : NullaryHom F x) (g : Degree) := a.hom.Homogeneous g

@[simps src dst hom]
def one (F : SplitDiagram (TermContext C) DG.DGCat) (p : NullaryOp x) : NullaryHom F x where
  src := p
  dst := p
  hom := BundledGrassmannHom.one _
  first := rfl
  last := rfl

@[simps src dst hom]
def plain {p q : NullaryOp x} (v : DGHom (F.obj x) (F.nullaryValue p) (F.nullaryValue q)) :
    NullaryHom F x where
  src := p
  dst := q
  hom := .plain v
  first := rfl
  last := rfl

@[simps src dst hom]
def map (a : NullaryHom F x) (f : ActiveCat.mk x ⟶ ActiveCat.mk y) : NullaryHom F y where
  src := a.src ≫ f
  dst := a.dst ≫ f
  hom := a.hom.map (F.act f)
  first := by rw [F.nullaryValue_comp, ← a.first]; rfl
  last := by rw [F.nullaryValue_comp, ← a.last]; rfl

@[simps src dst hom]
def compTotal (a b : NullaryHom F x) : NullaryHom F x where
  src := a.src
  dst := b.dst
  hom := a.hom.compTotal b.hom
  first := a.first
  last := b.last

theorem dst_eq_src (e : a.dst = b.src) : a.hom.dst = b.hom.src := by
  rw [a.last,b.first,e]

@[simps src dst hom]
def mapDiagram (a : NullaryHom F x) (τ : F ⟶ G) : NullaryHom G x where
  src := a.src
  dst := a.dst
  hom := a.hom.map (τ.app x)
  first := by rw [← τ.nullaryValue_map, ← a.first]; rfl
  last := by rw [← τ.nullaryValue_map, ← a.last]; rfl

variable (τ : F ⟶ G)

theorem mapDiagram_one (p : NullaryOp x) : (one F p).mapDiagram τ = one G p :=
  NullaryHom.ext rfl rfl ((BundledGrassmannHom.map_one ..).trans (congrArg BundledGrassmannHom.one
        (τ.nullaryValue_map p)))

theorem mapDiagram_map (a : NullaryHom F x) (f : ActiveCat.mk x ⟶ ActiveCat.mk y) :
    (a.map f).mapDiagram τ = (a.mapDiagram τ).map f := by
  refine NullaryHom.ext rfl rfl ?_
  simp only [map_hom, mapDiagram_hom, ← BundledGrassmannHom.map_comp]
  exact congrArg _ (τ.natural _)

theorem mapDiagram_compTotal (e : a.dst = b.src) :
    (a.compTotal b).mapDiagram τ = (a.mapDiagram τ).compTotal (b.mapDiagram τ) :=
  NullaryHom.ext rfl rfl (BundledGrassmannHom.map_compTotal _ (dst_eq_src e))

theorem mapDiagram_bijective (h : DGCat.QuasiFullyFaithful (τ.app x)) :
    Function.Bijective (fun a : NullaryHom F x => a.mapDiagram τ) := by
  constructor
  · intro a b k
    have s := congrArg src k
    have t := congrArg dst k
    simp only [mapDiagram_src, mapDiagram_dst] at s t
    exact NullaryHom.ext s t (BundledGrassmannHom.same h (by rw [a.first,b.first,s]) (by rw [a.last,b.last,t])
      (congrArg hom k))
  · intro b
    have s := (τ.nullaryValue_map b.src).trans b.first.symm
    have t := (τ.nullaryValue_map b.dst).trans b.last.symm
    exact ⟨⟨b.src, b.dst, BundledGrassmannHom.lift h _ _ b.hom s t, rfl, rfl⟩,
      NullaryHom.ext rfl rfl (BundledGrassmannHom.lift_map h _ _ _ s t)⟩

def MappedCompEqId {z : TermContext C} (a : NullaryHom F x) (b : NullaryHom F y)
    (f : ActiveCat.mk x ⟶ ActiveCat.mk z) (k : ActiveCat.mk y ⟶ ActiveCat.mk z) (t : NullaryOp z) :
      Prop :=
  (a.map f).compTotal (b.map k) = one F t

variable {z : TermContext C} {u v : NullaryOp x} {m n : NullaryOp y}
    {f : ActiveCat.mk x ⟶ ActiveCat.mk z} {k : ActiveCat.mk y ⟶ ActiveCat.mk z} {t : NullaryOp z}

theorem plain_mappedCompEqId {w : DGHom (F.obj x) (F.nullaryValue u) (F.nullaryValue v)}
    {o : DGHom (F.obj y) (F.nullaryValue m) (F.nullaryValue n)} {i j : ℤ}
    (e : u ≫ f = t) (h : v ≫ f = m ≫ k) (d : n ≫ k = t)
    (mw : Morita.Homogeneous (0, i) w) (mo : Morita.Homogeneous (0, j) o) :
    (plain w).MappedCompEqId (plain o) f k t ↔
      CompMapsToId (F.act f) w (F.act k) o (F.nullaryValue t) := by
  rw [BundledGrassmannHom.compMapsToId_iff mw mo rfl rfl
    (by rw [← F.nullaryValue_comp, e])
    (by rw [← F.nullaryValue_comp, ← F.nullaryValue_comp, h])
    (by rw [← F.nullaryValue_comp, d])]
  exact ⟨fun c => congrArg hom c, fun c => NullaryHom.ext e d c⟩

theorem homogeneous_plain (l : a.src = u) (r : a.dst = v)
    {g : Degree} (ma : a.Homogeneous g) :
    ∃ w : DGHom (F.obj x) (F.nullaryValue u) (F.nullaryValue v), Morita.Homogeneous g w ∧ plain w =
      a := by
  subst u v
  exact ⟨_,ma.coeff a.first a.last,NullaryHom.ext rfl rfl (ma.plain a.first a.last)⟩

variable {c : NullaryHom F y}

theorem MappedCompEqId.mapDiagram (e : a.MappedCompEqId c f k t)
    (h : a.dst ≫ f = c.src ≫ k) :
    (a.mapDiagram τ).MappedCompEqId (c.mapDiagram τ) f k t := by
  rw [MappedCompEqId, ← mapDiagram_one τ, ← mapDiagram_map, ← mapDiagram_map,
      ← mapDiagram_compTotal _ (show
      (a.map f).dst = (c.map k).src from h),
    show _ = one F t from e]

theorem MappedCompEqId.of_mapDiagram (e : (a.mapDiagram τ).MappedCompEqId (c.mapDiagram τ) f k t)
    (h : a.dst ≫ f = c.src ≫ k) (w : DGCat.QuasiFullyFaithful (τ.app z)) :
    a.MappedCompEqId c f k t := by
  apply (mapDiagram_bijective τ w).injective
  dsimp only
  rw [mapDiagram_compTotal τ h, mapDiagram_map, mapDiagram_map, mapDiagram_one]
  exact e

end NullaryHom

open Seam

variable {s : Seam.{u'}} {p q : s.Node}

structure GeneratorAdjunction (I : CompositionIndex s C) (F : SplitDiagram (TermContext C) DG.DGCat)
    (a : NullaryArrow p q) (b : NullaryArrow q p) where
  degree : ℤ
  η : NullaryHom F ctx⟦I.homColor p p⟧
  ε : NullaryHom F ctx⟦I.homColor q q⟧
  srcη : η.src = I.generator (.unit p)
  dstη : η.dst = I.composite a b
  srcε : ε.src = I.composite b a
  dstε : ε.dst = I.generator (.unit q)
  grη : η.Homogeneous (0, degree)
  grε : ε.Homogeneous (0, -degree)
  leftTriangle : η.MappedCompEqId ε (I.right a p) (I.left a q) (I.generator a)
  rightTriangle : η.MappedCompEqId ε (I.left b p) (I.right b q) (I.generator b)

variable {I : CompositionIndex s C} {a : NullaryArrow p q} {b : NullaryArrow q p}

def CompositionIndex.generatorAdjunction (I : CompositionIndex s C)
    (adj : (I.markedComposition F).Adj a b) : GeneratorAdjunction I F a b where
  degree := adj.degree
  η := NullaryHom.plain adj.η
  ε := NullaryHom.plain adj.ε
  srcη := rfl
  dstη := rfl
  srcε := rfl
  dstε := rfl
  grη := BundledGrassmannHom.plain_homogeneous adj.grη
  grε := BundledGrassmannHom.plain_homogeneous adj.grε
  leftTriangle := (NullaryHom.plain_mappedCompEqId (I.right_unit a) (I.middle a b)
    (I.left_unit a) adj.grη adj.grε).mpr adj.leftTriangle
  rightTriangle := (NullaryHom.plain_mappedCompEqId (I.left_unit b) (I.middle b a).symm
    (I.right_unit b) adj.grη adj.grε).mpr adj.rightTriangle

namespace GeneratorAdjunction

theorem adj (w : GeneratorAdjunction I F a b) : Nonempty ((I.markedComposition F).Adj a b) := by
  obtain ⟨u, m, e⟩ := NullaryHom.homogeneous_plain w.srcη w.dstη w.grη
  obtain ⟨v, n, d⟩ := NullaryHom.homogeneous_plain w.srcε w.dstε w.grε
  refine ⟨⟨u, v, w.degree, m, n, ?_, ?_⟩⟩
  · apply (NullaryHom.plain_mappedCompEqId (I.right_unit a) (I.middle a b)
      (I.left_unit a) m n).mp
    rw [e, d]; exact w.leftTriangle
  · apply (NullaryHom.plain_mappedCompEqId (I.left_unit b) (I.middle b a).symm
      (I.right_unit b) m n).mp
    rw [e, d]; exact w.rightTriangle

theorem leftEndpoints (w : GeneratorAdjunction I F a b) :
    w.η.dst ≫ I.right a p = w.ε.src ≫ I.left a q := by
  rw [w.dstη, w.srcε, I.middle]

theorem rightEndpoints (w : GeneratorAdjunction I F a b) :
    w.η.dst ≫ I.left b p = w.ε.src ≫ I.right b q := by
  rw [w.dstη, w.srcε, I.middle]

def mapDiagram (w : GeneratorAdjunction I F a b) (τ : F ⟶ G) : GeneratorAdjunction I G a b where
  degree := w.degree
  η := w.η.mapDiagram τ
  ε := w.ε.mapDiagram τ
  srcη := w.srcη
  dstη := w.dstη
  srcε := w.srcε
  dstε := w.dstε
  grη := w.grη.map _
  grε := w.grε.map _
  leftTriangle := w.leftTriangle.mapDiagram _ w.leftEndpoints
  rightTriangle := w.rightTriangle.mapDiagram _ w.rightEndpoints

theorem lift (w : GeneratorAdjunction I G a b) (τ : F ⟶ G)
    (h : ∀ p q, DGCat.QuasiFullyFaithful (τ.app ctx⟦I.homColor p q⟧)) :
    Nonempty (GeneratorAdjunction I F a b) := by
  obtain ⟨u, (e : u.mapDiagram τ = w.η)⟩ :=
    (NullaryHom.mapDiagram_bijective τ (h p p)).surjective w.η
  obtain ⟨v, (d : v.mapDiagram τ = w.ε)⟩ :=
    (NullaryHom.mapDiagram_bijective τ (h q q)).surjective w.ε
  refine ⟨⟨w.degree, u, v,
    (congrArg NullaryHom.src e).trans w.srcη, (congrArg NullaryHom.dst e).trans w.dstη,
    (congrArg NullaryHom.src d).trans w.srcε, (congrArg NullaryHom.dst d).trans w.dstε,
    BundledGrassmannHom.of_map_homogeneous (h p p) ?_, BundledGrassmannHom.of_map_homogeneous (h q q) ?_, ?_, ?_⟩⟩
  · exact show (u.mapDiagram τ).Homogeneous _ from e ▸ w.grη
  · exact show (v.mapDiagram τ).Homogeneous _ from d ▸ w.grε
  · refine NullaryHom.MappedCompEqId.of_mapDiagram τ ?_ ?_ (h p q)
    · rw [e, d]; exact w.leftTriangle
    · change (u.mapDiagram τ).dst ≫ _ = (v.mapDiagram τ).src ≫ _
      rw [e, d]; exact w.leftEndpoints
  · refine NullaryHom.MappedCompEqId.of_mapDiagram τ ?_ ?_ (h q p)
    · rw [e, d]; exact w.rightTriangle
    · change (u.mapDiagram τ).dst ≫ _ = (v.mapDiagram τ).src ≫ _
      rw [e, d]; exact w.rightEndpoints

end GeneratorAdjunction

section
variable {A B : DG.DGCat} {U : Type u} {V : Type u'} {i : U → A.Obj} {j : V → B.Obj}
    {f : A ⟶ B}

theorem generates_image (h : A.bundled.Generates i) (w : DGCat.SplitGenerates f)
    (k : ∀ u, ∃ v, j v = f.obj (i u)) :
    B.bundled.Generates j := by
  have g := Morita.BundledCategory.Generates.transOp h (DGCat.quasiFunctor f) w
  intro M d
  refine g M fun u => ?_
  obtain ⟨v, e⟩ := k u
  have dv := d v
  rw [e] at dv
  exact dv

theorem generates_of_fullyFaithful (h : B.bundled.Generates j) (w : DGCat.QuasiFullyFaithful f)
    (k : ∀ v, ∃ u, f.obj (i u) = j v) :
    A.bundled.Generates i := by
  apply Morita.BundledCategory.generates_iff.mpr
  intro a
  refine (Morita.BundledCategory.BuiltFrom.map_iff (DGCat.quasiFunctor f)
      ((DGCat.qff_iff_quasiFunctor _).mp w)).mp ?_
  refine (h.builtFrom (f.obj a)).mono ?_
  rintro _ ⟨v, rfl⟩
  obtain ⟨u, e⟩ := k v
  exact ⟨i u, ⟨u, rfl⟩, e⟩

end

namespace CompositionIndex

variable (I : CompositionIndex s C)

theorem rigid_mapDiagram (τ : F ⟶ G)
    (h : ∀ p q, DGCat.SplitGenerates (τ.app ctx⟦I.homColor p q⟧))
    (r : (I.markedComposition F).Rigid) :
    (I.markedComposition G).Rigid := by
  constructor
  · intro p q
    refine generates_image (r.right p q) (h p q) ?_
    rintro ⟨a, b, ⟨d⟩⟩
    exact ⟨⟨a, b, ((I.generatorAdjunction d).mapDiagram τ).adj⟩, (τ.nullaryValue_map _).symm⟩
  · intro p q
    refine generates_image (r.left p q) (h p q) ?_
    rintro ⟨a, b, ⟨d⟩⟩
    exact ⟨⟨a, b, ((I.generatorAdjunction d).mapDiagram τ).adj⟩, (τ.nullaryValue_map _).symm⟩

theorem rigid_back (τ : F ⟶ G)
    (h : ∀ p q, DGCat.QuasiFullyFaithful (τ.app ctx⟦I.homColor p q⟧))
    (r : (I.markedComposition G).Rigid) :
    (I.markedComposition F).Rigid := by
  constructor
  · intro p q
    refine generates_of_fullyFaithful (r.right p q) (h p q) ?_
    rintro ⟨a, b, ⟨d⟩⟩
    exact ⟨⟨a, b, ((I.generatorAdjunction d).lift τ h).some.adj⟩, τ.nullaryValue_map _⟩
  · intro p q
    refine generates_of_fullyFaithful (r.left p q) (h p q) ?_
    rintro ⟨a, b, ⟨d⟩⟩
    exact ⟨⟨a, b, ((I.generatorAdjunction d).lift τ h).some.adj⟩, τ.nullaryValue_map _⟩

theorem rigid_iff (τ : F ⟶ G)
    (h : ∀ p q, WeakEq (τ.app ctx⟦I.homColor p q⟧)) :
    (I.markedComposition F).Rigid ↔ (I.markedComposition G).Rigid :=
  ⟨I.rigid_mapDiagram τ (fun p q => (h p q).2), I.rigid_back τ (fun p q => (h p q).1)⟩

end CompositionIndex
end BarGluing

namespace SplitDiagram

open Seam Seam.Color

theorem rigid_iff_band {s : Seam.{u}}
    {X Y : SplitDiagram (TermContext s.Color) DG.DGCat} (τ : X ⟶ Y)
    (h : ∀ p q, WeakEq (τ.app ctx⟦arrow p q⟧)) :
    X.Rigid ↔ Y.Rigid :=
  s.colorComposition.rigid_iff τ h

end SplitDiagram

end

end OAI.CategoryTheory.DG
