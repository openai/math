module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Slope.Walk
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Raw
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Snake.Factorization

/-!
# Printing raw matrices

A Print is a quilt system in raw matrices supported over zones.
Print it by evaluating on a walk. Also the ordered product test:
a raw matrix with p q entries induces zero when framed by f,g.

Support descent here is strict: first lift the raw face diagrams,
never their evaluations.

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P4.Slope
open SharedCat P3.Global Log Category
attribute [local instance] Abelian.hasFiniteBiproducts

universe r

section

variable {R S : Type*} [Ring R] [Ring S]
    {C : Type*} [Category* C] [Abelian C] {s : Subring R}

abbrev restrictMat (s : Subring R) : RawOver s ⥤ MatP s :=
  RawOver.restrict s ⋙ Raw.toMatP _

@[instance_reducible]
def readMat (s : Subring R) : RawOver s ⥤ MatP s where
  obj X :=
    ⟨⟨(X.n ()).carrier⟩, ⟨Matrix.of (fun i j => ⟨X.e () i j,X.good i j⟩)⟩,
      ((restrictMat s).obj X).idem⟩
  map f :=
    ⟨⟨Matrix.of (fun i j => ⟨f.mat () i j,f.good i j⟩)⟩,
      ((restrictMat s).map f).comm⟩
  map_id := (restrictMat s).map_id
  map_comp := (restrictMat s).map_comp

instance : (readMat s).Additive := inferInstanceAs ((restrictMat s).Additive)

/-!
Throughout the evaluation we use strict definitional compatibility
of support enlargement, i.e. evaluation on the nose (not via
comparison isomorphisms). To keep those definitional equalities
small we present the evaluator with a compressed representative.
-/

abbrev blockMat {d e : Log.Shape} {x y : C}
    (a : d → e → (x ⟶ y)) : (⨁ (fun _ : d => x)) ⟶ (⨁ (fun _ : e => y)) :=
  biproduct.matrix a

structure Spec (C : Type*) [Category* C] [Abelian C] where
  d : Log.Shape
  x : C
  a : d → d → (x ⟶ x)
  h : blockMat a ≫ blockMat a = blockMat a

namespace Spec
variable (i j : Spec C)

abbrev kar : Idempotents.Karoubi C :=
  ⟨_, blockMat i.a, i.h⟩

def trunk : C := (Kar.split C).obj i.kar

def stem (m : i.d → j.d → (i.x ⟶ j.x))
    (h : i.kar.p ≫ blockMat m ≫ j.kar.p = blockMat m) :
    i.trunk ⟶ j.trunk :=
  (Kar.split C).map ⟨blockMat m, h⟩

end Spec

abbrev spec (N : RObj s C) (X : RawOver s) : Spec C :=
  ⟨X.n (), N.X, fun i j => N.act ⟨X.e () j i, X.good j i⟩,
    ((readMat s ⋙ Kar.map N.eval).obj X).idem⟩

@[instance_reducible]
def charge (N : RObj s C) : RawOver s ⥤ C where
  obj X := (spec N X).trunk
  map f := (spec N _).stem (spec N _)
    (fun i j => N.act ⟨f.mat () j i, f.good j i⟩)
    ((readMat s ⋙ Kar.map N.eval).map f).comm
  map_id := (readMat s ⋙ N.evalP).map_id
  map_comp := (readMat s ⋙ N.evalP).map_comp

lemma charge_def (N : RObj s C) :
    charge N = RawOver.restrict s ⋙ Raw.toMatP _ ⋙ N.evalP := rfl

instance (N : RObj s C) : (charge N).Additive :=
  inferInstanceAs ((readMat s ⋙ N.evalP).Additive)

def chargeMap {M N : RObj s C} (f : M ⟶ N) : charge M ⟶ charge N :=
  Functor.whiskerLeft (readMat s) (RObj.evalPMap f)

lemma chargeMap_id (N : RObj s C) (X) : (chargeMap (𝟙 N)).app X = 𝟙 _ :=
  NatTrans.congr_app (RObj.evalPMap_id (A := N)) _

lemma charge_res {t : Subring R} (N : RObj t C) (h : s ≤ t) :
    charge (N.res (Subring.inclusion h)) = RawOver.enlarge h ⋙ charge N := rfl

end

/-! ## Matrix criterion -/

section

variable {R₁ R R₂ : Type*} [Ring R₁] [Ring R] [Ring R₂]
    (φ : R₁ →+* R) (ψ : R₂ →+* R)
    {C : Type*} [Category* C] [Abelian C]
    {A : RObj R₁ C} {B : RObj R₂ C} {N : RObj R C}
    (f : A ⟶ N.res φ) (g : N.res ψ ⟶ B)

private lemma annul_free {X Y}
    (t : (Mat.prolong φ).obj X ⟶ (Mat.prolong ψ).obj Y)
    (h : ∀ i j, f.hom ≫ N.act (t.mat i j) ≫ g.hom = 0) :
    (RObj.evalMap f).app X ≫ N.eval.map t ≫ (RObj.evalMap g).app Y = 0 := by
  refine A.ι_hom_ext fun j => B.π_hom_ext fun i => ?_
  erw [RObj.ι_evalMap_app_assoc, assoc, assoc, assoc, RObj.evalMap_app_π,
    N.eval_entry_assoc t i j, h, comp_zero, zero_comp]

private lemma annul_proj {X Y}
    (t : (MatP.prolong φ).obj X ⟶ (MatP.prolong ψ).obj Y)
    (h : ∀ i j, f.hom ≫ N.act (t.f.mat i j) ≫ g.hom = 0) :
    (RObj.evalPMap f).app X ≫ N.evalP.map t ≫ (RObj.evalPMap g).app Y = 0 := by
  erw [← cancel_mono (B.incl Y), assoc, assoc, RObj.evalPMap_incl,
    N.evalP_incl_assoc t, RObj.evalPMap_incl_assoc f X,
    annul_free φ ψ f g t.f h, comp_zero, zero_comp]

end

variable {I : Type} {R : Type r} [Ring R] {σ : Supports I R} {n : ℕ}

section
variable {L A B : Block I} {M : σ.Mod L.s} {Y : σ.Mod B.s} (l : σ.Link L A B M Y)

abbrev LtoAll (σ : Supports I R) (L A B : Block I) :
    σ.R L.s ≤ σ.R (L.s ∪ A.s ∪ B.s) :=
  σ.mono (Set.subset_union_left.trans Set.subset_union_left)

abbrev BtoAll (σ : Supports I R) (L A B : Block I) :
    σ.R B.s ≤ σ.R (L.s ∪ A.s ∪ B.s) :=
  σ.mono Set.subset_union_right

abbrev twoSpan (σ : Supports I R) (L A B : Block I) : AddSubgroup R :=
  Snake.orderedSpan (σ.R (L.s ∪ A.s)) (σ.R (A.s ∪ B.s))

lemma pq_span (x : R) (h : x ∈ twoSpan σ L A B) :
    ∃ t : x ∈ σ.R (L.s ∪ A.s ∪ B.s), l.f.hom ≫ l.N.act ⟨x,t⟩ ≫ l.g.hom = 0 := by
  induction h using AddSubgroup.closure_induction with
  | mem x h =>
    obtain ⟨p,hp,q,hq,rfl⟩ := h
    let p' := σ.incl (Set.subset_union_left (t := B.s)) ⟨_, hp⟩
    let q' := σ.incl (Set.union_subset_union_left B.s
      (Set.subset_union_right (s := L.s))) ⟨_, hq⟩
    refine ⟨(p' * q').property, ?_⟩
    change _ ≫ l.N.act (p' * q') ≫ _ = _
    erw [RObj.act_mul, assoc]
    exact l.pq ⟨_,hp⟩ ⟨_,hq⟩
  | zero =>
    refine ⟨zero_mem _, ?_⟩
    change _ ≫ l.N.act 0 ≫ _ = _
    erw [RObj.act_zero, zero_comp, comp_zero]
  | add x y _ _ hx hy =>
    obtain ⟨hx,h⟩ := hx; obtain ⟨hy,g⟩ := hy
    refine ⟨add_mem hx hy, ?_⟩
    change _ ≫ l.N.act (⟨x,hx⟩ + ⟨y,hy⟩) ≫ _ = _
    erw [RObj.act_add, Preadditive.add_comp, Preadditive.comp_add, h, g, add_zero]
  | neg x _ hx =>
    obtain ⟨hx,h⟩ := hx
    refine ⟨neg_mem hx, ?_⟩
    change _ ≫ l.N.act (-⟨x,hx⟩) ≫ _ = _
    erw [RObj.act_neg, Preadditive.neg_comp, Preadditive.comp_neg, h, neg_zero]

lemma annul {X Z}
    (t : (RawOver.enlarge (LtoAll σ L A B)).obj X ⟶
         (RawOver.enlarge (BtoAll σ L A B)).obj Z)
    (h : ∀ i j, t.raw.matrix i j ∈ twoSpan σ L A B) :
    (chargeMap l.f).app X ≫ (charge l.N).map t ≫ (chargeMap l.g).app Z = 0 :=
  annul_proj _ _ l.f l.g (X := (readMat _).obj X) (Y := (readMat _).obj Z)
    ((readMat _).map t) (fun i j => (pq_span l _ (h i j)).choose_spec)

end

/-! ## Zone transitions -/

variable {s : PathShape I n}

abbrev shard (σ : Supports I R) (s : PathShape I n) (i) := σ.R (zone s i).s

abbrev importZone (σ : Supports I R) (s : PathShape I n) {i j} (a : i ⟶ j) :
    RawOver (shard σ s j) ⥤ RawOver (shard σ s i) :=
  RawOver.enlarge (σ.mono (zone_le s a))

namespace Walk
variable (W : Walk σ s)

abbrev give (i) : RawOver (shard σ s i) ⥤ AddCommGrpCat.{max 1 r} :=
  charge (W.member i)

@[instance_reducible]
def take {i j} (a : i ⟶ j) : importZone σ s a ⋙ W.give i ⟶ W.give j :=
  chargeMap (W.pass a)

lemma take_back (i) (X) : (W.take (.back i)).app X = 𝟙 _ :=
  chargeMap_id _ _

lemma take_next (i) (X) : (W.take (.next i)).app X = 𝟙 _ :=
  chargeMap_id _ _

end Walk

/-! ## Supported systems -/

variable {K : Ridge n} {p : Rect.Cfg}

structure Print (σ : Supports I R) (s : PathShape I n) (Q : Quilt K p) where
  row : Q.Part ⥤ Raw R
  supported {i} {x y : K.Look i} (u : x ⟶ y) :
    (row.map ((Q.lift i).map u)).over (shard σ s i)

variable {Q : Quilt K p}

namespace Print

variable (X Y : Print σ s Q)

@[instance_reducible]
def border (i) : K.Look i ⥤ RawOver (shard σ s i) :=
  RawOver.liftFunctor (Q.lift i ⋙ X.row) X.supported

lemma border_lift {i j} (a : i ⟶ j) :
    K.lift a ⋙ X.border i = X.border j ⋙ importZone σ s a := rfl

variable (W : Walk σ s)

@[instance_reducible]
def pan : Pan K AddCommGrpCat.{max 1 r} where
  node i := X.border i ⋙ W.give i
  edge {_ j} a := Functor.whiskerLeft (X.border j) (W.take a)

/-- Map of supported systems. -/
@[instance_reducible]
def map (f : X.row ⟶ Y.row) (hf : ∀ i t, (f.app ((Q.lift i).obj t)).over (shard σ s i)) :
    X.pan W ⟶ Y.pan W :=
  let b i t : (X.border i).obj t ⟶ (Y.border i).obj t :=
    RawOver.liftHom _ (hf i t)
  ⟨fun {i} t => (W.give i).map (b i t), fun {i} x y a => by
    change (W.give i).map ((X.border i).map a) ≫ (W.give i).map (b i y) =
      (W.give i).map (b i x) ≫ (W.give i).map ((Y.border i).map a)
    rw [← Functor.map_comp, ← Functor.map_comp]
    exact (W.give i).congr_map (Proj.Hom.raw_ext (f.naturality _)),
    fun {_ j} a t => ((W.take a).naturality (b j t)).symm⟩

end Print
end BSD.P4.Slope

end OAI.NumberTheory.BirchSwinnertonDyer
