module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Families

/-!
# Scalars from tight product isomorphisms

Criterion to check the axioms only with exact boxplus targets.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Limits

namespace BSD.P2.Rect

open Log
attribute [local instance 2000] Preorder.smallCategory

variable {A P S R : Type*} [AddCommGroup P] [PartialOrder P] [IsOrderedAddMonoid P]
variable [AddCommGroup S] [PartialOrder S] [IsOrderedAddMonoid S] [SeamFlip S]
variable [Ring R] {r : P}
variable {G : Layout A P S r} {L : Plot R} {M : Support A R}
variable {s t z : Set A} {D D' E E' F F' : Twist A P S}

/-- Tight product operations. -/
structure Spark (W : ScalarCore G L M) where
  mul {D E : _} (d : G.Good D) (e : G.Good E) (h : Disjoint (D.live r) (E.live r)) :
    W.source d e h ⟶ W.raw (G.good_boxplus d e h)
  unit : standard R 1 ⟶ W.raw G.base
  lift {ι : Type} {b : Budget ι} {s t z : ι → Set A} (x : ∀ i, Forked (s i) (t i) (z i))
    {D E : _} (d : G.Fits b s D) (e : G.Fits b t E) :
    VP.LiftWith ((M.tensor x).obj (W.obj d) (W.obj e)) (W.obj (d.fork e x))
      (fun i => mul (d.good i) (e.good i) ((d.on i).disjoint (e.on i) (x i))) IsIso
  lift_unit {ι : Type} (b : Budget ι) (s : ι → Set A) :
    VP.LiftWith (M.vpOne L b s) (W.obj (G.base_fits b s)) (fun _ => unit) IsIso

namespace Spark
variable {W : ScalarCore G L M} (p : Spark W)

@[instance_reducible]
def ops : ScalarOps G L M where
  toScalarCore := W
  rawMul d e h _ f k := p.mul d e h ≫ W.rawMap _ f k
  rawUnit d k := p.unit ≫ W.rawMap _ d k
  rawMul_over x _ _ _ d e f k :=
    ((p.lift (fun _ => x) d.spot e.spot).hom ≫ W.map _ f.spot (fun _ => k)).over ()
  rawUnit_over d k :=
    ((p.lift_unit _ _).hom ≫ W.map _ d.spot (fun _ => k)).over ()

@[instance_reducible]
def scalar (h : p.ops.Laws) : Scalar G L M where
  toScalarOps := p.ops
  laws := h
  lift_mul x _ _ _ d e f k := by
    refine VP.Hom.liftWith ((p.lift x d e).hom ≫ W.map _ f k) ?_
    intro t; obtain rfl := funext t
    rw [ScalarCore.map_id, Category.comp_id]; exact (p.lift x d e).prop
  lift_unit d k := by
    refine VP.Hom.liftWith ((p.lift_unit _ _).hom ≫ W.map _ d k) ?_
    intro t; obtain rfl := funext t
    rw [ScalarCore.map_id, Category.comp_id]; exact (p.lift_unit _ _).prop

end Spark

structure ExtendsProduct (W : ScalarOps G L M) : Prop where
  push : ∀ {s t z} (x : Forked s t z) {D E F F'}
    (d : G.On s D) (e : G.On t E) (f : G.On z F) (f' : G.On z F')
    (h : D.boxplus r E ≤ F) (k : F ≤ F'),
    W.hereMul x d e f h ≫ W.hereMap f f' k = W.hereMul x d e f' (h.trans k)
  unit_nat : ∀ {s D D'} (d : G.On s D) (d' : G.On s D')
    (h : Twist.base r ≤ D) (i : D ≤ D'),
    W.hereUnit d h ≫ W.hereMap d d' i = W.hereUnit d' (h.trans i)

theorem Spark.extendsProduct {A P S R : Type*} [AddCommGroup P] [PartialOrder P]
    [IsOrderedAddMonoid P] [AddCommGroup S] [PartialOrder S]
    [IsOrderedAddMonoid S] [SeamFlip S] [Ring R] {r : P}
    {G : Layout A P S r} {L : Plot R} {M : Support A R} {W : ScalarCore G L M}
    (p : Spark W) : ExtendsProduct p.ops where
  push x _ _ _ _ d e f f' h k := by
    apply Proj.Hom.raw_ext
    exact (Category.assoc _ _ _).trans
      (congrArg (_ ≫ ·) (W.rawMap_comp _ f.good f'.good h k))
  unit_nat d d' h k := by
    apply Proj.Hom.raw_ext
    exact (Category.assoc _ _ _).trans
      (congrArg (_ ≫ ·) (W.rawMap_comp _ d.good d'.good h k))

open Twist

structure Taut (W : ScalarOps G L M) : Prop extends ExtendsProduct W where
  leftMove : ∀ {s t z} (x : Forked s t z) {D D' E}
    (d : G.On s D) (d' : G.On s D') (e : G.On t E)
    (h : D ≤ D'),
    (M.kron x).map (W.hereMap d d' h) (𝟙 _) ≫ W.hereMul x d' e (d'.boxplus e x) le_rfl =
    W.hereMul x d e (d.boxplus e x) le_rfl ≫ W.hereMap _ _ (boxplus_le_boxplus r h le_rfl)
  braid : ∀ {s t z} (x : Forked s t z) {D E} (d : G.On s D) (e : G.On t E),
    ((M.kron x).braid (M.kron x.symm) _ _).hom ≫
      W.hereMul x.symm e d (d.boxplus e x) (boxplus_comm ..).le =
    W.hereMul x d e (d.boxplus e x) le_rfl
  lunit : ∀ {s t z} (x : Forked s t z) {E} (e : G.On t E),
    (M.kron x).map (W.hereUnit (G.on_base s) le_rfl) (𝟙 _) ≫
      W.hereMul x _ e (e.enlarge x.right) (base_boxplus ..).le =
    ((M.kron x).lunit (M.enlarge x.right) _).hom
  runit : ∀ {s t z} (x : Forked s t z) {D} (d : G.On s D),
    (M.kron x).map (𝟙 _) (W.hereUnit (G.on_base t) le_rfl) ≫
      W.hereMul x d _ (d.enlarge x.left) (boxplus_base ..).le =
    ((M.kron x).runit (M.enlarge x.left) _).hom
  pent : ∀ {s t u st tu z} (x : Forked s t st) (y : Forked st u z)
    (x' : Forked t u tu) (y' : Forked s tu z)
    {D E F} (d : G.On s D) (e : G.On t E) (f : G.On u F),
    (M.kron y).map (W.hereMul x d e (d.boxplus e x) le_rfl) (𝟙 _) ≫
      W.hereMul y _ f ((d.boxplus e x).boxplus f y) le_rfl =
    ((M.kron x).assoc (M.kron y) (M.kron x') (M.kron y') _ _ _).hom ≫
      (M.kron y').map (𝟙 _) (W.hereMul x' e f (e.boxplus f x') le_rfl) ≫
        W.hereMul y' d _ _ (boxplus_assoc ..).ge

namespace Taut

attribute [reassoc] braid lunit runit pent

variable {W : ScalarOps G L M} (H : Taut W)
include H

theorem comm (x : Forked s t z) (d : G.On s D) (e : G.On t E) (f : G.On z F)
    (h : D.boxplus r E ≤ F) (k : E.boxplus r D ≤ F) :
    ((M.kron x).braid (M.kron x.symm) _ _).hom ≫ W.hereMul x.symm e d f k =
      W.hereMul x d e f h := by
  rw [← H.push x.symm e d (d.boxplus e x) f (boxplus_comm ..).le h,H.braid_assoc,H.push]

theorem left (x : Forked s t z) (d : G.On s D) (d' : G.On s D')
    (e : G.On t E) (f : G.On z F) (i : D ≤ D') (h : D'.boxplus r E ≤ F) :
    (M.kron x).map (W.hereMap d d' i) (𝟙 _) ≫ W.hereMul x d' e f h =
      W.hereMul x d e f ((boxplus_le_boxplus r i le_rfl).trans h) := by
  rw [← H.push x d' e (d'.boxplus e x) f le_rfl h,← Category.assoc,H.leftMove,
    Category.assoc, ScalarCore.hereMap_comp, H.push]

theorem right (x : Forked s t z) (d : G.On s D) (e : G.On t E) (e' : G.On t E')
    (f : G.On z F) (i : E ≤ E') (h : D.boxplus r E' ≤ F) :
    (M.kron x).map (𝟙 _) (W.hereMap e e' i) ≫ W.hereMul x d e' f h =
      W.hereMul x d e f ((boxplus_le_boxplus r le_rfl i).trans h) := by
  rw [← H.comm x d e' f h ((boxplus_comm ..).le.trans h), Kronecker.braid_natural_assoc, H.left]
  exact H.comm ..

omit H in
theorem k_left (x : Forked s t z) {X Y Z : RawOver (M s)} (f : X ⟶ Y) (g : Y ⟶ Z)
    (T : RawOver (M t)) : (M.kron x).map (f ≫ g) (𝟙 T) =
      (M.kron x).map f (𝟙 T) ≫ (M.kron x).map g (𝟙 T) := by
  rw [← Kronecker.map_comp, Category.id_comp]

omit H in
theorem k_right (x : Forked s t z) {X Y Z : RawOver (M t)} (f : X ⟶ Y) (g : Y ⟶ Z)
    (T : RawOver (M s)) : (M.kron x).map (𝟙 T) (f ≫ g) =
      (M.kron x).map (𝟙 T) f ≫ (M.kron x).map (𝟙 T) g := by
  rw [← Kronecker.map_comp, Category.id_comp]

theorem laws : W.Laws where
  comm x := H.comm x
  unit_nat := H.unit_nat
  mul_nat x _ _ _ _ _ _ d e f d' e' f' h h' i j k := by
    rw [← Category.comp_id (W.hereMap d d' i),← Category.id_comp (W.hereMap e e' j),
      Kronecker.map_comp, Category.assoc, H.right,H.left,H.push]
  left x _ _ _ d e f h i j := by
    rw [← H.unit_nat (G.on_base _) d le_rfl i,k_left x, Category.assoc,H.left,
      ← H.push x _ _ (e.enlarge x.right) f (base_boxplus ..).le j,H.lunit_assoc x]
  right x _ _ _ d e f h i j := by
    rw [← H.unit_nat (G.on_base _) e le_rfl i,k_right x, Category.assoc,H.right,
      ← H.push x _ _ (d.enlarge x.left) f (boxplus_base ..).le j,H.runit_assoc x]
  assoc x y x' y' D E F _ _ _ d e f b c g h k h' k' := by
    rw [← H.push x d e (d.boxplus e x) b le_rfl h,k_left y, Category.assoc,H.left,
      ← H.push x' e f (e.boxplus f x') c le_rfl h',k_right y', Category.assoc,H.right,
      ← H.push y (d.boxplus e x) f ((d.boxplus e x).boxplus f y) g le_rfl
        ((boxplus_le_boxplus r h le_rfl).trans k),
      H.pent_assoc x y x' y',H.push]
end Taut

section
variable {W V : Scalar G L M}

/-- Compatibility with exact products and unit suffices. -/
@[instance_reducible]
def eqvOfTaut (f : W.toScalarCore.Eqv V.toScalarCore)
    (mul : ∀ {s t z} (x : Forked s t z) {D E} (d : G.On s D) (e : G.On t E),
      W.hereMul x d e (d.boxplus e x) le_rfl ≫ f.hereApp _ =
      (M.kron x).map (f.hereApp d) (f.hereApp e) ≫ V.hereMul x d e (d.boxplus e x) le_rfl)
    (unit : ∀ s, W.hereUnit (G.on_base s) le_rfl ≫ f.hereApp _ =
      V.hereUnit (G.on_base s) le_rfl) : W.Eqv V where
  toEqv := f
  app_unit d k := by
    rw [← W.laws.unit_nat (G.on_base _) d le_rfl k,Category.assoc,f.hereApp_naturality,
      ← Category.assoc,unit,V.laws.unit_nat]
  app_mul x _ _ _ d e g k := by
    rw [← W.hereMul_map x d e (d.boxplus e x) g le_rfl k,Category.assoc,f.hereApp_naturality,
      ← Category.assoc,mul,Category.assoc,V.hereMul_map]

end
end BSD.P2.Rect

end OAI.NumberTheory.BirchSwinnertonDyer
