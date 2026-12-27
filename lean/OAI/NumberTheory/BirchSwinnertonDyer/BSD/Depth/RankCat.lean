module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.Product
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory BSD.Bound
open Filter Topology

universe v u₀

namespace BSD.Depth

variable {C : Type u₀} [Category.{v} C] [Preadditive C] [RankCat C]
variable {T : TameSys C} [T.Law] [T.RankComplete] {r r' : Regime}

variable {X Y Z W : DSeq C} {F : Mat X Y} {G : Mat Y Z} {H : Mat Z W}

theorem IsRMap.pair (h : IsRMap T r F) (k : IsRMap T r G) : F.Pair G :=
  (h.sum_pair k).1

namespace RBound

variable {l m n : Label}

theorem pair (h : RBound T r l F) (k : RBound T r m G) : F.Pair G :=
  h.isRMap.pair k.isRMap

theorem triple (h : RBound T r l F) (k : RBound T r m G) (t : RBound T r n H) :
    F.Triple G H :=
  h.isRMap.triple k.isRMap t.isRMap

theorem comp (h : RBound T r l F) (k : RBound T r m G) :
    RBound T r (l * m) (F.comp G) :=
  RWt.comp h k (.const ..) (.const ..)

end RBound

instance : (rmat T r).Law where
  isTop := inferInstance
  id a := ⟨_, .id a.property⟩
  zero a b := ⟨Label.basic, .zero a.property b.property⟩
  add := by rintro _ _ _ _ ⟨_,h⟩ ⟨_,k⟩; exact ⟨_, h.add_sup k⟩
  neg := by rintro _ _ _ ⟨_,h⟩; exact ⟨_, h.neg⟩
  comp := by rintro _ _ _ _ _ ⟨_,h⟩ ⟨_,k⟩; exact ⟨_, h.comp k⟩
  pair := IsRMap.pair
  triple := IsRMap.triple

instance {R : Type*} [Semiring R] [Linear R C] [T.Scalars R] : (rmat T r).LawLinear R where
  smul := by rintro a _ _ _ ⟨_,h⟩; exact ⟨_, h.smul a⟩

namespace RCat

/-- Inclusion into a more permissive regime. -/
abbrev up (T : TameSys C) [T.Law] [T.RankComplete] (e : r ≤ r') :
    RCat T r ⥤ RCat T r' where
  obj X := ⟨X.out⟩
  map f := ⟨f.mat, by obtain ⟨_,h⟩ := f.rbound; exact ⟨_, h.relax e⟩⟩

instance (e : r ≤ r') : (up T e).Additive where
  map_add := by intros; rfl

instance (e : r ≤ r') : (up T e).Faithful where
  map_injective h := by
    have k := congrArg MatSystem.Hom.mat h
    exact MatSystem.hom_ext k

end RCat

abbrev DSeq.core {C : Type u₀} (X : C) := DSeq.single 0 X

section

variable {A B D : C}

abbrev Mat.single (x y : ℤ) (f : A ⟶ B) :
    Mat (.single x A) (.single y B) :=
  .of fun _ _ => f

abbrev Mat.core (f : A ⟶ B) : Mat (.core A) (.core B) :=
  .single 0 0 f

omit [RankCat C] in
theorem Mat.comp_single [∀ X Y : C, TopologicalSpace (X ⟶ Y)]
    [BSD.IsTopCat C] (x y z : ℤ) (f : A ⟶ B) (g : B ⟶ D) :
    (Mat.single x y f).comp (.single y z g) = .single x z (f ≫ g) := by
  ext
  rw [Mat.comp_apply, tsum_fintype, Fintype.sum_unique]

end

section

variable {I : Type} {u : I → ℝ} {A B : I → C}

omit [RankCat C] [T.RankComplete] in
theorem RTame.single (h : T.GoodObj u A) (x : I → ℤ) :
    RTame T u (fun i => .single (x i) (A i)) where
  format := .single ..
  obj := (h.reindex Sigma.fst).mono ((Poly.refl _).of_le' fun _ =>
    le_add_of_nonneg_right (ell_nonneg _))

omit [RankCat C] [T.RankComplete] in
theorem RTame.core (h : T.GoodObj u A) : RTame T u (fun i => .core (A i)) :=
  .single h _

omit [T.RankComplete] in
theorem RWt.core {l : I → Label} {f : ∀ i, A i ⟶ B i}
    (ha : T.GoodObj u A) (hb : T.GoodObj u B) (hf : T.GoodMap u f) :
    RWt T r u l (fun i => .core (f i)) where
  source := .core ha
  target := .core hb
  entries := ((hf.reindex Entry.i).mono (Entry.poly u)).mono (Entry.poly_rparam_param u r)
  charge := .of_literal (.const _ 0) fun e _ => by
    change - (l e.i).phi ↑(0:ℤ) ↑(0:ℤ) ≤ 0
    simp [Label.phi]

end

namespace RCat

/-- Core object with proof of singleton tameness. -/
abbrev coreObj (A : C) (h : T.GoodObj (fun _ : Unit => 0) (fun _ => A)) :
    RCat T r :=
  of _ (.core h)

variable [T.AllObj] [T.AllMap]

/-- Fully faithful inclusion of the base category (when every
singleton is tame). -/
abbrev core (T : TameSys C) [T.Law] [T.RankComplete] [T.AllObj] [T.AllMap]
    (r : Regime) : C ⥤ RCat T r where
  obj A := coreObj A (TameSys.AllObj.const_obj ..)
  map f := ⟨.core f, ⟨Label.basic, .core (TameSys.AllObj.const_obj ..)
    (TameSys.AllObj.const_obj ..) (TameSys.AllMap.const_map ..)⟩⟩
  map_id A := MatSystem.hom_ext (Mat.ext (by rintro ⟨⟩ ⟨⟩; exact (Mat.id_self (X:=.core A) ()).symm))
  map_comp f g := MatSystem.hom_ext (Mat.comp_single 0 0 0 f g).symm

instance : (core T r).Additive where
  map_add := by intros; rfl

instance : (core T r).Full where
  map_surjective f :=
    ⟨f () (), MatSystem.hom_ext (Mat.ext (by rintro ⟨⟩ ⟨⟩; rfl))⟩

instance : (core T r).Faithful where
  map_injective h := by
    have k := congrArg (fun f => MatSystem.Hom.mat f) h
    exact congrArg (fun F => Mat.ent F () ()) k

end RCat

end BSD.Depth

end OAI.NumberTheory.BirchSwinnertonDyer
