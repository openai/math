module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.ZarDesc
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.RelFun
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Sch.Atlas

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common

/-!
Relative representability.

Given a point functor over X representable after base change to
each affine test, it is representable:

1. It is a Zariski sheaf: descend first in X, then in a fiber.
2. For each affine open chart of X the subfunctor in that chart is
   representable, by composition of structure morphisms.
3. These charts glue along their open overlaps, giving a scheme Z.
4. The local, partial equivalence between the functor and Z
   extends to an isomorphism by Zariski descent.
-/

open AlgebraicGeometry CategoryTheory

lemma Test.exists_to {R : Type} [CommRing R] {S : Test R}
    {P : ∀ {T : Test R}, (S ⟶ T) → Prop}
    (h : ∃ (T : Test R) (i : S ⟶ T), P i) : ∃ A, P (S.to A) := by
  obtain ⟨T,i,hi⟩ := h
  induction i using Test.under_induction
  exact ⟨_,hi⟩

namespace Sch.RelFun

variable {R : Type} [CommRing R] {S T U : Test R} {X : Sch R} (F : X.RelFun)

abbrev mapT (i : S ⟶ T) : F.pt S.ι → F.pt T.ι := F.map i.φ i.w

lemma proj_mapT (i : S ⟶ T) (x : F.pt S.ι) : F.proj (F.mapT i x) = X.mapT i (F.proj x) :=
  F.naturality i.φ i.w x

namespace Representable

variable {F} (h : F.Representable)

@[instance_reducible] def testFun : TestFun R where
  pt S := F.pt S.ι
  map := F.mapT
  map_id := h.map_id
  map_map i j := h.map_map i.φ i.w j.φ j.w

lemma sep {y z : F.pt S.ι}
    (H : ∀ p : S.sp, ∃ (T : Test R) (i : S ⟶ T), i.Around p ∧ F.mapT i y = F.mapT i z)
    (h : F.Representable) : y = z := by
  have e : F.proj z = F.proj y := X.testFun_isSheaf.sep (fun p => by
    obtain ⟨_,i,hi,s⟩ := H p
    refine ⟨_,i,hi,?_⟩
    exact (F.proj_mapT i z).symm.trans ((congrArg F.proj s.symm).trans (F.proj_mapT i y)))
  let z' : F.fiberPt (F.proj y) (.id _) := ⟨z,e.trans (X.map_id _).symm⟩
  suffices F.overSelf y = z' by exact congrArg Subtype.val this
  refine (h.fiber (F.proj y)).testFun_isSheaf.sep (S := Test.self S) fun p => ?_
  obtain ⟨A,ha,s⟩ := Test.exists_to (H p)
  exact ⟨_,A.fromBase,ha,Subtype.ext s⟩

variable {h} (d : h.testFun.Family S)

def push : X.testFun.Family S where
  rel i x := ∃ y, d.rel i y ∧ F.proj y = x
  unique := by
    rintro _ _ _ _ ⟨_,hx,rfl⟩ ⟨_,hy,rfl⟩
    exact congrArg F.proj (d.unique hx hy)
  map := by
    rintro _ _ _ _ ⟨y,hy,rfl⟩ j
    exact ⟨_,d.map hy j,F.proj_mapT _ _⟩
  cover p := by
    obtain ⟨_,i,hi,y,r⟩ := d.cover p
    exact ⟨_,i,hi,_,y,r,rfl⟩

def restrict {x : X.pt S.ι} (hx : (push d).Glues x) :
    (h.fiber x).testFun.Family (Test.self S) where
  rel {A} _ z := d.rel (S.to A) z.val
  unique r s := Subtype.ext (d.unique r s)
  map r j := by
    have a := d.map r (S.underMap j)
    rw [Test.to_underMap] at a
    exact a
  cover p := by
    obtain ⟨A,ha,y,r⟩ := Test.exists_to (d.cover p)
    exact ⟨_,A.fromBase,ha, ⟨y,(hx ⟨y,r,rfl⟩).symm⟩, r⟩

lemma glue : ∃ y, d.Glues y := by
  obtain ⟨x,hx⟩ := X.testFun_isSheaf.glue (push d)
  obtain ⟨y,hy⟩ := (h.fiber x).testFun_isSheaf.glue (restrict d hx)
  refine ⟨y.val, ?_⟩
  intro T i
  induction i using Test.under_induction
  rename_i A
  intro z r
  exact congrArg Subtype.val (hy (i := A.fromBase) (y := ⟨z,(hx ⟨z,r,rfl⟩).symm⟩) r)

theorem isSheaf (h : F.Representable) : h.testFun.IsSheaf where
  sep H := sep H h
  glue := glue

end Representable

section Lift

variable {A B C : Type} [CommRing A] [CommRing B] [CommRing C]
  {f : R →+* A} {g : R →+* B} {k : R →+* C} (x : X.pt f)

def liftAlong (i : A →+* B) (w : i.comp f = g) (y : F.pt g)
    (e : X.map i w x = F.proj y) : F.fiberPt x i := by
  subst g; exact ⟨y,e.symm⟩

lemma liftAlong_inj {i : A →+* B} {w : i.comp f = g} {y z : F.pt g} {e e'} :
    F.liftAlong x i w y e = F.liftAlong x i w z e' → y = z := by
  subst g; exact fun h => congrArg Subtype.val h

lemma liftAlong_map (i : A →+* B) (w : i.comp f = g) (y : F.pt g)
    (e : X.map i w x = F.proj y) (j : B →+* C) (h : j.comp g = k) (e') :
    F.liftAlong x (j.comp i) (ringHom_triangle w h) (F.map j h y) e' =
      F.fiberMap x j rfl (F.liftAlong x i w y e) := by
  subst g k; rfl

end Lift

variable (c : X.AffChart)
variable {A B : Type} [CommRing A] [CommRing B] {f : R →+* A} {g : R →+* B}

abbrev partPt (f : R →+* A) := {y : F.pt f // c.contains (F.proj y)}

def partMap (i : A →+* B) (w : i.comp f = g) (y : F.partPt c f) : F.partPt c g :=
  ⟨F.map i w y.1, by rw [F.naturality]; exact c.contains_map y.2 _ _⟩

namespace Representable

variable {F c} (h : F.Representable)

def toProbe (y : F.partPt c f) : Spec (.of A) ⟶ (h.fiber c.pt).scheme.left :=
  (h.fiber c.pt).probe (F.liftAlong c.pt _ (c.lift_a y.2) y.1 (c.map_lift y.2))

lemma toProbe_over (y : F.partPt c f) :
    h.toProbe y ≫ (h.fiber c.pt).scheme.hom = spMap (c.lift y.2) :=
  probe_over _

lemma toProbe_eq (y : F.partPt c f) (i : c.S →+* A) (w : i.comp c.a = f)
    (e : X.map i w c.pt = F.proj y.1) :
    h.toProbe y = (h.fiber c.pt).probe (F.liftAlong c.pt i w y.1 e) := by
  have eq := c.map_inj ((c.map_lift y.2).trans e.symm)
  subst i; rfl

lemma toProbe_map (j : A →+* B) (w : j.comp f = g) (y : F.partPt c f) :
    h.toProbe (F.partMap c j w y) = spMap j ≫ h.toProbe y := by
  have e : X.map _ (ringHom_triangle (c.lift_a y.2) w) c.pt = F.proj (F.map j w y.1) := by
    rw [F.naturality, ← X.map_map _ (c.lift_a y.2), c.map_lift]
  refine (h.toProbe_eq _ _ _ e).trans ?_
  dsimp only [partMap]
  rw [F.liftAlong_map _ _ _ _ (c.map_lift y.2)]
  exact (h.fiber c.pt).probe_map j rfl _

lemma toProbe_inj {y z : F.partPt c f} (e : h.toProbe y = h.toProbe z) : y = z := by
  have hi : c.lift y.2 = c.lift z.2 :=
    spMap_injective (by rw [← h.toProbe_over, ← h.toProbe_over, e])
  have s : X.map _ (c.lift_a y.2) c.pt = F.proj z.1 := by
    rw [← c.map_lift z.2]
    exact X.map_congr hi _
  have s' := e.trans (h.toProbe_eq z _ _ s)
  exact Subtype.ext (F.liftAlong_inj _ ((h.fiber c.pt).probe_injective s'))

lemma toProbe_surj (u : Spec (.of A) ⟶ (h.fiber c.pt).scheme.left)
    (e : u ≫ (h.fiber c.pt).scheme.hom ≫ spMap c.a = spMap f) :
    ∃ y : F.partPt c f, h.toProbe y = u := by
  obtain ⟨i,z,rfl⟩ := (h.fiber c.pt).exists_probe u
  rw [← Category.assoc,probe_over,← spMap_comp] at e
  have := spMap_injective e
  subst f
  have hz : c.contains (F.proj z.val) := z.property.symm ▸ c.contains_map_pt i rfl
  exact ⟨⟨z.val,hz⟩, h.toProbe_eq _ i rfl z.property.symm⟩

@[instance_reducible]
def part (c : X.AffChart) : Sch R where
  pt := F.partPt c
  map := F.partMap c
  representable := by
    refine SchemeModel.of_bijective (Sch.ofOver
      (Over.mk ((h.fiber c.pt).scheme.hom ≫ spMap c.a)))
      (fun f y => Over.homMk (h.toProbe y) ?_) ?_ ?_
    · change h.toProbe y ≫ (h.fiber c.pt).scheme.hom ≫ spMap c.a = spMap f
      rw [← Category.assoc, toProbe_over, ← spMap_comp, c.lift_a]
    · intros
      exact Over.OverMorphism.ext (h.toProbe_map _ _ _)
    · intro A _ f
      constructor
      · intro y z e; exact h.toProbe_inj (congrArg (fun u => u.left) e)
      · intro u
        obtain ⟨y,e⟩ := h.toProbe_surj (f := f) u.left (Over.w u)
        exact ⟨y, Over.OverMorphism.ext e⟩

def partProj (c : X.AffChart) : h.part c ⟶ X where
  app _ y := F.proj y.val
  naturality _ _ _ := F.naturality _ _ _

end Representable

section Atlas

variable {I : Type}

def Representable.atlas {F : X.RelFun} (h : F.Representable) (c : I → X.AffChart) :
    AtlasRel (fun i => h.part (c i)) where
  rel x y := x.val = y.val
  same := Subtype.val_injective.eq_iff
  symm := Eq.symm
  trans := Eq.trans
  map e i w := congrArg (F.map i w) e
  domain i j := by
    refine ⟨(h.partProj (c i)).scheme.left ⁻¹ᵁ (c j).opens, ?_⟩
    intro S _ a x
    trans (c j).contains ((h.partProj (c i)).app a x)
    · change _ ↔ (c j).contains (F.proj x.val)
      constructor
      · rintro ⟨y,e⟩
        rw [e]
        exact y.property
      · intro h
        exact ⟨⟨x.val,h⟩,rfl⟩
    rw [AffChart.contains, probe_app]
    constructor <;> rintro h _ ⟨p,rfl⟩ <;> exact h ⟨p,rfl⟩

lemma exists_localEquiv (h : F.Representable) :
    ∃ Z : Sch R, Nonempty (h.testFun.LocalEquiv Z.testFun) := by
  obtain ⟨I,c,hc⟩ := X.exists_atlas
  obtain ⟨Z,u,hu,he⟩ := (h.atlas c).exists_glue
  refine ⟨Z, ⟨{
    rel := fun y z => ∃ i x, x.val = y ∧ (u i).app _ x = z
    map := ?_
    unique := ?_
    unique' := ?_
    cover := ?_
    cover' := ?_ }⟩⟩
  · rintro S T _ _ ⟨i,x,rfl,rfl⟩ j
    exact ⟨i,(h.part _).mapT j x,rfl,(u i).naturalityT j x⟩
  · rintro _ _ _ _ ⟨i,x,rfl,rfl⟩ ⟨j,y,e,rfl⟩
    exact he.mp e.symm
  · rintro _ _ _ _ ⟨i,x,rfl,rfl⟩ ⟨j,y,rfl,e⟩
    exact he.mpr e.symm
  · intro S y p
    obtain ⟨i,hi⟩ := hc (X.probe (F.proj y) p)
    obtain ⟨_,j,hj,a⟩ := probe_around hi
    have : (c i).contains (F.proj (F.mapT j y)) := by rwa [proj_mapT]
    exact ⟨_,j,hj,_,i,⟨F.mapT j y,this⟩,rfl,rfl⟩
  · intro S y p
    obtain ⟨i,hi⟩ := hu.covers (Z.probe y p)
    have := hu.openImmersion i
    obtain ⟨_,j,hj,a⟩ := probe_around (x := y) (p := p) (V := (u i).scheme.left.opensRange) hi
    obtain ⟨x,e⟩ := ((u i).range_app_of_open _).mpr a
    exact ⟨_,j,hj,x.val,i,x,rfl,e⟩

end Atlas

theorem representable_impl (h : F.Representable) :
    Nonempty (SchemeModel (@F.pt) (@F.map)) := by
  obtain ⟨Z,⟨e⟩⟩ := F.exists_localEquiv h
  refine SchemeModel.of_equiv Z (fun a => e.equiv Z.testFun_isSheaf h.isSheaf (Test.of a)) ?_
  intro S T _ _ f g i w x
  exact e.naturality Z.testFun_isSheaf x (⟨i,w⟩ : Test.of f ⟶ Test.of g)

end Sch.RelFun
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
