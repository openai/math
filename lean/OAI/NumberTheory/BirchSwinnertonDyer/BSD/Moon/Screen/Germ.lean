module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Screen.Test
public import Mathlib.Algebra.Category.Grp.FilteredColimits
public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.CategoryTheory.Preadditive.Injective.Basic
public import Mathlib.CategoryTheory.Limits.ConcreteCategory.Filtered

/-! # Extending maps on germs -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Limits

namespace BSD.Moon.Screen

private theorem extend_ab {A B D : Ab.{1}} [Injective D] (u : A ⟶ B) (v : A ⟶ D)
    (k : ∀ x, u x = 0 → v x = 0) : ∃ w, u ≫ w = v := by
  have z : kernel.ι u ≫ v = 0 := by
    ext x
    exact k _ (ConcreteCategory.congr_hom (kernel.condition u) x)
  let t : Abelian.coimage u ⟶ D := cokernel.desc _ v z
  let w := Injective.factorThru t (Abelian.factorThruCoimage u)
  refine ⟨w, ?_⟩
  rw [← Abelian.coimage.fac u, Category.assoc]
  unfold w
  rw [Injective.comp_factorThru]
  exact cokernel.π_desc ..

private theorem extend_filtered {J : Type 1} [SmallCategory J] [IsFiltered J]
    {F G : J ⥤ Ab.{1}} {D : Ab.{1}} [Injective D]
    (u : F ⟶ G) (v : F ⟶ (Functor.const J).obj D)
    (k : ∀ j x, u.app j x = 0 → v.app j x = 0) :
    ∃ w, u ≫ w = v := by
  let h := colimit.desc F ⟨D,v⟩
  have hh j : colimit.ι F j ≫ h = v.app j := colimit.ι_desc ..
  have : ∀ x, colim.map u x = 0 → h x = 0 := by
    intro x e
    obtain ⟨j,y,rfl⟩ := Concrete.colimit_exists_rep F x
    obtain ⟨l,f,z⟩ := ((colimit.isColimit G).eq_iff' (u.app j y) 0).mp
      (((ConcreteCategory.congr_hom (colimit.ι_map u j) y).symm.trans e).trans
        (map_zero (colimit.ι G j).hom).symm)
    have z' : v.app l (F.map f y) = 0 :=
      k l _ ((ConcreteCategory.congr_hom (u.naturality f) y).trans
        (z.trans (map_zero (G.map f).hom)))
    exact (ConcreteCategory.congr_hom (hh j) y).trans
      ((ConcreteCategory.congr_hom (v.naturality f) y).symm.trans z')
  obtain ⟨t,e⟩ := extend_ab _ _ this
  refine ⟨(colimit.cocone G).ι ≫ (Functor.const J).map t, ?_⟩
  apply NatTrans.ext
  funext j
  change u.app j ≫ colimit.ι G j ≫ t = _
  erw [← Category.assoc, ← colimit.ι_map, Category.assoc, e, hh]

/-- Probe points, satisfying weak product and equalizer lifting. -/
structure Probe where
  R : Land → Type
  map {Y Z} : (Y ⟶ Z) → R Y → R Z
  map_id {Y} (y : R Y) : map (𝟙 Y) y = y
  map_comp {X Y Z} (f : Y ⟶ Z) (g : Z ⟶ X) (y) : map (f ≫ g) y = map g (map f y)
  cone {X Y Z} {f : Y ⟶ X} {g : Z ⟶ X} {y z} (ef : Et f) (eg : Et g)
      (e : map f y = map g z) :
    ∃ (W : Land) (a : W ⟶ Y) (b : W ⟶ Z) (w : R W),
      Et a ∧ Et b ∧ a ≫ f = b ≫ g ∧ map a w = y ∧ map b w = z
  eqz {X Y Z} {f : Y ⟶ X} {a b : Z ⟶ Y} {z} (ef : Et f)
      (e : a ≫ f = b ≫ f) (h : map a z = map b z) :
    ∃ (W : Land) (c : W ⟶ Z) (w : R W), Et c ∧ c ≫ a = c ≫ b ∧ map c w = z

namespace Probe

variable {P : Probe} {X : Land}

/-- Neighborhoods of x. -/
structure N (P : Probe) (x : P.R X) where
  T : Test X
  y : P.R T.Y
  over : P.map T.f y = x

variable {x : P.R X}

@[ext]
structure Arr (U V : P.N x) : Type 1 where
  g : V.T.Y ⟶ U.T.Y
  et : Et g
  eqn : g ≫ U.T.f = V.T.f
  pt : P.map g V.y = U.y

instance : SmallCategory (P.N x) where
  Hom := Arr
  id U := ⟨𝟙 _, Et.id _, rfl, P.map_id U.y⟩
  comp {U V W} h k :=
    ⟨k.g ≫ h.g, k.et.comp h.et, (congrArg _ h.eqn).trans k.eqn,
      by rw [P.map_comp, k.pt, h.pt]⟩

def N.pre (U : P.N x) {Z} (g : Z ⟶ U.T.Y) (e : Et g) (z) (p : P.map g z = U.y) :
    P.N x :=
  ⟨U.T.pre g e, z, (P.map_comp ..).trans ((congrArg _ p).trans U.over)⟩

def arr (U : P.N x) {Z} (g : Z ⟶ U.T.Y) (e : Et g) (z) (p : P.map g z = U.y) :
    U ⟶ U.pre g e z p :=
  ⟨g,e,rfl,p⟩

theorem arr_ind {U : P.N x} {motive : ∀ V, (U ⟶ V) → Prop}
    (pre : ∀ Z g e z p, motive _ (arr U (Z := Z) g e z p)) :
    ∀ V h, motive V h := by
  rintro ⟨⟨Z,f,ef⟩,z,v⟩ ⟨g,e,q,p⟩
  change Z ⟶ U.T.Y at g
  change @Eq (Z ⟶ X) (g ≫ U.T.f) f at q
  subst f
  exact pre Z g e z p

instance : IsFiltered (P.N x) where
  nonempty := ⟨⟨.id,x,P.map_id x⟩⟩
  cocone_objs U V := by
    obtain ⟨W,a,b,w,ea,eb,e,pa,pb⟩ := P.cone U.T.et V.T.et (U.over.trans V.over.symm)
    exact ⟨_,arr U a ea w pa,⟨b,eb,e.symm,pb⟩,trivial⟩
  cocone_maps {U V} h k := by
    obtain ⟨W,c,w,ec,e,p⟩ := P.eqz U.T.et (h.eqn.trans k.eqn.symm) (h.pt.trans k.pt.symm)
    exact ⟨_,arr V c ec w p, Arr.ext e⟩

theorem eq_pre {U V : P.N x} (h : U ⟶ V) : U.T.pre h.g h.et = V.T := by
  induction V, h using arr_ind
  exact rfl

def diag (P : Probe) (x : P.R X) (a : Slide X) (F : Sheet X) : P.N x ⥤ Ab.{1} where
  obj U := F.sec (U.T.post a)
  map {U V} h := AddCommGrpCat.ofHom (F.res (U.T.post a) h.g h.et) ≫
    eqToHom (congrArg (fun T : Test X ↦ F.sec (T.post a)) (eq_pre h))
  map_id U := by
    ext s
    exact F.res_id (U.T.post a) s
  map_comp {U V W} h k := by
    induction V, h using arr_ind with | pre Z g e z p =>
    induction W, k using arr_ind with | pre Z' g' e' z' p' =>
    ext s
    exact F.res_comp (U.T.post a) g e g' e' s

variable {F G : Sheet X} {a : Slide X} {D : Ab.{1}}

/-- Compatible family of maps to D. -/
structure Voice (P : Probe) (x : P.R X) (a : Slide X) (F : Sheet X) (D : Ab.{1}) where
  app (U : P.N x) : F.sec (U.T.post a) →+ D
  compat (U : P.N x) {Z} (g : Z ⟶ U.T.Y) (e : Et g) (z p s) :
    app (U.pre g e z p) (F.res (U.T.post a) g e s) = app U s

/-- Injectivity applied at the germ. -/
theorem extend [Injective D] (u : Path .id F G) (v : P.Voice x a F D)
    (k : ∀ (U : P.N x) s, u.app (U.T.post a) s = 0 → v.app U s = 0) :
    ∃ w : P.Voice x a G D, ∀ (U : P.N x) s, w.app U (u.app (U.T.post a) s) = v.app U s := by
  let u' : P.diag x a F ⟶ P.diag x a G :=
    ⟨fun U ↦ AddCommGrpCat.ofHom (u.app (U.T.post a)), by
      intro U V h
      induction V, h using arr_ind with | pre Z g e z p =>
      ext s
      exact u.natural (U.T.post a) g e s⟩
  let v' : P.diag x a F ⟶ (Functor.const _).obj D :=
    ⟨fun U ↦ AddCommGrpCat.ofHom (v.app U), by
      intro U V h
      induction V, h using arr_ind with | pre Z g e z p =>
      ext s
      exact v.compat U g e z p s⟩
  obtain ⟨w,h⟩ := extend_filtered u' v' k
  exact ⟨⟨fun U ↦ (w.app U).hom, fun U _ g e z p s ↦
    ConcreteCategory.congr_hom (w.naturality (arr U g e z p)) s⟩,
    fun U s ↦ ConcreteCategory.congr_hom (NatTrans.congr_app h U) s⟩

end Probe

end BSD.Moon.Screen

end OAI.NumberTheory.BirchSwinnertonDyer
