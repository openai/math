module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Bound.Inclusion
public import OAI.NumberTheory.Langlands.FundamentalCurve.Ambient.Lens

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Bound
open CategoryTheory Sites

/-!
Pro-objects: large tests observed on the small topos via left Kan
extension, before sheafifying. Concrete fraction rules (a map to
a bounded test, a section there).
-/

open Opposite Limits

variable {k : Type} [CommRing k] (s : Size) (D : Display k)

def spread : (small s D).Psh ⥤ D.Psh := (send s D).functor.op.lan

instance [Refines s D] : PreservesFiniteLimits (spread s D) := by
  unfold spread; infer_instance

def spreadIso [IsSite D] :
    includeSheaf s D ≅ sheafToPresheaf _ _ ⋙ spread s D ⋙ presheafToSheaf D.J _ :=
  Functor.sheafPullbackConstruction.sheafPullbackIso _ _ _ _

variable {s D} {X Y : D.Test} {A B : (small s D).Test}
variable (F : (small s D).Psh)

def unit : F ⟶ (send s D).functor.op ⋙ (spread s D).obj F :=
  (send s D).functor.op.lanUnit.app F

lemma bij_unit : Function.Bijective ((unit F).app (op A)) := by
  let f := ((send s D).functor.op.lanUnit.app F).app (op A)
  exact (asIso f).toEquiv.bijective

def germ (a : X ⟶ val A) (x : F.obj (op A)) :
    ((spread s D).obj F).obj (op X) :=
  ((spread s D).obj F).map a.op ((unit F).app _ x)

set_option backward.isDefEq.respectTransparency.types false in
lemma germ_id (x : F.obj (op A)) :
    germ F (𝟙 _) x = (unit F).app _ x := by simp [germ]

lemma germ_comp (a : Y ⟶ X) (b : X ⟶ val A) (x : F.obj (op A)) :
    germ F (a ≫ b) x = ((spread s D).obj F).map a.op (germ F b x) :=
  Functor.map_comp_apply _ b.op a.op _

lemma germ_move (a : X ⟶ val A) (b : A ⟶ B) (x : F.obj (op B)) :
    germ F (a ≫ valMap b) x = germ F a (F.map b.op x) := by
  rw [germ_comp,germ,germ,NatTrans.naturality_apply]; rfl

lemma germ_map {G : (small s D).Psh} (f : F ⟶ G) (a : X ⟶ val A) (x : F.obj (op A)) :
    ((spread s D).map f).app _ (germ F a x) = germ G a (f.app _ x) := by
  erw [germ,germ,NatTrans.naturality_apply]
  congr 1
  exact (ConcreteCategory.congr_hom (congr_app
    ((send s D).functor.op.lanUnit.naturality f) (op A)) x).symm

lemma germ_surj (z : ((spread s D).obj F).obj (op X)) :
    ∃ (A : (small s D).Test) (a : X ⟶ val A), ∃ x, germ F a x = z := by
  obtain ⟨A,x,e⟩ := Types.jointly_surjective_of_isColimit
    ((send s D).functor.op.isPointwiseLeftKanExtensionLeftKanExtensionUnit F (op X)) z
  exact ⟨A.left.unop,A.hom.unop,x,e⟩

lemma germ_eq [Refines s D] {a : X ⟶ val A} {b : X ⟶ val B}
    {x : F.obj (op A)} {y : F.obj (op B)}
    (h : germ F a x = germ F b y) :
    ∃ (Z : (small s D).Test) (f : X ⟶ val Z) (p : Z ⟶ A) (q : Z ⟶ B),
      f ≫ valMap p = a ∧ f ≫ valMap q = b ∧ F.map p.op x = F.map q.op y := by
  obtain ⟨Z,p,q,w⟩ := (Types.FilteredColimit.isColimit_eq_iff _
    ((send s D).functor.op.isPointwiseLeftKanExtensionLeftKanExtensionUnit F (op X))
    (i := .mk (Y := op A) a.op) (j := .mk (Y := op B) b.op) (xi := x) (xj := y)).mp h
  exact ⟨_,Z.hom.unop,p.left.unop,q.left.unop,
    congrArg Quiver.Hom.unop (CostructuredArrow.w p),
    congrArg Quiver.Hom.unop (CostructuredArrow.w q),w⟩

/-- Define a map on fractions by proving coherence with moving. -/
lemma germ_desc [Refines s D] {T : Type*}
    (j : ∀ ⦃A⦄, (X ⟶ val A) → F.obj (op A) → T)
    (h : ∀ ⦃A B⦄ (a : X ⟶ val A) (b : A ⟶ B) (x : F.obj (op B)),
      j (a ≫ valMap b) x = j a (F.map b.op x)) :
    ∃ r : ((spread s D).obj F).obj (op X) → T, ∀ ⦃A⦄ (a : X ⟶ val A) x, r (germ F a x) = j a x := by
  choose B f x w using germ_surj (X := X) F
  refine ⟨fun z => j (f z) (x z),fun A a y => ?_⟩
  obtain ⟨_,_,_,_,u,v,e⟩ := germ_eq F (w (germ F a y))
  dsimp only
  exact (congrArg (fun g => j g _) u.symm).trans ((h _ _ _).trans
    ((congrArg (j _) e).trans (((h _ _ _).symm).trans (congrArg (fun g => j g _) v))))

end OAI.NumberTheory.Langlands.FundamentalCurve.Bound

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Bound.Scope
open CategoryTheory Sites Ambient Opposite Limits

variable {k : Type} [Field k] {s : Size} {D : Display k}
variable {C : Type 2} [Category.{1} C] (L : Lens (small s D) C)

def pre : C ⥤ D.Psh :=
  L.observe ⋙ sheafToPresheaf _ _ ⋙ spread s D

/-- Observations at a pro-test. -/
abbrev atTest (X : D.Test) : C ⥤ Type 1 :=
  pre L ⋙ (evaluation _ _).obj (op X)

instance [Refines s D] (X : D.Test) : PreservesFiniteLimits (atTest L X) := by
  unfold atTest pre
  constructor
  intro J _ _
  infer_instance

variable {X Y : D.Test} {A B : (small s D).Test} {U V : C}

abbrev mk (a : X ⟶ val A) (x : L.obj A ⟶ U) : (atTest L X).obj U :=
  germ (L.test U) a x

abbrev root (a : X ⟶ val A) : (atTest L X).obj (L.obj A) :=
  mk L a (𝟙 _)

lemma mk_move (a : X ⟶ val A) (b : A ⟶ B) (x : L.obj B ⟶ U) :
    mk L (a ≫ valMap b) x = mk L a (L.map b ≫ x) :=
  germ_move _ _ _ _

lemma mk_map (a : X ⟶ val A) (x : L.obj A ⟶ U) (f : U ⟶ V) :
    (atTest L X).map f (mk L a x) = mk L a (x ≫ f) :=
  germ_map _ ((sheafToPresheaf _ _).map (L.observe.map f)) _ _

lemma root_map (a : X ⟶ val A) (x : L.obj A ⟶ U) :
    (atTest L X).map x (root L a) = mk L a x := by
  rw [root,mk_map,Category.id_comp]

lemma root_move (a : X ⟶ val A) (b : A ⟶ B) :
    root L (a ≫ valMap b) = (atTest L X).map (L.map b) (root L a) := by
  rw [root_map, root, mk_move, Category.comp_id]

lemma rep (x : (atTest L X).obj U) :
    ∃ (A : (small s D).Test) (a : X ⟶ val A) (f : L.obj A ⟶ U),
      mk L a f = x :=
  germ_surj (L.test U) x

lemma eq [Refines s D] {a : X ⟶ val A} {b : X ⟶ val B}
    {x : L.obj A ⟶ U} {y : L.obj B ⟶ U} (h : mk L a x = mk L b y) :
    ∃ (Z : (small s D).Test) (f : X ⟶ val Z) (p : Z ⟶ A) (q : Z ⟶ B),
      f ≫ valMap p = a ∧ f ≫ valMap q = b ∧ L.map p ≫ x = L.map q ≫ y :=
  germ_eq _ h

lemma mk_id_bij : Function.Bijective (mk L (A := A) (U := U) (𝟙 _)) := by
  have h (x : L.obj A ⟶ U) : mk L (𝟙 _) x = (unit (L.test U)).app _ x :=
    germ_id _ _
  exact (funext h).symm ▸ bij_unit (L.test U)

variable {H : C ⥤ Type 1}

lemma app_mk (u : atTest L X ⟶ H) (a : X ⟶ val A) (x : L.obj A ⟶ U) :
    u.app _ (mk L a x) = H.map x (u.app _ (root L a)) := by
  rw [← root_map, NatTrans.naturality_apply]

lemma ext {u v : atTest L X ⟶ H}
    (h : ∀ ⦃A⦄ (a : X ⟶ val A), u.app _ (root L a) = v.app _ (root L a)) : u = v := by
  ext _ x
  change u.app _ x = v.app _ x
  obtain ⟨_,_,_,rfl⟩ := rep L x
  rw [app_mk,app_mk _ v,h]

lemma desc [Refines s D] (z : ∀ ⦃A⦄, (X ⟶ val A) → H.obj (L.obj A))
    (hz : ∀ ⦃A B⦄ (a : X ⟶ val A) (b : A ⟶ B),
      H.map (L.map b) (z a) = z (a ≫ valMap b)) :
    ∃ u : atTest L X ⟶ H, ∀ ⦃A⦄ (a : X ⟶ val A), u.app _ (root L a) = z a := by
  have i (U : C) : ∃ r : (atTest L X).obj U → H.obj U, ∀ ⦃A⦄ (a : X ⟶ val A) f,
      r (mk L a f) = H.map f (z a) := by
    refine germ_desc (L.test U) (fun _ a f => H.map f (z a)) ?_
    intro A B a b f
    change H.map f _ = H.map (L.map b ≫ f) _
    erw [Functor.map_comp_apply,hz]
  choose r e using i
  refine ⟨{ app := fun U => ↾(r U), naturality := ?_ }, fun _ a => ?_⟩
  · intro U V g
    ext x
    obtain ⟨_,a,f,rfl⟩ := rep L x
    change r V ((atTest L X).map _ _) = H.map g (r U _)
    rw [mk_map,e,e,Functor.map_comp_apply]
  · exact (e _ a (𝟙 _)).trans (by simp)

end OAI.NumberTheory.Langlands.FundamentalCurve.Bound.Scope

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Bound
open CategoryTheory Sites

open Opposite
variable {k : Type} [CommRing k] {s : Size}

section
variable (s) {D : Display k} (F : D.Psh)

abbrev narrow : (small s D).Psh := (send s D).functor.op ⋙ F

def counit : (spread s D).obj (narrow s F) ⟶ F :=
  ((send s D).functor.op.lanAdjunction _).counit.app F

variable {s} {A : (small s D).Test} {T : D.Test}

lemma counit_unit (x : F.obj (op (val A))) :
    (counit s F).app (op (val A)) ((unit (narrow s F)).app (op A) x) = x :=
  ConcreteCategory.congr_hom (congr_app
    (((send s D).functor.op.lanAdjunction _).right_triangle_components F)
    (op A)) x

lemma counit_germ (a : T ⟶ val A) (x : F.obj (op (val A))) :
    (counit s F).app _ (germ (narrow s F) a x) = F.map a.op x := by
  erw [germ,NatTrans.naturality_apply,counit_unit]

lemma counit_inj (h : s.ok T.base) : Function.Injective ((counit s F).app (op T)) := by
  intro x y e
  obtain ⟨x,rfl⟩ := (bij_unit (narrow s F) (A := cut _ h)).2 x
  obtain ⟨y,rfl⟩ := (bij_unit (narrow s F) (A := cut _ h)).2 y
  have := ((counit_unit F (A := cut _ h) x).symm.trans e).trans
    (counit_unit F (A := cut _ h) y)
  rw [this]

end

lemma germ_eq_at {D : Display k} [Refines s D] (F : (small s D).Psh)
    {T : D.Test} {A : (small s D).Test} (a : T ⟶ val A) {x y}
    (h : germ F a x = germ F a y) :
    ∃ (C : (small s D).Test) (c : T ⟶ val C) (p : C ⟶ A),
      c ≫ valMap p = a ∧ F.map p.op x = F.map p.op y := by
  obtain ⟨B,b,p,q,rfl,i,w⟩ := germ_eq F h
  obtain ⟨C,c,r,m,rfl,z⟩ := Refines.eq b _ _ B.data.property A.data.property i
  let u : cut C m ⟶ B := r
  have z : u ≫ q = u ≫ p := z
  refine ⟨_,c,u ≫ p,(Category.assoc c r (valMap p)).symm,?_⟩
  conv_rhs => rw [← z]
  rw [op_comp,op_comp,Functor.map_comp_apply,Functor.map_comp_apply,w]

end OAI.NumberTheory.Langlands.FundamentalCurve.Bound
