import OAI.CategoryTheory.DG.DGModule.Restriction

/-!
Modules over varying DG categories form a total category with an external tensor product.
-/

/-! The total category of representations. -/

namespace OAI.CategoryTheory.DG

noncomputable section

open _root_.CategoryTheory DGModule

universe v u

variable {D : Type u} [Category.{v} D]

structure TotalRepOver (Q : D ⥤ DG.DGCat) where
  base : D
  rep : DGModule (Q.obj base)

abbrev TotalRep := TotalRepOver (𝟭 DG.DGCat)

namespace TotalRepOver

variable {Q : D ⥤ DG.DGCat} {X Y Z : TotalRepOver Q}

structure Hom (X Y : TotalRepOver Q) where
  base : X.base ⟶ Y.base
  hom : X.rep ⟶ restrict (Q.map base) Y.rep

lemma Hom.ext {f g : TotalRepOver.Hom X Y}
    (hb : f.base = g.base) (hh : HEq f.hom g.hom) :
    f = g := by
  cases f; cases g; cases hb; cases hh; rfl

abbrev Hom.app (f : TotalRepOver.Hom X Y) (a) :
    BigradedDG.Hom (X.rep.C a)
      (Y.rep.C (DGCat.DGFunctor.obj (Q.map f.base) a)) :=
  f.hom.app a

instance : CategoryStruct (TotalRepOver Q) where
  Hom := TotalRepOver.Hom
  id X := ⟨𝟙 _, overCast (Q.map_id X.base).symm (𝟙 X.rep)⟩
  comp f g := ⟨f.base ≫ g.base, overCast (Q.map_comp _ _).symm (overComp f.hom g.hom)⟩

lemma id_hom (X : TotalRepOver Q) :
    HEq (𝟙 X : X ⟶ X).hom (𝟙 X.rep) :=
  overCast_heq (Q.map_id X.base).symm (𝟙 X.rep)

lemma comp_hom (f : X ⟶ Y) (g : Y ⟶ Z) :
    HEq (f ≫ g).hom (overComp f.hom g.hom) :=
  overCast_heq (Q.map_comp f.base g.base).symm (overComp f.hom g.hom)

instance : Category (TotalRepOver Q) where
  id_comp {X _} f :=
    TotalRepOver.Hom.ext (Category.id_comp f.base) <|
      (comp_hom (𝟙 X) f).trans <|
      overComp_congr (Q.map_id X.base) rfl (id_hom X) (HEq.refl f.hom)
  comp_id {_ Y} f :=
    TotalRepOver.Hom.ext (Category.comp_id f.base) <|
      (comp_hom f (𝟙 Y)).trans <|
      overComp_congr rfl (Q.map_id Y.base) (HEq.refl f.hom) (id_hom Y)
  assoc f g h :=
    TotalRepOver.Hom.ext (Category.assoc f.base g.base h.base) <|
      (comp_hom (f ≫ g) h).trans <|
      (overComp_congr (Q.map_comp f.base g.base) rfl (comp_hom f g) (HEq.refl h.hom)).trans <|
      (overComp_assoc f.hom g.hom h.hom).trans <|
      (overComp_congr rfl (Q.map_comp g.base h.base) (HEq.refl f.hom) (comp_hom g h)).symm.trans <|
      (comp_hom f (g ≫ h)).symm

lemma hom_ext {f g : X ⟶ Y} (hb : f.base = g.base)
    (he : ∀ a, HEq (f.app a) (g.app a)) : f = g :=
  TotalRepOver.Hom.ext hb (over_ext (congrArg Q.map hb) he)

lemma fac_ext {f g : X ⟶ Y} (hb : f.base = g.base)
    (he : ∀ a m, HEq (f.app a m) (g.app a m)) : f = g :=
  TotalRepOver.Hom.ext hb (over_fac_ext (congrArg Q.map hb) he)

variable (Q)

def π : TotalRepOver Q ⥤ D where
  obj := base
  map := Hom.base
  map_id _ := rfl
  map_comp _ _ := rfl

def total : TotalRepOver Q ⥤ TotalRep where
  obj X := ⟨Q.obj X.base, X.rep⟩
  map f := ⟨Q.map f.base, f.hom⟩
  map_id X := TotalRepOver.Hom.ext (Q.map_id _) (id_hom X)
  map_comp f g := TotalRepOver.Hom.ext (Q.map_comp _ _) (comp_hom f g)

variable {Q}

lemma hom_ext_of_total {f g : X ⟶ Y}
    (hb : f.base = g.base)
    (ht : (total Q).map f = (total Q).map g) : f = g := by
  apply TotalRepOver.Hom.ext hb
  change HEq ((total Q).map f).hom ((total Q).map g).hom
  rw [ht]

/-- Lift an arrow from `TotalRep` given compatible base arrow. -/
def lift (b : X.base ⟶ Y.base)
    (g : (total Q).obj X ⟶ (total Q).obj Y)
    (e : Q.map b = g.base) : X ⟶ Y :=
  ⟨b, overCast e.symm g.hom⟩

@[simp] lemma total_lift (b : X.base ⟶ Y.base)
    (g : (total Q).obj X ⟶ (total Q).obj Y)
    (e : Q.map b = g.base) : (total Q).map (lift b g e) = g :=
  TotalRepOver.Hom.ext e (overCast_heq e.symm g.hom)

end TotalRepOver

namespace TotalRep

variable {X Y Z : TotalRep}

def fiber (A : DG.DGCat) : DGModule A ⥤ TotalRep where
  obj M := ⟨A, M⟩
  map f := ⟨𝟙 A, f⟩
  map_id _ := rfl
  map_comp _ _ := rfl

end TotalRep

namespace TotalRepOver

variable (Q : D ⥤ DG.DGCat)

def fiber (d : D) : DGModule (Q.obj d) ⥤ TotalRepOver Q where
  obj M := ⟨d, M⟩
  map f := lift (𝟙 d) ((TotalRep.fiber _).map f) (Q.map_id d)
  map_id _ := rfl
  map_comp _ _ := by
    apply hom_ext_of_total (Category.id_comp _).symm
    erw [total_lift, Functor.map_comp, Functor.map_comp, total_lift, total_lift]
    rfl

end TotalRepOver

end

end OAI.CategoryTheory.DG

/-! A small dependent transport language for dg modules. -/

namespace OAI.CategoryTheory.DG

noncomputable section

open _root_.CategoryTheory MonoidalCategory OAI.Algebra.BigradedComplex BigradedDG _root_.OAI.CategoryTheory.DG.DGCat _root_.OAI.CategoryTheory.DGCat

namespace DGModule

variable {A B D : DG.DGCat}

structure Fiber (M : DGModule A) where
  obj : A.Obj
  complex : Cochain
  eq : complex = M.C obj

variable {M : DGModule A} {N : DGModule B} {P : DGModule D}
  {f : A ⟶ B} {g : B ⟶ D}

@[ext] lemma Fiber.ext {x y : M.Fiber} (e : x.obj = y.obj) : x = y := by
  rcases x with ⟨_, _, rfl⟩
  rcases y with ⟨_, _, rfl⟩
  cases e; rfl

abbrev fiber (M : DGModule A) (a : A.Obj) : M.Fiber := ⟨a, _, rfl⟩

@[elab_as_elim,cases_eliminator]
def Fiber.ind {C : M.Fiber → Sort*} (dot : ∀ a, C (M.fiber a)) (x) : C x := by
  rcases x with ⟨i, _, rfl⟩
  exact dot i

structure MapsFiber (h : M ⟶ restrict f N) (x : M.Fiber) (y : N.Fiber)
    (φ : x.complex ⟶ y.complex) : Prop where
  idx : f.obj x.obj = y.obj
  arrow : HEq (h.app x.obj) φ

lemma mapsFiber_fiber (h : M ⟶ restrict f N) (a : A.Obj) :
    MapsFiber h (M.fiber a) (N.fiber (f.obj a)) (h.app a) :=
  ⟨rfl, HEq.rfl⟩

@[elab_as_elim]
theorem MapsFiber.ind {h : M ⟶ restrict f N}
    {C : ∀ (x : M.Fiber) (y : N.Fiber) (φ : x.complex ⟶ y.complex), MapsFiber h x y φ → Prop}
    (dot : ∀ a, C _ _ _ (mapsFiber_fiber h a))
    {x : M.Fiber} {y : N.Fiber} {φ} (s : MapsFiber h x y φ) : C _ _ _ s := by
  cases x; cases y
  cases s.idx
  cases s.arrow
  exact dot _

lemma mapsFiber_exists (h : M ⟶ restrict f N) (x : M.Fiber) :
    ∃ (y : N.Fiber) (φ : x.complex ⟶ y.complex), MapsFiber h x y φ := by
  cases x; exact ⟨_, _, mapsFiber_fiber ..⟩

lemma mapsFiber_id (x : M.Fiber) : MapsFiber (f := 𝟙 A) (𝟙 M) x x (𝟙 _) := by
  cases x; exact ⟨rfl, HEq.rfl⟩

lemma MapsFiber.comp {h : M ⟶ restrict f N} {k : N ⟶ restrict g P}
    {x y z φ ψ} (s : MapsFiber h x y φ) (t : MapsFiber k y z ψ) :
    MapsFiber (overComp h k) x z (φ ≫ ψ) := by
  cases s using MapsFiber.ind
  cases z; cases t.idx; cases t.arrow; exact ⟨rfl, HEq.rfl⟩

lemma MapsFiber.cast {h : M ⟶ restrict f N} {x y φ}
    (s : MapsFiber h x y φ) {g : A ⟶ B} (e : f = g) :
    MapsFiber (overCast e h) x y φ := by subst e; exact s

end DGModule

namespace TotalRepOver

universe v u

variable {D : Type u} [Category.{v} D] {Q : D ⥤ DG.DGCat}
  {X Y Z : TotalRepOver Q}

abbrev FiberPoint (X : TotalRepOver Q) := X.rep.Fiber

/-- `f` sends `x` to `y` with chain action `φ`. -/
def Sends (f : X ⟶ Y) (x : X.FiberPoint) (y : Y.FiberPoint) (φ : x.complex ⟶ y.complex) : Prop :=
  DGModule.MapsFiber f.hom x y φ

lemma sends_exists (f : X ⟶ Y) (x : X.FiberPoint) :
    ∃ (y : Y.FiberPoint) (φ : x.complex ⟶ y.complex), Sends f x y φ :=
  DGModule.mapsFiber_exists f.hom x

lemma sends_id (x : X.FiberPoint) : Sends (𝟙 X) x x (𝟙 _) :=
  (DGModule.mapsFiber_id x).cast _

lemma Sends.comp {f : X ⟶ Y} {g : Y ⟶ Z}
    {x y z φ ψ} (s : Sends f x y φ) (t : Sends g y z ψ) :
    Sends (f ≫ g) x z (φ ≫ ψ) :=
  (DGModule.MapsFiber.comp s t).cast _

def Agree (f g : X ⟶ Y) (x : X.FiberPoint) : Prop :=
  HEq (f.app x.obj) (g.app x.obj)

lemma fiberPoint_ext {f g : X ⟶ Y}
    (base : f.base = g.base)
    (dots : ∀ x : X.FiberPoint, Agree f g x) : f = g :=
  hom_ext base (fun a => dots (X.rep.fiber a))

lemma agree {f g : X ⟶ Y} {x : X.FiberPoint} {y : Y.FiberPoint} {φ ψ : x.complex ⟶ y.complex}
    (s : Sends f x y φ) (t : Sends g x y ψ) (eq : φ = ψ) :
    Agree f g x := by
  subst eq
  exact (DGModule.MapsFiber.arrow s).trans (DGModule.MapsFiber.arrow t).symm

end TotalRepOver

end

end OAI.CategoryTheory.DG

/-! Transporting module maps along changes of view. -/

namespace OAI.CategoryTheory.DG

noncomputable section

open _root_.CategoryTheory MonoidalCategory OAI.Algebra.BigradedComplex BigradedDG _root_.OAI.CategoryTheory.DG.DGCat _root_.OAI.CategoryTheory.DGCat

namespace DGModule

variable {A B A' B' : DG.DGCat}
  {M : DGModule A} {N : DGModule B} {M' : DGModule A'} {N' : DGModule B'}

/-- A change of coordinates along a base isomorphism. -/
structure Reindexing (M : DGModule A) (M' : DGModule A') where
  idx : A ≅ A'
  eq : M = restrict idx.hom M'

namespace Reindexing

abbrev refl (M : DGModule A) : Reindexing M M :=
  ⟨.refl _, rfl⟩

variable (V : Reindexing M M') (W : Reindexing N N')

abbrev push (x : M.Fiber) : M'.Fiber :=
  ⟨DGFunctor.obj V.idx.hom x.obj, x.complex, x.eq.trans (congrArg (fun m => m.C x.obj) V.eq)⟩

private def raw {f : A ⟶ B} {f' : A' ⟶ B'}
    (h : M' ⟶ restrict f' N')
    (e : f ≫ W.idx.hom = V.idx.hom ≫ f') :
    M ⟶ restrict f N :=
  eqToHom V.eq ≫
    (pull V.idx.hom).map h ≫
    eqToHom (congrArg (fun g => restrict g N') e.symm) ≫
    eqToHom (congrArg (restrict f) W.eq.symm)

private lemma app_cast {X Y X' Y' : DGModule A}
    (e : X = X') (e' : Y' = Y) (g : X' ⟶ Y') (a) :
    HEq ((eqToHom e ≫ g ≫ eqToHom e').app a) (g.app a) := by
  subst e; subst e'; rfl

variable {f : A ⟶ B} {f' : A' ⟶ B'}
    (h : M' ⟶ restrict f' N')
    (e : f ≫ W.idx.hom = V.idx.hom ≫ f')

private lemma raw_app (a) :
    HEq ((V.raw W h e).app a) (h.app (DGFunctor.obj V.idx.hom a)) := by
  unfold raw
  erw [eqToHom_trans]
  exact app_cast _ _ ((pull V.idx.hom).map h) a

/-- Transport a module map by a pair of views. -/
def transport : M ⟶ restrict f N := by
  let app (a : A.Obj) : BigradedDG.Hom (M.C a) ((restrict f N).C a) := cast (by
      change BigradedDG.Hom _ _ = BigradedDG.Hom (M.C a) (N.C _)
      congr 1
      · exact (congrArg (fun m => m.C a) V.eq).symm
      · exact (congrArg N'.C (congrArg (fun k => DGFunctor.obj k a) e.symm)).trans
          (congrArg (fun n => n.C (f.obj a)) W.eq.symm)
      ) (h.app (DGFunctor.obj V.idx.hom a))
  have m (a) : app a = (V.raw W h e).app a :=
    eq_of_heq ((cast_heq _ _).trans (V.raw_app W h e a).symm)
  exact ⟨app, by intros; rw [m, m]; exact (V.raw W h e).linear _ _⟩

lemma transport_app (a) :
    HEq ((V.transport W h e).app a) (h.app (DGFunctor.obj V.idx.hom a)) :=
  cast_heq _ _

lemma idx_injective : Function.Injective (DGFunctor.obj V.idx.hom) :=
  Function.LeftInverse.injective (g := DGFunctor.obj V.idx.inv)
    (fun a => congrArg (fun k => DGFunctor.obj k a) V.idx.hom_inv_id)

lemma mapsFiber_transport {x : M.Fiber} {y : N.Fiber} {φ : x.complex ⟶ y.complex}
    (s : MapsFiber h (V.push x) (W.push y) φ) :
    MapsFiber (V.transport W h e) x y φ :=
  ⟨W.idx_injective
    ((congrArg (fun k => DGFunctor.obj k x.obj) e).trans s.idx),
    (V.transport_app W h e x.obj).trans s.arrow⟩

end Reindexing
end DGModule

end

end OAI.CategoryTheory.DG

/-! External tensor product of representations. -/

namespace OAI.CategoryTheory.DG

noncomputable section

open _root_.CategoryTheory MonoidalCategory OAI.Algebra.BigradedComplex BigradedDG _root_.OAI.CategoryTheory.DG.DGCat _root_.OAI.CategoryTheory.DGCat

namespace DGModule

variable {A B D E : DG.DGCat}

/-- External tensor product. -/
def externalTensor (M : DGModule A) (N : DGModule B) : DGModule (A ⊗ B) where
  C a := M.C a.1 ⊗ N.C a.2
  act a b := Tensor.pair (M.act a.1 b.1) (N.act a.2 b.2)
  assoc' z y x := (Tensor.pair_square (fun z y x => (M.assoc' z y x).symm)
    (fun z y x => (N.assoc' z y x).symm) z y x).symm
  unit := fun a x => by
    change (Tensor.pair ..).e ((product _ _).e (A.unit a.1) (B.unit a.2)) x = x
    induction x using Tensor.ind with
    | hp _ _ _ _ h _ =>
      rw [Tensor.pair_eq _ _ B.unit_deg h, zero_koszulSign, one_smul, M.unit, N.unit]
    | ha _ _ h k =>
      rw [map_add, h, k]

variable (M : DGModule A) (N : DGModule B)

section

variable {U V W D E G J K L P R S : Cochain}
  {p : Pairing U V W} {q : Pairing D E G}
  {p' : Pairing J K L} {q' : Pairing P R S}

lemma interchange
    (f : BigradedDG.Hom U J) (g : BigradedDG.Hom V K) (k : BigradedDG.Hom W L)
    (r : BigradedDG.Hom D P) (s : BigradedDG.Hom E R) (t : BigradedDG.Hom G S)
    (h : ∀ x y, k (p.e x y) = p'.e (f x) (g y))
    (h' : ∀ x y, t (q.e x y) = q'.e (r x) (s y))
    (x y) :
    Tensor.map k t ((Tensor.pair p q).e x y) =
      (Tensor.pair p' q').e (Tensor.map f r x) (Tensor.map g s y) := by
  induction x using Tensor.ind with
  | ha _ _ h k => simp [h,k]
  | hp _ _ _ _ _ hx =>
    induction y using Tensor.ind with
    | ha _ _ h k => simp [h,k]
    | hp _ _ _ _ hy _ =>
      rw [Tensor.pair_eq _ _ hx hy, CochainMap.map_smul, Tensor.map_prod,
        Tensor.map_prod, Tensor.map_prod, h, h']
      exact (Tensor.pair_eq _ _ (r.preservesDegree hx) (g.preservesDegree hy) ..).symm

end

variable {M N}

def externalMapOver {f : A ⟶ D} {g : B ⟶ E} {P : DGModule D} {R : DGModule E}
    (h : M ⟶ restrict f P) (k : N ⟶ restrict g R) :
    externalTensor M N ⟶ restrict (f ⊗ₘ g) (externalTensor P R) where
  app a := Tensor.map (h.app a.1) (k.app a.2)
  linear _ _ := interchange
    (f.map _ _) (h.app _) (h.app _) (g.map _ _) (k.app _) (k.app _)
    h.linear k.linear _ _

lemma rep_ext {M N : DGModule A} (hc : M.C = N.C)
    (ha : ∀ a b, HEq (M.act a b) (N.act a b)) : M = N := by
  rcases M with ⟨⟨_, _, _⟩, _⟩
  rcases N with ⟨⟨_, _, _⟩, _⟩
  cases hc
  congr 2
  exact funext (fun a => funext (fun b => eq_of_heq (ha a b)))

private lemma pair_ext {U V W : Cochain} {p q : Pairing U V W}
    (h : ∀ x y, p.e x y = q.e x y) : p = q := by
  cases p; cases q; congr; ext; exact h ..

lemma externalTensor_restrict (f : A ⟶ D) (g : B ⟶ E)
    (P : DGModule D) (R : DGModule E) :
    externalTensor (restrict f P) (restrict g R) = restrict (f ⊗ₘ g) (externalTensor P R) := by
  let u : externalTensor (restrict f P) (restrict g R) ⟶
      restrict (f ⊗ₘ g) (externalTensor P R) :=
    externalMapOver (𝟙 _) (𝟙 _)
  have e (a) : u.app a = (tensor (P.C (f.obj a.1)) (R.C (g.obj a.2))).id :=
    Tensor.id
  refine rep_ext rfl fun a b => heq_of_eq (pair_ext ?_)
  intro x y
  have h := u.linear x y
  rw [e, e] at h
  exact h

lemma pair_swap {U V W X Y Z : Cochain} (p : Pairing U V W) (q : Pairing X Y Z) (x y) :
    Tensor.symmH _ _ ((Tensor.pair p q).e x y) =
      (Tensor.pair q p).e (Tensor.symmH _ _ x) (Tensor.symmH _ _ y) := by
  induction x using Tensor.ind with
  | ha => simp [*]
  | hp x x' i j hx hx' =>
    induction y using Tensor.ind with
    | ha => simp [*]
    | hp y y' k k' hy hy' =>
      rw [Tensor.pair_eq _ _ hx' hy, CochainMap.map_smul,
        Tensor.symmH_eq _ _ (p.deg hx hy) (q.deg hx' hy'),
        Tensor.symmH_eq _ _ hx hx', Tensor.symmH_eq _ _ hy hy',
        map_smul, map_smul, LinearMap.smul_apply, Tensor.pair_eq _ _ hx hy',
        koszulSign_add, add_koszulSign, add_koszulSign, koszulSign_comm j k, smul_smul, smul_smul, smul_smul]
      congr 1
      calc
        _ = (koszulSign k j * koszulSign k j) * (koszulSign i j * (koszulSign k k' * koszulSign i k')) := by ac_rfl
        _ = _ := by rw [koszulSign_sq,one_mul]; ac_rfl

open DGCat.TensorUnit

lemma pair_left {X Y Z : Cochain} (p : Pairing X Y Z) (x y) :
    (leftUnitorIso _).hom ((Tensor.pair TensorUnit.mul p).e x y) =
      p.e ((leftUnitorIso _).hom x) ((leftUnitorIso _).hom y) := by
  induction x using Tensor.ind with
  | ha => simp [*]
  | hp x x' i j hx hx' =>
    induction y using Tensor.ind with
    | ha => simp [*]
    | hp y y' k k' hy hy' =>
      rw [Tensor.pair_eq _ _ hx' (mem_degree_zero y), koszulSign_zero, one_smul, leftUnitor_hom,
          leftUnitor_hom, leftUnitor_hom]
      change ((x : ℂ)*y) • _ = _
      rw [map_smul, map_smul, LinearMap.smul_apply, smul_smul, mul_comm]

def scalar : DGModule (𝟙_ DG.DGCat) where
  C _ := scalarComplex
  act _ _ := TensorUnit.mul
  assoc' x y z := (@mul_assoc ℂ _ (x : ℂ) (y : ℂ) (z : ℂ)).symm
  unit := fun _ m => one_mul (m : ℂ)

variable (M N) (P : DGModule D)

def assoc :
    externalTensor (externalTensor M N) P ⟶ restrict (α_ _ _ _).hom
      (externalTensor M (externalTensor N P)) where
  app _ := (Tensor.assocIso _ _ _).hom
  linear _ _ := Tensor.triple_comp ..

def braid : externalTensor M N ⟶ restrict (β_ _ _).hom (externalTensor N M) where
  app _ := Tensor.symmH _ _
  linear _ _ := pair_swap ..

def left : externalTensor scalar M ⟶ restrict (λ_ _).hom M where
  app _ := (leftUnitorIso _).hom
  linear _ _ := pair_left ..

def right : externalTensor M scalar ⟶ restrict (ρ_ _).hom M :=
  overComp (braid M scalar) (left M)

private lemma reverse {X Y Z U V W : Cochain} {p : Pairing X Y Z} {q : Pairing U V W}
    (i : Iso X.cx U.cx) (j : Iso Y.cx V.cx)
    (k : Iso Z.cx W.cx)
    (h : ∀ x y, k.hom (p.e x y) = q.e (i.hom x) (j.hom y)) (x y) :
    k.inv (q.e x y) = p.e (i.inv x) (j.inv y) := by
  apply Function.LeftInverse.injective k.inv_hom_apply
  rw [k.hom_inv_apply, h, i.hom_inv_apply, j.hom_inv_apply]

def assocInv :
    externalTensor M (externalTensor N P) ⟶ restrict (α_ _ _ _).inv
      (externalTensor (externalTensor M N) P) where
  app _ := (Tensor.assocIso _ _ _).inv
  linear _ _ := DGModule.reverse (Tensor.assocIso ..) (Tensor.assocIso ..)
    (Tensor.assocIso ..) (Tensor.triple_comp _ _ _) _ _

def leftInv : M ⟶ restrict (λ_ _).inv (externalTensor scalar M) where
  app _ := (leftUnitorIso _).inv
  linear _ _ := DGModule.reverse (leftUnitorIso _) (leftUnitorIso _) (leftUnitorIso _)
    (pair_left _) _ _

def rightInv : M ⟶ restrict (ρ_ _).inv (externalTensor M scalar) :=
  overComp (leftInv M) (braid scalar M)

end DGModule

end

end OAI.CategoryTheory.DG

namespace OAI.CategoryTheory.DG

noncomputable section

open _root_.CategoryTheory MonoidalCategory OAI.Algebra.BigradedComplex BigradedDG _root_.OAI.CategoryTheory.DG.DGCat _root_.OAI.CategoryTheory.DGCat

namespace DGModule

variable {A B D E : DG.DGCat} {M : DGModule A} {N : DGModule B}
  {P : DGModule D} {R : DGModule E}

abbrev Fiber.externalTensor (x : M.Fiber) (y : N.Fiber) : (M.externalTensor N).Fiber :=
  ⟨(x.obj, y.obj), x.complex ⊗ y.complex, congrArg₂ (· ⊗ ·) x.eq y.eq⟩

abbrev unitFiber : scalar.Fiber :=
  ⟨(), 𝟙_ Cochain, rfl⟩

lemma MapsFiber.externalTensor {f : A ⟶ D} {g : B ⟶ E}
    {h : M ⟶ restrict f P} {k : N ⟶ restrict g R}
    {x u y v φ ψ} (s : MapsFiber h x u φ) (t : MapsFiber k y v ψ) :
    MapsFiber (externalMapOver h k) (x.externalTensor y) (u.externalTensor v) (φ ⊗ₘ ψ) := by
  cases s using MapsFiber.ind
  cases t using MapsFiber.ind
  exact ⟨rfl, HEq.rfl⟩

lemma MapsFiber.congr {f : A ⟶ B} {h : M ⟶ restrict f N}
    {x x' : M.Fiber} {y y' : N.Fiber} {φ φ'}
    (s : MapsFiber h x y φ)
    (sx : x = x') (sy : y = y') (e : HEq φ φ') :
    MapsFiber h x' y' φ' := by
  cases sx; cases sy; cases e; exact s

lemma mapsFiber_assoc (x : M.Fiber) (y : N.Fiber) (z : P.Fiber) :
    MapsFiber (assoc M N P) ((x.externalTensor y).externalTensor z)
      (x.externalTensor (y.externalTensor z))
      (α_ x.complex y.complex z.complex).hom := by
  cases x; cases y; cases z
  exact ⟨rfl, HEq.rfl⟩

lemma mapsFiber_assocInv (x : M.Fiber) (y : N.Fiber) (z : P.Fiber) :
    MapsFiber (assocInv M N P) (x.externalTensor (y.externalTensor z))
      ((x.externalTensor y).externalTensor z)
      (α_ x.complex y.complex z.complex).inv := by
  cases x; cases y; cases z
  exact ⟨rfl, HEq.rfl⟩

lemma mapsFiber_left (x : M.Fiber) :
    MapsFiber (left M) (unitFiber.externalTensor x) x
      (λ_ x.complex).hom := by
  cases x
  exact ⟨rfl, HEq.rfl⟩

lemma mapsFiber_leftInv (x : M.Fiber) :
    MapsFiber (leftInv M) x (unitFiber.externalTensor x)
      (λ_ x.complex).inv := by
  cases x
  exact ⟨rfl, HEq.rfl⟩

lemma mapsFiber_right (x : M.Fiber) :
    MapsFiber (right M) (x.externalTensor unitFiber) x
      (ρ_ x.complex).hom := by
  cases x
  exact ⟨rfl, HEq.rfl⟩

lemma mapsFiber_rightInv (x : M.Fiber) :
    MapsFiber (rightInv M) x (x.externalTensor unitFiber)
      (ρ_ x.complex).inv := by
  cases x
  exact ⟨rfl, HEq.rfl⟩

lemma mapsFiber_braid (x : M.Fiber) (y : N.Fiber) :
    MapsFiber (braid M N) (x.externalTensor y) (y.externalTensor x)
      (β_ x.complex y.complex).hom := by
  cases x; cases y
  exact ⟨rfl, HEq.rfl⟩

end DGModule

end

end OAI.CategoryTheory.DG
