module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.SheafFamily
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sheaf.Const

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate

open CategoryTheory

universe v v' u u'

variable {C : Type u} {C' : Type u'}
  [Category.{v} C] [Category.{v'} C']
  {F G H : C ⥤ TopCat.{0}}

namespace SheafFamily

variable {R S : Type} [CommRing R] [CommRing S] {σ : R →+* S} {i : ℤ}

section
variable {A B D : DG}

/-- Constant sheaf family. -/
@[instance_reducible] def const (F : C ⥤ TopCat.{0}) (A : DG) (a : A.BddBelow) :
    SheafFamily F where
  obj X := Sheaf.const (F.obj X) A a
  pull f := Sheaf.constMap a a (base F f) A.id
  pull_id X x s :=
    congrArg (β := A) s (CMap.congr_point (base_id F X) x)
  pull_comp f g x s :=
    congrArg (β := A) s (CMap.congr_point (base_comp F f g) x)

variable (a : A.BddBelow) (b : B.BddBelow) (d : D.BddBelow)

section
variable (F)

theorem const_obj (X) : (const F A a).obj X = Sheaf.const (F.obj X) A a := rfl

theorem const_pull {X Y} (f : X ⟶ Y) :
    (const F A a).pull f = Sheaf.constMap a a (base F f) A.id := rfl

theorem pre_const (K : C' ⥤ C) : (const F A a).pre K = const (thenF K F) A a := rfl

instance const_module [m : Module R A] (X x) :
    Module R (((const F A a).obj X).stalk x) := m

theorem const_linear [Module R A] [A.Linear R] : (const F A a).Linear R where
  obj X := (inferInstance : (Sheaf.const (F.obj X) A a).Linear R)
  pull _ _ _ _ := rfl

instance [Module R A] [A.Linear R] {n : ∀ X x, Module R (((const F A a).obj X).stalk x)}
    [e : Sheaf.Same (const_module F a) n] : @Linear _ _ _ (const F A a) R _ n := by
  obtain rfl := e.eq
  exact const_linear F a
end

section
variable {U : SheafFamily G} (α : Base G F) (v : ∀ X, A.Hom (U.obj X).Γ i)
  (h : ∀ {X Y} (f : X ⟶ Y) z, (U.pull f).Γ (v Y z) = v X z)

/-- From constant via global sections. -/
@[instance_reducible] def ofConst : (const F A a).Map α U i where
  app X := Sheaf.ofConst a (α.app X) (v X)
  natural {X Y} f x s := by
    change v X (s (base F f (α.app X x))) x = (U.pull f).Γ (v Y (s (α.app Y _))) x
    rw [α.natural, h f]

theorem ofConst_app (X) :
    (ofConst a α v h).app X = Sheaf.ofConst a (α.app X) (v X) := rfl

theorem ofConst_semilinear [Module R A] [∀ X x, Module S ((U.obj X).stalk x)] [U.Linear S]
    (hv : ∀ X, (v X).Semilinear σ) : (ofConst a α v h).Semilinear σ :=
  fun X => Sheaf.ofConst_semilinear a (hv X)

end

@[instance_reducible] def constMap (α : Base G F) (v : A.Hom B i) :
    (const F A a).Map α (const G B b) i where
  app X := Sheaf.constMap a b (α.app X) v
  natural {X Y} f x s := by
    change v (s (base F f (α.app X x))) = v (s (α.app Y _))
    rw [α.natural]

theorem constMap_app (α : Base G F) (v : A.Hom B i) (X) :
    (constMap a b α v).app X = Sheaf.constMap a b (α.app X) v := rfl

theorem constMap_pre (α : Base G F) (v : A.Hom B i) (K : C' ⥤ C) :
    (constMap a b α v).pre K = constMap a b (α.pre K) v := rfl

theorem constMap_semilinear (α : Base G F) [Module R A] [Module S B]
    {v : A.Hom B i} (hv : v.Semilinear σ) : (constMap a b α v).Semilinear σ := fun _ _ => hv

variable (F)

@[instance_reducible] def constPair (p : A.Pair B D) :
    (const F A a).Pair (const F B b) (const F D d) where
  app X := Sheaf.constPair (F.obj X) a b d p
  natural _ _ _ _ := rfl

theorem constPair_app (p : A.Pair B D) (X) :
    (constPair F a b d p).app X = Sheaf.constPair (F.obj X) a b d p := rfl

theorem constPair_pre (p : A.Pair B D) (K : C' ⥤ C) :
    (constPair F a b d p).pre K = constPair (thenF K F) a b d p := rfl

theorem constPair_bilinear [Module R A] [Module R B] [Module R D] {p : A.Pair B D}
    (hp : p.Bilinear R) : (constPair F a b d p).Bilinear R := fun _ _ => hp

end

variable {M N P : Type} [AddCommGroup M] [AddCommGroup N] [AddCommGroup P]

variable (F M) in
abbrev constant : SheafFamily F :=
  const F (DG.single M) ⟨0, (DG.single_single _ _).ge⟩

abbrev constantMap (α : Base G F) (v : M →+ N) : (constant F M).Map α (constant G N) :=
  constMap _ _ α (DG.singleMap 0 v)

theorem constantMap_app (α : Base G F) (v : M →+ N) (X) :
    (constantMap α v).app X = Sheaf.constantMap (α.app X) v := rfl

theorem constantMap_semilinear (α : Base G F) [Module R M] [Module S N] (σ : R →+* S)
    (v : M →+ N) (hv : ∀ (r : R) x, v (r • x) = σ r • v x) :
    (constantMap α v).Semilinear σ := fun _ _ => hv

variable (M) in
abbrev constantMove (α : Base G F) : (constant F M).Map α (constant G M) :=
  constMap _ _ α (DG.id _)

theorem constantMove_app (α : Base G F) (X) :
    (constantMove M α).app X = Sheaf.constantMove M (α.app X) := rfl

variable (R M) in
theorem constantMove_linear (α : Base G F) [Module R M] :
    (constantMove M α).Linear R := fun _ _ _ _ => rfl

variable (F)

abbrev constantPair (p : M →+ N →+ P) :
    (constant F M).Pair (constant F N) (constant F P) :=
  constPair F _ _ _ (DG.singlePair 0 0 0 rfl p)

variable (R) in
theorem constantPair_bilinear [Module R M] [Module R N] [Module R P]
    (p : M →+ N →+ P) (hl : ∀ (r : R) x y, p (r • x) y = r • p x y)
    (hr : ∀ (r : R) x y, p x (r • y) = r • p x y) :
    (constantPair F p).Bilinear R := fun _ _ => ⟨hl, hr⟩

section
variable {F} (T : SheafFamily F) (R) [∀ X x, Module R ((T.obj X).stalk x)] [T.Linear R]

@[instance_reducible] def smulPair : (constant F R).Pair T T where
  app X := (T.obj X).smulPair R
  natural f x r a := T.pull_linear R f x r a

theorem smulPair_app (X) : (T.smulPair R).app X = (T.obj X).smulPair R := rfl

theorem smulPair_pre (K : C' ⥤ C) : (T.smulPair R).pre K = (T.pre K).smulPair R := rfl

theorem smulPair_bilinear : (T.smulPair R).Bilinear R :=
  fun X => (T.obj X).smulPair_bilinear R

variable (s : ∀ X, (T.obj X).Γ) (ds : ∀ X, (T.obj X).Γ.Deg i (s X))
    (cs : ∀ X, (T.obj X).Γ.Cycle (s X))
    (h : ∀ {X Y} (f : X ⟶ Y), (T.pull f).Γ (s Y) = s X)

/-- Map from constant via a natural homogeneous cycle. -/
@[instance_reducible] def point : (constant F R).Hom T i :=
  ofConst _ (.id F) (fun X => (T.obj X).Γ.point R (s X) (ds X) (cs X)) (by
    intro X Y f r
    rw [DG.point_apply, DG.point_apply, (T.pull_linear R f).Γ.map_smul, h]
    rfl)

theorem point_app (X) :
    (T.point R s ds cs h).app X = (T.obj X).point R (s X) (ds X) (cs X) := rfl

theorem point_linear : (T.point R s ds cs h).Linear R :=
  fun X => (T.obj X).point_linear R (s X) (ds X) (cs X)

end

variable (R)

abbrev mulPair : (constant F R).Pair (constant F R) (constant F R) :=
  constantPair F AddMonoidHom.mul

theorem mulPair_app (X) : (mulPair F R).app X = Sheaf.mulPair (F.obj X) R := rfl

theorem mulPair_eq_smulPair : mulPair F R = (constant F R).smulPair R := rfl

theorem mulPair_bilinear : (mulPair F R).Bilinear R :=
  (constant F R).smulPair_bilinear R

end SheafFamily

/-! ### Specialization to TopCat -/

/-- Constant-sheaf family, precursor to CS. -/
abbrev CSF (M : Type) [AddCommGroup M] : SheafFamily (SheafFamily.stay TopCat.{0}) :=
  SheafFamily.constant (SheafFamily.stay _) M

namespace CSF

variable {M N P : Type} [AddCommGroup M] [AddCommGroup N] [AddCommGroup P]
  {R S : Type} [CommRing R] [CommRing S]

abbrev coeff (v : M →+ N) : (CSF M).Hom (CSF N) :=
  SheafFamily.constantMap (.id _) v

abbrev cupWith (p : M →+ N →+ P) : (CSF M).Pair (CSF N) (CSF P) :=
  SheafFamily.constantPair _ p

variable (R) in
abbrev cup : (CSF R).Pair (CSF R) (CSF R) :=
  cupWith AddMonoidHom.mul

theorem coeff_semilinear [Module R M] [Module S N] (v : M →+ N) (σ : R →+* S)
    (hv : ∀ (r : R) x, v (r • x) = σ r • v x) : (coeff v).Semilinear σ :=
  SheafFamily.constantMap_semilinear _ σ v hv

theorem coeff_id (M : Type) [AddCommGroup M] : coeff (.id M) = (CSF M).id := rfl

theorem coeff_comp (w : N →+ P) (v : M →+ N) :
    coeff (w.comp v) = (coeff w).comp (coeff v) := rfl

variable (R) in
theorem cupWith_bilinear [Module R M] [Module R N] [Module R P]
    (p : M →+ N →+ P) (hl : ∀ (r : R) x y, p (r • x) y = r • p x y)
    (hr : ∀ (r : R) x y, p x (r • y) = r • p x y) :
    (cupWith p).Bilinear R :=
  SheafFamily.constantPair_bilinear _ R p hl hr

variable (R) in
theorem cup_bilinear : (cup R).Bilinear R :=
  SheafFamily.mulPair_bilinear _ R

theorem commSq_coeff {M' N' P' : Type} [AddCommGroup M'] [AddCommGroup N'] [AddCommGroup P']
    (p : M →+ N →+ P) (q : M' →+ N' →+ P')
    (u : M →+ M') (v : N →+ N') (w : P →+ P')
    (h : ∀ a b, w (p a b) = q (u a) (v b)) :
    (cupWith p).CommSq (cupWith q) (coeff u) (coeff v) (coeff w) :=
  fun _ _ => h

variable (F M) in
theorem pre_eq : (CSF M).pre F = SheafFamily.constant F M := rfl

variable (M) in
theorem obj_eq (X) : (CSF M).obj X = Sheaf.constant X M := rfl

variable (M) in
theorem pull_eq {X Y} (f : X ⟶ Y) :
    (CSF M).pull f = Sheaf.constantMove M (CMap.top f) := rfl

theorem coeff_app (v : M →+ N) (X) :
    (coeff v).app X = Sheaf.constantMap (.id X) v := rfl

theorem cupWith_app (p : M →+ N →+ P) (X) :
    (cupWith p).app X =
      Sheaf.constPair X ⟨0, (DG.single_single _ _).ge⟩ ⟨0, (DG.single_single _ _).ge⟩
        ⟨0, (DG.single_single _ _).ge⟩ (DG.singlePair 0 0 0 rfl p) := rfl

variable (R) in
theorem cup_app (X) : (cup R).app X = Sheaf.mulPair X R := rfl

end CSF
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
