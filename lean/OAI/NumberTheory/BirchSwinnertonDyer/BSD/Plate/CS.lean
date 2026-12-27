module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.SheafFamilyConst
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.SheafFamily.SheafFamilyR

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate

open CategoryTheory

/-- Derived constant-sheaf theory. -/
abbrev CS (M : Type) [AddCommGroup M] : Theory TopCat.{0} :=
  (CSF M).rTh

namespace CS

variable {X Y : TopCat.{0}}
  {M N L : Type} [AddCommGroup M] [AddCommGroup N] [AddCommGroup L]
  {R R' : Type} [CommRing R] [CommRing R']

section
variable (M)

theorem obj_eq (X) : (CS M).obj X = (Sheaf.constant X M).RΓ := rfl

theorem pull_eq (f : X ⟶ Y) :
    (CS M).pull f = (Sheaf.constantMove M (CMap.top f)).RΓ := rfl

theorem pre_eq {C : Type*} [Category* C] (F : C ⥤ TopCat.{0}) :
    (CS M).pre F = (SheafFamily.constant F M).rTh := rfl

theorem ge (X) : ((CS M).obj X).GE 0 :=
  (Sheaf.constant_single (X:=X) (M:=M)).ge.RΓ

end

abbrev coeff (u : M →+ N) : (CS M).Hom (CS N) :=
  (CSF.coeff u).rTh

theorem coeff_app (u : M →+ N) (X) :
    (coeff u).app X = (Sheaf.constantMap (.id X) u).RΓ := rfl

@[simp] theorem coeff_id (M : Type) [AddCommGroup M] :
    coeff (.id M) = (CS M).id :=
  (CSF M).id_rTh

theorem coeff_comp (u : N →+ L) (v : M →+ N) :
    coeff (u.comp v) = (coeff u).comp (coeff v) :=
  (CSF.coeff u).comp_rTh (CSF.coeff v)

theorem coeff_semilinear [Module R M] [Module R' N]
    (u : M →+ N) (σ : R →+* R') (hu : ∀ (r : R) x, u (r • x) = σ r • u x) :
    (coeff u).Semilinear σ :=
  (CSF.coeff_semilinear u σ hu).rTh

theorem coeff_linear (u : M →+ N) (R : Type) [CommRing R] [Module R M] [Module R N]
    (hu : ∀ (r : R) x, u (r • x) = r • u x) : (coeff u).Linear R :=
  coeff_semilinear u (.id R) hu

theorem coeff_ring (σ : R →+* R') : (coeff σ.toAddMonoidHom).Semilinear σ :=
  coeff_semilinear _ _ (map_mul σ)

section
variable (M)

/-- Constant cochain. -/
abbrev cnst (X : TopCat.{0}) : (DG.single M).Hom ((CS M).obj X) :=
  (Sheaf.constant X M).η.Γ.comp (Sheaf.constantSection X M)

theorem cnst_apply (X : TopCat.{0}) (a) :
    cnst M X a = (Sheaf.constant X M).η.Γ (Sheaf.constantSection X M a) := rfl

/-- Point evaluation. -/
abbrev atPt (x : X) : ((CS M).obj X).Hom (DG.single M) :=
  (Sheaf.constant X M).evR x

@[simp] theorem atPt_cnst (x : X) (a) : atPt M x (cnst M X a) = a :=
  (Sheaf.constant X M).evR_η x _

@[simp] theorem pull_cnst (f : X ⟶ Y) (a) : (CS M).pull f (cnst M Y a) = cnst M X a :=
  (Sheaf.constantMove M (CMap.top f)).RΓ_η _

@[simp] theorem atPt_pull (f : X ⟶ Y) (x : X) (a) :
    atPt M x ((CS M).pull f a) = atPt M (X:=Y) (f x) a :=
  (Sheaf.constantMove M (CMap.top f)).evR_RΓ x a

theorem atPt_bijective [Subsingleton X] (x : X) : Function.Bijective (atPt M x) :=
  (Sheaf.constant X M).evR_bijective x

theorem cnst_atPt [Subsingleton X] (x : X) (a) : cnst M X (atPt M x a) = a :=
  (atPt_bijective M x).1 (atPt_cnst ..)

theorem cnst_bijective (X : TopCat.{0}) [Nonempty X] [Subsingleton X] :
    Function.Bijective (cnst M X) :=
  let x : X := Classical.ofNonempty
  Function.bijective_iff_has_inverse.mpr ⟨_, atPt_cnst M x, cnst_atPt M x⟩

variable (R) [Module R M]

theorem atPt_linear (x : X) : (atPt M x).Linear R :=
  (Sheaf.constant X M).evR_linear R x

theorem cnst_linear (X : TopCat.{0}) : (cnst M X).Linear R :=
  ((Sheaf.constant X M).η_linear R).Γ.comp Sheaf.constSection_linear

end

@[simp] theorem cnst_deg (a) : ((CS M).obj X).Deg 0 (cnst M X a) :=
  (cnst M X).deg₀ (DG.single_deg _)

@[simp] theorem cnst_cycle (a) : ((CS M).obj X).Cycle (cnst M X a) :=
  (cnst M X).cycle rfl

@[simp] theorem coeff_cnst (u : M →+ N) (a) :
    (coeff u).app X (cnst M X a) = cnst N X (u a) :=
  (Sheaf.constantMap (.id X) u).RΓ_η _

@[simp] theorem atPt_coeff (u : M →+ N) (x : X) (a) :
    atPt N x ((coeff u).app X a) = u (atPt M x a) :=
  (Sheaf.constantMap (.id X) u).evR_RΓ x _

/-- Under a Singleton test, const naturality extends to all spaces. -/
theorem cnst_ext {T : Theory TopCat.{0}} {i : ℤ} (u v : (CS M).Hom T i)
    (P : TopCat.{0}) [Nonempty P]
    (h : ∀ a, u.app P (cnst M P a) = v.app P (cnst M P a)) (a) :
    u.app X (cnst M X a) = v.app X (cnst M X a) := by
  let f : X ⟶ P := TopCat.ofHom (ContinuousMap.const X Classical.ofNonempty)
  rw [← pull_cnst M f a, u.natural, v.natural, h]

/-! ### Pairings -/

abbrev cupWith (p : M →+ N →+ L) : (CS M).Pair (CS N) (CS L) :=
  (CSF.cupWith p).rTh

variable (R) in
abbrev cup : (CS R).Pair (CS R) (CS R) :=
  cupWith .mul

theorem cupWith_bilinear (p : M →+ N →+ L) (R : Type) [CommRing R]
    [Module R M] [Module R N] [Module R L]
    (hl : ∀ (r : R) x y, p (r • x) y = r • p x y)
    (hr : ∀ (r : R) x y, p x (r • y) = r • p x y) :
    (cupWith p).Bilinear R :=
  (CSF.cupWith_bilinear R p hl hr).rTh

variable (R) in
theorem cup_bilinear : (cup R).Bilinear R := (CSF.cup_bilinear R).rTh

variable {M' N' L' : Type} [AddCommGroup M'] [AddCommGroup N'] [AddCommGroup L']

theorem cupWith_coeff (p : M →+ N →+ L) (p' : M' →+ N' →+ L')
    (u : M →+ M') (v : N →+ N') (w : L →+ L')
    (h : ∀ a b, w (p a b) = p' (u a) (v b)) :
    (cupWith p).CommSq (cupWith p') (coeff u) (coeff v) (coeff w) :=
  (CSF.commSq_coeff p p' u v w h).rTh

theorem cup_coeff (σ : R →+* R') :
    (cup R).CommSq (cup R') (coeff σ.toAddMonoidHom) (coeff σ.toAddMonoidHom)
      (coeff σ.toAddMonoidHom) :=
  cupWith_coeff _ _ _ _ _ (map_mul σ)

theorem cupWith_app (p : M →+ N →+ L) (X) :
    (cupWith p).app X = ((CSF.cupWith p).app X).RΓ := rfl

variable (R) in
theorem cup_app (X) : (cup R).app X = (Sheaf.mulPair X R).RΓ := rfl

theorem atPt_cupWith (p : M →+ N →+ L) (x : X) (a b) :
    atPt L x ((cupWith p).app X a b) = p (atPt M x a) (atPt N x b) :=
  ((CSF.cupWith p).app X).evR_RΓ x a b

theorem cupWith_cnst_left (p : M →+ N →+ L) (m b) :
    (cupWith p).app X (cnst M X m) b = (coeff (p m)).app X b :=
  let s := Sheaf.constantSection X M
  Sheaf.Γ.ext fun x =>
    (((CSF.cupWith p).app X).R_left_apply (s m)
      (s.deg₀ (DG.single_deg _)) (s.cycle rfl) x (b.val x)).symm

theorem cupWith_cnst_right (p : M →+ N →+ L) (a n) :
    (cupWith p).app X a (cnst N X n) = (coeff (p.flip n)).app X a := by
  let s := Sheaf.constantSection X N
  have hs := s.deg₀ (DG.single_deg n)
  have cs : (Sheaf.constant X N).Γ.Cycle (s n) := s.cycle rfl
  let q := (CSF.cupWith p).app X
  have : q.right (s n) hs cs = (CSF.coeff (p.flip n)).app X :=
    Sheaf.Map.ext fun x => DG.Hom.ext fun b => q.right_apply (s n) hs cs x b
  refine Sheaf.Γ.ext fun x => ?_
  have h := q.R_right_apply (s n) hs cs x (a.val x)
  rw [this] at h
  exact h.symm

theorem cupWith_cnst (p : M →+ N →+ L) (m n) :
    (cupWith p).app X (cnst M X m) (cnst N X n) = cnst L X (p m n) := by
  rw [cupWith_cnst_left,coeff_cnst]

theorem cupWith_assoc (p : M →+ N →+ L) (q : L →+ M' →+ L')
    (r : M →+ N' →+ L') (s : N →+ M' →+ N')
    (h : ∀ a b c, q (p a b) c = r a (s b c)) (a b c) :
    (cupWith q).app X ((cupWith p).app X a b) c =
      (cupWith r).app X a ((cupWith s).app X b c) :=
  (CSF.cupWith p).rTh_assoc (CSF.cupWith q) (CSF.cupWith r) (CSF.cupWith s)
    (fun _ _ => h) X a b c

theorem coeff_zero (X) : (coeff (0 : M →+ N)).app X = 0 :=
  Sheaf.Map.RΓ_zero (A := Sheaf.constant X M) (B := Sheaf.constant X N) (f := .id _)

theorem coeff_add (u v : M →+ N) (X) :
    (coeff (u + v)).app X = (coeff u).app X + (coeff v).app X :=
  Sheaf.Map.RΓ_add (Sheaf.constantMap (.id X) u) (Sheaf.constantMap (.id X) v)

theorem coeff_smul [Module R N] (r : R) (u : M →+ N) (X) :
    (coeff (r • u)).app X = r • (coeff u).app X :=
  Sheaf.Map.RΓ_smul r (Sheaf.constantMap (.id X) u)

theorem coeff_scale [Module R M] (r : R) (a : (CS M).obj X) :
    (coeff (.smul r)).app X a = r • a :=
  DFunLike.congr_fun (Sheaf.Map.RΓ_scale (Sheaf.constant X M) R r) a

variable (R)

abbrev one (X : TopCat.{0}) : (CS R).obj X :=
  cnst R X (1 : R)

theorem cup_eq : cup R = cupWith .mul := rfl

theorem cup_assoc (a b c) :
    (cup R).app X ((cup R).app X a b) c = (cup R).app X a ((cup R).app X b c) := by
  rw [cup_eq]
  exact cupWith_assoc (X:=X) (M:=R) (N:=R) (L:=R) (M':=R) (N':=R) (L':=R)
    .mul .mul .mul .mul mul_assoc a b c

theorem atPt_cup (x : X) (a b) :
    atPt R x ((cup R).app X a b) = (atPt R x a : R) * (atPt R x b : R) := by
  rw [cup_eq,atPt_cupWith]; rfl

theorem cup_cnst_left (r : R) (a) :
    (cup R).app X (cnst R X r) a = r • a := by
  rw [cup_eq]
  rw [cupWith_cnst_left]
  exact coeff_scale r a

theorem cup_cnst_right (a) (r : R) :
    (cup R).app X a (cnst R X r) = r • a := by
  have : (AddMonoidHom.mul (R:=R)).flip = AddMonoidHom.smul := by ext; exact mul_comm ..
  rw [cup_eq]
  rw [cupWith_cnst_right,this,coeff_scale]

theorem one_cup (a) : (cup R).app X (one R X) a = a := by
  rw [one,cup_cnst_left,one_smul]

theorem cup_one (a) : (cup R).app X a (one R X) = a := by
  rw [one,cup_cnst_right,one_smul]

end CS
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
