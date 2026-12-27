module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Affine
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Properties
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.RingTheory.Localization.FractionRing
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Joint
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.FiberProd

/-!
# Generic points of test rings

Auxiliary constructions used in proving Néron mapping properties.
`J R G A` is the group of generic points, i.e., morphisms from the base change
of `Spec A` (from `R` to its fraction field) to a fixed group scheme `G` over the field.

`J R G` here lives in a larger universe than test rings. This is just for
convenience; it is small. Every value can be identified with the value of
the original functor at the generic-fiber ring.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Neron

open CategoryTheory

/-- Group of generic points. -/
structure J (R : Type) [CommRing R] {K : Type} [Field K] [Algebra R K] (G : GS K)
    (A : Type) [CommRing A] [Algebra R A] where
  hom : (Sch.spec (algebraMap R A)).bc (algebraMap R K) ⟶ G.space

namespace J

variable {R K A B C D S : Type} [CommRing R] [Field K] [Algebra R K]
    {G H I : GS K}
    [CommRing A] [CommRing B] [CommRing C] [CommRing D] [CommRing S]
    [Algebra R A] [Algebra R B] [Algebra R C]

/-- Evaluation in any ring over the generic point. -/
def app (x : J R G A) (f : K →+* S)
    (i : (Sch.spec (algebraMap R A)).pt (f.comp (algebraMap R K))) : G.pt f :=
  x.hom.app f i

lemma ext {x y : J R G A} (h : ∀ {S} [CommRing S] (f : K →+* S) (i),
    x.app f i = y.app f i) : x = y := by
  cases x; cases y; congr; exact Sch.hom_ext (fun f i => h f i)

instance : Zero (J R G A) := ⟨⟨{
  app := fun f _ => (0 : G.pt f)
  naturality := fun i hi _ => (map_zero (G.map i hi)).symm
}⟩⟩

instance : Add (J R G A) := ⟨fun x y => ⟨{
  app := fun f i => x.app f i + y.app f i
  naturality := by
    intro S T _ _ f g j h i
    exact (congrArg₂ (fun a b : G.pt g => a + b)
      (x.hom.naturality j h i) (y.hom.naturality j h i)).trans (map_add (G.map j h) _ _).symm
}⟩⟩

instance : Neg (J R G A) := ⟨fun x => ⟨{
  app := fun f i => -x.app f i
  naturality := by
    intro S T _ _ f g j h i
    exact (congrArg (fun a : G.pt g => -a) (x.hom.naturality j h i)).trans
      (map_neg (G.map j h) _).symm
}⟩⟩

@[simp] lemma app_add (x y : J R G A) (f : K →+* S) (i) :
    (x+y).app f i = x.app f i + y.app f i := rfl

@[simp] lemma app_neg (x : J R G A) (f : K →+* S) (i) :
    (-x).app f i = -x.app f i := rfl

@[simp] lemma app_zero (f : K →+* S) (i) : (0 : J R G A).app f i = 0 := rfl

instance : AddCommGroup (J R G A) where
  add_assoc _ _ _ := ext (fun _ _ => by simp [add_assoc])
  zero_add _ := ext (fun _ _ => by simp)
  add_zero _ := ext (fun _ _ => by simp)
  add_comm _ _ := ext (fun _ _ => by simp [add_comm])
  neg_add_cancel _ := ext (fun _ _ => by simp)
  nsmul := nsmulRec
  zsmul := zsmulRec

/-- Evaluation as an additive map. -/
def eval (f : K →+* S) (i : A →+* S)
    (h : i.comp (algebraMap R A) = f.comp (algebraMap R K)) : J R G A →+ G.pt f where
  toFun x := x.app f ⟨i,h⟩
  map_zero' := rfl
  map_add' _ _ := rfl

lemma naturality (x : J R G A) {f : K →+* S} {g : K →+* D} (i : A →+* S)
    (h : i.comp (algebraMap R A) = f.comp (algebraMap R K)) (j : S →+* D) (hj : j.comp f = g) :
    G.map j hj (eval f i h x) =
      eval g (j.comp i) (ringHom_triangle h (by rw [← hj]; rfl)) x :=
  (x.hom.naturality j hj ⟨i,h⟩).symm

def map (f : A →ₐ[R] B) : J R G A →+ J R G B where
  toFun x := ⟨(Sch.specMap f.toRingHom (RingHom.ext f.commutes)).bc (algebraMap R K) ≫ x.hom⟩
  map_zero' := rfl
  map_add' _ _ := rfl

lemma eval_map (f : A →ₐ[R] B) (g : K →+* S) (i : B →+* S)
    (h : i.comp (algebraMap R B) = g.comp (algebraMap R K)) (x : J R G A) :
    eval g i h (map f x) =
      eval g (i.comp f.toRingHom) (ringHom_triangle (RingHom.ext f.commutes) h) x := rfl

@[simp] lemma map_id (x : J R G A) : map (AlgHom.id R A) x = x := rfl

lemma map_comp (f : B →ₐ[R] C) (g : A →ₐ[R] B) (x : J R G A) :
    map (f.comp g) x = map f (map g x) := rfl

def post (u : G ⟶ H) : J R G A →+ J R H A where
  toFun x := ⟨x.hom ≫ u.space⟩
  map_zero' := ext (fun f _ => map_zero (u.app f))
  map_add' _ _ := ext (fun f _ => map_add (u.app f) _ _)

lemma post_map (u : G ⟶ H) (f : A →ₐ[R] B) (x : J R G A) :
    post u (map f x) = map f (post u x) := rfl

end J

open scoped nonZeroDivisors

section fractions

variable (R K A : Type) [CommRing R] [CommRing A] [Algebra R A] [Field K] [Algebra R K]

/-- The generic localization inverts the image of `R⁰`. -/
abbrev den : Submonoid A :=
  Algebra.algebraMapSubmonoid A R⁰

/-- Ring of the generic fiber. -/
abbrev FF := Localization (den R A)

abbrev toFF : A →ₐ[R] FF R A := IsScalarTower.toAlgHom _ _ _

variable {R A K}

variable {B S T : Type} [CommRing B] [Algebra R B] [CommRing S] [CommRing T]
    {G : GS K}

variable [IsFractionRing R K]

lemma generic_unit (k : K →+* S) {r : R} (hr : r ∈ R⁰) :
    IsUnit (k (algebraMap R K r)) :=
  (IsLocalization.map_units K (⟨r,hr⟩ : R⁰)).map k

lemma generic_units (k : K →+* S) (a : A →+* S)
    (h : a.comp (algebraMap R A) = k.comp (algebraMap R K)) (s : den R A) :
    IsUnit (a s) := by
  obtain ⟨_,r,hr,rfl⟩ := s
  exact (RingHom.congr_fun h r).symm ▸ generic_unit k hr

lemma den_self (k : K →+* A) (hk : k.comp (algebraMap R K) = algebraMap R A) :
    IsLocalization (den R A) A :=
  IsLocalization.of_le_isUnit (fun x hx => generic_units k (.id A) hk.symm ⟨x,hx⟩)

lemma den_probe [Algebra A T] [IsLocalization (den R A) T] (k : K →+* T)
    (hk : (algebraMap A T).comp (algebraMap R A) = k.comp (algebraMap R K)) :
    IsIso (((Sch.spec (algebraMap R A)).bc (algebraMap R K)).ofPt
      (a := k) ⟨algebraMap A T,hk⟩) := by
  rw [Sch.isIso_iff_app]
  intro S _ f
  refine ⟨fun i j h => Subtype.ext (IsLocalization.ringHom_ext (den R A)
    (congrArg Subtype.val h)), ?_⟩
  rintro ⟨a,h⟩
  let g : T →+* S := IsLocalization.lift (generic_units f a h)
  have hg : g.comp (algebraMap A T) = a := IsLocalization.lift_comp _
  have : g.comp k = f := by
    apply IsLocalization.ringHom_ext R⁰
    rw [RingHom.comp_assoc, ← hk, ← RingHom.comp_assoc, hg, h]
  exact ⟨⟨g,this⟩, Subtype.ext hg⟩

lemma J.eval_bijective [Algebra A T] [IsLocalization (den R A) T] (k : K →+* T)
    (hk : (algebraMap A T).comp (algebraMap R A) = k.comp (algebraMap R K)) :
    Function.Bijective (J.eval k _ hk : J R G A →+ G.pt k) := by
  let X := (Sch.spec (algebraMap R A)).bc (algebraMap R K)
  let p : X.pt k := ⟨algebraMap A T,hk⟩
  have : IsIso (X.ofPt p) := den_probe k hk
  have sq (x : J R G A) : X.ofPt p ≫ x.hom = G.space.ofPt (J.eval k _ hk x) :=
    Sch.ofPt_comp _ _
  constructor
  · intro x y h
    have : x.hom = y.hom := by rw [← cancel_epi (X.ofPt p), sq, sq, h]
    cases x; cases y; congr
  · intro z
    let x : J R G A := ⟨inv (X.ofPt p) ≫ G.space.ofPt z⟩
    refine ⟨x, (G.space.ofPtEquiv k).injective ?_⟩
    exact (sq x).symm.trans (IsIso.hom_inv_id_assoc _ _)

lemma J.eval_self (k : K →+* A) (hk : k.comp (algebraMap R K) = algebraMap R A) :
    Function.Bijective (J.eval k (.id A) hk.symm : J R G A →+ G.pt k) :=
  letI := den_self k hk
  J.eval_bijective (A := A) k hk.symm

lemma units_den [Algebra A T] [IsLocalization (den R A) T] (r : R⁰) :
    IsUnit (((algebraMap A T).comp (algebraMap R A)) r) :=
  IsLocalization.map_units T (⟨_, ⟨_,r.2,rfl⟩⟩ : den R A)

lemma exists_base [Algebra A T] [IsLocalization (den R A) T] :
    ∃ k : K →+* T, (algebraMap A T).comp (algebraMap R A) = k.comp (algebraMap R K) :=
  ⟨IsLocalization.lift units_den, (IsLocalization.lift_comp _).symm⟩

lemma J.map_loc [Algebra A B] [IsScalarTower R A B] [IsLocalization (den R A) B] :
    Function.Bijective (J.map (IsScalarTower.toAlgHom R A B) : J R G A →+ J R G B) := by
  obtain ⟨k,hk⟩ := exists_base (A := A) (T := B) (R := R) (K := K)
  have hk' : k.comp (algebraMap R K) = algebraMap R B :=
    hk.symm.trans (IsScalarTower.algebraMap_eq _ _ _).symm
  apply (Function.Bijective.of_comp_iff' (J.eval_self (G := G) k hk') _).mp
  exact J.eval_bijective k hk

namespace FF

variable (R K A) in
def base : K →+* FF R A :=
  IsLocalization.lift (units_den (R := R) (A := A))

lemma base_sq :
    (algebraMap A (FF R A)).comp (algebraMap R A) =
    (base R K A).comp (algebraMap R K) := (IsLocalization.lift_comp _).symm

lemma maps_units (f : A →ₐ[R] B) (s : den R A) :
    IsUnit (((toFF R B).comp f) s) := by
  obtain ⟨_,r,hr,rfl⟩ := s
  change IsUnit (algebraMap B (FF R B) (f _))
  rw [f.commutes]
  exact units_den (A := B) ⟨r,hr⟩

def map (f : A →ₐ[R] B) : FF R A →ₐ[R] FF R B :=
  IsLocalization.liftAlgHom (maps_units f)

lemma map_toFF (f : A →ₐ[R] B) (a : A) :
    map f (toFF R A a) = toFF R B (f a) :=
  IsLocalization.lift_eq (S := FF R A) (maps_units f) a

lemma map_base (f : A →ₐ[R] B) :
    (map f).toRingHom.comp (base R K A) = base R K B := by
  apply IsLocalization.ringHom_ext R⁰
  rw [RingHom.comp_assoc, ← base_sq, ← base_sq]
  exact RingHom.ext fun r => (map_toFF _ _).trans (congrArg _ (f.commutes _))

end FF

def J.val : J R G A →+ G.pt (FF.base R K A) :=
  J.eval _ _ FF.base_sq

lemma J.val_bijective : Function.Bijective (J.val (R := R) (A := A) (G := G)) :=
  J.eval_bijective _ _

lemma J.val_map (x : J R G A) (f : A →ₐ[R] B) :
    G.map (FF.map f).toRingHom (FF.map_base f) (J.val x) = J.val (J.map f x) := by
  rw [val, naturality, val, eval_map]
  exact congrArg (x.app _) (Subtype.ext (RingHom.ext (FF.map_toFF f)))

lemma J.eq_of_joint_generic [G.Separated] {ι : Sort*} {B : ι → Type}
    [∀ i, CommRing (B i)] [∀ i, Algebra R (B i)]
    (f : ∀ i, A →ₐ[R] B i)
    (hf : ∀ x y, (∀ i, FF.map (f i) x = FF.map (f i) y) → x = y)
    {x y : J R G A} (hxy : ∀ i, J.map (f i) x = J.map (f i) y) : x = y := by
  apply J.val_bijective.injective
  refine G.maps_ext _ (fun i => FF.map_base (f i)) hf ?_
  intro i
  rw [val_map, val_map, hxy]

lemma toFF_injective [Module.IsTorsionFree R A] : Function.Injective (toFF R A) := by
  intro x y h
  obtain ⟨⟨_,r,hr,rfl⟩,e⟩ := (IsLocalization.eq_iff_exists (den R A) (FF R A)).mp h
  rw [← Algebra.smul_def, ← Algebra.smul_def] at e
  exact Module.IsTorsionFree.isSMulRegular (M := A) (isRegular_iff_mem_nonZeroDivisors.mpr hr) e

lemma J.eq_of_joint [G.Separated] {ι : Sort*} {B : ι → Type}
    [∀ i, CommRing (B i)] [∀ i, Algebra R (B i)] [∀ i, Module.IsTorsionFree R (B i)]
    (f : ∀ i, A →ₐ[R] B i) (hf : ∀ x y, (∀ i, f i x = f i y) → x = y)
    {x y : J R G A} (hxy : ∀ i, J.map (f i) x = J.map (f i) y) : x = y := by
  refine J.eq_of_joint_generic f ?_ hxy
  intro x y h
  obtain ⟨⟨a,d⟩,ha⟩ := IsLocalization.surj (den R A) (x - y)
  change (x - y) * _ = toFF R A a at ha
  have : a = 0 := by
    refine hf _ _ (fun i => toFF_injective (R := R) ?_)
    rw [← FF.map_toFF, ← ha, map_mul, map_sub, h, sub_self, zero_mul, map_zero, map_zero]
  rw [this, map_zero] at ha
  exact sub_eq_zero.mp ((IsLocalization.map_units (FF R A) d).mul_left_eq_zero.mp ha)

end fractions

variable {R K A B C : Type} [CommRing R] [Field K] [Algebra R K]
    [CommRing A] [CommRing B] [CommRing C] [Algebra R A] [Algebra R B]
    [Algebra R C] {G : GS K}

namespace J

/-- Extension to a ring in a tower of algebras. -/
abbrev extend (x : J R G A) (B : Type) [CommRing B] [Algebra R B] [Algebra A B]
    [IsScalarTower R A B] : J R G B :=
  map (IsScalarTower.toAlgHom R A B) x

/-- Fitting the probe `p`: `x` factors through it. -/
def Fits (x : J R G A) (p : J R G B) : Prop :=
  ∃ f : B →ₐ[R] A, map f p = x

lemma Fits.refl (x : J R G A) : x.Fits x := ⟨AlgHom.id .., rfl⟩

lemma Fits.map {x : J R G A} {p : J R G B} (h : x.Fits p) (f : A →ₐ[R] C) :
    (map f x).Fits p := by
  obtain ⟨g,rfl⟩ := h
  exact ⟨f.comp g,rfl⟩

lemma Fits.trans {x : J R G A} {p : J R G B} {q : J R G C}
    (h : x.Fits p) (h' : p.Fits q) : x.Fits q := by
  obtain ⟨g,rfl⟩ := h
  exact h'.map _

/-- Injective on torsion-free rings. -/
def Thin (p : J R G A) : Prop :=
  ∀ {T} [CommRing T] [Algebra R T] [Module.IsTorsionFree R T] {f g : A →ₐ[R] T},
    map f p = map g p → f = g

/-- If a smooth test point fits our probe after mapping into a torsion-free
local algebra, it fits it already over the corresponding local ring. -/
def Sticky (p : J R G A) : Prop :=
  ∀ {B} [CommRing B] [Algebra R B] [Algebra.Smooth R B]
    (x : J R G B) (q : Ideal B) [q.IsPrime]
    {T} [CommRing T] [Algebra R T] [IsLocalRing T] [Module.IsTorsionFree R T]
    (g : Localization.AtPrime q →ₐ[R] T) [IsLocalHom g],
    (map g (x.extend _)).Fits p → (x.extend (Localization.AtPrime q)).Fits p

end J

/-- A chart in the construction: smooth algebra, with generic point,
thin and sticky. -/
structure Patch (R : Type) [CommRing R] {K : Type} [Field K] [Algebra R K] (G : GS K) where
  A : Type
  [ring : CommRing A]
  [algebra : Algebra R A]
  smooth : Algebra.Smooth R A
  pt : J R G A
  thin : pt.Thin
  sticky : pt.Sticky

attribute [instance] Patch.ring Patch.algebra Patch.smooth

/-- Underlying affine scheme. -/
abbrev Patch.sch (P : Patch R G) := Sch.spec (algebraMap R P.A)

/-- Covering condition: each smooth test point fits some chart at each closed point. -/
def Covering {ι : Type} (P : ι → Patch R G) : Prop :=
  ∀ {B} [CommRing B] [Algebra R B] [Algebra.Smooth R B] (x : J R G B)
    (q : Ideal B) [q.IsMaximal],
    ∃ i, (x.extend (Localization.AtPrime q)).Fits (P i).pt

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Neron
