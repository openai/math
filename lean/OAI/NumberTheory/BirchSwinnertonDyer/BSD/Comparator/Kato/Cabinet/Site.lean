module
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.ValLift
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.DimImpl
public import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Kato.Shelf
public import Mathlib.RingTheory.Unramified.Finite

/-!
# Affine étale site: algebra, covers, neighborhoods of points
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.Kato.Cabinet

open BSDSpec.Kato (Shelf Γ)
open Nat (Primes)
open CategoryTheory Limits AlgebraicGeometry

abbrev Site := Shelf.Site
abbrev J := Shelf.topology
abbrev Ground (p : Primes) := Localization.Away (p.1 : ℤ)

variable {p : Primes}

@[instance_reducible]
def Coord (X : Site p) : Type := X.left.unop
instance (X : Site p) : CommRing (Coord X) := inferInstanceAs (CommRing X.left.unop)

variable {X Y : Site p} {T : Type} [CommRing T]

def read (f : X ⟶ Y) : Coord Y →+* Coord X := f.left.unop.hom

abbrev space (X : Site p) := Spec (.of (Coord X))
abbrev arrow (f : X ⟶ Y) : space X ⟶ space Y :=
  Spec.map (CommRingCat.ofHom (read f))

lemma read_injective : Function.Injective (read (X := X) (Y := Y)) := by
  intro f g h
  exact MorphismProperty.CostructuredArrow.Hom.ext
    (Quiver.Hom.unop_inj (CommRingCat.hom_ext h))

lemma ground_ext (f g : Ground p →+* T) : f = g :=
  IsLocalization.ringHom_ext (Submonoid.powers (p.1 : ℤ)) (Subsingleton.elim _ _)

lemma base_ext (f g : space X ⟶ Shelf.Base p) : f = g := by
  obtain ⟨f,rfl⟩ := Spec.map_surjective f
  obtain ⟨g,rfl⟩ := Spec.map_surjective g
  exact congrArg Spec.map (CommRingCat.hom_ext (ground_ext _ _))

def write (f : Coord Y →+* Coord X) : X ⟶ Y :=
  MorphismProperty.CostructuredArrow.homMk (CommRingCat.ofHom f).op trivial
    (base_ext (X := X) _ _)

def baseMap (X : Site p) : Ground p →+* Coord X := (Spec.preimage X.hom).hom

lemma unit_ground (p : Primes) : IsUnit (p.1 : Ground p) := by
  simpa using IsLocalization.Away.algebraMap_isUnit (S := Ground p) (p.1 : ℤ)

lemma unit_coord (X : Site p) : IsUnit (p.1 : Coord X) := by
  simpa using (unit_ground p).map (baseMap X)

def toInt (T : Type) [CommRing T] := Spec.map (CommRingCat.ofHom (Int.castRingHom T))

def Nice (T : Type) [CommRing T] := Etale (toInt T)

lemma nice_iff (T : Type) [CommRing T] [Algebra ℤ T] : Nice T ↔ Algebra.Etale ℤ T := by
  rw [Nice, toInt, HasRingHomProperty.Spec_iff (P := @Etale)]
  change (Int.castRingHom T).Etale ↔ _
  rw [Subsingleton.elim (Int.castRingHom T) (algebraMap ℤ T), RingHom.etale_algebraMap]

lemma Nice.change {S : Type} [CommRing S] (hS : Nice S)
    (f : Spec (.of T) ⟶ Spec (.of S)) : Nice T ↔ Etale f := by
  have : Etale (toInt S) := hS
  have eq : toInt T = f ≫ toInt S := by
    obtain ⟨g,rfl⟩ := Spec.map_surjective f
    rw [toInt, toInt, ← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext (Subsingleton.elim _ _))
  rw [Nice, eq]
  exact ⟨fun h => Etale.of_comp f (toInt S), fun h => inferInstance⟩

lemma Nice.extend {S : Type} [CommRing S] (hS : Nice S) (T : Type) [CommRing T]
    [Algebra S T] [Algebra.Etale S T] : Nice T :=
  (hS.change (Spec.map (CommRingCat.ofHom (algebraMap S T)))).mpr
    (HasRingHomProperty.Spec_iff.mpr (RingHom.etale_algebraMap.mpr inferInstance))

lemma niceGround (p : Primes) : Nice (Ground p) := (nice_iff _).mpr inferInstance

lemma niceCoord (X : Site p) : Nice (Coord X) :=
  ((niceGround p).change X.hom).mpr X.prop

instance (X : Site p) : Algebra.Etale ℤ (Coord X) :=
  (nice_iff _).mp (niceCoord X)

lemma arrow_etale (f : X ⟶ Y) : Etale (arrow f) :=
  ((niceCoord Y).change _).mp (niceCoord X)

def baseLift (u : IsUnit (p.1 : T)) : Ground p →+* T :=
  IsLocalization.Away.lift (g := Int.castRingHom T) (p.1 : ℤ) (by simpa)

@[instance_reducible]
def object (p : Primes) (T : Type) [CommRing T]
    (h : Nice T) (u : IsUnit (p.1 : T)) : Site p :=
  let f := Spec.map (CommRingCat.ofHom (baseLift u))
  have : Etale f := ((niceGround p).change f).mp h
  Scheme.AffineEtale.mk f

@[instance_reducible]
def root (p : Primes) := object p (Ground p) (niceGround p) (unit_ground p)

def rootTerminal (p : Primes) : IsTerminal (root p) :=
  IsTerminal.ofUniqueHom (fun X => write (Y := root p) (baseMap X))
    (fun _ _ => read_injective (ground_ext _ _))

/-! ### Covers -/

lemma arrows_cover {ι : Type*} {Y : ι → Site p} (f : ∀ i, Y i ⟶ X) :
    Sieve.ofArrows _ f ∈ J p X ↔ ∀ x : space X, ∃ i, x ∈ Set.range (arrow (f i)) := by
  let F := Scheme.AffineEtale.Spec (Shelf.Base p)
  refine (F.mem_inducedTopology_iff_of_isCoverDense (Shelf.Base p).smallEtaleTopology _).trans ?_
  rw [Sieve.functorPushforward_ofArrows, Scheme.ofArrows_mem_smallEtaleTopology_iff,
    Set.eq_univ_iff_forall]
  simp only [Set.mem_iUnion]
  rfl

lemma cover_iff (S : Sieve X) :
    S ∈ J p X ↔ ∀ x : space X, ∃ (Y : Site p) (f : Y ⟶ X), S f ∧ x ∈ Set.range (arrow f) := by
  nth_rw 1 [← Sieve.ofArrows_category S]
  rw [arrows_cover]
  refine forall_congr' fun x => ⟨?_,?_⟩
  · rintro ⟨f,h⟩
    exact ⟨_, _, f.property, h⟩
  · rintro ⟨Y,f,hf,h⟩
    exact ⟨⟨Over.mk f,hf⟩, h⟩

lemma arrow_open (f : X ⟶ Y) : IsOpen (Set.range (arrow f)) :=
  have := arrow_etale f
  (arrow f).isOpenMap.isOpen_range

open Filter in
lemma eventually_cover {α : Type*} {l : Filter α} (R : α → Sieve X)
    (S : Sieve X) (h : S ∈ J p X)
    (hh : ∀ {Y} (f : Y ⟶ X), S f → ∀ᶠ a in l, R a f) :
    ∀ᶠ a in l, R a ∈ J p X := by
  choose Y f hf hfx using (cover_iff S).mp h
  obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover _ (fun x => arrow_open (f x))
    (fun x _ => Set.mem_iUnion.mpr ⟨x,hfx x⟩)
  filter_upwards [(eventually_all_finite s.finite_toSet).mpr
    (fun x _ => hh (f x) (hf x))] with a ha
  refine (cover_iff _).mpr fun x => ?_
  obtain ⟨y,hy,hyx⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ x))
  exact ⟨_, _, ha y hy, hyx⟩

/-! ### Neighborhoods -/

def eval (p : Primes) (T : Type) [CommRing T] : Site p ⥤ Type where
  obj X := Coord X →+* T
  map f := ↾(fun x => x.comp (read f))
  map_id _ := rfl
  map_comp _ _ := rfl

open scoped TensorProduct

lemma diagonal {U : Type} [CommRing U] (u v : Coord Y →+* U) (x : U →+* T)
    (h : x.comp u = x.comp v) :
    ∃ t, x t = 1 ∧ ∀ b, u b * t = v b * t := by
  obtain ⟨a,ha,h1⟩ := (Algebra.FormallyUnramified.iff_exists_tensorProduct
    (R := ℤ) (S := Coord Y)).mp inferInstance
  let f := Algebra.TensorProduct.lift u.toIntAlgHom v.toIntAlgHom (fun _ _ => Commute.all ..)
  have hx (b : Coord Y ⊗[ℤ] Coord Y) :
      x (f b) = x (v (Algebra.TensorProduct.lmul' ℤ b)) := by
    induction b with
    | add _ _ h k => rw [map_add, map_add, h, k, map_add, map_add, map_add]
    | tmul s t =>
      have he : x (u s) = x (v s) := DFunLike.congr_fun h s
      simp [f, he]
  refine ⟨f a, by rw [hx, h1, map_one, map_one], fun b => ?_⟩
  have e := congrArg f (ha b)
  rw [map_mul, map_sub, sub_mul, map_zero, sub_eq_zero] at e
  simpa [f] using e.symm

lemma cone (x : Coord X →+* T) (y : Coord Y →+* T) :
    ∃ (Z : Site p) (z : Coord Z →+* T) (f : Z ⟶ X) (g : Z ⟶ Y),
      z.comp (read f) = x ∧ z.comp (read g) = y := by
  let U := Coord X ⊗[ℤ] Coord Y
  let i : Coord X →+* U := Algebra.TensorProduct.includeLeftRingHom
  let j : Coord Y →+* U := Algebra.TensorProduct.includeRight.toRingHom
  let Z := object p U ((niceCoord X).extend U) (by simpa using (unit_coord X).map i)
  let w := Algebra.TensorProduct.lift x.toIntAlgHom y.toIntAlgHom (fun _ _ => Commute.all ..)
  refine ⟨Z, w.toRingHom, write i, write j, ?_, ?_⟩
  · refine RingHom.ext fun a => ?_
    change w (a ⊗ₜ 1) = _
    simp [w]
  · refine RingHom.ext fun a => ?_
    change w (1 ⊗ₜ a) = _
    simp [w]

lemma equalize (x : Coord X →+* T) (f g : X ⟶ Y)
    (h : x.comp (read f) = x.comp (read g)) :
    ∃ (Z : Site p) (z : Coord Z →+* T) (k : Z ⟶ X), z.comp (read k) = x ∧ k ≫ f = k ≫ g := by
  obtain ⟨t,ht,e⟩ := diagonal _ _ _ h
  let U := Localization.Away t
  let i := algebraMap (Coord X) U
  let Z := object p U ((niceCoord X).extend U) (by simpa using (unit_coord X).map i)
  have hu : IsUnit (x t) := ht.symm ▸ isUnit_one
  refine ⟨Z, (IsLocalization.Away.lift t hu : U →+* T), write i,
    RingHom.ext (IsLocalization.Away.lift_eq t (S := U) hu),
    read_injective (RingHom.ext fun a => ?_)⟩
  change i (read f a) = i (read g a)
  exact (IsLocalization.Away.algebraMap_isUnit t).mul_right_cancel (by
    rw [← map_mul, ← map_mul, e])

lemma eval_cofiltered (u : IsUnit (p.1 : T)) :
    IsCofiltered (eval p T).Elements where
  nonempty := ⟨(eval p T).elementsMk (root p) (baseLift u)⟩
  cone_objs x y := by
    obtain ⟨Z,z,f,g,h,k⟩ := cone (X := x.obj) (Y := y.obj) x.val y.val
    exact ⟨(eval p T).elementsMk Z z, ⟨f,h⟩, ⟨g,k⟩, trivial⟩
  cone_maps {x y} f g := by
    obtain ⟨Z,z,j,e,e'⟩ := equalize x.val f.hom g.hom (f.map_val.trans g.map_val.symm)
    refine ⟨(eval p T).elementsMk Z z, ⟨j,e⟩, ?_⟩
    exact Functor.Elements.hom_ext e'

/-! ### Site points via valuation lifting -/

abbrev sp {U : Type} [CommRing U] (f : U →+* T) := Spec.map (CommRingCat.ofHom f)

section val
open IsLocalRing
variable [IsDomain T] [ValuationRing T]
    (L : Type) [Field L] [Algebra T L] [IsFractionRing T L] [IsAlgClosed L]

include L in
lemma lift_val {A B : Type} [CommRing A] [CommRing B]
    (f : B →+* A) (hf : Etale (sp f))
    (y : B →+* T) (x : Spec (.of A)) (h : sp y (closedPoint T) = sp f x) :
    ∃ z : A →+* T, z.comp f = y ∧ sp z (closedPoint T) = x := by
  obtain ⟨w,hy,hx⟩ := Scheme.Pullback.exists_preimage_pullback _ _ h
  let a := pullback.fst (sp y) (sp f)
  let b := pullback.snd (sp y) (sp f)
  have := Common.Krull.lqf_unramified a
  obtain ⟨s,hs,hw⟩ := Common.val_lift_scheme L a w hy
  obtain ⟨z,hz⟩ := Spec.map_surjective (s ≫ b)
  refine ⟨z.hom, ?_,?_⟩
  · change ((CommRingCat.ofHom f ≫ z).hom) = _
    have : sp z.hom ≫ sp f = sp y := by
      rw [show sp z.hom = _ from hz, Category.assoc, ← pullback.condition, ← Category.assoc,
        hs, Category.id_comp]
    rw [sp, sp, sp, ← Spec.map_comp] at this
    exact congrArg CommRingCat.Hom.hom (Spec.map_injective this)
  · rw [show sp z.hom = _ from hz, Scheme.Hom.comp_apply, hw]
    exact hx

@[instance_reducible] def eye (p : Primes) (u : IsUnit (p.1 : T))
    (L : Type) [Field L] [Algebra T L] [IsFractionRing T L] [IsAlgClosed L] : (J p).Point where
  fiber := eval p T
  isCofiltered := eval_cofiltered u
  initiallySmall := initiallySmall_of_essentiallySmall _
  jointly_surjective {X} S h (y : Coord X →+* T) := by
    obtain ⟨Y,f,hf,x,hx⟩ := (cover_iff S).mp h (sp y (closedPoint T))
    obtain ⟨z,hz,_⟩ := lift_val L (read f) (arrow_etale f) y x hx.symm
    exact ⟨Y,f,hf,z,hz⟩

end val

/-! ### Geometric generic point -/

abbrev Ω := AlgebraicClosure ℚ

lemma unit_Ω (p : Primes) : IsUnit (p.1 : Ω) := isUnit_iff_ne_zero.mpr (by exact_mod_cast p.2.ne_zero)

abbrev generic (p : Primes) := eye p (unit_Ω p) Ω

abbrev P (X : Site p) := Coord X →+* Ω

def pmap (f : X ⟶ Y) (x : P X) : P Y := RingHom.comp x (read f)

scoped instance (X : Site p) : MulAction Γ (P X) where
  smul g x := g.toRingEquiv.toRingHom.comp x
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

lemma pact (g : Γ) (x : P X) (a : Coord X) : (g • x) a = g (x a) := rfl

lemma pmap_act (f : X ⟶ Y) (g : Γ) (x : P X) : pmap f (g • x) = g • pmap f x := rfl

scoped instance (p : Primes) : Unique (P (root p)) where
  default := baseLift (unit_Ω p)
  uniq _ := ground_ext _ _

scoped instance (X : Site p) : Finite (P X) := by
  have := Algebra.FormallyUnramified.finite_of_free Ω (Ω ⊗[ℤ] Coord X)
  let f (x : P X) : (Ω ⊗[ℤ] Coord X) →ₐ[Ω] Ω :=
    Algebra.TensorProduct.lift (AlgHom.id _ _) x.toIntAlgHom (fun _ _ => Commute.all ..)
  refine Finite.of_injective f fun x y h => RingHom.ext fun a => ?_
  simpa [f] using DFunLike.congr_fun h (1 ⊗ₜ a)

open Filter in
lemma orbit_open (x : P X) : IsOpen (MulAction.stabilizer Γ x : Set Γ) := by
  suffices ∀ᶠ g : Γ in nhds 1, ∀ y : P X, g • x = y → y = x from
    Subgroup.isOpen_of_mem_nhds _ (this.mono fun _ hg => hg _ rfl)
  refine eventually_all.mpr fun y => ?_
  by_cases h : y = x
  · exact Eventually.of_forall fun _ _ => h
  obtain ⟨a,ha⟩ := not_forall.mp (show ¬ ∀ a, y a = x a from fun t => h (RingHom.ext t))
  filter_upwards [(stabilizer_isOpen_of_isIntegral (K := ℚ) (x a)).mem_nhds
    (Subgroup.one_mem _)] with g hg hy
  exfalso
  exact ha (hy ▸ (show (g • x) a = x a from hg))

/-! ### Gluing functions on fibers of a site point -/

abbrev Point (p : Primes) := GrothendieckTopology.Point.{0} (J p)

lemma glue {M : Type} (Φ : Point p) {S : Sieve X} (h : S ∈ J p X)
    (d : ∀ {Y} (f : Y ⟶ X), S f → Φ.fiber.obj Y → M)
    (hd : ∀ {Y Z W} (a : W ⟶ Y) (b : W ⟶ Z) {f : Y ⟶ X} {g : Z ⟶ X}
      (hf : S f) (hg : S g), a ≫ f = b ≫ g → ∀ w,
        d f hf (Φ.fiber.map a w) = d g hg (Φ.fiber.map b w)) :
    ∃ t : Φ.fiber.obj X → M, ∀ {Y} (f : Y ⟶ X) (hf : S f) y, t (Φ.fiber.map f y) = d f hf y := by
  choose Y f hf y hy using Φ.jointly_surjective S h
  refine ⟨fun x => d (f x) (hf x) (y x), fun {Z} g hg z => ?_⟩
  let x := Φ.fiber.map g z
  let u : Φ.fiber.elementsMk (Y x) (y x) ⟶ Φ.fiber.elementsMk X x := ⟨f x, hy x⟩
  let v : Φ.fiber.elementsMk Z z ⟶ Φ.fiber.elementsMk X x := ⟨g, rfl⟩
  obtain ⟨w,a,b,e⟩ := IsCofiltered.cospan u v
  have ht := hd a.hom b.hom (hf x) hg (congrArg Functor.Elements.Hom.hom e) w.val
  rw [a.map_val, b.map_val] at ht
  exact ht

lemma p_jointly {S : Sieve X} (h : S ∈ J p X) (x : P X) :
    ∃ (Y : Site p) (f : Y ⟶ X) (_ : S f) (y : P Y), pmap f y = x :=
  (generic p).jointly_surjective S h x

lemma shelf_proof (p : Primes) : Shelf p := by
  intro M _ ρ
  apply Presheaf.isSheaf_of_isSheaf_comp _ _ (forget Ab)
  rw [isSheaf_iff_isSheaf_of_type]
  intro X S h d hd
  have q : ∃ t : P X → M, ∀ {Y} (f : Y ⟶ X) (hf : S f) y, t (pmap f y) = (d f hf).val y :=
    glue (generic p) h (fun f hf => (d f hf).val)
      (fun {_ _ _} a b {_ _} hf hg e w => congrFun (congrArg Subtype.val (hd a b hf hg e)) w)
  obtain ⟨t,ht⟩ := q
  refine ⟨⟨t,fun g x => ?_⟩, fun {_} f hf => Subtype.ext (funext (ht f hf)), ?_⟩
  · obtain ⟨Y,f,hf,y,rfl⟩ := p_jointly h x
    change t (pmap f (g • y)) = _
    rw [ht f hf, ht f hf]
    exact (d f hf).property g y
  · intro s hs
    refine Subtype.ext (funext fun x => ?_)
    obtain ⟨Y,f,hf,y,rfl⟩ := p_jointly h x
    exact (congrFun (congrArg Subtype.val (hs f hf)) y).trans (ht f hf y).symm

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.Kato.Cabinet
