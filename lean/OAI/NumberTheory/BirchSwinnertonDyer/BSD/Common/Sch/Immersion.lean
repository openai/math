module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Sch.GeoCharts
public import Mathlib.AlgebraicGeometry.Morphisms.Immersion
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.FiberProd

/-!
# Immersions, probes and coordinates
-/

@[expose] public section

noncomputable section

/-! ## Immersions of schemes -/

namespace OAI.NumberTheory.BirchSwinnertonDyer

section

open AlgebraicGeometry CategoryTheory Limits

namespace BSD.Common.Sch

variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]
  {X Y : Sch R} (u : X ⟶ Y) {f : R →+* S}

lemma NatHom.mem_range_app (y : Y.pt f) :
    y ∈ Set.range (u.app f) ↔ ∃ p : Spec (.of S) ⟶ X.scheme.left,
      p ≫ u.scheme.left = Y.probe y := by
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨_, (probe_app u x).symm⟩
  · rintro ⟨p,hp⟩
    obtain ⟨x,rfl⟩ := exists_probe_of_over (f := f) p
      (by rw [← Over.w u.scheme, ← Category.assoc, hp, probe_over])
    exact ⟨x, Y.probe_injective ((probe_app u x).trans hp)⟩

lemma exists_ideal_factor {P : Scheme} (a : P ⟶ Spec (.of S)) [IsClosedImmersion a] :
    ∃ I : Ideal S, ∀ {T : Type} [CommRing T] (i : S →+* T),
      (∃ p : Spec (.of T) ⟶ P, p ≫ a = spMap i) ↔ I ≤ RingHom.ker i := by
  obtain ⟨I,e,he⟩ := IsClosedImmersion.Spec_iff.mp ‹IsClosedImmersion a›
  change Ideal S at I
  change P ≅ Spec (.of (S ⧸ I)) at e
  change a = e.hom ≫ spMap (Ideal.Quotient.mk I) at he
  refine ⟨I, fun i => ?_⟩
  constructor
  · rintro ⟨p,h⟩
    have h' : i = (spPreimage (p ≫ e.hom)).comp (Ideal.Quotient.mk I) := by
      apply spMap_injective
      rw [← h, he, spMap_comp, spMap_spPreimage, Category.assoc]
    rw [h']
    exact fun x hx =>
      RingHom.mem_ker.mpr (by rw [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem.mpr hx, map_zero])
  · intro h
    refine ⟨spMap (Ideal.Quotient.lift I i h) ≫ e.inv, ?_⟩
    rw [he, Category.assoc, Iso.inv_hom_id_assoc, ← spMap_comp]
    rfl

/-- Equations for factoring through a closed immersion. -/
lemma NatHom.exists_ideal [IsClosedImmersion u.scheme.left] (y : Y.pt f) :
    ∃ I : Ideal S, ∀ {T : Type} [CommRing T] {g : R →+* T} (i : S →+* T) (h : i.comp f = g),
      Y.map i h y ∈ Set.range (u.app g) ↔ I ≤ RingHom.ker i := by
  obtain ⟨I,hI⟩ := exists_ideal_factor (pullback.snd u.scheme.left (Y.probe y))
  refine ⟨I, fun i h => ?_⟩
  rw [u.mem_range_app, probe_map, ← hI]
  constructor
  · rintro ⟨p,e⟩
    exact ⟨pullback.lift _ _ e, pullback.lift_snd _ _ e⟩
  · rintro ⟨q,e⟩
    exact ⟨q ≫ pullback.fst _ _, by rw [Category.assoc, pullback.condition, ← e, Category.assoc]⟩

lemma NatHom.range_app_joint [IsClosedImmersion u.scheme.left] (y : Y.pt f)
    {ι : Type*} {T : ι → Type} [∀ j, CommRing (T j)] {g : ∀ j, R →+* T j}
    (i : ∀ j, S →+* T j) (h : ∀ j, (i j).comp f = g j)
    (hi : ∀ x, (∀ j, i j x = 0) → x = 0)
    (hy : ∀ j, Y.map _ (h j) y ∈ Set.range (u.app (g j))) :
    y ∈ Set.range (u.app f) := by
  obtain ⟨I,hI⟩ := u.exists_ideal y
  rw [← Y.map_id y, hI]
  exact fun x hx => hi x (fun j => (hI _ _).mp (hy j) hx)

lemma NatHom.factor_of_scheme {P Q : MorphismProperty Scheme} [P.RespectsIso] [Q.RespectsIso]
    {Z : Scheme} (p : X.scheme.left ⟶ Z) (q : Z ⟶ Y.scheme.left)
    (hp : P p) (hq : Q q) (h : p ≫ q = u.scheme.left) :
    ∃ (W : Sch R) (v : X ⟶ W) (w : W ⟶ Y),
      P v.scheme.left ∧ Q w.scheme.left ∧ v ≫ w = u := by
  let T := Over.mk (q ≫ Y.scheme.hom)
  let p' : X.scheme ⟶ T := Over.homMk p
    (by change p ≫ q ≫ _ = _; rw [← Category.assoc, h, Over.w])
  let q' : T ⟶ Y.scheme := Over.homMk q rfl
  let W := (toOver R).objPreimage T
  let e : W.scheme ≅ T := (toOver R).objObjPreimageIso T
  let v : X ⟶ W := (toOver R).preimage (p' ≫ e.inv)
  let w : W ⟶ Y := (toOver R).preimage (e.hom ≫ q')
  have hv : v.scheme = p' ≫ e.inv := (toOver R).map_preimage _
  have hw : w.scheme = e.hom ≫ q' := (toOver R).map_preimage _
  refine ⟨W, v, w, ?_, ?_, ?_⟩
  · rw [hv, Over.comp_left, P.cancel_right_of_respectsIso]
    exact hp
  · rw [hw, Over.comp_left, Q.cancel_left_of_respectsIso]
    exact hq
  · apply (toOver R).map_injective
    change (v ≫ w).scheme = u.scheme
    rw [scheme_comp, hv, hw, Category.assoc, Iso.inv_hom_id_assoc]
    ext1
    exact h

lemma NatHom.exists_factorization [h : IsImmersion u.scheme.left] :
    ∃ (W : Sch R) (v : X ⟶ W) (w : W ⟶ Y),
      IsClosedImmersion v.scheme.left ∧ IsOpenImmersion w.scheme.left ∧ v ≫ w = u := by
  obtain ⟨Z,p,q,hp,hq,e⟩ := IsImmersion.isImmersion_iff_exists.mp h
  exact u.factor_of_scheme p q hp hq e

end BSD.Common.Sch

end

/-! ## Products on underlying schemes -/

section

open AlgebraicGeometry CategoryTheory Limits

namespace BSD.Common.Sch

variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]
  {X Y : Sch R}

def toTrivial (X : Sch R) : X ⟶ trivial R :=
  ⟨fun _ _ => .unit, fun _ _ _ => rfl⟩

lemma prod_ptPullback (X Y : Sch R) :
    PtPullback (prodFst X Y) (prodSnd X Y) (toTrivial X) (toTrivial Y) where
  w := rfl
  ext := Prod.ext
  lift x y _ := ⟨(x,y),rfl,rfl⟩

lemma trivial_isIso : IsIso (trivial R).scheme.hom := by
  let e : (trivial R).scheme ≅ Over.mk (𝟙 _) :=
    compareModel (trivial R).model (trivialModel R)
  have h : e.hom.left ≫ 𝟙 _ = (trivial R).scheme.hom := Over.w e.hom
  rw [← h, Category.comp_id]
  exact inferInstanceAs (IsIso ((Over.forget _).map e.hom))

lemma isPullback_prod (X Y : Sch R) :
    IsPullback (prodFst X Y).scheme.left (prodSnd X Y).scheme.left X.scheme.hom Y.scheme.hom := by
  have := trivial_isIso (R := R)
  apply (prod_ptPullback X Y).scheme.of_iso
    (.refl _) (.refl _) (.refl _) (asIso (trivial R).scheme.hom) <;> simp

lemma prodFst_prop (P : MorphismProperty Scheme) [P.IsStableUnderBaseChange]
    (h : P Y.scheme.hom) : P (prodFst X Y).scheme.left :=
  MorphismProperty.of_isPullback (isPullback_prod X Y).flip h

lemma prodSnd_prop (P : MorphismProperty Scheme) [P.IsStableUnderBaseChange]
    (h : P X.scheme.hom) : P (prodSnd X Y).scheme.left :=
  MorphismProperty.of_isPullback (isPullback_prod X Y) h

def diagonal (X : Sch R) : X ⟶ X.prod X := prodLift (𝟙 X) (𝟙 X)

lemma diagonal_fst :
    X.diagonal.scheme.left ≫ (prodFst X X).scheme.left = 𝟙 _ := by
  rw [← Over.comp_left, ← scheme_comp]
  change (𝟙 X : X ⟶ X).scheme.left = _
  rw [scheme_id]
  rfl

lemma diagonal_isImmersion (X : Sch R) :
    IsImmersion X.diagonal.scheme.left := by
  have : IsImmersion (X.diagonal.scheme.left ≫ (prodFst X X).scheme.left) := by
    rw [diagonal_fst]
    infer_instance
  exact IsImmersion.of_comp _ (prodFst X X).scheme.left

lemma diagonal_isClosedImmersion (X : Sch R) [IsSeparated X.scheme.hom] :
    IsClosedImmersion X.diagonal.scheme.left := by
  have : IsClosedImmersion (X.diagonal.scheme.left ≫ (prodFst X X).scheme.left) := by
    rw [diagonal_fst]
    infer_instance
  have : IsSeparated (prodFst X X).scheme.left := prodFst_prop _ inferInstance
  exact IsClosedImmersion.of_comp _ (prodFst X X).scheme.left

variable {W Z : Sch R} {p : W ⟶ X} {q : W ⟶ Y} {u : X ⟶ Z} {v : Y ⟶ Z}

lemma PtPullback.diagonal_sq (h : PtPullback p q u v) :
    PtPullback (prodLift p q) (p ≫ u)
      (prodLift (prodFst X Y ≫ u) (prodSnd X Y ≫ v)) Z.diagonal where
  w := hom_ext (fun f x => Prod.ext rfl congr($(h.w.symm).app f x))
  ext h₁ _ := h.ext (congrArg Prod.fst h₁) (congrArg Prod.snd h₁)
  lift {_} _ {f} xy z e := by
    change (u.app f xy.1, v.app f xy.2) = (z,z) at e
    obtain ⟨e₁,e₂⟩ := Prod.mk.inj e
    obtain ⟨w,a,b⟩ := h.lift _ _ (e₁.trans e₂.symm)
    exact ⟨w, Prod.ext a b, by rw [comp_app, a, e₁]⟩

lemma PtPullback.isImmersion_prodLift (h : PtPullback p q u v) :
    IsImmersion (prodLift p q).scheme.left :=
  MorphismProperty.of_isPullback h.diagonal_sq.scheme.flip Z.diagonal_isImmersion

lemma PtPullback.isClosedImmersion_prodLift [IsSeparated Z.scheme.hom] (h : PtPullback p q u v) :
    IsClosedImmersion (prodLift p q).scheme.left :=
  MorphismProperty.of_isPullback h.diagonal_sq.scheme.flip Z.diagonal_isClosedImmersion

end BSD.Common.Sch

end

/-! ## Totalized affine-chart coordinates -/

section

open CategoryTheory

namespace BSD.Common.Sch.AffChart

variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]
  {X : Sch R} (c : X.AffChart) {f : R →+* S} {g : R →+* T}

open Classical in
/-- A coordinate function, extended by zero. -/
def coord (s : c.S) (x : X.pt f) : S :=
  if h : c.contains x then c.lift h s else 0

lemma coord_of_contains {x : X.pt f} (hx : c.contains x) (s : c.S) :
    c.coord s x = c.lift hx s :=
  _root_.dite_eq_left hx

lemma coord_map {x : X.pt f} (hx : c.contains x) (i : S →+* T) (h : i.comp f = g) (s : c.S) :
    c.coord s (X.map i h x) = i (c.coord s x) := by
  rw [coord_of_contains _ (c.contains_map hx i h), coord_of_contains _ hx, lift_map]
  rfl

@[simp] lemma coord_pt (s : c.S) : c.coord s c.pt = s := by
  rw [coord_of_contains _ c.contains_pt, lift_pt]
  rfl

lemma contains_app (x : (spec c.a).pt f) : c.contains (c.hom.app f x) :=
  (c.contains_iff_range _).mpr ⟨x,rfl⟩

lemma lift_app (x : (spec c.a).pt f) : c.lift (c.contains_app x) = x.val :=
  c.lift_map_pt x.val x.property

@[simp] lemma coord_app (s : c.S) (x : (spec c.a).pt f) :
    c.coord s (c.hom.app f x) = x.val s := by
  rw [coord_of_contains _ (c.contains_app x), lift_app]

def liftPt {x : X.pt f} (hx : c.contains x) : (spec c.a).pt f :=
  ⟨c.lift hx, c.lift_a hx⟩

@[simp] lemma app_liftPt {x : X.pt f} (hx : c.contains x) :
    c.hom.app f (c.liftPt hx) = x :=
  c.map_lift hx

@[simp] lemma liftPt_app (x : (spec c.a).pt f) :
    c.liftPt (c.contains_app x) = x :=
  Subtype.ext (c.lift_app x)

lemma eq_of_coord_eq {x y : X.pt f} (hx : c.contains x) (hy : c.contains y)
    (h : ∀ s, c.coord s x = c.coord s y) : x = y := by
  simp only [c.coord_of_contains hx, c.coord_of_contains hy] at h
  rw [← c.app_liftPt hx, ← c.app_liftPt hy]
  exact congrArg _ (Subtype.ext (RingHom.ext h))

end BSD.Common.Sch.AffChart

end

/-! ## Generator coordinates on an affine scheme -/

section

open MvPolynomial

namespace BSD.Common.Sch

variable {R S T U : Type} [CommRing R] [CommRing S] [CommRing T] [CommRing U]
  {a : R →+* S} {f : R →+* T} {g : R →+* U} {ι : Type} {x : ι → S}

def Generates (a : R →+* S) (x : ι → S) : Prop :=
  Function.Surjective (eval₂Hom a x)

/-- Coordinates associated to a family of elements. -/
@[instance_reducible]
def evalCoords (x : ι → S) (y : (spec a).pt f) (j : ι) : T := y.val (x j)

lemma generates_iff [Algebra R S] :
    Generates (algebraMap R S) x ↔ Algebra.adjoin R (Set.range x) = ⊤ := by
  rw [Algebra.adjoin_range_eq_range_aeval, AlgHom.range_eq_top]
  rfl

lemma generates_id : Generates a (fun s : S => s) :=
  fun s => ⟨X s, by simp⟩

lemma exists_generates (ha : a.FiniteType) :
    ∃ (n : ℕ) (x : Fin n → S), Generates a x := by
  let := a.toAlgebra
  have : Algebra.FiniteType R S := ha
  obtain ⟨n,f,hf⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.mp this
  refine ⟨n, f ∘ X, ?_⟩
  change Function.Surjective (aeval (R := R) (f ∘ X))
  rwa [show aeval (f ∘ X) = f by ext; simp]

lemma evalCoords_map (i : T →+* U) (h : i.comp f = g) (y : (spec a).pt f) :
    evalCoords x ((spec a).map i h y) = i ∘ evalCoords x y := rfl

lemma eval_evalCoords (x : ι → S) (y : (spec a).pt f) (p : MvPolynomial ι R) :
    eval₂Hom f (evalCoords x y) p = y.val (eval₂Hom a x p) := by
  rw [map_eval₂Hom, y.property]
  rfl

namespace Generates

lemma injective_evalCoords (hx : Generates a x) :
    Function.Injective (evalCoords x : (spec a).pt f → _) := by
  intro y z h
  refine Subtype.ext (RingHom.ext fun s => ?_)
  obtain ⟨p,rfl⟩ := hx s
  rw [← eval_evalCoords, ← eval_evalCoords, h]

lemma range_evalCoords (hx : Generates a x) (v : ι → T) :
    v ∈ Set.range (evalCoords x : (spec a).pt f → _) ↔
      RingHom.ker (eval₂Hom a x) ≤ RingHom.ker (eval₂Hom f v) := by
  constructor
  · rintro ⟨y,rfl⟩ p hp
    rw [RingHom.mem_ker] at hp ⊢
    rw [eval_evalCoords, hp, map_zero]
  · intro h
    let j := (eval₂Hom a x).liftOfSurjective hx ⟨_,h⟩
    have e : j.comp (eval₂Hom a x) = eval₂Hom f v := RingHom.liftOfSurjective_comp _ _ _
    have hj : j.comp a = f := by
      rw [← eval₂Hom_comp_C a x, ← RingHom.comp_assoc, e, eval₂Hom_comp_C]
    refine ⟨⟨j,hj⟩, funext fun k => ?_⟩
    change j (x k) = v k
    simpa using RingHom.congr_fun e (X k)

lemma mem_range_map (hx : Generates a x) (i : T →+* U) (h : i.comp f = g)
    (hi : Function.Injective i) (z : (spec a).pt g) :
    z ∈ Set.range ((spec a).map i h) ↔ ∀ j, evalCoords x z j ∈ Set.range i := by
  constructor
  · rintro ⟨y,rfl⟩ j
    exact ⟨_,rfl⟩
  intro hz
  choose v hv using hz
  obtain ⟨y,hy⟩ := (hx.range_evalCoords (f := f) v).mpr (fun p hp => by
    rw [RingHom.mem_ker]
    apply hi
    rw [map_eval₂Hom, h, funext hv, eval_evalCoords, RingHom.mem_ker.mp hp, map_zero, map_zero])
  exact ⟨y, hx.injective_evalCoords (by rw [evalCoords_map, hy]; exact funext hv)⟩

end Generates
end BSD.Common.Sch

end

/-! ## Localization lemma for open immersions -/

section

open AlgebraicGeometry CategoryTheory IsLocalRing

namespace BSD.Common.Sch

variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T] [IsLocalRing T]
  {X Y : Sch R} {a : R →+* S} {f : R →+* T}

lemma exists_unit_open (y : Y.pt a) (i : S →+* T) (hi : i.comp a = f)
    (V : Y.scheme.left.Opens) (h : Y.support (Y.map i hi y) ∈ V) :
    ∃ s : S, IsUnit (i s) ∧
      ∀ {U : Type} [CommRing U] {g : R →+* U} (j : S →+* U) (hj : j.comp a = g),
        IsUnit (j s) → Set.range (Y.probe (Y.map j hj y)) ⊆ V := by
  rw [support, probe_map] at h
  let W : (Spec (.of S)).Opens := (Y.probe y) ⁻¹ᵁ V
  change PrimeSpectrum.comap i (closedPoint T) ∈ W at h
  obtain ⟨_,⟨s,rfl⟩,hs,hW⟩ :=
    PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open h W.2
  refine ⟨s, notMem_maximalIdeal.mp hs, ?_⟩
  intro U _ g j hj hu
  rw [probe_map]
  rintro _ ⟨p,rfl⟩
  apply hW (a := PrimeSpectrum.comap j p)
  change j s ∉ p.asIdeal
  exact fun hm => p.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hm hu)

lemma NatHom.exists_unit (u : X ⟶ Y) [IsOpenImmersion u.scheme.left]
    (y : Y.pt a) (i : S →+* T) (hi : i.comp a = f)
    (h : Y.map i hi y ∈ Set.range (u.app f)) :
    ∃ s : S, IsUnit (i s) ∧
      ∀ {U : Type} [CommRing U] {g : R →+* U} (j : S →+* U) (hj : j.comp a = g),
        IsUnit (j s) → Y.map j hj y ∈ Set.range (u.app g) := by
  obtain ⟨s,hs,hV⟩ := exists_unit_open y i hi _ ((u.range_app_local _).mp h)
  exact ⟨s, hs, fun j hj hu => (u.range_app_of_open _).mpr (hV j hj hu)⟩

end BSD.Common.Sch

end

end OAI.NumberTheory.BirchSwinnertonDyer
