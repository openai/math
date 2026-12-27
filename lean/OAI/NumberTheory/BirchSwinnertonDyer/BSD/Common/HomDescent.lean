module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.HomOver
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Fpqc
import Mathlib.RingTheory.Henselian

/-!
# Descent of morphisms (faithfully flat; arbitrary Galois)
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open AlgebraicGeometry CategoryTheory Limits

namespace BSD.Common

variable {R S T U : Type} [CommRing R] [CommRing S] [CommRing T] [CommRing U]

set_option backward.isDefEq.respectTransparency false in
lemma scheme_ext_local {X Y : Scheme.{0}} {f g : X ⟶ Y}
    (h : ∀ x, X.fromSpecStalk x ≫ f = X.fromSpecStalk x ≫ g) : f = g := by
  have base x : f x = g x := by
    simpa only [Scheme.Hom.comp_apply, Scheme.fromSpecStalk_closedPoint]
      using congr($(h x) (IsLocalRing.closedPoint _))
  refine Scheme.Hom.ext (by ext x; exact base x) (fun U => ?_)
  have test {V : X.Opens} {p q : Γ(Y, U) ⟶ Γ(X, V)}
      (k : ∀ x hx, p ≫ X.presheaf.germ V x hx = q ≫ X.presheaf.germ V x hx) : p = q := by
    ext s
    exact TopCat.Presheaf.section_ext X.sheaf _ _ _ (fun x hx => congr($(k x hx) s))
  refine test (V := g ⁻¹ᵁ U) (fun x hx => ?_)
  rw [Category.assoc,
    TopCat.Presheaf.germ_res, ← Scheme.Hom.germ_stalkMap, ← Scheme.Hom.germ_stalkMap]
  have aux {y z : Y} (hy : y ∈ U) (hz : z ∈ U) (e : y = z)
      (a : Y.presheaf.stalk y ⟶ X.presheaf.stalk x)
      (b : Y.presheaf.stalk z ⟶ X.presheaf.stalk x)
      (k : Spec.map a ≫ Y.fromSpecStalk y = Spec.map b ≫ Y.fromSpecStalk z) :
      Y.presheaf.germ U y hy ≫ a = Y.presheaf.germ U z hz ≫ b := by
    subst z; rw [Spec.map_injective ((cancel_mono _).mp k)]
  exact aux _ _ (base x) _ _ (by rw [Scheme.SpecMap_stalkMap_fromSpecStalk,
    Scheme.SpecMap_stalkMap_fromSpecStalk, h])

namespace Sch

set_option backward.isDefEq.respectTransparency false in
lemma pt_ext_local {X : Sch R} {a : R →+* S} {x y : X.pt a}
    (h : ∀ {T} [CommRing T] [IsLocalRing T] (i : S →+* T),
      X.map (g := i.comp a) i rfl x = X.map i rfl y) :
    x = y := by
  apply X.probe_injective
  apply scheme_ext_local
  intro p
  obtain ⟨i,e⟩ : ∃ i : S →+* (Spec (.of S)).presheaf.stalk p, spMap i = (Spec (.of S)).fromSpecStalk p :=
    ⟨_, spMap_spPreimage _⟩
  rw [← e, ← probe_map i rfl, ← probe_map i rfl, h]

lemma hom_ext_local {X Y : Sch R} {u v : X ⟶ Y}
    (h : ∀ {T} [CommRing T] [IsLocalRing T] (a : R →+* T) (x : X.pt a),
      u.app a x = v.app a x) :
    u = v := by
  ext S _ a x
  exact pt_ext_local (fun i => by rw [← u.naturality, ← v.naturality, h])

end Sch

lemma GS.hom_ext_local {X Y : GS R} {u v : X ⟶ Y}
    (h : ∀ {T} [CommRing T] [IsLocalRing T] (a : R →+* T) (x : X.pt a),
      u.app a x = v.app a x) :
    u = v :=
  (GS.forgetSpace R).map_injective (Sch.hom_ext_local h)

variable {K L : Type} [Field K] [Field L] [Algebra K L]

open IsLocalRing Polynomial in
lemma algHom_ext_separable [Algebra.IsSeparable K L] [IsLocalRing R] [Algebra K R]
    (i j : L →ₐ[K] R) (h : ∀ x, residue R (i x) = residue R (j x)) : i = j := by
  ext x
  have root (f : L →ₐ[K] R) : ((minpoly K x).map (algebraMap K R)).eval (f x) = 0 := by
    rw [eval_map_algebraMap, aeval_algHom_apply, minpoly.aeval, map_zero]
  refine eq_of_eval_eq_zero_of_not_isUnit_sub (root i) (root j) ?_ ?_
  · exact (residue_eq_zero_iff _).mp (by rw [map_sub, h, sub_self])
  · rw [derivative_map, eval_map_algebraMap, aeval_algHom_apply]
    exact (isUnit_iff_ne_zero.mpr (Separable.aeval_derivative_ne_zero
      (Algebra.IsSeparable.isSeparable K x) (minpoly.aeval K x))).map i

lemma gal_transitive [IsGalois K L] [IsLocalRing R] [Algebra K R] (i j : L →ₐ[K] R) :
    ∃ σ : Gal(L/K), i.comp σ.toAlgHom = j := by
  let q := IsScalarTower.toAlgHom K R (IsLocalRing.ResidueField R)
  algebraize [(q.comp i).toRingHom]
  have : IsScalarTower K L (IsLocalRing.ResidueField R) :=
    .of_algebraMap_eq' (q.comp i).comp_algebraMap.symm
  obtain ⟨σ,hσ⟩ := (Normal.algHomEquivAut K _ L).symm.surjective (q.comp j)
  exact ⟨σ, algHom_ext_separable _ _ (fun x => DFunLike.congr_fun hσ x)⟩

variable {a : R →+* S}

namespace Sch

/-- Descend along a faithfully flat extension, with a cocycle condition tested against local
rings. -/
lemma hom_descent_ff {X Y : Sch R} (ha : a.FaithfullyFlat) (u : X.bc a ⟶ Y.bc a)
    (h : ∀ {T} [CommRing T] [IsLocalRing T] {b : R →+* T} (i j : S →+* T)
      (hi : i.comp a = b) (hj : j.comp a = b), u.bcMap i hi = u.bcMap j hj) :
    ∃ v : X ⟶ Y, v.bc a = u := by
  let G : PartialGraph X Y :=
    { rel := fun {T} _ b x y => ∃ (i : S →+* T) (hi : i.comp a = b), (u.bcMap i hi).onBase x = y
      uniq := by
        rintro T _ b x _ _ ⟨i,hi,rfl⟩ ⟨j,hj,rfl⟩
        apply pt_ext_local
        intro U _ _ k
        rw [← NatHom.bcMap_naturality, ← NatHom.bcMap_naturality,
          NatHom.bcMap_bcMap, NatHom.bcMap_bcMap, h _ (k.comp j) _ (ringHom_triangle hj rfl)]
      map := by
        rintro _ _ _ _ _ _ k w x _ ⟨i,hi,rfl⟩
        exact ⟨_, ringHom_triangle hi w, by rw [← NatHom.bcMap_bcMap u i hi k w,
          NatHom.bcMap_naturality]⟩
      cover := by
        intro T _ b x
        obtain ⟨_,_,_,i,hf,w⟩ := ff_square ha b
        exact ⟨_,_,_,hf,_,i,w.symm,rfl⟩ }
  exact ⟨G.hom, hom_ext (fun i x => G.hom_app (x := x) ⟨i,rfl,rfl⟩)⟩

variable {X Y : Sch K}

lemma baseChange_injective :
    Function.Injective (fun u : X ⟶ Y => u.baseChange L) :=
  bc_injective_ff (ff_field _)

lemma hom_descent [IsGalois K L] (u : X.HomOver Y L) (h : ∀ σ, u.gal σ = u) :
    ∃ v : X ⟶ Y, v.baseChange L = u := by
  refine hom_descent_ff (ff_field _) u ?_
  intro T _ _ b i j hi hj
  algebraize [b]
  let f : L →ₐ[K] T := ⟨i, DFunLike.congr_fun hi⟩
  let g : L →ₐ[K] T := ⟨j, DFunLike.congr_fun hj⟩
  obtain ⟨σ,e⟩ := gal_transitive f g
  change u.mapOver f = u.mapOver g
  rw [← e, ← NatHom.mapOver_mapOver]
  exact congrArg (fun v => NatHom.mapOver v f) (h σ).symm

end Sch

namespace GS

section

variable {X Y : GS R}

lemma hom_descent_of_space (ha : a.FaithfullyFlat) (u : X.bc a ⟶ Y.bc a)
    (h : ∃ v : X.space ⟶ Y.space, v.bc a = u.space) :
    ∃ v : X ⟶ Y, v.bc a = u := by
  obtain ⟨v,e⟩ := h
  refine ⟨homOfAdd v ?_, (forgetSpace S).map_injective e⟩
  intro T _ b x y
  obtain ⟨U,_,j,i,hj,w⟩ := ff_square ha b
  have add (p q : X.pt (i.comp a)) : spaceApp v _ (p+q) = spaceApp v _ p + spaceApp v _ q := by
    have fac (r : X.pt (i.comp a)) : spaceApp v _ r = u.app i r := congr($(e).app i r)
    rw [fac,fac,fac]
    exact map_add (u.app i) p q
  apply Y.map_injective_ff hj w
  rw [map_add, ← spaceApp_nat, ← spaceApp_nat, ← spaceApp_nat, map_add, add]

lemma hom_descent_ff (ha : a.FaithfullyFlat) (u : X.bc a ⟶ Y.bc a)
    (h : ∀ {T} [CommRing T] [IsLocalRing T] {b : R →+* T} (i j : S →+* T)
      (hi : i.comp a = b) (hj : j.comp a = b), u.bcMap i hi = u.bcMap j hj) :
    ∃ v : X ⟶ Y, v.bc a = u := by
  apply hom_descent_of_space ha
  refine Sch.hom_descent_ff ha _ ?_
  intro T _ _ b i j hi hj
  rw [← NatHom.bcMap_space, ← NatHom.bcMap_space, h i j hi hj]

end

variable {X Y : GS K}

lemma baseChange_injective :
    Function.Injective (fun u : X ⟶ Y => u.baseChange L) :=
  bc_injective_ff (ff_field _)

lemma hom_descent [IsGalois K L] (u : X.HomOver Y L) (h : ∀ σ, u.gal σ = u) :
    ∃ v : X ⟶ Y, v.baseChange L = u := by
  apply hom_descent_of_space (ff_field _)
  refine Sch.hom_descent (X := X.space) (Y := Y.space) u.space (fun σ => ?_)
  exact (u.mapOver_space σ.toAlgHom).symm.trans (congrArg NatHom.space (h σ))

end GS

namespace Sch

variable {X Y : Sch R}

lemma bcMap_injective_ff {i : S →+* T} (hi : i.FaithfullyFlat)
    {b : R →+* T} (w : i.comp a = b) :
    Function.Injective (fun u : X.bc a ⟶ Y.bc a => u.bcMap i w) := by
  subst b
  exact bc_injective_ff hi

lemma bcMap_assoc {f : S →+* T} {g : S →+* U} (i : T →+* U) (w : i.comp f = g)
    (u : (X.bc a).bc f ⟶ (Y.bc a).bc f) :
    u.bcMap i w = NatHom.bcMap (X := X) (Y := Y) (f := f.comp a) (g := g.comp a)
      u i (by rw [← w]; rfl) := by
  subst g; rfl

section

variable [Algebra R K] [Algebra R L]

omit [Algebra K L] in
lemma mapOver_injective (i : K →ₐ[R] L) :
    Function.Injective (fun u : X.HomOver Y K => u.mapOver i) :=
  bcMap_injective_ff (ff_field _) i.comp_algebraMap

variable [IsScalarTower R K L]

lemma extendOver_injective :
    Function.Injective (fun u : X.HomOver Y K => u.extendOver L) :=
  mapOver_injective _

end

lemma hom_descent_bcMap [IsGalois K L]
    {f : R →+* K} {g : R →+* L} (w : (algebraMap K L).comp f = g)
    (u : X.bc g ⟶ Y.bc g) (h : ∀ σ : Gal(L/K), ∀ e, u.bcMap σ.toRingEquiv.toRingHom e = u) :
    ∃ v : X.bc f ⟶ Y.bc f, v.bcMap _ w = u := by
  subst g
  refine hom_descent (X := X.bc f) (Y := Y.bc f) u (fun σ => ?_)
  exact (bcMap_assoc (a := f) _ σ.toAlgHom.comp_algebraMap u).trans (h σ _)

lemma hom_descent_extendOver (K : Type) [Field K] [Algebra R K] [Algebra R L] [Algebra K L]
    [IsScalarTower R K L] [IsGalois K L] (u : X.HomOver Y L)
    (h : ∀ σ : Gal(L/K), u.gal (σ.restrictScalars R) = u) :
    ∃ v : X.HomOver Y K, v.extendOver L = u :=
  hom_descent_bcMap (IsScalarTower.toAlgHom R K L).comp_algebraMap u (fun σ _ => h σ)

end Sch

namespace GS

variable {X Y : GS R}

lemma bcMap_injective_ff {i : S →+* T} (hi : i.FaithfullyFlat)
    {b : R →+* T} (w : i.comp a = b) :
    Function.Injective (fun u : X.bc a ⟶ Y.bc a => u.bcMap i w) := by
  subst b
  exact bc_injective_ff hi

lemma bcMap_assoc {f : S →+* T} {g : S →+* U} (i : T →+* U) (w : i.comp f = g)
    (u : (X.bc a).bc f ⟶ (Y.bc a).bc f) :
    u.bcMap i w = NatHom.bcMap (X := X) (Y := Y) (f := f.comp a) (g := g.comp a)
      u i (by rw [← w]; rfl) := by
  subst g; rfl

section

variable [Algebra R K] [Algebra R L]

omit [Algebra K L] in
lemma mapOver_injective (i : K →ₐ[R] L) :
    Function.Injective (fun u : X.HomOver Y K => u.mapOver i) :=
  bcMap_injective_ff (ff_field _) i.comp_algebraMap

variable [IsScalarTower R K L]

lemma extendOver_injective :
    Function.Injective (fun u : X.HomOver Y K => u.extendOver L) :=
  mapOver_injective _

end

lemma hom_descent_bcMap [IsGalois K L]
    {f : R →+* K} {g : R →+* L} (w : (algebraMap K L).comp f = g)
    (u : X.bc g ⟶ Y.bc g) (h : ∀ σ : Gal(L/K), ∀ e, u.bcMap σ.toRingEquiv.toRingHom e = u) :
    ∃ v : X.bc f ⟶ Y.bc f, v.bcMap _ w = u := by
  subst g
  refine hom_descent (X := X.bc f) (Y := Y.bc f) u (fun σ => ?_)
  exact (bcMap_assoc (a := f) _ σ.toAlgHom.comp_algebraMap u).trans (h σ _)

lemma hom_descent_extendOver (K : Type) [Field K] [Algebra R K] [Algebra R L] [Algebra K L]
    [IsScalarTower R K L] [IsGalois K L] (u : X.HomOver Y L)
    (h : ∀ σ : Gal(L/K), u.gal (σ.restrictScalars R) = u) :
    ∃ v : X.HomOver Y K, v.extendOver L = u :=
  hom_descent_bcMap (IsScalarTower.toAlgHom R K L).comp_algebraMap u (fun σ _ => h σ)

end GS

end BSD.Common

end OAI.NumberTheory.BirchSwinnertonDyer
