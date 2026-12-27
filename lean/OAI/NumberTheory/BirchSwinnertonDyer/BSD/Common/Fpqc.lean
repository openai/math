module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.DescentProps
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Sch.GeoCharts
public import Mathlib.AlgebraicGeometry.Sites.Fpqc

/-!
# Descent of points and local epimorphisms
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open AlgebraicGeometry CategoryTheory Limits

namespace BSD.Common

variable {R S T U : Type} [CommRing R] [CommRing S] [CommRing T] [CommRing U]

open scoped TensorProduct

lemma ff_id (R : Type) [CommRing R] : (RingHom.id R).FaithfullyFlat :=
  .of_bijective Function.bijective_id

lemma ff_comp {i : R →+* S} {j : S →+* T} (hi : i.FaithfullyFlat) (hj : j.FaithfullyFlat) :
    (j.comp i).FaithfullyFlat :=
  RingHom.FaithfullyFlat.stableUnderComposition i j hi hj

/-- A faithfully flat map admits cobase change along any other map. -/
lemma ff_square {b : R →+* T} (hb : b.FaithfullyFlat) (a : R →+* S) :
    ∃ (U : Type) (_ : CommRing U) (i : S →+* U) (j : T →+* U),
      i.FaithfullyFlat ∧ i.comp a = j.comp b := by
  algebraize [a,b]
  refine ⟨_,_,algebraMap S (S ⊗[R] T), Algebra.TensorProduct.includeRight.toRingHom,
    RingHom.faithfullyFlat_algebraMap_iff.mpr inferInstance, ?_⟩
  exact ((IsScalarTower.algebraMap_eq R S (S ⊗[R] T)).symm.trans
    Algebra.TensorProduct.includeRight.comp_algebraMap.symm)

lemma fpqc_effectiveEpi {X Y : Scheme.{0}} {u : X ⟶ Y} (h : fpqcMap u) :
    EffectiveEpi u := by
  obtain ⟨⟨_,_⟩,_⟩ := h
  infer_instance

namespace Sch

variable {X Y Z : Sch R} {f : R →+* S} {g : R →+* T}

lemma map_injective_ff (X : Sch R) {i : S →+* T} (hi : i.FaithfullyFlat) (w : i.comp f = g) :
    Function.Injective (X.map i w) := by
  have := fpqc_effectiveEpi ((fpqc_spMap_iff i).mpr hi)
  intro x y h

  apply X.probe_injective
  rw [← cancel_epi (spMap i), ← probe_map i w, ← probe_map i w, h]

set_option backward.isDefEq.respectTransparency false in
lemma descend_ff {i : S →+* T} (hi : i.FaithfullyFlat) (w : i.comp f = g) (x : X.pt g)
    (h : ∀ {U} [CommRing U] {k : R →+* U} (a b : T →+* U)
      (ha : a.comp g = k) (hb : b.comp g = k),
        a.comp i = b.comp i → X.map a ha x = X.map b hb x) :
    ∃ y, X.map i w y = x := by
  have := fpqc_effectiveEpi ((fpqc_spMap_iff i).mpr hi)
  have aux {W : Scheme.{0}} (u v : W ⟶ Spec (.of T)) (e : u ≫ spMap i = v ≫ spMap i) :
      u ≫ X.probe x = v ≫ X.probe x := by
    apply AffineDensity.ext
    intro U p
    obtain ⟨a,ha⟩ : ∃ a, spMap a = p ≫ u := ⟨_, spMap_spPreimage _⟩
    obtain ⟨b,hb⟩ : ∃ b, spMap b = p ≫ v := ⟨_, spMap_spPreimage _⟩
    have E : a.comp i = b.comp i := spMap_injective (by
      rw [spMap_comp, spMap_comp, ha, hb, Category.assoc, Category.assoc, e])
    have E' : a.comp g = b.comp g := by rw [← w, ← RingHom.comp_assoc, E]; rfl
    rw [← Category.assoc, ← Category.assoc p, ← ha, ← hb, ← probe_map a E',
      ← probe_map b rfl, h a b E' rfl E]
  let d := EffectiveEpi.desc (spMap i) (X.probe x) aux

  have fac : spMap i ≫ d = X.probe x := EffectiveEpi.fac _ _ _
  have over : d ≫ X.scheme.hom = spMap f := by
    rw [← cancel_epi (spMap i), ← Category.assoc, fac, probe_over, ← spMap_comp, w]
  obtain ⟨y, hy⟩ := exists_probe_of_over _ over
  exact ⟨y,X.probe_injective (by rw [probe_map, hy, fac])⟩

/-- The graph of a partially specified morphism. -/
structure PartialGraph (X Y : Sch R) where
  rel {S : Type} [CommRing S] (f : R →+* S) : X.pt f → Y.pt f → Prop
  uniq {S : Type} [CommRing S] {f : R →+* S} {x : X.pt f} {y z : Y.pt f}
    (h : rel f x y) (k : rel f x z) : y = z
  map {S T : Type} [CommRing S] [CommRing T] {f : R →+* S} {g : R →+* T}
    (i : S →+* T) (w : i.comp f = g) {x y} (h : rel f x y) :
      rel g (X.map i w x) (Y.map i w y)
  cover {S : Type} [CommRing S] {f : R →+* S} (x : X.pt f) :
    ∃ (T : Type) (_ : CommRing T) (i : S →+* T), i.FaithfullyFlat ∧
      ∃ y, rel (i.comp f) (X.map i rfl x) y

lemma map_square {V : Type} [CommRing V] (X : Sch R) {k : R →+* U} {l : R →+* V}
    {i : S →+* T} {j : S →+* U} {a : T →+* V} {b : U →+* V}
    {hi : i.comp f = g} {hj : j.comp f = k} {ha : a.comp g = l} {hb : b.comp k = l}
    (e : a.comp i = b.comp j) (x : X.pt f) :
    X.map a ha (X.map i hi x) = X.map b hb (X.map j hj x) := by
  rw [map_map, map_map]; exact X.map_congr e _

namespace PartialGraph

variable (G : PartialGraph X Y)

/-- Characterize the extended value at a point. -/
def value (x : X.pt f) (y : Y.pt f) : Prop :=
  ∀ {T} [CommRing T] {g : R →+* T} (i : S →+* T) (w : i.comp f = g) {z},
    G.rel g (X.map i w x) z → Y.map i w y = z

lemma value_unique {x : X.pt f} {y z : Y.pt f} (hy : G.value x y) (hz : G.value x z) :
    y = z := by
  obtain ⟨T,_,i,hi,t,ht⟩ := G.cover x
  exact Y.map_injective_ff hi rfl ((hy i rfl ht).trans (hz i rfl ht).symm)

lemma value_map {x : X.pt f} {y : Y.pt f} (h : G.value x y) (i : S →+* T) (w : i.comp f = g) :
    G.value (X.map i w x) (Y.map i w y) := by
  intro U _ k j w' z e
  rw [map_map] at e ⊢
  exact h _ _ e

lemma value_of_rel {x : X.pt f} {y : Y.pt f} (h : G.rel f x y) :
    G.value x y := by
  intro _ _ _ i w _ k
  exact G.uniq (G.map i w h) k

lemma value_exists (x : X.pt f) : ∃ y, G.value x y := by
  obtain ⟨T,_,i,hi,t,ht⟩ := G.cover x
  obtain ⟨y,rfl⟩ := descend_ff (f := f) hi rfl t (by
    intro U _ k a b ha hb e
    apply G.uniq (G.map a ha ht)
    have eq : X.map a ha (X.map i rfl x) = X.map b hb (X.map i rfl x) := by
      rw [map_map, map_map]; exact X.map_congr e _
    rw [eq]; exact G.map b hb ht)
  refine ⟨y,?_⟩
  intro U _ g j w z k

  obtain ⟨V,_,a,b,ha,e⟩ := ff_square hi j
  have w' : b.comp (i.comp f) = a.comp g := by rw [← RingHom.comp_assoc, ← e, ← w]; rfl
  apply Y.map_injective_ff (g := a.comp g) ha rfl
  refine G.uniq ?_ (G.map a rfl k)
  rw [X.map_square (hj := rfl) (hb := w') e, Y.map_square (hj := rfl) (hb := w') e]
  exact G.map b w' ht

def hom : X ⟶ Y where
  app _ x := (G.value_exists x).choose
  naturality i w x :=
    G.value_unique (G.value_exists _).choose_spec
      (G.value_map (G.value_exists x).choose_spec i w)

lemma hom_app {x : X.pt f} {y : Y.pt f} (h : G.rel f x y) :
    G.hom.app f x = y :=
  G.value_unique (G.value_exists x).choose_spec (G.value_of_rel h)

end PartialGraph

/-- Surjective locally for faithfully flat extensions. -/
def FpqcEpi (u : X ⟶ Y) : Prop :=
  ∀ {S} [CommRing S] {f : R →+* S} (y : Y.pt f),
    ∃ (T : Type) (_ : CommRing T) (i : S →+* T), i.FaithfullyFlat ∧
      ∃ x, u.app (i.comp f) x = Y.map i rfl y

namespace FpqcEpi

variable {u : X ⟶ Y}

lemma of_surjective
    (h : ∀ {S} [CommRing S] (f : R →+* S), Function.Surjective (u.app f)) : FpqcEpi u :=
  fun {S} _ _ _ => ⟨_,_,_,ff_id S,h _ _⟩

lemma comp (hu : FpqcEpi u) {v : Y ⟶ Z} (hv : FpqcEpi v) : FpqcEpi (u ≫ v) := by
  intro S _ f z
  obtain ⟨T,_,i,hi,y,hy⟩ := hv z
  obtain ⟨U,_,j,hj,x,hx⟩ := hu y
  refine ⟨_,_,_,ff_comp hi hj,x,?_⟩
  change (u ≫ v).app (j.comp (i.comp f)) x = _
  rw [comp_app, hx, v.naturality, hy, map_map]

lemma bc (h : FpqcEpi u) (a : R →+* S) : FpqcEpi (u.bc a) :=
  fun {_} _ {f} x => h (f := f.comp a) x

lemma pullback (h : FpqcEpi u) {W : Sch R} {v : Z ⟶ Y} {p : W ⟶ X} {q : W ⟶ Z}
    (sq : PtPullback p q u v) : FpqcEpi q := by
  intro S _ f z
  obtain ⟨T,_,i,hi,x,e⟩ := h (v.app f z)
  rw [← v.naturality] at e
  obtain ⟨w,-,hw⟩ := sq.lift _ _ e
  exact ⟨_,_,_,hi,w,hw⟩

lemma pair (h : FpqcEpi u) (y z : Y.pt f) :
    ∃ (T : Type) (_ : CommRing T) (i : S →+* T), i.FaithfullyFlat ∧
      ∃ x w : X.pt (i.comp f), u.app _ x = Y.map i rfl y ∧ u.app _ w = Y.map i rfl z := by
  obtain ⟨T,_,i,hi,x,e⟩ := h y
  obtain ⟨U,_,j,hj,w,k⟩ := h (Y.map (g := i.comp f) i rfl z)
  rw [map_map] at k
  exact ⟨_,_,_,ff_comp hi hj,X.map j rfl x,w,
    by rw [u.naturality, e, map_map], k⟩

lemma epi (h : FpqcEpi u) : Epi u where
  left_cancellation {Z} p q e := by
    ext S _ f y
    obtain ⟨T,_,i,hi,x,k⟩ := h y
    apply Z.map_injective_ff hi (g := i.comp f) rfl
    rw [← p.naturality, ← q.naturality, ← k]
    exact congr($(e).app _ x)

lemma desc (h : FpqcEpi u) (p : X ⟶ Z)
    (hp : ∀ {S} [CommRing S] (f : R →+* S) (x y : X.pt f),
      u.app f x = u.app f y → p.app f x = p.app f y) :
    ∃ v, u ≫ v = p := by

  let G : PartialGraph Y Z :=
    { rel := fun f y z => ∃ x, u.app f x = y ∧ p.app f x = z
      uniq := by
        rintro _ _ _ _ _ _ ⟨x,rfl,rfl⟩ ⟨w,e,rfl⟩
        exact hp _ x w e.symm
      map := by
        rintro _ _ _ _ _ _ i w _ _ ⟨x,rfl,rfl⟩
        exact ⟨_,u.naturality i w x,p.naturality i w x⟩
      cover := by
        intro _ _ _ y
        obtain ⟨_,_,_,hi,x,e⟩ := h y
        exact ⟨_,_,_,hi,_,x,e,rfl⟩ }
  exact ⟨G.hom, hom_ext (fun _ x => G.hom_app ⟨x,rfl,rfl⟩)⟩

lemma isIso_of_mono (h : FpqcEpi u) [Mono u] : IsIso u := by
  obtain ⟨v,e⟩ := h.desc (𝟙 X) (fun f _ _ k => (mono_iff_app u).mp inferInstance f k)
  have := h.epi
  exact ⟨v,e,by rw [← cancel_epi u, ← Category.assoc, e, Category.id_comp, Category.comp_id]⟩

end FpqcEpi

lemma bc_injective_ff {a : R →+* S} (ha : a.FaithfullyFlat) :
    Function.Injective (fun u : X ⟶ Y => u.bc a) := by
  have := fpqc_effectiveEpi (X.fpqc_bcProj ha)
  intro u v e
  apply (toOver R).map_injective
  ext1
  change u.scheme.left = v.scheme.left
  change u.bc a = v.bc a at e
  rw [← cancel_epi (X.bcProj a), ← bcProj_naturality, ← bcProj_naturality, e]

end Sch

namespace GS

variable {X Y Z : GS R} {f : R →+* S} {g : R →+* T}

lemma map_injective_ff (X : GS R) {i : S →+* T} (hi : i.FaithfullyFlat) (w : i.comp f = g) :
    Function.Injective (X.map i w) :=
  X.space.map_injective_ff hi w

lemma bc_injective_ff {a : R →+* S} (ha : a.FaithfullyFlat) :
    Function.Injective (fun u : X ⟶ Y => u.bc a) :=
  fun _ _ e => (forgetSpace R).map_injective
    (Sch.bc_injective_ff ha (congrArg (forgetSpace S).map e))

abbrev spaceApp (v : X.space ⟶ Y.space) (f : R →+* S) : X.pt f → Y.pt f := v.app f

lemma spaceApp_nat (v : X.space ⟶ Y.space) (i : S →+* T) (w : i.comp f = g) (x : X.pt f) :
    spaceApp v g (X.map i w x) = Y.map i w (spaceApp v f x) :=
  v.naturality i w x

@[instance_reducible]
def homOfAdd (v : X.space ⟶ Y.space) (h : ∀ {S} [CommRing S] (f : R →+* S)
    (x y : X.pt f), spaceApp v f (x+y) = spaceApp v f x + spaceApp v f y) : X ⟶ Y where
  app f := AddMonoidHom.mk' _ (h f)
  naturality i w x := v.naturality i w x

abbrev FpqcEpi (u : X ⟶ Y) := Sch.FpqcEpi u.space

variable {u : X ⟶ Y}

lemma FpqcEpi.epi (h : FpqcEpi u) : Epi u where
  left_cancellation _ _ e := by
    have := Sch.FpqcEpi.epi h
    exact (forgetSpace R).map_injective ((cancel_epi u.space).mp (congrArg (forgetSpace R).map e))

lemma FpqcEpi.desc (h : FpqcEpi u) (p : X ⟶ Z)
    (hp : ∀ {S} [CommRing S] (f : R →+* S) (x y : X.pt f),
      u.app f x = u.app f y → p.app f x = p.app f y) :
    ∃ v, u ≫ v = p := by
  obtain ⟨v,e⟩ := Sch.FpqcEpi.desc h p.space hp
  refine ⟨homOfAdd v ?_, (forgetSpace R).map_injective e⟩
  have fac {T} [CommRing T] (g : R →+* T) (z : X.pt g) :
      spaceApp v g (u.app g z) = p.app g z :=
    congr($(e).app g z)
  intro S _ f x y
  obtain ⟨T,_,i,hi,z,w,hz,hw⟩ := h.pair x y
  apply Z.map_injective_ff hi (g := i.comp f) rfl
  change u.app _ z = Y.map i rfl x at hz
  change u.app _ w = Y.map i rfl y at hw
  rw [map_add, ← spaceApp_nat, ← spaceApp_nat, ← spaceApp_nat, map_add, ← hz, ← hw,
    ← map_add, fac, fac, fac, map_add]

end GS

end BSD.Common

end OAI.NumberTheory.BirchSwinnertonDyer
