module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.StrictLocal.Strict
public import Mathlib.Algebra.Category.CommAlgCat.Basic

import Mathlib.RingTheory.Unramified.LocalStructure
import Mathlib.CategoryTheory.Presentable.Directed
import OAI.NumberTheory.Langlands.AG.AlgebraColim.Algebra

/-!
# Existence of the strict localization as a directed limit

We only ask for some directed limit of pointed étale algebras whose limit
is strictly local, with compatible closed point. This already suffices
for the usual universal property (using étale lifting).

Take the colimit in `CommAlgCat` over a small filtered category `Chart`
of standard étale neighborhoods. Inverting denominators and taking
étale extensions can be refined in `Chart`; thus the limit inverts
and solves. For a preorder index use a final functor; this also lets
us jointly hit all coefficients at a finite stage.
-/

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.StrictLocal

open NumberTheory.Langlands

open CategoryTheory CategoryTheory.Limits
open Polynomial IsLocalRing

variable (R K : Type) [CommRing R] [Field K] [Algebra R K]

/-- A small category of pointed étale charts. -/
structure Chart where
  pair : StandardEtalePair R
  x : pair.Ring →ₐ[R] K

variable {R K}

namespace Chart

abbrev ring (P : Chart R K) := P.pair.Ring

@[ext]
structure Hom (P Q : Chart R K) where
  map : P.ring →ₐ[R] Q.ring
  comm : ∀ a, Q.x (map a) = P.x a

instance : SmallCategory (Chart R K) where
  Hom := Hom
  id _ := ⟨.id _ _, fun _ => rfl⟩
  comp f g := ⟨g.map.comp f.map, fun a => (g.comm _).trans (f.comm a)⟩
  id_comp f := Hom.ext (AlgHom.comp_id f.map)
  comp_id f := Hom.ext (AlgHom.id_comp f.map)
  assoc f g h := Hom.ext (AlgHom.comp_assoc h.map g.map f.map).symm

def hom {P Q : Chart R K} (f : P ⟶ Q) := Hom.map f

lemma comm {P Q : Chart R K} (f : P ⟶ Q) (a) : Q.x (hom f a) = P.x a :=
  Hom.comm f a

variable {B : Type} [CommRing B] [Algebra R B]

lemma refine_standard [Algebra.IsStandardEtale R B] (x : B →ₐ[R] K) :
    ∃ (P : Chart R K) (f : B →ₐ[R] P.ring), ∀ a, P.x (f a) = x a := by
  obtain ⟨p⟩ : Nonempty (StandardEtalePresentation R B) :=
    Algebra.IsStandardEtale.nonempty_standardEtalePresentation
  exact ⟨⟨_, x.comp p.equivRing.symm.toAlgHom⟩, p.equivRing.toAlgHom, fun a =>
    congrArg x (p.equivRing.symm_apply_apply a)⟩

instance : Nonempty (Chart R K) := by
  obtain ⟨P, _⟩ := refine_standard (Algebra.ofId R K)
  exact ⟨P⟩

set_option backward.isDefEq.respectTransparency.types false in
lemma refine_etale [Algebra.Etale R B] (x : B →ₐ[R] K) :
    ∃ (P : Chart R K) (f : B →ₐ[R] P.ring), ∀ a, P.x (f a) = x a := by
  have := RingHom.ker_isPrime x
  obtain ⟨b, hb, h⟩ := Algebra.IsEtaleAt.exists_isStandardEtale (R := R) (RingHom.ker x)
  have g : ∀ y : Submonoid.powers b, IsUnit (x y) := by
    rintro ⟨_, n, rfl⟩
    rw [Subtype.coe_mk, map_pow]
    exact (show x b ≠ 0 from hb).isUnit.pow _
  obtain ⟨P, f, hf⟩ := refine_standard (IsLocalization.liftAlgHom (S := Localization.Away b) g)
  refine ⟨P, f.comp (IsScalarTower.toAlgHom ..), fun a => ?_⟩
  rw [AlgHom.comp_apply, hf, IsScalarTower.toAlgHom_apply, IsLocalization.liftAlgHom_apply]
  exact IsLocalization.lift_eq g _

variable {P Q : Chart R K}

set_option backward.isDefEq.respectTransparency.types false in
lemma make_unit {a : Q.ring} (ha : Q.x a ≠ 0) :
    ∃ (T : Chart R K) (f : Q ⟶ T), IsUnit (hom f a) := by
  let B := Localization.Away a
  have : Algebra.Etale Q.ring B := Algebra.Etale.of_isLocalizationAway a
  have := Algebra.Etale.comp R Q.ring B
  have g : ∀ y : Submonoid.powers a, IsUnit (Q.x y) := by
    rintro ⟨_, n, rfl⟩
    rw [Subtype.coe_mk, map_pow]
    exact ha.isUnit.pow _
  obtain ⟨T, f, hf⟩ := refine_etale (IsLocalization.liftAlgHom (S := B) g)
  refine ⟨T, ⟨f.comp (IsScalarTower.toAlgHom ..), fun a => ?_⟩,
    (IsLocalization.Away.algebraMap_isUnit a (S := B)).map f⟩
  rw [AlgHom.comp_apply, hf, IsScalarTower.toAlgHom_apply, IsLocalization.liftAlgHom_apply]
  exact IsLocalization.lift_eq g _

lemma coeq_aux (p : StandardEtalePair R) {x y : B}
    (hx : p.HasMap x) (hy : p.HasMap y)
    (f : B →ₐ[R] K) (hf : f x = f y) :
    ∃ a : B, f a ≠ 0 ∧ a * (y - x) = 0 := by
  let g := p.f.map (algebraMap R B)
  have hu : IsUnit (g.derivative.eval x) := by
    rw [derivative_map, eval_map]
    exact hx.isUnit_derivative_f p
  obtain ⟨c, hc⟩ := exists_mul_sq_add_linear_part_eq_eval_add g x (y - x)
  have hx : g.eval x = 0 := by rw [eval_map]; exact hx.1
  have hy : g.eval y = 0 := by rw [eval_map]; exact hy.1
  refine ⟨c * (y - x) + g.derivative.eval x, ?_, ?_⟩
  · rw [map_add, map_mul, map_sub, hf, sub_self, mul_zero, zero_add]
    exact (hu.map f).ne_zero
  · rw [add_mul, mul_assoc, ← sq]
    rwa [hx, add_zero, add_sub_cancel, hy] at hc

open Algebra.TensorProduct
open scoped TensorProduct

instance : IsFiltered (Chart R K) where
  cocone_objs P Q := by
    have := Algebra.Etale.comp R P.ring (P.ring ⊗[R] Q.ring)
    obtain ⟨T, f, hf⟩ := refine_etale (lift P.x Q.x (fun _ _ => .all ..))
    refine ⟨T, ⟨f.comp includeLeft, fun a => ?_⟩, ⟨f.comp includeRight, fun a => ?_⟩, trivial⟩
    · rw [AlgHom.comp_apply, hf, includeLeft_apply, lift_tmul, map_one, mul_one]
    · rw [AlgHom.comp_apply, hf, includeRight_apply, lift_tmul, map_one, one_mul]
  cocone_maps {P Q} f g := by
    have hx := P.pair.hasMap_X
    obtain ⟨a, ha, he⟩ := coeq_aux _ (hx.map (hom f)) (hx.map (hom g)) Q.x (by rw [comm, comm])
    obtain ⟨T, h, hu⟩ := make_unit ha
    refine ⟨T, h, Hom.ext (StandardEtalePair.hom_ext ?_)⟩
    have := congrArg (hom h) he
    rw [map_mul, map_zero, hu.mul_right_eq_zero, map_sub, sub_eq_zero] at this
    exact this.symm

end Chart

/-- Étale lifting relative to a chart implies simple root lifting there. -/
lemma root_lift {A S : Type} [CommRing A] [CommRing S]
    (φ : A →+* S) (q : S →+* K)
    (H : ∀ (B : Type) [CommRing B] [Algebra A B] [Algebra.Etale A B]
      (x : B →+* K), (∀ a, x (algebraMap A B a) = q (φ a)) →
      ∃ f : B →+* S, (∀ a, f (algebraMap A B a) = φ a) ∧ ∀ b, q (f b) = x b)
    (p : A[X]) (hp : p.Monic) (z : K)
    (hz : (p.map φ).eval₂ q z = 0)
    (hd : (p.map φ).derivative.eval₂ q z ≠ 0) :
    ∃ s : S, (p.map φ).eval s = 0 ∧ q s = z := by
  let P : StandardEtalePair A := ⟨p, hp, derivative p, 1, 0, 1, by simp⟩
  let : Algebra A K := (q.comp φ).toAlgebra
  let : Algebra A S := φ.toAlgebra
  rw [eval₂_map] at hz
  rw [derivative_map, eval₂_map] at hd
  have h : P.HasMap z := ⟨hz, hd.isUnit⟩
  obtain ⟨f, hf, hf'⟩ := H P.Ring (P.lift z h).toRingHom (fun a => (P.lift z h).commutes a)
  let g : P.Ring →ₐ[A] S := ⟨f, hf⟩
  refine ⟨g P.X, ?_, (hf' P.X).trans (P.lift_X ..)⟩
  rw [eval_map]
  exact (P.hasMap_X.map g).1

variable (R K) in
def diagram : Chart R K ⥤ CommAlgCat R where
  obj P := CommAlgCat.of R P.ring
  map f := CommAlgCat.ofHom (Chart.hom f)
  map_id _ := rfl
  map_comp _ _ := rfl

section

variable (c : Cocone (diagram R K)) (q : c.pt →ₐ[R] K)

def inc (P : Chart R K) : P.ring →ₐ[R] c.pt := (c.ι.app P).hom

variable (hq : ∀ (P : Chart R K) (a), q (inc c P a) = P.x a)
include hq

lemma root_chart (P : Chart R K) (p : P.ring[X]) (hp : p.Monic) (z : K)
    (hz : (p.map (inc c P).toRingHom).eval₂ q.toRingHom z = 0)
    (hd : (p.map (inc c P).toRingHom).derivative.eval₂ q.toRingHom z ≠ 0) :
    ∃ s, (p.map (inc c P).toRingHom).eval s = 0 ∧ q s = z := by
  refine root_lift (inc c P).toRingHom q.toRingHom ?_ p hp z hz hd
  intro B _ _ _ x hx
  have hx' (a) : x (algebraMap P.ring B a) = P.x a := (hx a).trans (hq P a)
  let : Algebra R B := Algebra.compHom B (algebraMap R P.ring)
  have : IsScalarTower R P.ring B := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have := Algebra.Etale.comp R P.ring B
  let y : B →ₐ[R] K := ⟨x, fun a => (hx' (algebraMap R P.ring a)).trans (P.x.commutes a)⟩
  obtain ⟨T, f, hf⟩ := Chart.refine_etale y
  let e : P ⟶ T := ⟨f.comp (IsScalarTower.toAlgHom ..), fun a => (hf _).trans (hx' a)⟩
  exact ⟨((c.ι.app T).hom.comp f).toRingHom,
    fun a => ConcreteCategory.congr_hom (c.w e) a, fun b => (hq _ _).trans (hf b)⟩

lemma unit_chart (P : Chart R K) (a : P.ring) (ha : IsUnit (q (inc c P a))) :
    IsUnit (inc c P a) := by
  rw [hq] at ha
  obtain ⟨T, g, h⟩ := Chart.make_unit ha.ne_zero
  rw [← show inc c T (Chart.hom g a) = inc c P a from ConcreteCategory.congr_hom (c.w g) a]
  exact h.map (c.ι.app T).hom

end

lemma limit_strict [IsSepClosed K] {c : Cocone (diagram R K)}
    (hc : IsColimit c)
    (lift : ∀ s : Finset c.pt, ∃ P, ∀ a ∈ s, ∃ b, inc c P b = a) :
    ∃ (_ : IsLocalRing c.pt) (q : c.pt →ₐ[R] K), StrictLocal c.pt ∧ IsLocalHom q.toRingHom := by
  let d : Cocone (diagram R K) := {
    pt := CommAlgCat.of R K
    ι := {
      app := fun P => CommAlgCat.ofHom P.x
      naturality := by
        intro P Q f
        ext a
        exact Chart.comm f a } }
  let q : c.pt →ₐ[R] K := (hc.desc d).hom
  have hq (P) (a) : q (inc c P a) = P.x a :=
    ConcreteCategory.congr_hom (hc.fac d P) a
  have : IsLocalHom q.toRingHom := by
    constructor
    intro a
    obtain ⟨P, hP⟩ := lift {a}
    obtain ⟨b, rfl⟩ := hP a (Finset.mem_singleton_self a)
    exact unit_chart c q hq P b
  have := RingHom.domain_isLocalRing q.toRingHom
  refine ⟨this, q, of_solves q.toRingHom ?_, inferInstance⟩
  intro p hp z
  obtain ⟨P, hP⟩ := lift p.coeffs
  have hu : p ∈ lifts (inc c P).toRingHom :=
    (lifts_iff_coeffs_subset_range p).mpr fun a ha => hP a ha
  obtain ⟨p, rfl, -, hp⟩ := lifts_and_natDegree_eq_and_monic hu hp
  exact root_chart c q hq P p hp z

variable (R K) in
/-- There is a directed limit of étale R-algebras that is strictly
Henselian local, with a local extension of the given R-point in K. -/
public theorem exists_system [IsSepClosed K] :
    ∃ (ι : Type) (_ : Preorder ι) (_ : Nonempty ι) (_ : IsDirectedOrder ι)
      (A : ι ⥤ CommAlgCat.{0} R) (c : Cocone A) (_ : IsColimit c)
      (_ : IsLocalRing c.pt) (q : c.pt →ₐ[R] K),
      (∀ i, Algebra.Etale R (A.obj i)) ∧ StrictLocal c.pt ∧ IsLocalHom q.toRingHom := by
  obtain ⟨ι, _, _, _, F, _⟩ := IsFiltered.exists_directed (Chart R K)
  let c := colimit.cocone (diagram R K)
  let hc := colimit.isColimit (diagram R K)
  let h := (Functor.Final.isColimitWhiskerEquiv F c).symm hc
  have lift (s : Finset c.pt) : ∃ P, ∀ a ∈ s, ∃ b, inc c P b = a := by
    obtain ⟨i⟩ := (inferInstance : Nonempty ι)
    obtain ⟨j, _, y, e⟩ := AG.AlgebraColim.lift_family h i (fun x : s => x.val)
    exact ⟨F.obj j, fun a ha => ⟨y ⟨a, ha⟩, e ⟨a, ha⟩⟩⟩
  obtain ⟨hl, q, hs, hq⟩ := limit_strict hc lift
  exact ⟨ι, _, inferInstance, inferInstance, _, _, h, hl, q,
    fun i => inferInstanceAs (Algebra.Etale R (F.obj i).ring), hs, hq⟩

end OAI.AlgebraicGeometry.Langlands.EtaleTheory.StrictLocal
