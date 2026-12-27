module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Dimension
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Properties
import Mathlib.AlgebraicGeometry.Morphisms.FlatMono

/-!
# Rays

Projective space with its affine charts for (also relative) linear forms.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Wlt
open AlgebraicGeometry CategoryTheory
variable {X Y Z : Land} {f : X ⟶ Y}

private lemma mono_criterion (hf : Ft f)
    (ext : ∀ {R : Type} [CommRing R] [IsNoetherianRing R] [Countable R] (a b : spec R ⟶ X),
      a ≫ f = b ≫ f → a = b) : Mono f.scm := by
  obtain ⟨P,a,b,pb⟩ := hf.pb f
  suffices e : a.scm = b.scm by
    constructor
    intro W g h w
    obtain ⟨_,rfl,rfl⟩ := pb.scm.exists_lift g h w
    rw [e]
  apply P.scm.affineCover.hom_ext
  intro i
  let U := P.over (P.scm.affineCover.f i)
  let u : U ⟶ P := Land.arrow (P.scm.affineCover.f i)
  obtain ⟨R,_,_,_,v,hv⟩ := U.exists_fromSpec (show IsAffine (P.scm.affineCover.X i) by infer_instance)
  have e := ext (v ≫ u ≫ a) (v ≫ u ≫ b) (by simp [Category.assoc,pb.w])
  have := congrArg Land.Arrow.scm ((cancel_epi _).mp e)
  simpa [u] using this

private lemma iso_aux {A B : Scheme.{0}} (p : A ⟶ B) [Mono p] (x : A)
    (s : Spec (B.presheaf.stalk (p x)) ⟶ A)
    (e : s ≫ p = B.fromSpecStalk (p x)) :
    IsIso (p.stalkMap x) := by
  let m := p.stalkMap x
  have eq : Spec.map m ≫ s = A.fromSpecStalk x := by
    apply (cancel_mono p).mp
    rw [Category.assoc,e,Scheme.SpecMap_stalkMap_fromSpecStalk]
  have xs : s (IsLocalRing.closedPoint _) = x := by
    simpa using congrArg (fun t => t (IsLocalRing.closedPoint _)) eq
  obtain ⟨v,w⟩ : ∃ v : A.presheaf.stalk x ⟶ B.presheaf.stalk (p x),
      Spec.map v ≫ A.fromSpecStalk x = s := by
    suffices ∀ y : A, s (IsLocalRing.closedPoint _) = y →
        ∃ v : A.presheaf.stalk y ⟶ _, Spec.map v ≫ A.fromSpecStalk y = s from this x xs
    rintro _ rfl
    exact ⟨_,Scheme.Spec_stalkClosedPointTo_fromSpecStalk s⟩
  refine ⟨v, Spec.map_injective ?_, Spec.map_injective ?_⟩
  · apply (cancel_mono (B.fromSpecStalk (p x))).mp
    rw [Spec.map_comp, Category.assoc, Scheme.SpecMap_stalkMap_fromSpecStalk,
      ← Category.assoc,w,e,Spec.map_id,Category.id_comp]
  · apply (cancel_mono (A.fromSpecStalk x)).mp
    rw [Spec.map_comp, Category.assoc,w,eq,Spec.map_id,Category.id_comp]

private lemma op_criterion (hf : Ft f)
    (ext : ∀ {R : Type} [CommRing R] [IsNoetherianRing R] [Countable R] (a b : spec R ⟶ X),
      a ≫ f = b ≫ f → a = b)
    (lift : ∀ {R S : Type} [CommRing R] [IsNoetherianRing R] [Countable R] [IsLocalRing R]
      [CommRing S] [IsNoetherianRing S] [Countable S] [IsLocalRing S]
      (i : R →+* S) [IsLocalHom i] (x : spec S ⟶ X) (y : spec R ⟶ Y),
      x ≫ f = specMap i ≫ y → ∃ t : spec R ⟶ X, t ≫ f = y) : Op f := by
  have := mono_criterion hf ext
  have : Flat f.scm := by
    refine Flat.of_stalkMap _ fun x => ?_
    obtain ⟨s,w⟩ := lift (f.scm.stalkMap x).hom (Land.arrow (X.scm.fromSpecStalk x))
      (Land.arrow (Y.scm.fromSpecStalk (f.scm x))) (Land.arrow_ext (by
        simp only [Land.comp_scm,Land.arrow_scm,specMap_scm]
        exact (Scheme.SpecMap_stalkMap_fromSpecStalk f.scm).symm))
    have := iso_aux f.scm x s.scm (by rw [← Land.comp_scm,w,Land.arrow_scm])
    exact RingHom.Flat.of_bijective (ConcreteCategory.bijective_of_isIso _)
  exact IsOpenImmersion.of_flat_of_mono f.scm

public structure Ray (I : Type) (f : X ⟶ Y) where
  proper : Proper f
  good : ∀ {R : Type} [CommRing R] [IsNoetherianRing R] [Countable R],
    (spec R ⟶ X) → (I → R) → Prop
  pull {R : Type} [CommRing R] [IsNoetherianRing R] [Countable R]
    {S : Type} [CommRing S] [IsNoetherianRing S] [Countable S]
    {x : spec R ⟶ X} {c} : good x c → (g : spec S ⟶ spec R) →
    good (g ≫ x) (fun i => g.ring (c i))
  scale {R : Type} [CommRing R] [IsNoetherianRing R] [Countable R]
    {x : spec R ⟶ X} {c} : good x c → (u : Rˣ) → good x (fun i => ↑u * c i)
  propn {R : Type} [CommRing R] [IsNoetherianRing R] [Countable R]
    {x : spec R ⟶ X} {c d} : good x c → good x d →
    ∃ u : Rˣ, ∀ i, c i = ↑u * d i
  coords {R : Type} [CommRing R] [IsNoetherianRing R] [Countable R]
    [IsLocalRing R] (x : spec R ⟶ X) : ∃ c, good x c ∧ ∃ i, c i = 1
  ext {R : Type} [CommRing R] [IsNoetherianRing R] [Countable R]
    {x y : spec R ⟶ X} : x ≫ f = y ≫ f → {c : I → R} → good x c → good y c → x = y
  realize {R : Type} [CommRing R] [IsNoetherianRing R] [Countable R]
    (y : spec R ⟶ Y) (c : I → R) : Ideal.span (Set.range c) = ⊤ →
    ∃ x : spec R ⟶ X, x ≫ f = y ∧ good x c

variable {I : Type}

namespace Ray

@[expose] public def bc {P} (r : Ray I f) {a : P ⟶ X} {b : P ⟶ Z} {g : Z ⟶ Y}
    (pb : PB a b f g) : Ray I b where
  proper := r.proper.bc pb
  good x := r.good (x ≫ a)
  pull h i := by rw [Category.assoc]; exact r.pull h i
  scale := r.scale
  propn := r.propn
  coords x := r.coords _
  ext := by
    intro R _ _ _ x y e c hc hd
    refine pb.hom_ext (r.ext ?_ hc hd) e
    rw [Category.assoc,Category.assoc,pb.w,←Category.assoc, e,Category.assoc]
  realize y c h := by
    obtain ⟨x,w,hx⟩ := r.realize (y ≫ g) c h
    obtain ⟨t,rfl,rfl⟩ := pb.exists_lift x y w
    exact ⟨t,rfl,hx⟩

open Common

private lemma propn_aux {R : Type} [CommRing R] {x : PS.Point I R}
    {c d} (hc : x.Coords c) (hd : x.Coords d) :
    ∃ u : Rˣ, ∀ i, c i = ↑u * d i := by
  obtain ⟨e,he⟩ := hc
  obtain ⟨g,hg⟩ := hd
  change _ ≃ₗ[R] R at e g
  let t := g.symm.trans e
  have eq (a) : t a = t 1 * a := by
    rw [mul_comm]
    simpa using t.map_smul a 1
  obtain ⟨a,w⟩ := t.surjective 1
  have u : IsUnit (t 1) := IsUnit.of_mul_eq_one _ ((eq a).symm.trans w)
  refine ⟨u.unit, fun i => ?_⟩
  rw [u.unit_spec, ←eq, ←he, ←hg, LinearEquiv.trans_apply]
  exact congrArg e (g.symm_apply_apply _).symm

private lemma absolute (I : Type) [Finite I] :
    ∃ (X : Land), Nonempty (Ray I X.endpt) := by
  let T := PS ℤ I
  let X := (spec ℤ).over T.scheme.hom
  refine ⟨X, ⟨{
    proper := ?_
    good := fun {R} _ _ _ x c => ∃ p : PS.Point I R,
      T.probe (f := Int.castRingHom R) p = x.scm ∧ p.Coords c
    pull := ?_
    scale := ?_
    propn := ?_
    coords := ?_
    ext := ?_
    realize := ?_ }⟩⟩
  · rw [Subsingleton.elim X.endpt (Land.arrow T.scheme.hom)]
    unfold Proper; rw [Land.arrow_scm]; infer_instance
  · rintro R _ _ _ S _ _ _ x c ⟨p,w,h⟩ g
    refine ⟨_, ?_, h.map g.ring⟩
    rw [Land.comp_scm, ← w]
    have e : g.scm = spMap g.ring := by
      rw [show spMap g.ring = (specMap g.ring).scm from (specMap_scm _).symm,specMap_of_ring]
    rw [e]
    exact Sch.probe_map g.ring (Subsingleton.elim ..) _
  · rintro R _ _ _ x c ⟨p,w,e,h⟩ u
    refine ⟨p,w,e.trans (.smulOfUnit u), fun i => ?_⟩
    rw [LinearEquiv.trans_apply,h]; rfl
  · rintro R _ _ _ x c d ⟨p,w,h⟩ ⟨q,w',h'⟩
    obtain rfl := T.probe_injective (w.trans w'.symm)
    exact propn_aux h h'
  · intro R _ _ _ _ x
    obtain ⟨f,p,w⟩ := Sch.exists_probe (X := T) x.scm
    obtain rfl := Subsingleton.elim f (Int.castRingHom R)
    obtain ⟨i,h⟩ := PS.Point.exists_inChart p
    exact ⟨_,⟨p,w,h.coords⟩,i,h.self⟩
  · rintro R _ _ _ x y - c ⟨p,w,h⟩ ⟨q,w',h'⟩
    exact Land.arrow_ext (by rw [← w, ← w', h.unique h'])
  · intro R _ _ _ y c hc
    exact ⟨Land.arrow _, Subsingleton.elim .., _, (Land.arrow_scm (X := spec R) (Y := X) _).symm,
      PS.Point.coords_mkPts c hc⟩

public lemma exists_ray (I : Type) [Finite I] (Y : Land) :
    ∃ (X : Land) (f : X ⟶ Y), Nonempty (Ray I f) := by
  obtain ⟨X,⟨r⟩⟩ := absolute I
  obtain ⟨P,a,b,pb⟩ := r.proper.ft.pb Y.endpt
  exact ⟨P,b,⟨r.bc pb⟩⟩

variable [Fintype I] {r : Ray I f} {a : I → Y.Sec}

private lemma realize_affine (r : Ray I f) (g : Z ⟶ Y) (aff : IsAffine Z.scm)
    (c : I → Z.Sec) (h : ∑ k, g.res (a k) * c k = 1) :
    ∃ j : Z ⟶ X, j ≫ f = g ∧
      ∀ {R : Type} [CommRing R] [IsNoetherianRing R] [Countable R] (z : spec R ⟶ Z),
        r.good (z ≫ j) (fun k => z.eval (c k)) := by
  obtain ⟨R,_,_,_,e,_⟩ := Z.exists_fromSpec aff
  obtain ⟨x,w,hx⟩ := r.realize (e ≫ g) (fun k => e.eval (c k)) (by
    have := congrArg e.eval h
    simp only [map_one,map_sum,map_mul] at this
    rw [Ideal.eq_top_iff_one,← this]
    exact Submodule.sum_mem _ (fun k _ => Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨k,rfl⟩)))
  refine ⟨inv e ≫ x, by simp [Category.assoc,w], ?_⟩
  intro S _ _ _ z
  have p := r.pull hx (z ≫ inv e)
  simpa [← Land.eval_comp, Category.assoc] using p

variable {J : Type} [Finite J]

private structure Window (r : Ray I f) (a : I → Y.Sec) (i : I)
    (e : J ≃ {k // k ≠ i}) (j : affine J Y ⟶ X) : Prop where
  one : a i = 1
  w : j ≫ f = axis _ _
  pts {R : Type} [CommRing R] [IsNoetherianRing R] [Countable R]
    (x : spec R ⟶ affine J Y) :
    ∃ c, r.good (x ≫ j) c ∧ ∑ k, (x ≫ j ≫ f).eval (a k) * c k = 1 ∧
      ∀ k, c (e k) = x.eval (spot _ _ k)

private lemma make (r : Ray I f) (aff : IsAffine Y.scm) (i : I) (hi : a i = 1)
    (e : J ≃ {k // k ≠ i}) :
    ∃ (j : affine J Y ⟶ X) (c : I → (affine J Y).Sec),
      Window r a i e j ∧ ∑ k, (axis J Y).res (a k) * c k = 1 ∧
      (∀ k, c (e k) = spot _ _ k) ∧
      ∀ x : (affine J Y).Pt, r.good (j x).asArrow (fun k => x.eval (c k)) := by
  obtain ⟨c,hc,h⟩ := solve i (a := fun k => (axis J Y).res (a k)) (by simp [hi])
    1 (fun k => spot _ _ (e.symm k))
  have he (k : J) : c (e k) = spot _ _ k := by simpa using h (e k)
  obtain ⟨j,w,hj⟩ := r.realize_affine (axis J Y) (by rw [affine_scm]; infer_instance) c hc
  refine ⟨j,c,⟨hi,w,?_⟩, hc, he, fun x => hj _⟩
  intro R _ _ _ x
  exact ⟨_, hj x, by simpa [w] using congrArg x.eval hc, by simp [he]⟩

private lemma scale_sum {R : Type} [CommRing R] (a d : I → R) (u : R) :
    (∑ k, a k * (u * d k)) = u * ∑ k, a k * d k := by
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun _ _ => mul_left_comm ..)

namespace Window

variable {i : I} {e : J ≃ {k // k ≠ i}} {j : affine J Y ⟶ X} (h : Window r a i e j)
variable {R : Type} [CommRing R] [IsNoetherianRing R] [Countable R]
include h

private lemma mem {x : spec R ⟶ X} {c} (hc : r.good x c) :
    (∃ y, y ≫ j = x) ↔ IsUnit (∑ k, (x ≫ f).eval (a k) * c k) := by
  constructor
  · rintro ⟨y,rfl⟩
    obtain ⟨d,hd,h1,-⟩ := h.pts y
    obtain ⟨u,hu⟩ := r.propn hc hd
    simp_rw [Category.assoc, hu]
    rw [scale_sum,h1,mul_one]
    exact u.isUnit
  · rintro ⟨u,hu⟩
    let b k := (↑u⁻¹ : R) * c k
    have hb : (∑ k, (x ≫ f).eval (a k) * b k) = 1 := by
      dsimp [b]
      rw [scale_sum,← hu]
      simp
    obtain ⟨y,w,hy⟩ := affine_exists_eval (x ≫ f) (fun k => b (e k))
    obtain ⟨d,hd,h1,he⟩ := h.pts y
    rw [h.w,w] at h1
    obtain rfl : d = b := by
      refine funext (unique i (by simp [h.one]) (h1.trans hb.symm) (fun k => ?_))
      obtain ⟨k,rfl⟩ := e.surjective k
      rw [he,hy]
    exact ⟨y,r.ext (by rw [Category.assoc,h.w,w]) hd (r.scale hc u⁻¹)⟩

private lemma op : Op j := by
  apply op_criterion (Ft.of_comp (c := f) (by rw [h.w]; exact (axis_sm ..).ft))
  · intro R _ _ _ x y w
    obtain ⟨c,hc,h1,hx⟩ := h.pts x
    obtain ⟨d,hd,h2,hy⟩ := h.pts y
    rw [w] at hc
    rw [← Category.assoc,w,Category.assoc] at h1
    obtain ⟨u,hu⟩ := r.propn hc hd
    simp_rw [hu] at h1
    rw [scale_sum,h2,mul_one] at h1
    exact affine_ext_eval (by rw [← h.w, ← Category.assoc,w,Category.assoc])
      (fun k => by rw [← hx,← hy,hu,h1,one_mul])
  · intro R S _ _ _ _ _ _ _ _ i _ x y w
    obtain ⟨c,hc,-⟩ := r.coords y
    have := (h.mem (r.pull hc (specMap i))).mp ⟨x,w⟩
    apply (h.mem hc).mpr
    rw [← isUnit_map_iff i]
    simp_rw [map_sum,map_mul]
    simpa only [Category.assoc,Land.eval_specMap_comp,specMap_ring] using this

private lemma range (x : X.Pt) (c : I → Ω x.color) (hc : r.good x.asArrow c) :
    x ∈ Set.range j ↔ ∑ k, (f x).eval (a k) * c k ≠ 0 := by
  change _ ↔ ∑ k, (x.asArrow ≫ f).eval (a k) * c k ≠ 0
  rw [← isUnit_iff_ne_zero, ← h.mem hc]
  constructor
  · rintro ⟨y,rfl⟩; exact ⟨_,rfl⟩
  · rintro ⟨y,w⟩
    exact ⟨y (center _), by rw [← Land.comp_apply,w,asArrow_center]⟩

end Window

public lemma complement (r : Ray I f) (aff : IsAffine Y.scm) (i : I) (hi : a i = 1) :
    ∃ j : affine {k // k ≠ i} Y ⟶ X,
      Op j ∧ j ≫ f = axis _ _ ∧
      ∀ (x : X.Pt) (c : I → Ω x.color), r.good x.asArrow c →
        (x ∈ Set.range j ↔ ∑ k, (f x).eval (a k) * c k ≠ 0) := by
  obtain ⟨j,c,h,-⟩ := r.make aff i hi (.refl _)
  exact ⟨j,h.op,h.w,h.range⟩

public structure Standard (r : Ray I f) (i : I) (j : affine J Y ⟶ X)
    (c : I → (affine J Y).Sec) : Prop where
  op : Op j
  w : j ≫ f = axis _ _
  one : c i = 1
  pts (x : (affine J Y).Pt) : r.good (j x).asArrow (fun k => x.eval (c k))
  range (x : X.Pt) (d) : r.good x.asArrow d → (x ∈ Set.range j ↔ d i ≠ 0)

public lemma standard (r : Ray I f) (aff : IsAffine Y.scm) (i : I)
    (e : J ≃ {k // k ≠ i}) :
    ∃ (j : affine J Y ⟶ X) (c : I → (affine J Y).Sec),
      Standard r i j c ∧ ∀ k, c (e k) = spot _ _ k := by
  classical
  let a (k) : Y.Sec := if k = i then 1 else 0
  obtain ⟨j,c,h,h1,he,pts⟩ := r.make (a := a) aff i (_root_.ite_eq_left rfl) e
  refine ⟨j,c,⟨h.op,h.w,?_,pts,fun x d hd => ?_⟩,he⟩
  · simpa [a,apply_ite,ite_mul] using h1
  · have hx : x ∈ Set.range j ↔ ∑ k, (x.asArrow ≫ f).eval (a k) * d k ≠ 0 :=
      h.range x d hd
    simpa [a,apply_ite,ite_mul] using hx

end Ray
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Wlt
