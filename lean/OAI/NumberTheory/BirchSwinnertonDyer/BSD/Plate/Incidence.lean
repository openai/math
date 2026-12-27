module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.QP.Vectors

/-!
# Incidence affine bundle
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open BSD.Common AlgebraicGeometry CategoryTheory Limits

namespace BSD.Plate

variable {R S T U : Type} [CommRing R] [CommRing S] [CommRing T] [CommRing U]

variable {I J : Type} {X Y : Sch R} {L : LineBundle X} {a : R →+* S} {b : R →+* T}

namespace Incidence
open Sch LineBundle


@[instance_reducible]
def vecs (L : LineBundle X) (I : Type) [Finite I] : Sch R where
  pt a := Σ x : X.pt a, I → (L.fiber x).carrier
  map j h v := ⟨_,fun i => L.map j h rfl (v.2 i)⟩
  representable := by
    let u : X ⟶ Sch.pi (fun _ : I => X) := piLift (fun _ => 𝟙 X)
    let V : I → Sch R := fun _ => L.vectors
    let w := piLift (fun i => piπ V i ≫ L.vectorProj)
    refine SchemeModel.of_bijective (fiberProd u w)
      (fun _ z => ⟨⟨z.1,fun i => ⟨z.1,z.2 i⟩⟩,rfl⟩) (fun _ _ _ => rfl) (fun a => ?_)
    constructor
    · rintro ⟨x,v⟩ ⟨y,v'⟩ h
      obtain ⟨rfl,e⟩ := Prod.mk.inj (Subtype.mk.inj h)
      have : v = v' := funext fun i => (VecRaw.mk.inj (congrFun e i)).2.eq
      subst v'; rfl
    · rintro ⟨⟨x,v⟩,h⟩
      have aux (i : I) : ∃ y, v i = ⟨x,y⟩ := by
        have : x = VecRaw.point (v i) := congrFun h i
        subst x
        exact ⟨_,rfl⟩
      choose y hy using aux
      exact ⟨⟨x,y⟩,Subtype.ext (Prod.ext rfl (funext hy).symm)⟩


variable [Fintype I] (s : I → L.Section)

omit [Fintype I] in
lemma pair_map (i : I) {x : X.pt a} {y : X.pt b} (j : S →+* T) (h : j.comp a = b)
    (e : X.map j h x = y) (v : (L⁻¹).fiber x) :
    L.pair y ((L⁻¹).map j h e v) ((s i).app y) = j (L.pair x v ((s i).app x)) := by
  rw [← L.pair_map j h e, Section.naturality]

@[instance_reducible]
def eqn : Cut (vecs L⁻¹ I) :=
  Cut.scalar {
    app := fun a z => ∑ i, L.pair z.1 (z.2 i) ((s i).app z.1) - 1
    naturality := by
      intro S T _ _ a b j h z
      change ∑ i, L.pair _ ((L⁻¹).map j h rfl (z.2 i)) ((s i).app _) - 1 =
        j (∑ i, L.pair z.1 (z.2 i) ((s i).app z.1) - 1)
      simp only [pair_map,map_sub,map_sum,map_one]
  }

@[instance_reducible]
def plane : Sch R := (eqn s).zero

@[instance_reducible]
def proj : plane s ⟶ X where
  app _ z := z.val.1
  naturality _ _ _ := rfl

lemma valid (z : (plane s).pt a) :
    ∑ i, L.pair z.val.1 (z.val.2 i) ((s i).app z.val.1) = 1 :=
  sub_eq_zero.mp z.property


@[instance_reducible]
def pairing (i j : I) : plane s ⟶ (GS.Ga R).space where
  app _ z := L.pair z.val.1 (z.val.2 i) ((s j).app z.val.1)
  naturality k h z := pair_map s j k h rfl (z.val.2 i)

variable (p : I)

@[instance_reducible]
def coords : plane s ⟶ affineSpace R {i // i ≠ p} where
  app a z i := (pairing s i p).app a z
  naturality k h z := funext fun i => (pairing s i p).naturality k h z

lemma unique_coords (z z' : (plane s).pt a)
    (hz : (s p).SpansAt z.val.1) (e : z.val.1 = z'.val.1)
    (h : (coords s p).app _ z = (coords s p).app _ z') : z = z' := by
  classical
  rcases z with ⟨⟨x,v⟩,hv⟩
  rcases z' with ⟨⟨x',v'⟩,hv'⟩
  change x = x' at e; subst x'
  let d : ((L⁻¹).fiber x).Frame := hz.frame.dual
  have inj : Function.Injective (fun u => L.pair x u ((s p).app x)) := by
    have : ∀ u, d.coord u = L.pair x u ((s p).app x) := hz.frame.dual_coord
    simpa only [← this] using d.coord.injective
  have hu (i : I) (hi : i ≠ p) : v i = v' i := inj (congrFun h ⟨i,hi⟩)

  have : ∑ i, L.pair x (v i) ((s i).app x) = ∑ i, L.pair x (v' i) ((s i).app x) :=
    (sub_eq_zero.mp hv).trans (sub_eq_zero.mp hv').symm
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ p),
      ← Finset.sum_erase_add _ (fun i => L.pair x (v' i) _) (Finset.mem_univ p)] at this
  rw [Finset.sum_congr (g := fun i => L.pair x (v' i) ((s i).app x)) rfl
    (fun i hi => by rw [hu i (Finset.mem_erase.mp hi).1])] at this
  have e : v = v' := funext fun i => by
    rcases eq_or_ne i p with rfl|hi
    · exact inj (add_left_cancel this)
    exact hu i hi
  subst v'; rfl

lemma exists_coords (x : X.pt a) (hx : (s p).SpansAt x)
    (y : {i // i ≠ p} → S) :
    ∃ z : (plane s).pt a, z.val.1 = x ∧ (coords s p).app _ z = y := by
  classical
  let d : ((L⁻¹).fiber x).carrier := hx.frame.dual.val
  have hd (t : S) : L.pair x (t • d) ((s p).app x) = t := by
    have e : L.pair x d ((s p).app x) = 1 :=
      (hx.frame.pair_dual hx.frame.val).trans hx.frame.coord_val
    rw [map_smul,LinearMap.smul_apply,e,smul_eq_mul,mul_one]
  let v (t : S) (i : I) := (if he : i = p then t else y ⟨i,he⟩) • d
  let c := ∑ i ∈ Finset.univ.erase p, L.pair x (v 0 i) ((s i).app x)
  refine ⟨⟨⟨x,v (1-c)⟩,?_⟩,rfl,?_⟩
  · change ∑ i, L.pair x (v (1-c) i) ((s i).app x) - 1 = 0
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ p)]
    have hc : (∑ i ∈ Finset.univ.erase p, L.pair x (v (1-c) i) ((s i).app x)) = c := by
      refine Finset.sum_congr rfl (fun i hi => ?_)
      simp only [v,_root_.dite_eq_right (Finset.mem_erase.mp hi).1]
    rw [hc,show v (1-c) p = (1-c) • d by simp [v], hd]
    abel
  · funext i
    change L.pair x (v (1-c) i) ((s p).app x) = _
    rw [show v (1-c) i = y i • d by simp [v,i.property],hd]


lemma chart :
    ∃ f : (s p).basicOpen.obj.prod (affineSpace R (Fin (Nat.card I - 1))) ⟶ plane s,
      PtPullback f (prodFst _ _) (proj s) (s p).basicOpen.ι := by
  classical
  let E := (s p).basicOpen.obj.prod (affineSpace R (Fin (Nat.card I - 1)))
  let e : {i // i ≠ p} ≃ Fin (Nat.card I - 1) := Finite.equivFinOfCardEq (by
    simp)
  choose z hz hc using
    (fun (S : Type) (_ : CommRing S) (a : R →+* S) (x : E.pt a) =>
      exists_coords s p x.1.val x.1.property (fun i => x.2 (e i)))
  refine ⟨⟨fun a x => z _ _ a x,?_⟩,?_⟩
  · intro S T _ _ a b j h x
    apply unique_coords s p
    · rw [hz]
      exact (E.map j h x).1.property
    · rw [hz]
      change X.map j h x.1.val = X.map j h (z _ _ a x).val.1
      rw [hz]
    · rw [hc,(coords s p).naturality,hc]; rfl
  · refine ⟨hom_ext (fun a x => hz _ _ a x),?_,?_⟩
    · intro S _ a x y h g
      refine Prod.ext g (funext ?_)
      change z _ _ a x = z _ _ a y at h
      have := congrArg ((coords s p).app a) h
      rw [hc,hc] at this
      intro i
      obtain ⟨j,rfl⟩ := e.surjective i
      exact congrFun this j
    · intro S _ a z₀ x h
      let y : E.pt a := ⟨x,fun i => (coords s p).app _ z₀ (e.symm i)⟩
      refine ⟨y,?_,rfl⟩
      change z _ _ a y = z₀
      apply unique_coords s p
      · rw [hz]; exact x.property
      · rw [hz]; exact h.symm
      · rw [hc]
        funext i
        exact congrArg ((coords s p).app a z₀) (e.symm_apply_apply i)


lemma prop (hs : Generated s) (P : MorphismProperty Scheme)
    [IsZariskiLocalAtTarget P] [P.IsStableUnderBaseChange]
    (h : P (affineSpace R (Fin (Nat.card I - 1))).scheme.hom) :
    P (proj s).scheme.left := by
  apply GeoOps.target_local
  intro k _ a x
  obtain ⟨p,hx⟩ := hs.exists_spansAt x
  obtain ⟨f,hf⟩ := chart s p
  exact ⟨_,_,(s p).basicOpen.ι,_,f,inferInstance,⟨⟨x,hx⟩,rfl⟩,hf,P.of_isPullback (isPullback_prod _ _).flip h⟩

lemma smooth (hs : Generated s) : Smooth (proj s).scheme.left :=
  prop s hs _ inferInstance

lemma affineHom (hs : Generated s) : IsAffineHom (proj s).scheme.left :=
  prop s hs _ (by
    let J := Fin (Nat.card I - 1)
    have : IsAffine (affineSpace R J).scheme.left := isAffine_of_isAffineHom
      (inv ((affineSpace R J).probe (Sch.AffineSpace.generic R J)))
    exact isAffineHom_of_isAffine _)


private lemma affine_pre {X Y : Scheme} [IsAffine Y] (f : X ⟶ Y) {U : X.Opens} (hU : IsAffineOpen U)
    {V : Y.Opens} (hV : IsAffineOpen V) (h : f ⁻¹ᵁ V ≤ U) : IsAffineOpen (f ⁻¹ᵁ V) := by
  have : IsAffine (U : Scheme) := hU
  have := isAffineHom_of_isAffine (U.ι ≫ f)
  have ha := (hV.preimage (U.ι ≫ f)).image_of_isOpenImmersion U.ι
  convert ha
  ext x
  constructor
  · intro hx; exact ⟨⟨x,h hx⟩,hx,rfl⟩
  · rintro ⟨y,hy,rfl⟩; exact hy


lemma affine (hs : Generated s) (ha : ∀ i, IsAffineOpen (s i).basicOpen.opens) :
    IsAffine (plane s).scheme.left := by
  let E := plane s
  choose f hf using fun i => E.exists_func (fun {_} _ {a} => (pairing s i i).app a)
    (fun j h x => (pairing s i i).naturality j h x)
  have sum : ∑ i, f i = 1 := by
    refine func_ext (fun z => ?_)
    rw [map_sum,map_one]
    simp_rw [hf]
    exact valid s z
  have := affineHom s hs
  refine @isAffine_of_isAffineHom _ _ E.funcProbe ?_ inferInstance
  refine isAffineHom_of_forall_exists_isAffineOpen _ (fun y => ?_)
  have h : ∃ i, f i ∉ y.asIdeal := by
    by_contra! hn
    exact y.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr (sum ▸ Ideal.sum_mem _ fun i _ => hn i))
  obtain ⟨i,hi⟩ := h
  have hv := IsAffineOpen.Spec_basicOpen (R := .of E.Func) (f i)
  refine ⟨_,hi,hv,affine_pre _ ((ha i).preimage (proj s).scheme.left) hv ?_⟩
  intro x hx
  obtain ⟨K,_,a,z,rfl⟩ := exists_support_field x
  have hm : E.eval z (f i) ≠ 0 := by
    have hw : spMap (E.eval z) = E.probe z ≫ E.funcProbe := spMap_eval z
    change (E.probe z ≫ E.funcProbe) _ ∈ PrimeSpectrum.basicOpen (f i) at hx
    rw [← hw] at hx
    change ¬ ¬ IsUnit (E.eval z (f i)) at hx
    exact (not_not.mp hx).ne_zero
  rw [Scheme.Hom.mem_preimage, ← support_app, ← OpenSub.contains_local,
    Section.mem_basicOpen_field]
  intro he
  apply hm
  rw [hf]
  change L.pair _ _ ((s i).app ((proj s).app a z)) = 0
  rw [he,map_zero]


end Incidence

namespace QP

open LineBundle

variable (X : QP R) {L : LineBundle X.space} [Fintype I] (s : I → L.Section) (h : Generated s)

/-- Incidence torsor of splittings of `s`. -/
@[instance_reducible]
def incidence (h : Generated s) : QP R :=
  @ofAffineHom _ _ X _ (Incidence.proj s) (Incidence.affineHom s h) (Incidence.smooth s h)

@[instance_reducible]
def incidenceProj : X.incidence s h ⟶ X := ⟨Incidence.proj s⟩

theorem incidence_locallyProd :
    LocallyProd (X.incidenceProj s h) (affine R (Fin (Nat.card I - 1))) where
  chart x := by
    obtain ⟨p,hx⟩ := h.exists_spansAt x
    obtain ⟨f,hf⟩ := Incidence.chart s p
    exact ⟨_,X.basicι ⟨_,s p⟩,⟨f⟩,inferInstance,⟨⟨x,hx⟩,rfl⟩,hf⟩

theorem jouanolou :
    ∃ (n : ℕ) (Y : QP R) (u : Y ⟶ X), IsAffine Y.space.scheme.left ∧
      LocallyProd u (affine R (Fin n)) := by
  obtain ⟨_,g⟩ := X.qp.positive
  obtain ⟨J,_,t,ht,hb⟩ := g.finite
  let := Fintype.ofFinite J
  exact ⟨_,_,_,Incidence.affine t ht hb, X.incidence_locallyProd t ht⟩

end QP
end BSD.Plate

end OAI.NumberTheory.BirchSwinnertonDyer
