module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Incidence

/-!
# Jouanolou hypersurface over open affine-space subvariety
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open BSD.Common AlgebraicGeometry CategoryTheory Limits

namespace BSD.Plate

variable {R S T U : Type} [CommRing R] [CommRing S] [CommRing T] [CommRing U]

namespace QP

open Sch LineBundle

variable {I J : Type} {U' : QP R}

open MvPolynomial (eval₂Hom)
open PrimeSpectrum

lemma cover_basic (V : Set (PrimeSpectrum R)) (ho : IsOpen V) (hc : IsCompact V) :
    ∃ (J : Type) (_ : Fintype J) (_ : Nonempty J) (P : J → R),
      ∀ x, x ∈ V ↔ ∃ i, x ∈ basicOpen (P i) := by
  classical
  choose f hf using fun x : V =>
    show ∃ r, x.val ∈ basicOpen r ∧ (basicOpen r : Set _) ⊆ V from
      let ⟨_,⟨r,rfl⟩,h⟩ := isTopologicalBasis_basic_opens.exists_subset_of_mem_open x.property ho
      ⟨r,h⟩
  obtain ⟨t,ht⟩ := hc.elim_finite_subcover (fun x => basicOpen (f x))
    (fun x => (basicOpen (f x)).isOpen)
    (fun x hx => Set.mem_iUnion.mpr ⟨_,(hf ⟨x,hx⟩).1⟩)
  refine ⟨Option t,inferInstance,inferInstance,fun j => j.elim 0 (fun i => f i),fun x => ⟨?_,?_⟩⟩
  · intro hx
    obtain ⟨i,hi,h⟩ := Set.mem_iUnion₂.mp (ht hx)
    exact ⟨some ⟨i,hi⟩,h⟩
  · rintro (⟨_|i,h⟩)
    · simp at h
    exact (hf i).2 h

variable [Finite I]

lemma affine_open (j : U' ⟶ affine R I) [IsOpenImmersion j.hom.scheme.left] :
    ∃ (J : Type) (_ : Fintype J) (_ : Nonempty J) (P : J → MvPolynomial I R),
      ∀ {S : Type} [CommRing S] (a : R →+* S) (x : I → S),
      x ∈ Set.range (j.hom.app a) ↔ Ideal.span (Set.range (eval₂Hom a x ∘ P)) = ⊤ := by
  have := QuasiCompact.compactSpace_of_compactSpace U'.space.scheme.hom
  let f := (affineSpace R I).probe (Sch.AffineSpace.generic R I)
  obtain ⟨K,_,_,P,h⟩ := cover_basic (f ⁻¹' Set.range j.hom.scheme.left)
    (j.hom.scheme.left.opensRange.isOpen.preimage f.continuous)
    (f.homeomorph.isCompact_preimage.mpr (isCompact_range j.hom.scheme.left.continuous))
  refine ⟨K,inferInstance,inferInstance,P,fun a x => ?_⟩
  have t (z) :
      ((affine R I).space.probe (f := a) x) z ∈ Set.range j.hom.scheme.left ↔
      z ∈ (⨆ i, basicOpen ((eval₂Hom a x ∘ P) i)) := by
    have he := Sch.AffineSpace.probe_eq (a := a) x
    change ((affineSpace R I).probe (f := a) x) z ∈ _ ↔ _
    erw [he, TopologicalSpace.Opens.mem_iSup]
    exact h (spMap (eval₂Hom a x) z)
  rw [j.hom.mem_range_app, ← iSup_basicOpen_eq_top_iff]
  constructor
  · rintro ⟨p,e⟩
    exact top_unique fun z _ => (t z).mp ⟨_, by rw [← e, Scheme.Hom.comp_apply]⟩
  · intro he
    refine ⟨_,IsOpenImmersion.lift_fac _ _ ?_⟩
    rintro _ ⟨z,rfl⟩
    exact (t z).mpr (he.ge (by trivial))


namespace Jouanolou

variable (j : U' ⟶ affine R I) (P : J → MvPolynomial I R)
local notation "L" => (1 : LineBundle U'.space)

@[instance_reducible]
def s (l : J) : (L).Section where
  app {_} _ {a} x := eval₂Hom a (j.hom.app a x) (P l)
  naturality := by
    rintro S T _ _ a _ x _ i rfl rfl
    change i _ = _
    rw [MvPolynomial.map_eval₂Hom,j.hom.naturality]
    rfl

variable [Fintype J]

def OpenEq : Prop :=
  ∀ {S : Type} [CommRing S] (a : R →+* S) (x : I → S),
    x ∈ Set.range (j.hom.app a) ↔ Ideal.span (Set.range (eval₂Hom a x ∘ P)) = ⊤

omit [Fintype J] in
lemma gen (h : OpenEq j P) : Generated (s j P) :=
  fun x => (h _ _).mp (Set.mem_range_self x)

local notation "Y" => (Incidence.plane (s j P))
local notation "A" => (prod (affine R I) (affine R J))

@[instance_reducible]
def vec : Y ⟶ (affine R J).space where
  app {S} _ a z l := (L).pair z.val.1 (z.val.2 l) (1 : S)
  naturality := by
    intro S T _ _ a b i h z
    funext l
    let x := z.val.1
    have hw : (L).map (x := x) i h rfl (1 : S) = (1 : T) := i.map_one
    have hp := (L).pair_map (x := x) i h rfl (z.val.2 l) (1 : S)
    rw [hw] at hp
    exact hp


@[instance_reducible]
def incl : Y ⟶ (A).space :=
  Sch.prodLift (Incidence.proj _ ≫ j.hom) (vec j P)

omit [Fintype J] in
lemma pair (a : R →+* S) (x : U'.space.pt a) (v : ((L)⁻¹).fiber x) (t : S) :
    (L).pair x v t = t * (L).pair x v (1 : S) := by
  have h : t • (show ((L).fiber x).carrier from (1 : S)) = t := mul_one t
  exact (congrArg _ h.symm).trans (map_smul ((L).pair x v) t (1 : S))

lemma mono_incl (hj : Mono j.hom) : Mono (incl j P) := by
  rw [Sch.mono_iff_app] at hj ⊢
  rintro S _ a ⟨⟨x,v⟩,hv⟩ ⟨⟨x',v'⟩,hv'⟩ e
  obtain rfl : x = x' := hj a (congrArg Prod.fst e)
  have : v = v' := by
    funext l
    have hp : (L).pair x (v l) (1 : S) = (L).pair x (v' l) (1 : S) :=
      congrFun (congrArg Prod.snd e) l
    apply ((L).fiber x).pair_ext
    intro t
    change (L).pair x (v l) t = (L).pair x (v' l) t
    rw [pair a x (v l) t,pair a x (v' l) t,hp]
  subst v'; rfl


@[instance_reducible]
def equation : Cut (A).space :=
  Cut.scalar {
    app := fun a z => ∑ l, eval₂Hom a z.1 (P l) * (z.2 l) - 1
    naturality := by
      rintro S T _ _ a _ i rfl z
      change _ = i (∑ l, eval₂Hom a z.1 (P l) * (z.2 l) - 1)
      simp only [map_sub,map_sum,map_one,map_mul,MvPolynomial.map_eval₂Hom]
      rfl
  }

lemma range_incl (h : OpenEq j P) (a : R →+* S) (z : (A).space.pt a) :
    z ∈ Set.range ((incl j P).app a) ↔ (equation P).Zero z := by
  rcases z with ⟨x,y⟩
  change _ ↔ ∑ l, eval₂Hom a x (P l) * y l - 1 = 0
  rw [sub_eq_zero]
  constructor
  · rintro ⟨⟨⟨u,v⟩,hv⟩,e⟩
    change (j.hom.app a u, fun l => (L).pair u (v l) (1 : S)) = (x,y) at e
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
    simp_rw [← pair a]
    exact sub_eq_zero.mp hv
  intro he
  have : x ∈ Set.range (j.hom.app a) := by
    rw [h a x, Ideal.eq_top_iff_one, ← he]
    exact Ideal.sum_mem _ fun l _ => Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨l,rfl⟩)
  obtain ⟨u,rfl⟩ := this

  let v (l) : ((L)⁻¹).fiber u := LinearMap.mulRight S (y l)
  refine ⟨⟨⟨u,v⟩,?_⟩,Prod.ext rfl ?_⟩
  · exact sub_eq_zero.mpr he
  · exact funext fun l => one_mul (y l)

lemma closed_incl (h : OpenEq j P) (hj : Mono j.hom) :
    IsClosedImmersion (incl j P).scheme.left :=
  Cut.CutBy.closed (C := (equation P).single) ⟨mono_incl j P hj,fun z =>
    (range_incl j P h _ z).trans ⟨fun h _ => h,fun h => h ()⟩⟩

end Jouanolou


lemma affine_sum_iso [Finite J] {m : ℕ} (hm : Nat.card I + Nat.card J = m) :
    Nonempty (((affine R I).prod (affine R J)).space ≅ (affine R (Fin m)).space) := by
  let e : I ⊕ J ≃ Fin m := Finite.equivFinOfCardEq (by rw [Nat.card_sum,hm])
  exact ⟨{
    hom := {
      app := fun _ z i => Sum.elim z.1 z.2 (e.symm i)
      naturality := by
        intro S T _ _ a b j h z
        funext i
        change Sum.elim _ _ (e.symm i) = j (Sum.elim _ _ (e.symm i))
        cases e.symm i <;> rfl }
    inv := {
      app := fun _ z => ⟨fun i => z (e (.inl i)),fun j => z (e (.inr j))⟩
      naturality := fun _ _ _ => rfl }
    hom_inv_id := Sch.hom_ext fun _ z => Prod.ext
      (funext fun i => congrArg (Sum.elim z.1 z.2) (e.symm_apply_apply (.inl i)))
      (funext fun j => congrArg (Sum.elim z.1 z.2) (e.symm_apply_apply (.inr j)))
    inv_hom_id := Sch.hom_ext fun _ z => funext fun i => by
      change Sum.elim (fun j => z (e (.inl j))) (fun j => z (e (.inr j))) (e.symm i) = z i
      obtain ⟨j,rfl⟩ := e.surjective i
      rw [e.symm_apply_apply]; cases j <;> rfl
  }⟩


open Jouanolou in
theorem jouanolou_hypersurface (j : U' ⟶ affine R I)
    [IsOpenImmersion j.hom.scheme.left] :
    ∃ (d n : ℕ) (Y : QP R) (u : Y ⟶ U') (f : Y ⟶ affine R (Fin (d + 1))),
      Y.Dim d ∧ IsClosedImmersion f.hom.scheme.left ∧ LocallyProd u (affine R (Fin n)) := by
  obtain ⟨J,_,_,P,h⟩ := affine_open j
  let n := Nat.card J - 1
  let d := n + Nat.card I
  have hd : Nat.card I + Nat.card J = d + 1 := by
    have : 0 < Nat.card J := Nat.card_pos
    omega
  obtain ⟨e⟩ := affine_sum_iso (R := R) hd
  let lp := U'.incidence_locallyProd _ (gen j P h)
  refine ⟨d,n,_,_,⟨Jouanolou.incl j P ≫ e.hom⟩,?_,?_,lp⟩
  · let u := U'.incidenceProj _ (gen j P h)
    have : SmoothOfRelativeDimension n u.hom.scheme.left := lp.dim (by simpa only [Nat.card_fin] using affine_dim R (Fin n))
    have := (affine_dim R I).of_etale j
    unfold Dim
    rw [← Over.w u.hom.scheme]
    exact inferInstance
  · have := closed_incl j P h ((mono_scheme_iff _).mp inferInstance)
    change IsClosedImmersion (Jouanolou.incl j P ≫ e.hom).scheme.left
    rw [scheme_comp, Over.comp_left]
    have : IsIso e.hom.scheme.left := (Sch.isIso_scheme_iff _).mpr inferInstance
    infer_instance

end QP
end BSD.Plate

end OAI.NumberTheory.BirchSwinnertonDyer
