module

public import OAI.NumberTheory.Transcendence.Deep.Lisse.Affine

import Mathlib.RingTheory.Unramified.LocalStructure
import Mathlib.RingTheory.AdjoinRoot

/-!
# Refinement of étale covers by finite free and Zariski covers

Over an affine `Sp R`, choose finitely many standard étale charts
refining the cover. Pass to one finite free cover splitting their
monic polynomials. Then we have Zariski-local liftings into the
original charts: a root over a geometric point lifts globally,
and remaining in the chart is open.
-/

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.EtRefine
open Polynomial _root_.AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence

variable {R : Type} [CommRing R]

lemma lift_root {K : Type} [Field K] (g : R →+* K)
    (p : R[X]) (sp : p.Splits) (ne : p.map g ≠ 0)
    (x : K) (root : (p.map g).eval x = 0) :
    ∃ y, p.eval y = 0 ∧ g y = x := by
  induction sp using Submonoid.closure_induction with
  | mem p h =>
    rcases h with ⟨a,rfl⟩ | ⟨a,rfl⟩
    · simp at ne root
      contradiction
    · simp at root
      exact ⟨-a, by simp, by rw [map_neg]; exact (eq_neg_of_add_eq_zero_left root).symm⟩
  | one => simp at root
  | mul p q _ _ hp hq =>
    rw [Polynomial.map_mul] at ne root
    rw [eval_mul,mul_eq_zero] at root
    rcases root with h|h
    · obtain ⟨y,v,e⟩ := hp (left_ne_zero_of_mul ne) h
      exact ⟨y,by rw [eval_mul,v,zero_mul],e⟩
    · obtain ⟨y,v,e⟩ := hq (right_ne_zero_of_mul ne) h
      exact ⟨y,by rw [eval_mul,v,mul_zero],e⟩

lemma simultaneous [Nontrivial R] {ι : Type} (p : ι → R[X]) (hp : ∀ i, (p i).Monic)
    (s : Finset ι) :
    ∃ (S : Type) (_ : CommRing S) (_ : Algebra R S) (_ : Module.Finite R S)
      (_ : Module.Free R S) (_ : Nontrivial S),
      ∀ i ∈ s, ((p i).map (algebraMap R S)).Splits := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨R, inferInstance, inferInstance, inferInstance,
      inferInstance, inferInstance, by simp⟩
  | @insert i s _ ih =>
    obtain ⟨S,_,_,_,_,_,hs⟩ := ih
    obtain ⟨T,_,_,_,_,_,ht⟩ := ((hp i).map (algebraMap R S)).exists_splits_map
    algebraize [(algebraMap S T).comp (algebraMap R S)]
    refine ⟨T,inferInstance,inferInstance, Module.Finite.trans S _,
      Module.Free.trans (S := S), inferInstance, fun j hj => ?_⟩
    rw [IsScalarTower.algebraMap_eq R S T, ← map_map]
    obtain rfl|h := Finset.mem_insert.mp hj
    · exact ht
    · exact (hs j h).map _

lemma chart_lift {A S : Type} [CommRing A] [Algebra R A]
    [Algebra.Etale R A] (E : StandardEtalePresentation R A)
    [CommRing S] [Algebra R S]
    (sp : (E.f.map (algebraMap R S)).Splits)
    (q : PrimeSpectrum S)
    (h : Sp.map (algebraMap R S) q ∈ Set.range (Sp.map (algebraMap R A))) :
    ∃ d ∉ q.asIdeal, Nonempty (A →ₐ[R] Localization.Away d) := by
  obtain ⟨y,rfl⟩ := OverPoint.ps_surjective q
  let x := y.push (Sp.map (algebraMap R S))
  have : Etale (Sp.map (algebraMap R A)) := EtSite.sp_etale
  obtain ⟨t⟩ := (x.nonempty_lift_iff (Sp.map (algebraMap R A))).mpr (by
    simpa [x,OverPoint.ps] using h)
  let := (y.rv.comp (algebraMap R S)).toAlgebra
  let g : S →ₐ[R] y.Ω := { y.rv with commutes' := fun _ => rfl }
  have e : (Sp.pre t.hom).comp (algebraMap R A) = y.rv.comp (algebraMap R S) :=
    Function.LeftInverse.injective Sp.pre_map (by
      rw [Sp.map_comp, Sp.map_comp, Sp.map_pre, y.map_rv, t.fac])
  let u : A →ₐ[R] y.Ω := { Sp.pre t.hom with commutes' := DFunLike.congr_fun e }
  have sol := E.hasMap.map u
  obtain ⟨b,hb,eq⟩ := lift_root y.rv _ sp (((E.monic_f.map _).map _).ne_zero)
    (u E.x) (by rw [map_map]; exact (eval_map_algebraMap ..).trans sol.1)
  rw [eval_map_algebraMap] at hb
  change g b = _ at eq
  rw [← eq] at sol
  let d := aeval b E.g
  let i := IsScalarTower.toAlgHom R S (Localization.Away d)
  have hi : E.P.HasMap (i b) :=
    ⟨by rw [aeval_algHom_apply,hb,map_zero],
      by rw [aeval_algHom_apply]; exact IsLocalization.Away.algebraMap_isUnit d⟩
  exact ⟨d,(y.ps_mem_basicOpen d).mpr (by
      change g (aeval b E.g) ≠ 0
      rw [← aeval_algHom_apply]
      exact sol.2.ne_zero),
    ⟨(E.P.lift _ hi).comp E.equivRing.toAlgHom⟩⟩

variable (P : ∀ ⦃U : Scheme.{0}⦄, (U ⟶ Sp R) → Prop)
variable (pre : ∀ {U V : Scheme.{0}} (g : U ⟶ V) {f}, P f → P (g ≫ f))
variable (cover : ∀ x : Sp R, ∃ (U : Scheme.{0}) (f : U ⟶ Sp R),
  Etale f ∧ P f ∧ x ∈ Set.range f)
include cover pre

lemma affine (x : Sp R) :
    ∃ (B : Type) (_ : CommRing B) (_ : Algebra R B) (_ : Algebra.Etale R B),
      P (Sp.map (algebraMap R B)) ∧ x ∈ Set.range (Sp.map (algebraMap R B)) := by
  obtain ⟨U,f,_,p,u,rfl⟩ := cover x
  obtain ⟨B,_,i,_,b,rfl⟩ : ∃ (B : Type) (_ : CommRing B)
      (i : Sp B ⟶ U), IsOpenImmersion i ∧ u ∈ Set.range i := by
    obtain ⟨k,b,rfl⟩ := U.affineCover.exists_eq u
    exact ⟨_,_,U.affineCover.f k,(inferInstanceAs (IsOpenImmersion (U.affineCover.f k))),b,rfl⟩
  let := (Sp.pre (i ≫ f)).toAlgebra
  have e : Sp.map (algebraMap R B) = i ≫ f := Sp.map_pre _
  exact ⟨B,inferInstance,inferInstance,EtSite.etale_iff.mp (by rw [e]; infer_instance),
    by rw [e]; exact pre i p, by rw [e]; exact ⟨b,rfl⟩⟩

lemma chart (x : Sp R) :
    ∃ (A : Type) (_ : CommRing A) (_ : Algebra R A) (_ : Algebra.Etale R A)
      (_ : StandardEtalePresentation R A),
      P (Sp.map (algebraMap R A)) ∧ x ∈ Set.range (Sp.map (algebraMap R A)) := by
  obtain ⟨B,_,_,_,p,b,rfl⟩ := affine P pre cover x
  change PrimeSpectrum B at b
  obtain ⟨d,hd,std⟩ := Algebra.IsEtaleAt.exists_isStandardEtale (R := R) b.asIdeal
  let A := Localization.Away d
  obtain ⟨y,rfl⟩ : b ∈ Set.range (PrimeSpectrum.comap (algebraMap B A)) :=
    (PrimeSpectrum.localization_away_comap_range A d).ge hd
  refine ⟨A,inferInstance,inferInstance,inferInstance,std.1.some, ?_⟩
  rw [IsScalarTower.algebraMap_eq R B A, Sp.map_comp]
  exact ⟨pre _ p,y,rfl⟩

attribute [local instance] EtSite.sp_etale

public lemma finite_free [Nontrivial R] :
    ∃ (S : Type) (_ : CommRing S) (_ : Algebra R S) (_ : Module.Finite R S)
      (_ : Module.Free R S) (_ : Nontrivial S),
      ∀ q : PrimeSpectrum S, ∃ d ∉ q.asIdeal,
        P (Sp.map (algebraMap R (Localization.Away d))) := by
  choose A ring alg et E p h using chart P pre cover
  obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover
    (fun x => Set.range (Sp.map (algebraMap R (A x))))
    (fun _ => (Scheme.Hom.isOpenMap _).isOpen_range)
    (fun x _ => Set.mem_iUnion.mpr ⟨x,h x⟩)
  obtain ⟨S,_,_,_,_,_,sp⟩ := simultaneous (fun i => (E i).f) (fun i => (E i).monic_f) s
  refine ⟨S,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,
    fun q => ?_⟩
  obtain ⟨x,hx,hq⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ (Sp.map (algebraMap R S) q)))
  obtain ⟨d,hd,⟨g⟩⟩ := chart_lift (E x) (sp x hx) q hq
  refine ⟨d,hd,?_⟩
  rw [← g.comp_algebraMap, Sp.map_comp]
  exact pre _ (p x)

public lemma zar [Nontrivial R] :
    ∃ (S : Type) (_ : CommRing S) (_ : Algebra R S) (_ : Module.Finite R S)
      (_ : Module.Free R S) (_ : Nontrivial S),
      ∀ x : Sp S, ∃ (V : Scheme.{0}) (i : V ⟶ Sp S),
        IsOpenImmersion i ∧ P (i ≫ Sp.map (algebraMap R S)) ∧ x ∈ Set.range i := by
  obtain ⟨S,_,_,_,_,_,h⟩ := finite_free P pre cover
  refine ⟨S,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,
    fun x => ?_⟩
  obtain ⟨d,hd,p⟩ := h x
  rw [IsScalarTower.algebraMap_eq R S _, Sp.map_comp] at p
  exact ⟨_,_,IsOpenImmersion.of_isLocalization d,p,(PrimeSpectrum.localization_away_comap_range _ d).ge hd⟩

end OAI.AlgebraicGeometry.FunctionFieldBSD.EtRefine
